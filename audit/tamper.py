"""Adversarial tamper test suite for gsvm2rl-svm-bounds.
Runs identically under standard Python and `python3 -O` (zero `assert` statements),
propagating `-O` to Verifier B and reporting both distinct tamper cases and total
verifier-and-guard executions transparently."""

import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import guard


def fail(msg):
    raise RuntimeError(f"TAMPER SUITE FAILURE: {msg}")


def require(cond, msg):
    if not cond:
        fail(msg)


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def write_gz(path, text, trailing_bytes=b""):
    payload = text if isinstance(text, bytes) else text.encode("ascii")
    with open(path, "wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as gz:
            gz.write(payload)
        if trailing_bytes:
            raw.write(trailing_bytes)


def build_synthetic_fixture(tmp):
    """Build a valid 4-point gsvm2rl99 MPS + exact solution + valid 5-leaf tree cert
    exercising ALL 4 split disjunctions (var, set0, set1, setk)."""
    mps_lines = [
        "NAME          gsvm2rl99",
        "ROWS",
        " N  obj",
    ]
    for i in range(4):
        mps_lines.append(f" G  R{i}")
    for i in range(4):
        mps_lines.append(f" G  R{4 + i}")
    for i in range(4):
        mps_lines.append(f" L  R{8 + i}")
    mps_lines.append("COLUMNS")
    for j in range(4):
        mps_lines.append(f"    s_{j+1}  obj  1  R{4+j}  1")
        mps_lines.append(f"    s_{j+1}  R{8+j}  -1")
    for j in range(4):
        mps_lines.append(f"    u_{j+1}  R{4+j}  1  R{8+j}  1")
    for i in range(4):
        yv = "1" if i % 2 == 0 else "-1"
        mps_lines.append(f"    b  R{i}  {yv}")
    for i in range(4):
        mps_lines.append(f"    xi_{i+1}  obj  1  R{i}  1")
    mps_lines.append("    MARK0000  'MARKER'  'INTORG'")
    for i in range(4):
        mps_lines.append(f"    z_{i+1}  obj  2  R{i}  100")
    mps_lines.append("    MARK0001  'MARKER'  'INTEND'")
    mps_lines.append("RHS")
    for i in range(4):
        mps_lines.append(f"    rhs  R{i}  1")
    mps_lines.append("BOUNDS")
    for i in range(4):
        mps_lines.append(f" UP bnd  xi_{i+1}  2")
    for i in range(4):
        mps_lines.append(f" UP bnd  z_{i+1}  1")
    for j in range(4):
        mps_lines.append(f" FR bnd  u_{j+1}")
    mps_lines.append(" FR bnd  b")
    mps_lines.append("ENDATA")
    mps_text = "\n".join(mps_lines) + "\n"

    sol_lines = ["=obj= 4.0"]
    for i in range(4):
        sol_lines.append(f"xi_{i+1} 1")
    sol_text = "\n".join(sol_lines) + "\n"

    cert_lines = [
        "GSVM2RL_CERT_V1",
        "INSTANCE 99 4",
        "GLOBAL_LB 3 1",
        "CUTS 2",
        "C 0 2 0 1 2 1 1 2",
        "C 1 2 2 1 2 3 1 2",
        "SPLITS 4",
        "S 0 var 1 2 0",
        "S 1 set0 3 4 2 1 2",
        "S 2 set1 5 6 2 1 2",
        "S 4 setk 7 8 1 4 0 1 2 3",
        "LEAVES 5",
        "L 3 4 1 2 0 2 1 1 2 1 | 0",
        "L 5 4 1 2 0 2 1 1 2 1 | 0",
        "L 6 4 1 2 0 2 1 1 2 1 | 0",
        "L 7 4 1 2 0 2 1 1 2 1 | 0",
        "L 8 3 1 2 0 1 1 1 1 1 | 1 0 1 1",
        "END",
    ]
    cert_text = "\n".join(cert_lines) + "\n"

    mps_p = tmp / "gsvm2rl99.mps.gz"
    sol_p = tmp / "gsvm2rl99_sol1.sol.gz"
    cert_p = tmp / "gsvm2rl99.cert.gz"
    pins_p = tmp / "pins.tsv"
    write_gz(mps_p, mps_text)
    write_gz(sol_p, sol_text)
    write_gz(cert_p, cert_text)
    pins_text = (
        f"gsvm2rl99.mps.gz\t{sha256_bytes(mps_p.read_bytes())}\tlocal\n"
        f"gsvm2rl99_sol1.sol.gz\t{sha256_bytes(sol_p.read_bytes())}\tlocal\n"
    )
    pins_p.write_text(pins_text, encoding="utf-8")
    return mps_text, sol_text, cert_text, mps_p, sol_p, cert_p, pins_p


def run_verifier(vname, exe_A, exe_SA, verify_py, mps_p, cert_p, pins_p, sol_p):
    py_flags = ["-O", "-IB"] if not __debug__ else ["-IB"]
    if vname == "A":
        cmd = [str(exe_A), str(mps_p), str(cert_p), str(pins_p), str(sol_p)]
    elif vname == "SA":
        cmd = [str(exe_SA), str(mps_p), str(cert_p), str(pins_p), str(sol_p)]
    else:
        cmd = [sys.executable, *py_flags, str(verify_py), str(mps_p), str(cert_p), str(pins_p), str(sol_p)]
    return subprocess.run(cmd, capture_output=True, text=True, check=False)


def main():
    if len(sys.argv) != 3:
        sys.stderr.write("Usage: tamper.py <out_dir> <data_dir>\n")
        sys.exit(1)
    out_dir = Path(sys.argv[1])
    data_dir = Path(sys.argv[2])
    root = Path(__file__).resolve().parent.parent
    exe_A = out_dir / "A"
    exe_SA = out_dir / "SA"
    verify_py = root / "verify" / "verify_py.py"
    verifiers = ["A", "SA", "B"]

    distinct = 0
    executions = 0
    with tempfile.TemporaryDirectory(prefix="gsvm_tamper_") as td:
        tmp = Path(td)
        mps_text, sol_text, cert_text, mps_p, sol_p, cert_p, pins_p = build_synthetic_fixture(tmp)

        # Baseline: synthetic fixture MUST pass all 3 verifiers!
        for v in verifiers:
            r = run_verifier(v, exe_A, exe_SA, verify_py, mps_p, cert_p, pins_p, sol_p)
            require(r.returncode == 0, f"Synthetic baseline failed on {v}: {r.stderr}")

        def expect_reject_all(label, mps_t=None, sol_t=None, cert_t=None, bad_pin=None,
                              mps_trail=b"", cert_trail=b"", extra_pin_prefix=""):
            nonlocal distinct, executions
            t_mps = tmp / "t_mps" / "gsvm2rl99.mps.gz"
            t_sol = tmp / "t_mps" / "gsvm2rl99_sol1.sol.gz"
            t_cert = tmp / "t_mps" / "gsvm2rl99.cert.gz"
            t_pins = tmp / "t_mps" / "pins.tsv"
            t_mps.parent.mkdir(exist_ok=True)
            write_gz(t_mps, mps_text if mps_t is None else mps_t, trailing_bytes=mps_trail)
            write_gz(t_sol, sol_text if sol_t is None else sol_t)
            write_gz(t_cert, cert_text if cert_t is None else cert_t, trailing_bytes=cert_trail)
            h_mps = sha256_bytes(t_mps.read_bytes())
            h_sol = sha256_bytes(t_sol.read_bytes())
            if bad_pin == "mps":
                h_mps = "0" * 64
            elif bad_pin == "sol":
                h_sol = "0" * 64
            if bad_pin == "missing":
                t_pins.write_text("# empty\n", encoding="utf-8")
            else:
                t_pins.write_text(
                    extra_pin_prefix + f"gsvm2rl99.mps.gz\t{h_mps}\tlocal\ngsvm2rl99_sol1.sol.gz\t{h_sol}\tlocal\n",
                    encoding="utf-8",
                )
            distinct += 1
            for v in verifiers:
                r = run_verifier(v, exe_A, exe_SA, verify_py, t_mps, t_cert, t_pins, t_sol)
                require(r.returncode != 0, f"Tamper '{label}' was ACCEPTED by {v}!")
                executions += 1

        # Verify all-row linking violation detection on synthetic solution (u_1=1, s_1=0 -> max_row_viol >= 1.0)
        lv_mps = tmp / "lv_check" / "gsvm2rl99.mps.gz"
        lv_sol = tmp / "lv_check" / "gsvm2rl99_sol1.sol.gz"
        lv_cert = tmp / "lv_check" / "gsvm2rl99.cert.gz"
        lv_pins = tmp / "lv_check" / "pins.tsv"
        lv_mps.parent.mkdir(exist_ok=True)
        write_gz(lv_mps, mps_text)
        write_gz(lv_sol, sol_text + "u_1 1\ns_1 0\n")
        write_gz(lv_cert, cert_text)
        lv_pins.write_text(
            f"gsvm2rl99.mps.gz\t{sha256_bytes(lv_mps.read_bytes())}\tlocal\n"
            f"gsvm2rl99_sol1.sol.gz\t{sha256_bytes(lv_sol.read_bytes())}\tlocal\n",
            encoding="utf-8",
        )
        for v in verifiers:
            r = run_verifier(v, exe_A, exe_SA, verify_py, lv_mps, lv_cert, lv_pins, lv_sol)
            require(r.returncode == 0, f"Linking-row violation probe failed on {v}: {r.stderr}")
            jdata = json.loads(r.stdout.strip().splitlines()[-1])
            require(jdata["solutions"][0]["max_row_viol"] >= 1.0, f"{v} missed linking-row violation: {jdata}")

        # === GROUP 1: Raw MPS, Gzip & Pin Integrity (22 distinct x 3 = 66 executions) ===
        expect_reject_all("mps_sha_mismatch", bad_pin="mps")
        expect_reject_all("sol_sha_mismatch", bad_pin="sol")
        expect_reject_all("pin_entry_missing", bad_pin="missing")
        expect_reject_all("mps_row_type_flip", mps_t=mps_text.replace(" G  R0", " L  R0"))
        expect_reject_all("mps_rhs_change", mps_t=mps_text.replace("    rhs  R0  1", "    rhs  R0  2"))
        expect_reject_all("mps_bigM_change", mps_t=mps_text.replace("z_1  obj  2  R0  100", "z_1  obj  2  R0  99"))
        expect_reject_all("mps_xi_up_change", mps_t=mps_text.replace("UP bnd  xi_1  2", "UP bnd  xi_1  3"))
        expect_reject_all("mps_s_obj_change", mps_t=mps_text.replace("s_1  obj  1  R4  1", "s_1  obj  2  R4  1"))
        expect_reject_all("mps_b_coeff_zero", mps_t=mps_text.replace("b  R0  1", "b  R0  0"))
        expect_reject_all("mps_missing_endata", mps_t=mps_text.replace("ENDATA", ""))
        expect_reject_all("mps_z_not_binary_bnd", mps_t=mps_text.replace("UP bnd  z_1  1", "UP bnd  z_1  2"))
        expect_reject_all("sol_non_binary_z", sol_t=sol_text + "z_1 0.5\n")
        # Strict MPS, gzip, and base-10 integer parser edge cases
        expect_reject_all("mps_objsense_max", mps_t=mps_text.replace("ROWS\n", "OBJSENSE\n MAX\nROWS\n"))
        expect_reject_all("mps_ranges_section", mps_t=mps_text.replace("BOUNDS\n", "RANGES\n    rng  R0  1\nBOUNDS\n"))
        expect_reject_all("mps_rhs_obj_const", mps_t=mps_text.replace("RHS\n", "RHS\n    rhs  obj  10\n"))
        expect_reject_all("mps_dup_row_name", mps_t=mps_text.replace(" G  R0\n", " G  R0\n G  R0\n"))
        expect_reject_all("mps_dup_col_row_coeff", mps_t=mps_text.replace("    xi_1  obj  1  R0  1\n", "    xi_1  obj  1  R0  1\n    xi_1  R0  1\n"))
        expect_reject_all("mps_unknown_section", mps_t=mps_text.replace("ENDATA\n", "BOGUSSEC\nENDATA\n"))
        expect_reject_all("mps_trailing_after_endata", mps_t=mps_text + "TRAILING_DATA\n")
        expect_reject_all("cert_hex_int_token", cert_t=cert_text.replace("INSTANCE 99 4", "INSTANCE 0x63 4"))
        expect_reject_all("gz_trailing_bytes_mps", mps_trail=b"\x00extra")
        expect_reject_all("gz_trailing_bytes_cert", cert_trail=b"\x00extra")
        # Strict MPS marker/section/bound/numeric grammar & strict solution/pin parsing
        expect_reject_all(
            "mps_col_marker_intorg_spoof",
            mps_t=mps_text.replace("    MARK0000  'MARKER'  'INTORG'", "    zz  obj  -9  MARKER  INTORG\n    MARK0000  'MARKER'  'INTORG'"),
        )
        expect_reject_all(
            "mps_col_xmarker_intend_spoof",
            mps_t=mps_text.replace("    MARK0000  'MARKER'  'INTORG'", "    xMARKER_INTEND  R0  1  R1  1\n    MARK0000  'MARKER'  'INTORG'"),
        )
        expect_reject_all(
            "mps_unterminated_intorg",
            mps_t=mps_text.replace("    MARK0001  'MARKER'  'INTEND'\n", ""),
        )
        expect_reject_all(
            "mps_nested_intorg",
            mps_t=mps_text.replace("    MARK0000  'MARKER'  'INTORG'", "    MARK0000  'MARKER'  'INTORG'\n    MARK0002  'MARKER'  'INTORG'"),
        )
        expect_reject_all(
            "mps_unmatched_intend",
            mps_t=mps_text.replace("    MARK0001  'MARKER'  'INTEND'", "    MARK0001  'MARKER'  'INTEND'\n    MARK0002  'MARKER'  'INTEND'"),
        )
        expect_reject_all("mps_rows_extra_token", mps_t=mps_text.replace("ROWS\n", "ROWS MAX\n"))
        expect_reject_all("mps_columns_extra_token", mps_t=mps_text.replace("COLUMNS\n", "COLUMNS EXTRA\n"))
        expect_reject_all("mps_underscore_decimal", mps_t=mps_text.replace("z_1  obj  2  R0  100", "z_1  obj  2  R0  1_00"))
        expect_reject_all("mps_fr_bound_extra_val", mps_t=mps_text.replace(" FR bnd  b", " FR bnd  b  1"))
        expect_reject_all("sol_exact_1e5_int_viol", sol_t=sol_text + "z_1 0.00001\n")
        expect_reject_all("sol_dup_var", sol_t=sol_text + "z_1 0.5\nz_1 0\n")
        expect_reject_all("sol_3tok_junk", sol_t=sol_text + "z_1 0.5 junk\n")
        expect_reject_all("sol_unknown_var", sol_t=sol_text + "bogus_var 1.0\n")
        expect_reject_all("sol_dup_obj_header", sol_t="=obj= 4.0\n" + sol_text)
        expect_reject_all("pin_duplicate_key", extra_pin_prefix=f"gsvm2rl99.mps.gz\t{'a' * 64}\tlocal\n")
        # Differential byte, line-splitting, control-char, certificate-header, and MPS section-order grammar tests
        expect_reject_all(
            "mps_comment_cr_inject",
            mps_t=mps_text.replace("    u_4  R7  1  R11  1\n", "    u_4  R7  1  R11  1\n*note\r    u_4  R0  7\n"),
        )
        expect_reject_all("mps_cr_only_endings", mps_t=mps_text.replace("\n", "\r"))
        expect_reject_all("sol_cr_only_endings", sol_t=sol_text.replace("\n", "\r"))
        expect_reject_all("cert_leading_space_header", cert_t=cert_text.replace("GSVM2RL_CERT_V1", " GSVM2RL_CERT_V1", 1))
        expect_reject_all("cert_ws_only_line_before_cuts", cert_t=cert_text.replace("CUTS 2", "   \nCUTS 2", 1))
        expect_reject_all("mps_embedded_formfeed", mps_t=mps_text.replace("NAME          gsvm2rl99", "NAME\x0cgsvm2rl99", 1))
        expect_reject_all("mps_embedded_nel_byte", mps_t=mps_text.encode("ascii").replace(b"NAME          gsvm2rl99", b"NAME\x85gsvm2rl99", 1))
        expect_reject_all("mps_missing_name_section", mps_t=mps_text.replace("NAME          gsvm2rl99\n", "", 1))
        rhs_blk = mps_text[mps_text.index("RHS\n") : mps_text.index("BOUNDS\n")]
        expect_reject_all(
            "mps_rhs_before_columns",
            mps_t=mps_text.replace(rhs_blk, "", 1).replace("COLUMNS\n", rhs_blk + "COLUMNS\n", 1),
        )
        expect_reject_all("cert_double_cr_lf", cert_t=cert_text.replace("GSVM2RL_CERT_V1\n", "GSVM2RL_CERT_V1\r\r\n", 1))

        # Positive 4,500-digit integer parity probe (must be ACCEPTED identically by A, SA, and B!)
        big_num = "1" + "0" * 4500
        big_den = "2" + "0" * 4500
        big_cert_p = tmp / "t_mps" / "gsvm2rl99_big.cert.gz"
        write_gz(big_cert_p, cert_text.replace("C 0 2 0 1 2 1 1 2", f"C 0 2 0 {big_num} {big_den} 1 1 2", 1))
        for v in verifiers:
            r_big = run_verifier(v, exe_A, exe_SA, verify_py, mps_p, big_cert_p, pins_p, sol_p)
            require(r_big.returncode == 0, f"Positive 4500-digit integer parity probe failed on {v}: {r_big.stderr}")

        # === GROUP 2: 1-Fold Cut Soundness (16 distinct x 3 = 48 executions) ===
        expect_reject_all("cut_sum_gt_1", cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", "C 0 2 0 2 3 1 1 2"))
        expect_reject_all("cut_sum_lt_1", cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", "C 0 2 0 1 3 1 1 2"))
        expect_reject_all("cut_ydot_pos", cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", "C 0 2 0 1 2 2 1 2"))
        expect_reject_all("cut_ydot_neg", cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", "C 0 2 1 1 2 3 1 2"))
        expect_reject_all("cut_neg_lam", cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", "C 0 2 0 -1 2 1 3 2"))
        expect_reject_all("cut_zero_lam", cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", "C 0 2 0 0 2 1 1 1"))
        expect_reject_all("cut_zero_den", cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", "C 0 2 0 1 0 1 1 2"))
        expect_reject_all("cut_neg_den", cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", "C 0 2 0 1 -2 1 1 2"))
        expect_reject_all("cut_dup_index", cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", "C 0 2 0 1 2 0 1 2"))
        expect_reject_all("cut_idx_oob_hi", cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", "C 0 2 0 1 2 4 1 2"))
        expect_reject_all("cut_idx_oob_lo", cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", "C 0 2 -1 1 2 1 1 2"))
        expect_reject_all("cut_id_order", cert_t=cert_text.replace("C 1 2", "C 2 2"))
        expect_reject_all("cut_ksup_1", cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", "C 0 1 0 1 1"))
        expect_reject_all("cut_count_zero", cert_t=cert_text.replace("CUTS 2", "CUTS 0"))
        expect_reject_all("cut_truncated", cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", "C 0 2 0 1 2 1 1"))
        expect_reject_all("cut_violates_sol", sol_t="=obj= 1.0\nxi_1 0\nxi_2 0\nxi_3 1\nxi_4 1\n")

        # === GROUP 3: Partition Tree Completeness & Disjunctions (22 distinct x 3 = 66 executions) ===
        expect_reject_all("tree_missing_leaf", cert_t=cert_text.replace("LEAVES 5\nL 3 4 1 2 0 2 1 1 2 1 | 0\n", "LEAVES 4\n"))
        expect_reject_all("tree_extra_orphan_leaf", cert_t=cert_text.replace("LEAVES 5", "LEAVES 6").replace("END", "L 99 4 1 2 0 2 1 1 2 1 | 0\nEND"))
        expect_reject_all("tree_cycle", cert_t=cert_text.replace("S 4 setk 7 8 1 4 0 1 2 3", "S 4 setk 7 0 1 4 0 1 2 3"))
        expect_reject_all("tree_dag_shared_leaf", cert_t=cert_text.replace("S 4 setk 7 8 1 4 0 1 2 3", "S 4 setk 7 7 1 4 0 1 2 3"))
        expect_reject_all("tree_missing_root", cert_t=cert_text.replace("S 0 var 1 2 0", "S 9 var 1 2 0"))
        expect_reject_all("tree_dup_split_id", cert_t=cert_text.replace("SPLITS 4", "SPLITS 5").replace("S 4 setk", "S 2 var 7 8 3\nS 4 setk"))
        expect_reject_all("tree_collide_leaf_split", cert_t=cert_text.replace("L 8 ", "L 4 "))
        expect_reject_all("tree_rebranch_f0", cert_t=cert_text.replace("S 1 set0 3 4 2 1 2", "S 1 var 3 4 0"))
        expect_reject_all("tree_rebranch_f1", cert_t=cert_text.replace("S 2 set1 5 6 2 1 2", "S 2 var 5 6 0"))
        expect_reject_all("tree_var_oob", cert_t=cert_text.replace("S 0 var 1 2 0", "S 0 var 1 2 4"))
        expect_reject_all("tree_set0_conflict_f1", cert_t=cert_text.replace("S 2 set1 5 6 2 1 2", "S 2 set0 5 6 2 0 1"))
        expect_reject_all("tree_set1_conflict_f0", cert_t=cert_text.replace("S 1 set0 3 4 2 1 2", "S 1 set1 3 4 2 0 1"))
        expect_reject_all("tree_set0_len1", cert_t=cert_text.replace("S 1 set0 3 4 2 1 2", "S 1 set0 3 4 1 1"))
        expect_reject_all("tree_set1_dup_s", cert_t=cert_text.replace("S 2 set1 5 6 2 1 2", "S 2 set1 5 6 2 1 1"))
        expect_reject_all("tree_setk_neg_k", cert_t=cert_text.replace("S 4 setk 7 8 1 4 0 1 2 3", "S 4 setk 7 8 -1 4 0 1 2 3"))
        expect_reject_all("tree_setk_len1", cert_t=cert_text.replace("S 4 setk 7 8 1 4 0 1 2 3", "S 4 setk 7 8 1 1 0"))
        expect_reject_all("tree_setk_dup_s", cert_t=cert_text.replace("S 4 setk 7 8 1 4 0 1 2 3", "S 4 setk 7 8 1 4 0 1 2 2"))
        expect_reject_all("tree_unknown_kind", cert_t=cert_text.replace("S 0 var 1 2 0", "S 0 foo 1 2 0"))
        expect_reject_all("tree_missing_end", cert_t=cert_text.replace("END\n", ""))
        expect_reject_all("tree_trailing_junk", cert_t=cert_text + "JUNK\n")
        expect_reject_all("cert_bad_header", cert_t=cert_text.replace("GSVM2RL_CERT_V1", "GSVM2RL_CERT_V0"))
        expect_reject_all("cert_bad_n", cert_t=cert_text.replace("INSTANCE 99 4", "INSTANCE 99 5"))

        # === GROUP 4: Leaf Dual Multipliers & Weak-Duality Bounds (14 distinct x 3 = 42 executions) ===
        expect_reject_all("leaf_neg_act_c", cert_t=cert_text.replace("L 3 4 1 2 0 2 1 1 2 1 | 0", "L 3 4 1 2 0 -2 1 1 2 1 | 0"))
        expect_reject_all("leaf_zero_den_c", cert_t=cert_text.replace("L 3 4 1 2 0 2 1 1 2 1 | 0", "L 3 4 1 2 0 2 0 1 2 1 | 0"))
        expect_reject_all("leaf_oob_cut_id", cert_t=cert_text.replace("L 3 4 1 2 0 2 1 1 2 1 | 0", "L 3 4 1 2 9 2 1 1 2 1 | 0"))
        expect_reject_all("leaf_neg_act_b", cert_t=cert_text.replace("| 1 0 1 1", "| 1 0 -1 1"))
        expect_reject_all("leaf_oob_bi", cert_t=cert_text.replace("| 1 0 1 1", "| 1 5 1 1"))
        expect_reject_all("leaf_missing_pipe", cert_t=cert_text.replace("L 3 4 1 2 0 2 1 1 2 1 | 0", "L 3 4 1 2 0 2 1 1 2 1 0"))
        expect_reject_all("leaf_inflated_lb", cert_t=cert_text.replace("L 3 4 1 2 0 2 1 1 2 1 | 0", "L 3 5 1 2 0 2 1 1 2 1 | 0"))
        expect_reject_all("leaf_deflated_lb", cert_t=cert_text.replace("L 3 4 1 2 0 2 1 1 2 1 | 0", "L 3 3 1 2 0 2 1 1 2 1 | 0"))
        expect_reject_all("leaf_zero_lb_den", cert_t=cert_text.replace("L 3 4 1 2 0 2 1 1 2 1 | 0", "L 3 4 0 2 0 2 1 1 2 1 | 0"))
        expect_reject_all("global_lb_inflated", cert_t=cert_text.replace("GLOBAL_LB 3 1", "GLOBAL_LB 4 1"))
        expect_reject_all("global_lb_deflated", cert_t=cert_text.replace("GLOBAL_LB 3 1", "GLOBAL_LB 2 1"))
        expect_reject_all("leaf_dropped_cut", cert_t=cert_text.replace("L 3 4 1 2 0 2 1 1 2 1 | 0", "L 3 4 1 1 0 2 1 | 0"))
        expect_reject_all("leaf_dropped_br", cert_t=cert_text.replace("L 8 3 1 2 0 1 1 1 1 1 | 1 0 1 1", "L 8 3 1 2 0 1 1 1 1 1 | 0"))
        expect_reject_all("leaf_neg_nac", cert_t=cert_text.replace("L 3 4 1 2 0 2 1 1 2 1 | 0", "L 3 4 1 -1 | 0"))

        # === GROUP 5: Real gsvm2rl9 Certificate & Pin Tampers (6 distinct x 3 = 18 executions) ===
        real_mps = data_dir / "gsvm2rl9.mps.gz"
        real_sol = data_dir / "gsvm2rl9_sol1.sol.gz"
        real_cert_gz = root / "certs" / "gsvm2rl9.cert.gz"
        real_pins = root / "data" / "miplib_pins.tsv"
        with gzip.open(real_cert_gz, "rt", encoding="ascii") as rf:
            real_lines = rf.read().splitlines()

        def expect_real_reject(label, mod_lines=None, bad_pin_target=None):
            nonlocal distinct, executions
            rc_tmp = tmp / "real_cert.gz"
            rp_tmp = tmp / "real_pins.tsv"
            if mod_lines is not None:
                write_gz(rc_tmp, "\n".join(mod_lines) + "\n")
                use_cert = rc_tmp
            else:
                use_cert = real_cert_gz
            if bad_pin_target is not None:
                pt = real_pins.read_text(encoding="utf-8").splitlines()
                pt2 = [
                    (ln.split("\t")[0] + "\t" + ("0" * 64) + "\t" + ln.split("\t")[2])
                    if ln.startswith(bad_pin_target + "\t")
                    else ln
                    for ln in pt
                ]
                rp_tmp.write_text("\n".join(pt2) + "\n", encoding="utf-8")
                use_pins = rp_tmp
            else:
                use_pins = real_pins
            distinct += 1
            for v in verifiers:
                r = run_verifier(v, exe_A, exe_SA, verify_py, real_mps, use_cert, use_pins, real_sol)
                require(r.returncode != 0, f"Real tamper '{label}' ACCEPTED by {v}!")
                executions += 1

        l1 = list(real_lines)
        p_glb = l1[2].split()
        l1[2] = f"GLOBAL_LB {int(p_glb[1]) + 1} {p_glb[2]}"
        expect_real_reject("real9_inflated_glb", mod_lines=l1)
        l2 = list(real_lines)
        p_c0 = l2[4].split()
        p_c0[4] = str(int(p_c0[4]) + 1)
        l2[4] = " ".join(p_c0)
        expect_real_reject("real9_cut0_num_plus1", mod_lines=l2)
        l3 = [ln for ln in real_lines[:-2]] + ["END"]
        expect_real_reject("real9_dropped_leaf", mod_lines=l3)
        l4 = list(real_lines)
        for idx_l, ln in enumerate(l4):
            if ln.startswith("L "):
                ps = ln.split()
                ps[2] = str(int(ps[2]) + 1)
                l4[idx_l] = " ".join(ps)
                break
        expect_real_reject("real9_leaf_lb_plus1", mod_lines=l4)
        expect_real_reject("real9_bad_mps_pin", bad_pin_target="gsvm2rl9.mps.gz")
        expect_real_reject("real9_bad_sol_pin", bad_pin_target="gsvm2rl9_sol1.sol.gz")

        # === GROUP 6: Lean Source, lakefile.toml & Merkle-AST Export Guard ===
        tp = guard.load_type_pins(root)
        lean_src = (root / "lean" / "Gsvm2rl.lean").read_text(encoding="utf-8")
        lake_src = (root / "lean" / "lakefile.toml").read_text(encoding="utf-8")
        guard.source(lean_src, tp["theorems"], tp["declarations"])
        guard.check_lakefile(lake_src)

        def expect_guard_fail(label, fn):
            nonlocal distinct, executions
            try:
                fn()
            except Exception:
                distinct += 1
                executions += 1
                return
            fail(f"Guard tamper '{label}' was NOT rejected!")

        banned_list = (
            "prelude module elab command_elab term_elab elab_rules run_elab "
            "run_meta run_tac run_cmd initialize builtin_initialize simproc declare_syntax_cat "
            "default_instance implemented_by export axiom sorry admit unsafe partial syntax "
            "macro macro_rules notation infix infixl infixr set_option attribute native_decide "
            "extern opaque example postulate meta local scoped deriving mutual"
        ).split()
        for kw in banned_list:
            expect_guard_fail(f"lean_banned_{kw}", lambda kw=kw: guard.source(lean_src + f"\n{kw}\n", tp["theorems"], tp["declarations"]))

        expect_guard_fail("lean_double_import", lambda: guard.source("import Init\n" + lean_src, tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_wrong_import", lambda: guard.source(lean_src.replace("import Init", "import Mathlib", 1), tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_wrong_ns", lambda: guard.source(lean_src.replace("namespace Gsvm2rl", "namespace Fake", 1), tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_hash_check", lambda: guard.source(lean_src + "\n#check Q\n", tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_hash_eval", lambda: guard.source(lean_src + "\n#eval 1\n", tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_hash_reduce", lambda: guard.source(lean_src + "\n#reduce Q.zero\n", tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_meta_ident", lambda: guard.source(lean_src + "\ndef z := Lean\n", tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_unclosed_comment", lambda: guard.source(lean_src + "\n/- unclosed\n", tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_unmatched_close", lambda: guard.source(lean_src + "\n-/\n", tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_nested_comment_unclosed", lambda: guard.source(lean_src + "\n/- /- inner -/\n", tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_string_quote", lambda: guard.source(lean_src + '\ndef s := "hi"\n', tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_backtick_quote", lambda: guard.source(lean_src + "\ndef s := `hi\n", tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_guillemet_open", lambda: guard.source(lean_src + "\ndef «x» := 1\n", tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_comment_masked_sorry", lambda: guard.source(lean_src + "\n/- ok -/ sorry\n", tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_theorem_renamed", lambda: guard.source(lean_src.replace("theorem q_le_refl", "theorem q_le_reflx", 1), tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_theorem_added", lambda: guard.source(lean_src + "\ntheorem extra : True := trivial\n", tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_theorem_dropped", lambda: guard.source(lean_src.replace("theorem q_le_refl (a : Q) : Q.le a a := Int.le_refl _", ""), tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_decl_added", lambda: guard.source(lean_src + "\ndef extraDef : Nat := 0\n", tp["theorems"], tp["declarations"]))
        # Comment-stripped lakefile.toml attacks
        expect_guard_fail("lakefile_commented_autoimplicit", lambda: guard.check_lakefile(lake_src.replace("autoImplicit = false", "# autoImplicit = false")))
        expect_guard_fail("lakefile_true_autoimplicit", lambda: guard.check_lakefile(lake_src.replace("autoImplicit = false", "autoImplicit = true")))
        expect_guard_fail("lakefile_missing_leanoptions", lambda: guard.check_lakefile(lake_src.replace("[leanOptions]\nautoImplicit = false", "")))
        expect_guard_fail("lean_indented_noncomputable_classical", lambda: guard.source(lean_src.replace("end Gsvm2rl", "  noncomputable def extraChoice : Nat := Classical.choice (inferInstance : Nonempty Nat)\nend Gsvm2rl"), tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_bare_classical_token", lambda: guard.source(lean_src + "\ndef x := Classical\n", tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_abbrev_decl", lambda: guard.source(lean_src.replace("end Gsvm2rl", "abbrev sneaky := Nat\nend Gsvm2rl"), tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_instance_decl", lambda: guard.source(lean_src.replace("end Gsvm2rl", "instance : Inhabited Nat := ⟨0⟩\nend Gsvm2rl"), tp["theorems"], tp["declarations"]))
        expect_guard_fail("lean_private_def", lambda: guard.source(lean_src.replace("end Gsvm2rl", "private def sneaky : Nat := 0\nend Gsvm2rl"), tp["theorems"], tp["declarations"]))
        expect_guard_fail("lakefile_lib_inline_override", lambda: guard.check_lakefile(lake_src + "\nleanOptions = { autoImplicit = true }\n"))
        expect_guard_fail("lakefile_lib_subtable_override", lambda: guard.check_lakefile(lake_src + "\n[lean_lib.leanOptions]\nautoImplicit = true\n"))
        expect_guard_fail("lakefile_more_lean_args_override", lambda: guard.check_lakefile(lake_src + "\nmoreLeanArgs = [\"-DautoImplicit=true\"]\n"))
        expect_guard_fail(
            "lakefile_lib_list_autoimplicit_true",
            lambda: guard.check_lakefile(lake_src + "\nleanOptions = [{ name = \"autoImplicit\", value = true }]\n"),
        )
        expect_guard_fail(
            "lakefile_exe_list_autoimplicit_true",
            lambda: guard.check_lakefile(lake_src + "\n[[lean_exe]]\nname = \"x\"\nleanOptions = [{ name = \"autoImplicit\", value = true }]\n"),
        )
        expect_guard_fail(
            "lakefile_top_list_autoimplicit_true",
            lambda: guard.check_lakefile(lake_src.replace("[leanOptions]\nautoImplicit = false", "leanOptions = [{ name = \"autoImplicit\", value = true }]")),
        )
        expect_guard_fail(
            "lakefile_lib_list_pair_autoimplicit",
            lambda: guard.check_lakefile(lake_src + "\nleanOptions = [[\"autoImplicit\", true]]\n"),
        )

        core_path = out_dir / "lean" / "core.ndjson"
        if core_path.is_file():
            core_lines = core_path.read_text(encoding="utf-8").splitlines()
            guard.check_export(out_dir / "lean", root)

            def expect_core_fail(label, mod_core_lines):
                nonlocal distinct, executions
                p_nd = tmp / "mut.ndjson"
                p_nd.write_text("\n".join(mod_core_lines) + "\n", encoding="utf-8")
                try:
                    pins = guard.kernel_types(p_nd, tp["theorems"])
                    guard.need(pins == tp["type_pins"], "pin mismatch")
                except Exception:
                    distinct += 1
                    executions += 1
                    return
                fail(f"core.ndjson tamper '{label}' was NOT rejected!")

            max_in = max(json.loads(ln)["in"] for ln in core_lines if '"in":' in ln)
            ax_add = [
                json.dumps({"in": max_in + 1, "str": {"pre": 0, "str": "Classical"}}),
                json.dumps({"in": max_in + 2, "str": {"pre": max_in + 1, "str": "choice"}}),
                json.dumps({"axiom": {"name": max_in + 2, "levelParams": [], "type": 0}}),
            ]
            expect_core_fail("core_classical_choice", core_lines + ax_add)
            ax_sorry = [
                json.dumps({"in": max_in + 1, "str": {"pre": 0, "str": "sorryAx"}}),
                json.dumps({"axiom": {"name": max_in + 1, "levelParams": [], "type": 0}}),
            ]
            expect_core_fail("core_sorry_axiom", core_lines + ax_sorry)
            expect_core_fail("core_dup_json_key", ['{"in":999999,"in":999999,"str":{"pre":0,"str":"X"}}'] + core_lines)
            first_in = next(ln for ln in core_lines if '"in":' in ln)
            expect_core_fail("core_dup_in_id", core_lines + [first_in])
            expect_core_fail("core_unknown_decl", core_lines + ['{"bogus":{"name":0}}'])
            thm_idxs = [idx for idx, ln in enumerate(core_lines) if ln.startswith('{"thm":')]
            expect_core_fail("core_drop_last_thm", [ln for idx, ln in enumerate(core_lines) if idx != thm_idxs[-1]])
            m_thm = list(core_lines)
            d_t = json.loads(m_thm[thm_idxs[-1]])
            d_t["thm"]["type"] = 0
            m_thm[thm_idxs[-1]] = json.dumps(d_t)
            expect_core_fail("core_mut_thm_type", m_thm)
            m_lp = list(core_lines)
            d_lp = json.loads(m_lp[thm_idxs[-1]])
            d_lp["thm"]["levelParams"] = [1]
            m_lp[thm_idxs[-1]] = json.dumps(d_lp)
            expect_core_fail("core_thm_level_param", m_lp)
            def_idxs = [idx for idx, ln in enumerate(core_lines) if ln.startswith('{"def":')]
            m_def = list(core_lines)
            d_d = json.loads(m_def[def_idxs[-1]])
            d_d["def"]["value"] = 0
            m_def[def_idxs[-1]] = json.dumps(d_d)
            expect_core_fail("core_mut_def_value", m_def)
            m_dt = list(core_lines)
            d_dt = json.loads(m_dt[def_idxs[-1]])
            d_dt["def"]["type"] = 0
            m_dt[def_idxs[-1]] = json.dumps(d_dt)
            expect_core_fail("core_mut_def_type", m_dt)
            ind_idxs = [idx for idx, ln in enumerate(core_lines) if ln.startswith('{"inductive":')]
            require(len(ind_idxs) > 0, "No inductive records in core.ndjson")
            m_ctor = list(core_lines)
            d_ic = json.loads(m_ctor[ind_idxs[-1]])
            d_ic["inductive"]["ctors"][0]["type"] = 0
            m_ctor[ind_idxs[-1]] = json.dumps(d_ic)
            expect_core_fail("core_mut_ind_ctor", m_ctor)
            m_rec = list(core_lines)
            d_ir = json.loads(m_rec[ind_idxs[-1]])
            d_ir["inductive"]["recs"][0]["rules"][0]["rhs"] = 0
            m_rec[ind_idxs[-1]] = json.dumps(d_ir)
            expect_core_fail("core_mut_ind_rec_rhs", m_rec)
            m_rec_n = list(core_lines)
            d_irn = json.loads(m_rec_n[ind_idxs[-1]])
            d_irn["inductive"]["recs"][0]["numMotives"] = 999
            m_rec_n[ind_idxs[-1]] = json.dumps(d_irn)
            expect_core_fail("core_mut_ind_rec_motives", m_rec_n)
            def make_export_clone(tag):
                dst_d = tmp / f"mut_exp_{tag}"
                shutil.copytree(out_dir / "lean", dst_d)
                return dst_d

            d_ax = make_export_clone("axioms")
            (d_ax / "axioms").write_text("tampered axioms\n", encoding="utf-8")
            expect_guard_fail("core_mut_axioms_file", lambda: guard.check_export(d_ax, root))

            d_cl = make_export_clone("all_ax_classical")
            (d_cl / "all_axioms.tsv").write_text(
                (d_cl / "all_axioms.tsv").read_text(encoding="utf-8") + "Gsvm2rl.extraChoice\tClassical.choice\n",
                encoding="utf-8",
            )
            expect_guard_fail("core_all_axioms_classical", lambda: guard.check_export(d_cl, root))

            d_ex = make_export_clone("all_ax_extra")
            (d_ex / "all_axioms.tsv").write_text(
                (d_ex / "all_axioms.tsv").read_text(encoding="utf-8") + "Gsvm2rl.extraClean\t\n",
                encoding="utf-8",
            )
            expect_guard_fail("core_all_axioms_extra", lambda: guard.check_export(d_ex, root))

            d_su = make_export_clone("setup_autoimp")
            su_p = d_su / ".lake" / "build" / "ir" / "Gsvm2rl.setup.json"
            su_p.write_text(su_p.read_text(encoding="utf-8").replace('"autoImplicit": false', '"autoImplicit": true'), encoding="utf-8")
            expect_guard_fail("core_setup_autoimplicit_true", lambda: guard.check_export(d_su, root))

            d_tr = make_export_clone("trace_autoimp")
            tr_p = d_tr / ".lake" / "build" / "lib" / "lean" / "Gsvm2rl.trace"
            tr_p.write_text(tr_p.read_text(encoding="utf-8").replace("-DautoImplicit=false", "-DautoImplicit=true"), encoding="utf-8")
            expect_guard_fail("core_trace_autoimplicit_true", lambda: guard.check_export(d_tr, root))

            def test_tools_mut(tag, lines_list):
                mr = tmp / f"mut_tools_{tag}"
                (mr / "lean").mkdir(parents=True)
                for fn in ("Gsvm2rl.lean", "lakefile.toml", "type_pins.json"):
                    shutil.copyfile(root / "lean" / fn, mr / "lean" / fn)
                (mr / "lean" / "tools.tsv").write_text("\n".join(lines_list) + ("\n" if lines_list else ""), encoding="utf-8")
                expect_guard_fail(f"lean_tools_{tag}", lambda: guard.check_kernels(mr))

            tt = (root / "lean" / "tools.tsv").read_text(encoding="utf-8").splitlines()
            t0 = tt[0].split("\t"); t0[2] = "0" * 64
            test_tools_mut("sha_tamper", ["\t".join(t0)] + tt[1:])
            test_tools_mut("empty", [])
            test_tools_mut("missing_one", tt[:-1])
            test_tools_mut("dup_entry", tt + [tt[0]])
            first_ax = next(ln for ln in core_lines if ln.startswith('{"axiom":'))
            expect_core_fail("core_dup_axiom", core_lines + [first_ax])

        # === GROUP 7: Inventory, Generic Hygiene & Strong Parity Guard ===
        fake_rel = tmp / "fake_rel"
        (fake_rel / "audit").mkdir(parents=True)
        (fake_rel / "data").mkdir(parents=True)
        (fake_rel / "paper").mkdir(parents=True)
        (fake_rel / "README.md").write_text("ok 123.45\n", encoding="utf-8")
        (fake_rel / "clean.py").write_text("X = 'synthetic_clean'\n", encoding="utf-8")
        manifest_lines = [
            f"{sha256_bytes((fake_rel / 'README.md').read_bytes())}  README.md",
            f"{sha256_bytes((fake_rel / 'clean.py').read_bytes())}  clean.py",
        ]
        (fake_rel / "MANIFEST.sha256").write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")

        leak_dir = tmp / "leak_test"
        leak_dir.mkdir()
        (leak_dir / "bad.md").write_text("path /Users/synthetic_home_fixture/work\n", encoding="utf-8")
        expect_guard_fail("hygiene_mac_home_md", lambda: guard.check_generic_hygiene(leak_dir))
        (leak_dir / "bad.md").unlink()
        (leak_dir / "bad.py").write_text("P = '/home/synthetic_home_fixture/file'\n", encoding="utf-8")
        expect_guard_fail("hygiene_linux_home_py", lambda: guard.check_generic_hygiene(leak_dir))
        (leak_dir / "bad.py").unlink()
        (leak_dir / "bad_win.txt").write_text("C:\\Users\\synthetic_home_fixture\\x\n", encoding="utf-8")
        expect_guard_fail("hygiene_win_home_txt", lambda: guard.check_generic_hygiene(leak_dir))
        (leak_dir / "bad_win.txt").unlink()

        orig_expected = list(guard.EXPECTED_FILES)
        try:
            guard.EXPECTED_FILES = ["README.md", "clean.py"]
            guard.check_inventory(fake_rel)

            def test_inv(label, setup_fn):
                inv_d = tmp / f"inv_{label}"
                shutil.copytree(fake_rel, inv_d)
                setup_fn(inv_d)
                expect_guard_fail(f"inv_{label}", lambda: guard.check_inventory(inv_d))

            test_inv("symlink", lambda d: os.symlink(d / "README.md", d / "link.md"))
            test_inv("pycache", lambda d: (d / "__pycache__").mkdir())
            test_inv("pyc_file", lambda d: (d / "x.pyc").write_bytes(b"pyc"))
            test_inv("extra_file", lambda d: (d / "extra.txt").write_text("hi\n"))
            test_inv("missing_file", lambda d: (d / "clean.py").unlink())
            test_inv("hash_mismatch", lambda d: (d / "README.md").write_text("tampered\n"))
            test_inv("self_manifest", lambda d: (d / "MANIFEST.sha256").write_text(
                (d / "MANIFEST.sha256").read_text() + ("0" * 64) + "  MANIFEST.sha256\n"
            ))
            test_inv("dup_manifest", lambda d: (d / "MANIFEST.sha256").write_text(
                (d / "MANIFEST.sha256").read_text() + (d / "MANIFEST.sha256").read_text().splitlines()[0] + "\n"
            ))
            test_inv("missing_manifest", lambda d: (d / "MANIFEST.sha256").unlink())

            guard.EXPECTED_FILES = ["README.md", "clean.py", "ghost.txt"]
            expect_guard_fail("inv_expected_mismatch", lambda: guard.check_inventory(fake_rel))
        finally:
            guard.EXPECTED_FILES = orig_expected

        # 7.3 Strong Parity falsification attacks
        r_a9 = out_dir / "replay_A_gsvm2rl9.json"
        if r_a9.is_file():
            p_out = tmp / "p_out"
            p_out.mkdir()
            a9_data = json.loads(r_a9.read_text(encoding="utf-8"))
            (p_out / "replay_A_gsvm2rl9.json").write_text(json.dumps(a9_data), encoding="utf-8")
            (p_out / "replay_B_gsvm2rl9.json").write_text(json.dumps(a9_data), encoding="utf-8")

            p_root = tmp / "p_root"
            (p_root / "data").mkdir(parents=True)
            (p_root / "paper").mkdir(parents=True)
            (p_root / "lean").mkdir(parents=True)
            for rel_f in (
                "data/summary.tsv", "data/solutions.tsv", "data/baselines.tsv",
                "lean/type_pins.json", "README.md", "paper/main.tex",
            ):
                shutil.copyfile(root / rel_f, p_root / rel_f)
            guard.check_parity(p_root, p_out, "quick")

            def test_parity_mut(label, mut_fn):
                m_root = tmp / f"pr_{label}"
                m_out = tmp / f"po_{label}"
                shutil.copytree(p_root, m_root)
                shutil.copytree(p_out, m_out)
                mut_fn(m_root, m_out)
                expect_guard_fail(f"parity_{label}", lambda: guard.check_parity(m_root, m_out, "quick"))

            # Verifier mismatches
            def mut_b_field(key, delta):
                def _f(_r, o):
                    d = json.loads((o / "replay_B_gsvm2rl9.json").read_text())
                    d[key] = str(int(d[key]) + delta) if isinstance(d[key], str) else d[key] + delta
                    (o / "replay_B_gsvm2rl9.json").write_text(json.dumps(d))
                return _f

            test_parity_mut("B_num_mismatch", mut_b_field("global_lb_num", 1))
            test_parity_mut("B_leaves_mismatch", mut_b_field("leaves", 1))
            test_parity_mut("B_cuts_mismatch", mut_b_field("cuts", 1))
            test_parity_mut("B_minlhs_mismatch", mut_b_field("min_sol_lhs_num", 1))

            # Falsification: Simultaneous LB inflation across summary + README + paper!
            def mut_simul_lb(r, _o):
                for rf in ("data/summary.tsv", "README.md", "paper/main.tex"):
                    p = r / rf
                    p.write_text(p.read_text().replace("5,378.2329", "5,999.9999"))
            test_parity_mut("simul_lb_inflation", mut_simul_lb)

            # Falsification: Unsafe truncated primal UB in summary.tsv!
            test_parity_mut("unsafe_primal_trunc", lambda r, _o: (r / "data/summary.tsv").write_text(
                (r / "data/summary.tsv").read_text().replace("21.903857", "21.903856")
            ))

            # Falsification: Simultaneous gap_red percentage edit across summary + README + paper!
            def mut_gap_pct(r, _o):
                for rf in ("data/summary.tsv", "README.md", "paper/main.tex"):
                    p = r / rf
                    p.write_text(p.read_text().replace("54.72", "60.00"))
            test_parity_mut("simul_gap_red_edit", mut_gap_pct)

            # Simultaneous remaining gap edit
            def mut_rem_gap(r, _o):
                for rf in ("data/summary.tsv", "README.md", "paper/main.tex"):
                    p = r / rf
                    p.write_text(p.read_text().replace("27.69", "20.00"))
            test_parity_mut("simul_rem_gap_edit", mut_rem_gap)

            # Primal UB edit in README
            test_parity_mut("readme_primal_edit", lambda r, _o: (r / "README.md").write_text(
                (r / "README.md").read_text().replace("7,438.1812", "7,500.0000")
            ))

            # Baseline value edit in paper/main.tex
            test_parity_mut("tex_baseline_edit", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("342.65", "0.00")
            ))

            # Theorem count edit in paper/main.tex
            n_thms = len(tp["theorems"])
            test_parity_mut("tex_theorem_count_edit", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace(f"{n_thms} theorems", "56 theorems")
            ))

            # Solution feasibility flip in paper/main.tex
            test_parity_mut("tex_sol_feas_flip", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace(
                    "\\texttt{gsvm2rl12\\_sol1.sol.gz} & 22.120116381 & 22.120117 & 1.090e-15 & No",
                    "\\texttt{gsvm2rl12\\_sol1.sol.gz} & 22.120116381 & 22.120117 & 1.090e-15 & Yes",
                )
            ))

            # Summary exact_lb_num mismatch
            test_parity_mut("summary_num_mismatch", lambda r, _o: (r / "data/summary.tsv").write_text(
                (r / "data/summary.tsv").read_text().replace(a9_data["global_lb_num"], "12345")
            ))

            # Exact-cell & prose parity falsifications (substring prefix, abstract, COPT, LLM4MIP, dim n, raw sol, viol, runtime, compiled count, dropped sol)
            def mut_prefix_table(prefix_digit):
                def _f(r, _o):
                    for rf in ("README.md", "paper/main.tex"):
                        p_f = r / rf
                        p_f.write_text(p_f.read_text().replace("5,378.2329", f"{prefix_digit}5,378.2329"))
                return _f

            test_parity_mut("prefix_digit_95378", mut_prefix_table("9"))
            test_parity_mut("prefix_digit_15378", mut_prefix_table("1"))
            test_parity_mut("abstract_bound_6378", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("reach 5,378.2329 on", "reach 6,378.2329 on", 1)
            ))
            test_parity_mut("copt_cell_4889", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("2,889.26", "4,889.26")
            ))
            test_parity_mut("llm4mip_cell_tamper", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("12.0993", "11.0000")
            ))
            test_parity_mut("summary_dim_900", lambda r, _o: (r / "data/summary.tsv").write_text(
                (r / "data/summary.tsv").read_text().replace("gsvm2rl9\t200\t", "gsvm2rl9\t900\t", 1)
            ))
            test_parity_mut("tex_raw_sol_obj_edit", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("7438.181021170", "7439.000000000")
            ))
            test_parity_mut("tex_max_row_viol_edit", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("3.638e-12", "4.486e-14")
            ))
            test_parity_mut("tex_static_incumbent_edit", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("incumbent 12.6792", "incumbent 19.9999")
            ))
            test_parity_mut("tex_runtime_prose_edit", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("1,286.6\\,s", "12.3\\,s")
            ))
            test_parity_mut("tex_compiled_count_edit", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("506 compiled", "136 compiled")
            ))

            # Additional parity falsifications: Section 3 prose bounds, cut composition, tamper counts, extra Table 1 row,
            # token-bounded runtimes, Table 3 replay timings, and full-pool baseline row/violation invariants
            test_parity_mut("sec3_rl9_floor_6378", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("exact-$\\Q$ floor $5,378.2329$", "exact-$\\Q$ floor $6,378.2329$", 1)
            ))
            test_parity_mut("sec3_rl11_floor_18129", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("exact-$\\Q$ floor $17,129.2899$", "exact-$\\Q$ floor $18,129.2899$", 1)
            ))
            test_parity_mut("sec3_rl12_floor6_16493767", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("6-decimal floor $15.493767$", "6-decimal floor $16.493767$", 1)
            ))
            test_parity_mut("tex_cut_comp_2680", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("$2,687 / 3,314$", "$2,680 / 3,314$", 1)
            ))
            test_parity_mut("tex_tamper_count_edit", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace(f"executes {guard.EXPECTED_TAMPER_DISTINCT} distinct", "executes 200 distinct", 1)
            ))
            test_parity_mut("readme_tamper_count_edit", lambda r, _o: (r / "README.md").write_text(
                (r / "README.md").read_text().replace(f"**{guard.EXPECTED_TAMPER_DISTINCT} distinct", "**200 distinct", 1)
            ))
            test_parity_mut("tex_tab1_extra_row", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace(
                    "Remaining Gap (of Exact Primal UB) & 27.69\\% & 5.48\\% & 29.26\\% \\\\",
                    "Remaining Gap (of Exact Primal UB) & 27.69\\% & 5.48\\% & 29.26\\% \\\\\nContradictory Extra Row & 0 & 0 & 0 \\\\",
                    1,
                )
            ))
            test_parity_mut("readme_runtime_prefix_91286", lambda r, _o: (r / "README.md").write_text(
                (r / "README.md").read_text().replace("1,286.6 s", "91,286.6 s")
            ))
            test_parity_mut("tex_runtime_prefix_91286", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("1,286.6\\,s", "91,286.6\\,s")
            ))
            test_parity_mut("tex_tab3_timing_932", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("& 32.9s &", "& 932.9s &", 1)
            ))
            test_parity_mut("tsv_zg_mip_rows_edit", lambda r, _o: (r / "data/baselines.tsv").write_text(
                (r / "data/baselines.tsv").read_text().replace("5357\t11.309092", "1135\t11.309092", 1)
            ))
            test_parity_mut("tsv_zg_full_pool_viol_nonzero", lambda r, _o: (r / "data/baselines.tsv").write_text(
                (r / "data/baselines.tsv").read_text().replace("kTimeLimit\t0", "kTimeLimit\t1", 1)
            ))

            def mut_drop_sol_both(_r, o):
                for vf in ("replay_A_gsvm2rl9.json", "replay_B_gsvm2rl9.json"):
                    d = json.loads((o / vf).read_text())
                    d["solutions"] = []
                    (o / vf).write_text(json.dumps(d))

            test_parity_mut("drop_sol_all_verifiers", mut_drop_sol_both)

    mode_str = "-O" if not __debug__ else "std"
    require(distinct == guard.EXPECTED_TAMPER_DISTINCT and executions == guard.EXPECTED_TAMPER_EXEC,
            f"Unexpected tamper counts: distinct={distinct} (expected {guard.EXPECTED_TAMPER_DISTINCT}), "
            f"executions={executions} (expected {guard.EXPECTED_TAMPER_EXEC})")
    print(
        f"TAMPER PASS ({mode_str}): {distinct} distinct tamper cases / "
        f"{executions} total verifier-and-guard executions rejected!",
        flush=True,
    )


if __name__ == "__main__":
    main()
