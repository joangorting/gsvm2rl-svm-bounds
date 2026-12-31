"""Adversarial tamper test suite for gsvm2rl-svm-bounds.
Runs identically under standard Python and `python3 -O` (zero `assert` statements),
propagating `-O` to Verifier B and reporting both distinct tamper cases and total
verifier-and-guard executions transparently."""

import gzip
import hashlib
import json
import os
import pickle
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



def build_synthetic_v2_box_fixture(tmp):
    """Build a valid 6-row gsvm2rl98 MPS + exact solution + valid 91-leaf GSVM2RL_BOX_CERT_V2
    with non-zero rank residual (eps=1/1000 absorbed by delta=1/100), OPT=25/4 (gap=0/1),
    non-empty Z1={2,3}, non-zero incumbent dual alpha, gauge, and I/C/E leaves covering all regimes."""
    n = 6
    P = [4, 4, -6, -6, 0, 0]
    y = [1, -1, 1, -1, 1, -1]
    cx = [3, 3, 1, 1, 1, 1]
    cz = [6, 6, 2, 2, 2, 2]
    mps_lines = ["NAME          gsvm2rl98", "ROWS", " N  obj"]
    for i in range(n):
        mps_lines.append(f" G  R{i}")
    for i in range(n):
        mps_lines.append(f" G  R{n + i}")
    for i in range(n):
        mps_lines.append(f" L  R{2 * n + i}")
    mps_lines.append("COLUMNS")
    for j in range(n):
        mps_lines.append(f"    s_{j + 1}  obj  1  R{n + j}  1")
        mps_lines.append(f"    s_{j + 1}  R{2 * n + j}  -1")
    for j in range(n):
        if j == 0:
            for i in range(n):
                if P[i] != 0:
                    mps_lines.append(f"    u_1  R{i}  {P[i]}")
        elif j == 1:
            mps_lines.append("    u_2  R0  0.001")
        mps_lines.append(f"    u_{j + 1}  R{n + j}  1  R{2 * n + j}  1")
    for i in range(n):
        mps_lines.append(f"    b  R{i}  {y[i]}")
    for i in range(n):
        mps_lines.append(f"    xi_{i + 1}  obj  {cx[i]}  R{i}  1")
    mps_lines.append("    MARK0000  'MARKER'  'INTORG'")
    for i in range(n):
        mps_lines.append(f"    z_{i + 1}  obj  {cz[i]}  R{i}  100")
    mps_lines.append("    MARK0001  'MARKER'  'INTEND'")
    mps_lines.append("RHS")
    for i in range(n):
        mps_lines.append(f"    rhs  R{i}  1")
    mps_lines.append("BOUNDS")
    for i in range(n):
        mps_lines.append(f" UP bnd  xi_{i + 1}  2")
    for i in range(n):
        mps_lines.append(f" UP bnd  z_{i + 1}  1")
    for j in range(n):
        mps_lines.append(f" FR bnd  u_{j + 1}")
    mps_lines.append(" FR bnd  b")
    mps_lines.append("ENDATA")
    mps_text = "\n".join(mps_lines) + "\n"

    sol_text = "=obj= 6.25\ns_1 0.25\nu_1 0.25\nxi_5 1\nxi_6 1\nz_3 1\nz_4 1\n"

    mps_p = tmp / "gsvm2rl98.mps.gz"
    sol_p = tmp / "gsvm2rl98_sol1.sol.gz"
    cert_p = tmp / "gsvm2rl98.cert.gz"
    pins_p = tmp / "pins_v2.tsv"
    write_gz(mps_p, mps_text)
    write_gz(sol_p, sol_text)
    mps_sha = sha256_bytes(mps_p.read_bytes())

    tree_nodes = [
        "S 0 625 100", "S 0 0 100", "S 1 -90 100", "E 1 0 0 | 0 | 0", "S 1 90 100",
        "S 0 -1300 100", "E 1 0 2 4 1 5 1 | 0 | 0", "S 0 -650 100", "E 1 0 2 4 1 5 1 | 0 | 0",
        "S 0 -325 100", "E 1 0 2 4 1 5 1 | 0 | 0", "S 0 -163 100", "E 1 0 2 4 1 5 1 | 0 | 0",
        "S 1 0 100", "E 4 0 5 0 1 1 3 2 2 4 4 5 4 | 0 | 0", "E 4 0 5 0 3 1 1 3 2 4 4 5 4 | 0 | 0",
        "E 1 0 0 | 0 | 0", "S 0 20 100", "S 1 -90 100", "E 1 1 0 | 0 | 0", "S 1 90 100",
        "S 1 0 100", "E 8 8 6 0 24 1 20 2 3 3 7 4 8 5 8 | 0 | 0",
        "E 8 8 6 0 20 1 24 2 7 3 3 4 8 5 8 | 0 | 0", "E 1 1 0 | 0 | 0", "S 0 60 100",
        "S 1 -90 100", "S 1 -5145 100", "E 1 1 0 | 0 | 0", "S 1 -2618 100", "E 1 1 0 | 0 | 0",
        "S 1 -1354 100", "E 1 1 0 | 0 | 0", "S 1 -722 100", "E 1 1 0 | 0 | 0", "S 1 -406 100",
        "E 1 1 0 | 0 | 0", "S 1 -248 100", "E 1 1 0 | 0 | 0", "S 1 -169 100",
        "E 2 2 2 0 4 3 1 | 0 | 0", "S 1 -130 100", "E 2 2 2 0 2 3 1 | 0 | 0", "S 0 40 100",
        "E 2 2 3 0 6 3 1 5 2 | 0 | 0", "E 1 1 0 | 0 | 0", "S 1 90 100", "S 1 0 100",
        "S 1 -45 100", "S 1 -68 100", "S 0 40 100", "E 8 8 4 0 24 3 3 4 8 5 8 | 0 | 0", "C 0",
        "S 0 40 100", "E 1000 1000 4 0 756 3 337 4 1000 5 1000 | 0 | 0", "C 0", "S 1 -23 100",
        "S 0 40 100", "S 1 -34 100", "S 0 30 100", "E 1 1 3 0 3 4 1 5 1 | 0 | 0", "C 0",
        "S 0 30 100", "E 8 8 4 0 24 3 1 4 8 5 8 | 0 | 0", "C 0", "C 0", "S 0 40 100",
        "S 1 -12 100", "S 0 30 100", "S 1 -18 100", "E 20 20 4 0 6 3 1 4 20 5 20 | 0 | 0",
        "C 0", "C 0", "C 0", "C 0", "S 1 45 100", "S 1 22 100", "S 0 40 100", "S 1 11 100",
        "C 0", "S 0 30 100", "S 1 16 100", "C 0", "E 100 100 4 1 31 2 4 4 100 5 100 | 0 | 0",
        "C 0", "C 0", "S 0 40 100", "S 1 33 100", "S 0 30 100", "E 8 8 4 1 24 2 1 4 8 5 8 | 0 | 0",
        "C 0", "S 0 30 100", "E 1 1 3 1 3 4 1 5 1 | 0 | 0", "C 0", "C 0", "S 1 67 100",
        "S 0 40 100", "E 1000 1000 4 1 750 2 333 4 1000 5 1000 | 0 | 0", "C 0", "S 0 40 100",
        "E 8 8 4 1 24 2 3 4 8 5 8 | 0 | 0", "C 0", "S 1 5145 100", "S 1 2617 100", "S 1 1353 100",
        "S 1 721 100", "S 1 405 100", "S 1 247 100", "S 1 168 100", "S 1 129 100", "S 0 40 100",
        "E 2 2 3 1 6 2 1 4 2 | 0 | 0", "E 1 1 0 | 0 | 0", "E 2 2 2 1 2 2 1 | 0 | 0",
        "E 2 2 2 1 4 2 1 | 0 | 0", "E 1 1 0 | 0 | 0", "E 1 1 0 | 0 | 0", "E 1 1 0 | 0 | 0",
        "E 1 1 0 | 0 | 0", "E 1 1 0 | 0 | 0", "E 1 1 0 | 0 | 0", "S 1 -90 100", "S 1 -5145 100",
        "E 1 1 0 | 0 | 0", "S 1 -2618 100", "E 1 1 0 | 0 | 0", "S 1 -1354 100",
        "E 10 10 1 0 2 | 0 | 0", "S 1 -722 100", "E 100 100 2 0 34 3 6 | 0 | 0", "S 1 -406 100",
        "S 0 342 100", "S 1 -564 100", "E 100 100 2 0 43 3 12 | 0 | 0", "S 0 201 100",
        "E 100 100 2 0 58 3 22 | 0 | 0", "E 1 1 0 | 0 | 0", "E 1 1 0 | 0 | 0", "S 0 342 100",
        "S 1 -248 100", "S 0 201 100", "S 1 -327 100", "S 0 130 100", "E 4 4 2 0 2 3 1 | 0 | 0",
        "E 1 1 0 | 0 | 0", "E 100 100 2 0 36 3 7 | 0 | 0", "E 1 1 0 | 0 | 0", "E 1 1 0 | 0 | 0",
        "E 1 1 0 | 0 | 0", "S 1 90 100", "C 0", "S 1 5145 100", "S 1 2617 100", "S 1 1353 100",
        "S 1 721 100", "S 1 405 100", "S 0 342 100", "S 1 247 100", "E 1 1 0 | 0 | 0",
        "S 0 201 100", "S 1 326 100", "E 100 100 2 1 35 2 7 | 0 | 0", "S 0 130 100",
        "E 4 4 2 1 2 2 1 | 0 | 0", "E 1 1 0 | 0 | 0", "E 1 1 0 | 0 | 0", "E 1 1 0 | 0 | 0",
        "S 0 342 100", "S 1 563 100", "S 0 201 100", "E 100 100 2 1 58 2 22 | 0 | 0",
        "E 1 1 0 | 0 | 0", "E 100 100 2 1 43 2 12 | 0 | 0", "E 1 1 0 | 0 | 0",
        "E 100 100 2 1 34 2 6 | 0 | 0", "E 10 10 1 1 2 | 0 | 0", "E 1 1 0 | 0 | 0",
        "E 1 1 0 | 0 | 0", "S 1 6500 100", "E 1 1 0 | 0 | 0", "I 3",
    ]

    cert_lines = [
        "GSVM2RL_BOX_CERT_V2",
        "INSTANCE 98 6 1",
        f"MPS_SHA256 {mps_sha}",
        "GLOBAL_LB 25 4",
        "PRIMAL_UB 25 4",
        "PRIMAL_U 1 0 1 4",
        "PRIMAL_B 0 1",
        "PRIMAL_Z1 2 2 3",
        "FACTOR_SCALE 1000 100 1 100",
        "P_ROW 0 4000",
        "P_ROW 1 4000",
        "P_ROW 2 -6000",
        "P_ROW 3 -6000",
        "P_ROW 4 0",
        "P_ROW 5 0",
        "Q_ROW 0 1000 0 0 0 0 0",
        "ROOT_BOX -2600 -10200 | 1700 10200",
        "ROOT_DUAL 0 1 2 0 1 8 1 1 8",
        "ROOT_DUAL 0 -1 2 2 1 12 3 1 12",
        "ROOT_DUAL 1 1 1 4 1 1",
        "ROOT_DUAL 1 -1 1 5 1 1",
        "GAUGE 1 1",
        "INCUMBENT_DUAL 2 2 3 | 4 0 1 8 1 1 8 4 1 1 5 1 1",
        f"TREE_NODES {len(tree_nodes)} LEAVES 91",
        *tree_nodes,
        "END",
    ]
    cert_text = "\n".join(cert_lines) + "\n"
    write_gz(cert_p, cert_text)
    pins_text = (
        f"gsvm2rl98.mps.gz\t{mps_sha}\tlocal\n"
        f"gsvm2rl98_sol1.sol.gz\t{sha256_bytes(sol_p.read_bytes())}\tlocal\n"
    )
    pins_p.write_text(pins_text, encoding="utf-8")
    return mps_text, sol_text, cert_text, tree_nodes, mps_p, sol_p, cert_p, pins_p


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

        # Positive 256-digit integer parity probe (MAX_NUM_TOKEN_LEN=256 MUST be ACCEPTED identically by A, SA, B!)
        big_num = "1" + "0" * 255
        big_den = "2" + "0" * 255
        big_cert_p = tmp / "t_mps" / "gsvm2rl99_big256.cert.gz"
        write_gz(big_cert_p, cert_text.replace("C 0 2 0 1 2 1 1 2", f"C 0 2 0 {big_num} {big_den} 1 1 2", 1))
        for v in verifiers:
            r_big = run_verifier(v, exe_A, exe_SA, verify_py, mps_p, big_cert_p, pins_p, sol_p)
            require(r_big.returncode == 0, f"Positive 256-digit integer parity probe failed on {v}: {r_big.stderr}")
        # Negative 257-digit integer token overflow (> MAX_NUM_TOKEN_LEN=256)
        expect_reject_all(
            "v1_num_token_len_257",
            cert_t=cert_text.replace("C 0 2 0 1 2 1 1 2", f"C 0 2 0 {'1' + '0' * 256} {'2' + '0' * 256} 1 1 2", 1),
        )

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


        # === GROUP 4B: GSVM2RL_BOX_CERT_V2 Box-Partition, Residual, Envelope, Incumbent & CLI Hardening ===
        sys.path.insert(0, str(verify_py.parent))
        import verify_py as vpy_mod
        ve_rt = pickle.loads(pickle.dumps(vpy_mod.VerifyError("pickle_check")))
        require(isinstance(ve_rt, vpy_mod.VerifyError) and str(ve_rt) == "pickle_check",
                "verify_py.VerifyError failed pickle round-trip")

        v2_mps_t, v2_sol_t, v2_cert_t, v2_nodes, v2_mps_p, v2_sol_p, v2_cert_p, v2_pins_p = build_synthetic_v2_box_fixture(tmp)
        v2_ref = None
        for v in verifiers:
            rv = run_verifier(v, exe_A, exe_SA, verify_py, v2_mps_p, v2_cert_p, v2_pins_p, v2_sol_p)
            require(rv.returncode == 0, f"Synthetic v2 baseline failed on {v}: {rv.stderr}")
            vj = json.loads(rv.stdout.strip().splitlines()[-1])
            require(vj.get("exact_optimal") is True and vj.get("gap_num") == "0" and vj.get("gap_den") == "1",
                    f"Synthetic v2 baseline not exact_optimal on {v}: {vj}")
            v_cmp = {k: val for k, val in vj.items() if k != "verifier"}
            if v2_ref is None:
                v2_ref = v_cmp
            else:
                require(v_cmp == v2_ref, f"Synthetic v2 baseline JSON mismatch on {v}")

        def expect_v2_reject_all(label, cert_t=None, mps_t=None, extra_args=None):
            nonlocal distinct, executions
            t_dir = tmp / "t_v2"
            t_dir.mkdir(exist_ok=True)
            t_mps = t_dir / "gsvm2rl98.mps.gz"
            t_sol = t_dir / "gsvm2rl98_sol1.sol.gz"
            t_cert = t_dir / "gsvm2rl98.cert.gz"
            t_pins = t_dir / "pins_v2.tsv"
            write_gz(t_mps, v2_mps_t if mps_t is None else mps_t)
            write_gz(t_sol, v2_sol_t)
            write_gz(t_cert, v2_cert_t if cert_t is None else cert_t)
            h_mps = sha256_bytes(t_mps.read_bytes())
            h_sol = sha256_bytes(t_sol.read_bytes())
            t_pins.write_text(f"gsvm2rl98.mps.gz\t{h_mps}\tlocal\ngsvm2rl98_sol1.sol.gz\t{h_sol}\tlocal\n", encoding="utf-8")
            py_flags = ["-O", "-IB"] if not __debug__ else ["-IB"]
            distinct += 1
            for v in verifiers:
                executions += 1
                if extra_args is not None:
                    base_cmd = [str(exe_A)] if v == "A" else ([str(exe_SA)] if v == "SA" else [sys.executable, *py_flags, str(verify_py)])
                    cmd = [*base_cmd, str(t_mps), str(t_cert), *extra_args(t_pins, t_sol)]
                    r = subprocess.run(cmd, capture_output=True, text=True, check=False)
                else:
                    r = run_verifier(v, exe_A, exe_SA, verify_py, t_mps, t_cert, t_pins, t_sol)
                require(r.returncode != 0, f"v2 tamper '{label}' was UNEXPECTEDLY ACCEPTED by {v}!")

        def mut_v2_node(idx_n, new_line):
            lines_c = v2_cert_t.splitlines()
            hdr_len = lines_c.index(f"TREE_NODES {len(v2_nodes)} LEAVES 91") + 1
            lines_c[hdr_len + idx_n] = new_line
            return "\n".join(lines_c) + "\n"

        # Primal witness & header integrity
        expect_v2_reject_all("v2_mps_sha_mismatch", cert_t="\n".join(v2_cert_t.splitlines()[:2] + ["MPS_SHA256 " + "0" * 64] + v2_cert_t.splitlines()[3:]) + "\n")
        expect_v2_reject_all("v2_global_lb_gt_primal_ub", cert_t=v2_cert_t.replace("GLOBAL_LB 25 4", "GLOBAL_LB 26 4", 1))
        expect_v2_reject_all("v2_primal_ub_wrong", cert_t=v2_cert_t.replace("PRIMAL_UB 25 4", "PRIMAL_UB 26 4", 1))
        expect_v2_reject_all("v2_primal_infeasible_xi", cert_t=v2_cert_t.replace("PRIMAL_Z1 2 2 3", "PRIMAL_Z1 1 2", 1))
        expect_v2_reject_all("v2_primal_dup_u", cert_t=v2_cert_t.replace("PRIMAL_U 1 0 1 4", "PRIMAL_U 2 0 1 4 0 1 4", 1))

        # Rank-residual absorption & factorization tampering
        expect_v2_reject_all("v2_rank_residual_omitted_delta0", cert_t=v2_cert_t.replace("FACTOR_SCALE 1000 100 1 100", "FACTOR_SCALE 1000 100 0 1", 1))
        expect_v2_reject_all("v2_rank_residual_under_delta", cert_t=v2_cert_t.replace("FACTOR_SCALE 1000 100 1 100", "FACTOR_SCALE 1000 100 1 200", 1))
        expect_v2_reject_all("v2_delta_not_multiple_1_over_D", cert_t=v2_cert_t.replace("FACTOR_SCALE 1000 100 1 100", "FACTOR_SCALE 1000 100 1 300", 1))
        expect_v2_reject_all("v2_p_row_mutated", cert_t=v2_cert_t.replace("P_ROW 0 4000", "P_ROW 0 4050", 1))
        expect_v2_reject_all("v2_q_row_mutated", cert_t=v2_cert_t.replace("Q_ROW 0 1000 0 0 0 0 0", "Q_ROW 0 1050 0 0 0 0 0", 1))

        # Root box & root dual certifications
        expect_v2_reject_all("v2_root_box_inverted", cert_t=v2_cert_t.replace("ROOT_BOX -2600 -10200 | 1700 10200", "ROOT_BOX 1700 -10200 | -2600 10200", 1))
        expect_v2_reject_all("v2_root_dual_neg_nu", cert_t=v2_cert_t.replace("ROOT_DUAL 1 1 1 4 1 1", "ROOT_DUAL 1 1 1 4 -1 1", 1))
        expect_v2_reject_all("v2_root_dual_stationarity_fail", cert_t=v2_cert_t.replace("ROOT_DUAL 0 1 2 0 1 8 1 1 8", "ROOT_DUAL 0 1 2 0 1 4 1 1 8", 1))
        expect_v2_reject_all("v2_root_box_lo_too_tight", cert_t=v2_cert_t.replace("ROOT_BOX -2600 -10200 | 1700 10200", "ROOT_BOX -2500 -10200 | 1700 10200", 1))
        expect_v2_reject_all("v2_root_box_hi_too_tight", cert_t=v2_cert_t.replace("ROOT_BOX -2600 -10200 | 1700 10200", "ROOT_BOX -2600 -10200 | 1600 10200", 1))
        expect_v2_reject_all("v2_root_dual_duplicate", cert_t=v2_cert_t.replace("ROOT_DUAL 1 -1 1 5 1 1", "ROOT_DUAL 1 1 1 4 1 1", 1))

        # Gauge dual checks
        expect_v2_reject_all("v2_gauge_dual_violated", cert_t=v2_cert_t.replace("GAUGE 1 1", "GAUGE 1 2", 1))
        expect_v2_reject_all("v2_gauge_zero_den", cert_t=v2_cert_t.replace("GAUGE 1 1", "GAUGE 0 1", 1))

        # Incumbent-cell raw-MPS dual checks
        expect_v2_reject_all("v2_inc_dual_ay_nonzero", cert_t=v2_cert_t.replace("INCUMBENT_DUAL 2 2 3 | 4 0 1 8 1 1 8 4 1 1 5 1 1", "INCUMBENT_DUAL 2 2 3 | 4 0 1 8 1 1 8 4 1 2 5 1 1", 1))
        expect_v2_reject_all("v2_inc_dual_aA_violated", cert_t=v2_cert_t.replace("INCUMBENT_DUAL 2 2 3 | 4 0 1 8 1 1 8 4 1 1 5 1 1", "INCUMBENT_DUAL 2 2 3 | 4 0 1 4 1 1 4 4 1 1 5 1 1", 1))
        expect_v2_reject_all("v2_inc_dual_alpha_gt_cx", cert_t=v2_cert_t.replace("INCUMBENT_DUAL 2 2 3 | 4 0 1 8 1 1 8 4 1 1 5 1 1", "INCUMBENT_DUAL 2 2 3 | 4 0 1 8 1 1 8 4 2 1 5 2 1", 1))
        expect_v2_reject_all("v2_inc_dual_val_lt_lb", cert_t=v2_cert_t.replace("INCUMBENT_DUAL 2 2 3 | 4 0 1 8 1 1 8 4 1 1 5 1 1", "INCUMBENT_DUAL 2 2 3 | 4 0 1 8 1 1 8 4 1 2 5 1 2", 1))
        expect_v2_reject_all("v2_c_leaf_z1_not_forced", cert_t=mut_v2_node(179, "C 0"))
        expect_v2_reject_all("v2_c_leaf_bad_id", cert_t=mut_v2_node(52, "C 1"))

        # I leaf & box-partition topology (gaps, overlaps, truncated/extra nodes)
        expect_v2_reject_all("v2_i_leaf_feasible_row", cert_t=mut_v2_node(180, "I 0"))
        expect_v2_reject_all("v2_split_outside_box_lo", cert_t=mut_v2_node(0, "S 0 -2600 100"))
        expect_v2_reject_all("v2_split_outside_box_hi", cert_t=mut_v2_node(0, "S 0 1700 100"))
        expect_v2_reject_all("v2_split_bad_den", cert_t=mut_v2_node(0, "S 0 625 3"))
        expect_v2_reject_all("v2_tree_truncated_node", cert_t=v2_cert_t.replace("I 3\nEND", "END", 1))
        expect_v2_reject_all("v2_tree_extra_node", cert_t=v2_cert_t.replace("I 3\nEND", "I 3\nI 3\nEND", 1))

        # Convex-envelope slope caps, inactive row citation, rounding shortfall, token overflow
        expect_v2_reject_all("v2_env_hinge_cap_exceeded", cert_t=mut_v2_node(6, "E 1 0 2 4 2 5 1 | 0 | 0"))
        expect_v2_reject_all("v2_env_chord1_cap_exceeded", cert_t=mut_v2_node(40, "E 2 2 2 0 4 3 5 | 0 | 0"))
        expect_v2_reject_all("v2_env_chord2_cap_exceeded", cert_t=mut_v2_node(14, "E 4 0 5 0 11 1 3 2 2 4 4 5 4 | 0 | 0"))
        expect_v2_reject_all("v2_env_excess_cap_exceeded", cert_t=mut_v2_node(6, "E 1 0 2 4 1 5 1 | 1 4 2 | 0"))
        expect_v2_reject_all("v2_env_full_row_multiplier", cert_t=mut_v2_node(6, "E 1 0 3 0 1 4 1 5 1 | 0 | 0"))
        expect_v2_reject_all("v2_env_inactive_row_cited", cert_t=mut_v2_node(6, "E 1 0 3 2 1 4 1 5 1 | 0 | 0"))
        expect_v2_reject_all("v2_env_gamma_gt_qden", cert_t=mut_v2_node(179, "E 1 2 0 | 0 | 0"))
        expect_v2_reject_all("v2_env_zero_qden", cert_t=mut_v2_node(179, "E 0 0 0 | 0 | 0"))
        expect_v2_reject_all("v2_env_rounding_shortfall", cert_t=mut_v2_node(179, "E 10000 9999 0 | 0 | 0"))
        expect_v2_reject_all("v2_num_token_len_257", cert_t=v2_cert_t.replace("PRIMAL_B 0 1", f"PRIMAL_B 0 {'1' + '0' * 256}", 1))

        # CLI hardening (reject combined --pins + --allow-unpinned and unknown flags)
        expect_v2_reject_all("cli_pins_and_allow_unpinned", extra_args=lambda tp, ts: ["--pins", str(tp), "--allow-unpinned", str(ts)])
        expect_v2_reject_all("cli_unknown_flag", extra_args=lambda tp, ts: ["--pins", str(tp), "--bogus-flag", str(ts)])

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

            git_ok_d = tmp / "inv_top_git_ok"
            shutil.copytree(fake_rel, git_ok_d)
            (git_ok_d / ".git").mkdir()
            (git_ok_d / ".git" / "HEAD").write_text("ref: refs/heads/main\n", encoding="utf-8")
            guard.check_inventory(git_ok_d)

            test_inv("symlink", lambda d: os.symlink(d / "README.md", d / "link.md"))
            test_inv("pycache", lambda d: (d / "__pycache__").mkdir())
            test_inv("nested_git", lambda d: (d / "audit" / ".git").mkdir())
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
                "lean/type_pins.json", "CITATION.cff", "README.md", "paper/main.tex",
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
                (r / "paper/main.tex").read_text().replace("of 5,378.2329 (", "of 6,378.2329 (", 1)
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
            n_comp = int(tp["compiled_constant_count"])
            test_parity_mut("tex_compiled_count_edit", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace(f"{n_comp} compiled", "136 compiled")
            ))

            # Additional parity falsifications: Section 3 prose bounds, cut composition, tamper counts, extra Table 1 row,
            # token-bounded runtimes, Table 3 replay timings, and full-pool baseline row/violation invariants
            test_parity_mut("sec3_rl9_floor_6378", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("exact-$\\Q$ floor is $5,378.2329$", "exact-$\\Q$ floor is $6,378.2329$", 1)
            ))
            test_parity_mut("sec3_rl11_floor_18129", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("exact-$\\Q$ floor $18,121.6380$", "exact-$\\Q$ floor $19,121.6380$", 1)
            ))
            test_parity_mut("sec3_rl12_floor6_16493767", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("6-decimal floor is $15.493767$", "6-decimal floor is $16.493767$", 1)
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
                    "Remaining Gap (of Exact Primal UB) & 27.69\\% & \\textbf{0.00\\%} & 29.26\\% \\\\",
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
            test_parity_mut("cff_version_tamper", lambda r, _o: (r / "CITATION.cff").write_text(
                (r / "CITATION.cff").read_text().replace('version: "2.0.0"', 'version: "1.0.0"', 1)
            ))
            test_parity_mut("tex_trust_table_drop", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("Generic math theory", "Omitted layer", 1)
            ))
            test_parity_mut("readme_trust_table_drop", lambda r, _o: (r / "README.md").write_text(
                (r / "README.md").read_text().replace("Generic math theory", "Omitted layer", 1)
            ))
            test_parity_mut("cff_author_tamper", lambda r, _o: (r / "CITATION.cff").write_text(
                (r / "CITATION.cff").read_text().replace('given-names: "Anders"', 'given-names: "Mallory"', 1)
            ))
            test_parity_mut("tex_residual_prod_tamper", lambda r, _o: (r / "paper/main.tex").write_text(
                (r / "paper/main.tex").read_text().replace("5.72365", "5.72380", 1)
            ))
            test_parity_mut("readme_root_dual_count_tamper", lambda r, _o: (r / "README.md").write_text(
                (r / "README.md").read_text().replace("twelve signed exact-", "six signed exact-", 1)
            ))

            # Full-mode v2_box receipt & PDF OPT* fraction parity falsifications
            r_a11 = out_dir / "replay_A_gsvm2rl11.json"
            r_a12 = out_dir / "replay_A_gsvm2rl12.json"
            if r_a11.is_file() and r_a12.is_file():
                pf_out = tmp / "pf_out"
                pf_out.mkdir()
                for inst_n, src_p in (("gsvm2rl9", r_a9), ("gsvm2rl11", r_a11), ("gsvm2rl12", r_a12)):
                    raw_j = src_p.read_text(encoding="utf-8")
                    for vn in ("A", "SA", "B"):
                        (pf_out / f"replay_{vn}_{inst_n}.json").write_text(raw_j, encoding="utf-8")
                pf_root = tmp / "pf_root"
                shutil.copytree(p_root, pf_root)
                shutil.copyfile(root / "paper/main.pdf", pf_root / "paper/main.pdf")
                guard.check_parity(pf_root, pf_out, "full")

                def test_full_parity_mut(label, mut_fn):
                    mf_root = tmp / f"pfr_{label}"
                    mf_out = tmp / f"pfo_{label}"
                    shutil.copytree(pf_root, mf_root)
                    shutil.copytree(pf_out, mf_out)
                    mut_fn(mf_root, mf_out)
                    expect_guard_fail(f"parity_{label}", lambda: guard.check_parity(mf_root, mf_out, "full"))

                def mut_v2_leaf_counts(_r, o):
                    for vn in ("A", "SA", "B"):
                        fp = o / f"replay_{vn}_gsvm2rl11.json"
                        d = json.loads(fp.read_text(encoding="utf-8"))
                        d["leaf_counts"] = {"env": 114263, "inc": 15, "infeas": 706}
                        fp.write_text(json.dumps(d), encoding="utf-8")

                def mut_v2_eps_zero(_r, o):
                    for vn in ("A", "SA", "B"):
                        fp = o / f"replay_{vn}_gsvm2rl11.json"
                        d = json.loads(fp.read_text(encoding="utf-8"))
                        d["eps_num"] = "0"
                        fp.write_text(json.dumps(d), encoding="utf-8")

                test_full_parity_mut("v2_leaf_counts_all_tamper", mut_v2_leaf_counts)
                test_full_parity_mut("v2_residual_zero_all_tamper", mut_v2_eps_zero)

                # Mutate 50-digit OPT* numerator in extracted PDF text
                pdf_txt_orig = guard.pdf_text(pf_root / "paper/main.pdf")
                sum_tsv = guard.load_tsv(pf_root / "data/summary.tsv", "instance")
                sol_tsv = guard.load_tsv(pf_root / "data/solutions.tsv", "file")
                opt_num = sum_tsv["gsvm2rl11"]["exact_lb_num"]
                opt_num_mut = opt_num[:-1] + ("2" if opt_num[-1] != "2" else "3")
                pdf_txt_mut = pdf_txt_orig.replace(opt_num, opt_num_mut)
                require(pdf_txt_mut != pdf_txt_orig, "OPT* numerator not found in extracted PDF text")
                expect_guard_fail(
                    "parity_pdf_opt_num_tamper",
                    lambda: guard.check_pdf_text_parity(
                        pdf_txt_mut, sum_tsv, sol_tsv, {}, [], len(tp["theorems"]), len(tp["declarations"]), int(tp["compiled_constant_count"])
                    ),
                )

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
