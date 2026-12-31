"""
Independent pure-Python exact-Q verifier (Verifier B) for gsvm2rl-svm-bounds.
Standard library ONLY (fractions.Fraction, hashlib, json, math, os, re, sys, zlib).
Zero third-party imports, zero solver imports, zero shared parser code with C++.
Supports both GSVM2RL_CERT_V1 (1-fold branch-and-cut) and GSVM2RL_BOX_CERT_V2
(exact-Q low-rank box-partition with rank-residual absorption and primal-dual closure).
"""
import hashlib
import json
import math
import os
import re
import sys
import zlib
from fractions import Fraction

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

MAX_NUM_TOKEN_LEN = 256
MAX_TREE_DEPTH = 10000
STRICT_INT_RE = re.compile(r"^-?[0-9]+$")
FORBIDDEN_BYTE_RE = re.compile(rb"[^\t\x20-\x7e]")
STRICT_SHA_RE = re.compile(r"^[0-9a-f]{64}$")
STRICT_SLASH_RE = re.compile(r"^-?[0-9]+/[0-9]+$")
STRICT_DEC_RE = re.compile(r"^[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE]([+-]?[0-9]+))?$")


class VerifyError(Exception):
    """Picklable verification failure exception."""


def fmt_int_bounded(val, limit=48):
    s = str(val)
    if len(s) <= limit:
        return s
    return f"{s[:20]}...({len(s)}d)...{s[-12:]}"


def fmt_rat_bounded(q):
    return f"{fmt_int_bounded(q.numerator)}/{fmt_int_bounded(q.denominator)}"


def fail(msg):
    raise VerifyError(msg)


def need(cond, msg):
    if not cond:
        fail(msg)


def check_num_token_len(tok):
    need(0 < len(tok) <= MAX_NUM_TOKEN_LEN, f"Numeric token length out of bounds ({len(tok)} > {MAX_NUM_TOKEN_LEN})")


def parse_strict_int(tok):
    check_num_token_len(tok)
    need(bool(STRICT_INT_RE.match(tok)), f"Bad strict base-10 integer: {tok[:64]}")
    return int(tok, 10)


def parse_exact_rat(tok):
    check_num_token_len(tok)
    if STRICT_SLASH_RE.match(tok):
        sn, sd = tok.split("/", 1)
        den = int(sd, 10)
        need(den > 0, f"Non-positive denominator: {tok[:64]}")
        return Fraction(int(sn, 10), den)
    m = STRICT_DEC_RE.match(tok)
    need(m is not None, f"Bad decimal rational token: {tok[:64]}")
    if m.group(1) is not None:
        exp_val = abs(int(m.group(1), 10))
        need(exp_val <= 100000, f"Exponent out of range: {tok[:64]}")
    return Fraction(tok)


def parse_int_rat(sn, sd):
    num = parse_strict_int(sn)
    den = parse_strict_int(sd)
    need(den > 0, f"Non-positive denominator: {sn[:32]}/{sd[:32]}")
    return Fraction(num, den)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def split_strict_ascii_lines(data, path):
    if not data:
        return []
    raw_lines = data.split(b"\n")
    if data.endswith(b"\n"):
        raw_lines.pop()
    lines = []
    for raw_ln in raw_lines:
        if raw_ln.endswith(b"\r"):
            raw_ln = raw_ln[:-1]
        m = FORBIDDEN_BYTE_RE.search(raw_ln)
        need(m is None, f"Forbidden control or non-ASCII byte 0x{m.group(0)[0]:02x} in {path}" if m else "")
        lines.append(raw_ln.decode("ascii"))
    return lines


def read_strict_gz_lines(path):
    with open(path, "rb") as f:
        raw = f.read()
    need(len(raw) >= 18 and raw[0] == 0x1F and raw[1] == 0x8B, f"Invalid gzip header: {path}")
    dec = zlib.decompressobj(16 + zlib.MAX_WBITS)
    try:
        data = dec.decompress(raw) + dec.flush()
    except zlib.error as exc:
        fail(f"gzip inflate error in {path}: {exc}")
    need(dec.eof, f"Truncated gzip stream: {path}")
    need(len(dec.unused_data) == 0, f"Trailing bytes after gzip stream: {path}")
    return split_strict_ascii_lines(data, path)


def parse_pins(pins_path):
    pins = {}
    with open(pins_path, "rb") as f:
        raw = f.read()
    for line in split_strict_ascii_lines(raw, pins_path):
        parts = line.split()
        if not parts or parts[0].startswith("#"):
            continue
        need(2 <= len(parts) <= 3, f"Bad pin line: {line[:80]}")
        need(bool(STRICT_SHA_RE.match(parts[1])), f"Bad SHA-256 hex in pin line: {line[:80]}")
        need(parts[0] not in pins, f"Duplicate pin entry: {parts[0]}")
        pins[parts[0]] = parts[1]
    return pins


def parse_mps_exact(mps_path):
    rows = {}
    cols = {}
    rhs = {}
    bnds = {}
    ints = set()
    seen_secs = set()
    allowed_secs = {"NAME", "ROWS", "COLUMNS", "RHS", "BOUNDS", "ENDATA"}
    section_order = ("NAME", "ROWS", "COLUMNS", "RHS", "BOUNDS", "ENDATA")
    sec_idx = 0
    sec = None
    prev_col = None
    rhs_name = None
    bnd_name = None
    is_int = False
    saw_endata = False

    for line in read_strict_gz_lines(mps_path):
        if saw_endata:
            need(not line.strip(), "Trailing non-whitespace data after ENDATA")
            continue
        if not line.strip() or line[0] == "*":
            continue
        if not line[0].isspace():
            toks = line.split()
            need(bool(toks), "Empty section header")
            if sec == "COLUMNS":
                need(not is_int, "Unterminated INTORG marker region in COLUMNS")
            sec = toks[0]
            need(sec in allowed_secs, f"Unsupported or unknown MPS section: {sec}")
            need(sec not in seen_secs, f"Duplicate MPS section: {sec}")
            seen_secs.add(sec)
            need(sec_idx < len(section_order) and sec == section_order[sec_idx],
                 f"Out-of-order or missing MPS section before: {sec}")
            sec_idx += 1
            if sec == "NAME":
                need(1 <= len(toks) <= 2, "Unexpected tokens on NAME line")
            else:
                need(len(toks) == 1, f"Unexpected tokens on {sec} section header")
            if sec == "ENDATA":
                saw_endata = True
            continue
        toks = line.split()
        if not toks:
            continue
        if sec == "ROWS":
            need(len(toks) == 2, "Bad ROWS line")
            need(toks[0] in ("N", "G", "L", "E"), f"Bad row sense: {toks[0]}")
            need(toks[1] not in rows, f"Duplicate row name: {toks[1]}")
            rows[toks[1]] = toks[0]
        elif sec == "COLUMNS":
            if len(toks) == 3 and toks[1] == "'MARKER'" and toks[2] in ("'INTORG'", "'INTEND'"):
                if toks[2] == "'INTORG'":
                    need(not is_int, "Nested INTORG marker in COLUMNS")
                    is_int = True
                else:
                    need(is_int, "Unmatched INTEND marker in COLUMNS")
                    is_int = False
                continue
            need(len(toks) >= 3 and len(toks) % 2 == 1, "Bad COLUMNS line")
            cname = toks[0]
            if cname != prev_col:
                need(cname not in cols, f"Non-contiguous duplicate column declaration: {cname}")
                prev_col = cname
            cdict = cols.setdefault(cname, {})
            if is_int:
                ints.add(cname)
            for idx in range(1, len(toks), 2):
                rname = toks[idx]
                need(rname in rows, f"Undefined row in COLUMNS: {rname}")
                need(rname not in cdict, f"Duplicate (col, row) coefficient: {cname},{rname}")
                cdict[rname] = parse_exact_rat(toks[idx + 1])
        elif sec == "RHS":
            need(len(toks) >= 3 and len(toks) % 2 == 1, "Bad RHS line")
            if rhs_name is None:
                rhs_name = toks[0]
            else:
                need(toks[0] == rhs_name, "Multiple RHS vectors forbidden")
            for idx in range(1, len(toks), 2):
                rname = toks[idx]
                need(rname in rows, f"Undefined row in RHS: {rname}")
                need(rows[rname] != "N" and rname != "obj", f"RHS objective constant forbidden: {rname}")
                need(rname not in rhs, f"Duplicate RHS entry for row: {rname}")
                rhs[rname] = parse_exact_rat(toks[idx + 1])
        elif sec == "BOUNDS":
            need(len(toks) >= 3, "Bad BOUNDS line")
            btype = toks[0]
            if btype in ("FR", "BV", "MI", "PL"):
                need(len(toks) == 3, f"Bound type {btype} requires exactly 3 tokens")
                val = Fraction(0)
            elif btype in ("UP", "LO", "FX", "LI", "UI"):
                need(len(toks) == 4, f"Bound type {btype} requires exactly 4 tokens")
                val = parse_exact_rat(toks[3])
            else:
                fail(f"Unsupported BOUNDS type: {btype}")
            if bnd_name is None:
                bnd_name = toks[1]
            else:
                need(toks[1] == bnd_name, "Multiple BOUNDS vectors forbidden")
            need(toks[2] in cols, f"Undefined column in BOUNDS: {toks[2]}")
            bnds.setdefault(toks[2], []).append((btype, val))
        else:
            fail(f"Unexpected data line in section: {sec}")

    need(saw_endata and sec_idx == len(section_order), "MPS missing required section or ENDATA")
    need(not is_int, "Unterminated INTORG marker region in COLUMNS")
    n = len(ints)
    need(n > 0, "No integer columns in MPS")
    need(len(rows) == 3 * n + 1, "Unexpected row count")
    need(rows.get("obj") == "N", "Missing N obj row")
    need(len(cols) == 4 * n + 1, "Unexpected column count")

    need("b" in cols, "Missing column b")
    need(bnds.get("b") == [("FR", Fraction(0))], "Column b not FR")
    need("obj" not in cols["b"], "Nonzero objective on b")

    y = []
    cx = []
    cz = []
    cs = []
    AR = [[] for _ in range(n)]

    for i in range(n):
        ri = f"R{i}"
        rni = f"R{n + i}"
        r2ni = f"R{2 * n + i}"
        need(rows.get(ri) == "G" and rhs.get(ri) == Fraction(1), f"Bad hinge row {ri}")
        need(rows.get(rni) == "G" and rhs.get(rni, Fraction(0)) == Fraction(0), f"Bad abs+ row {rni}")
        need(rows.get(r2ni) == "L" and rhs.get(r2ni, Fraction(0)) == Fraction(0), f"Bad abs- row {r2ni}")

        z_s = f"z_{i + 1}"
        xi_s = f"xi_{i + 1}"
        s_s = f"s_{i + 1}"
        u_s = f"u_{i + 1}"
        need(z_s in cols and xi_s in cols and s_s in cols and u_s in cols, f"Missing vars for i={i}")

        need(z_s in ints, f"{z_s} not integer")
        need(set(cols[z_s].keys()) == {"obj", ri}, f"Bad cols in {z_s}")
        need(cols[z_s][ri] == Fraction(100), f"{z_s} coeff != 100")
        need(bnds.get(z_s) in ([("BV", Fraction(0))], [("UP", Fraction(1))]), f"{z_s} not binary [0,1]")
        need(cols[z_s]["obj"] > 0, f"Non-positive c^z on {z_s}")
        cz.append(cols[z_s]["obj"])

        need(xi_s not in ints, f"{xi_s} integer")
        need(set(cols[xi_s].keys()) == {"obj", ri}, f"Bad cols in {xi_s}")
        need(cols[xi_s][ri] == Fraction(1), f"{xi_s} coeff != 1")
        need(bnds.get(xi_s) == [("UP", Fraction(2))], f"{xi_s} bound not [0,2]")
        need(cols[xi_s]["obj"] > 0, f"Non-positive c^xi on {xi_s}")
        cx.append(cols[xi_s]["obj"])

        need(s_s not in ints, f"{s_s} integer")
        need(set(cols[s_s].keys()) == {"obj", rni, r2ni}, f"Bad cols in {s_s}")
        need(cols[s_s]["obj"] == Fraction(1), f"{s_s} obj != 1")
        need(cols[s_s][rni] == Fraction(1) and cols[s_s][r2ni] == Fraction(-1), f"Bad abs rows {s_s}")
        need(s_s not in bnds, f"Unexpected bounds on {s_s}")
        cs.append(cols[s_s]["obj"])

        need(u_s not in ints and "obj" not in cols[u_s], f"Bad {u_s}")
        need(cols[u_s].get(rni) == Fraction(1) and cols[u_s].get(r2ni) == Fraction(1), f"Bad abs {u_s}")
        need(bnds.get(u_s) == [("FR", Fraction(0))], f"{u_s} not FR")

        bi = cols["b"].get(ri)
        need(bi in (Fraction(1), Fraction(-1)), f"Bad b coeff in {ri}")
        y.append(1 if bi == 1 else -1)

    need(len(cols["b"]) == n, "Extra rows in column b")

    for j in range(n):
        u_s = f"u_{j + 1}"
        for rname, val in cols[u_s].items():
            need(rname.startswith("R"), f"Bad row name {rname}")
            ridx = parse_strict_int(rname[1:])
            if ridx < n:
                AR[ridx].append((j, val))
            else:
                need(ridx in (n + j, 2 * n + j), f"Unexpected row {rname} in {u_s}")

    return n, y, AR, cx, cz, cs


def audit_solution(sol_path, n, y, AR, cx, cz, cs):
    valid_vars = {"b"}
    for j in range(1, n + 1):
        valid_vars.add(f"s_{j}")
        valid_vars.add(f"u_{j}")
        valid_vars.add(f"xi_{j}")
        valid_vars.add(f"z_{j}")

    raw = {}
    seen_obj = False
    for line in read_strict_gz_lines(sol_path):
        t = line.split()
        if not t:
            continue
        need(len(t) == 2, f"Malformed solution line in {sol_path}: {line[:80]}")
        if t[0] == "=obj=":
            need(not seen_obj, f"Duplicate =obj= header in {sol_path}")
            seen_obj = True
            parse_exact_rat(t[1])
            continue
        need(t[0] in valid_vars, f"Unknown variable in solution {sol_path}: {t[0]}")
        need(t[0] not in raw, f"Duplicate variable in solution {sol_path}: {t[0]}")
        raw[t[0]] = parse_exact_rat(t[1])

    b_v = raw.get("b", Fraction(0))
    u_v = [raw.get(f"u_{j + 1}", Fraction(0)) for j in range(n)]
    s_v = [raw.get(f"s_{j + 1}", Fraction(0)) for j in range(n)]
    xi_v = [raw.get(f"xi_{i + 1}", Fraction(0)) for i in range(n)]
    z_v = [raw.get(f"z_{i + 1}", Fraction(0)) for i in range(n)]

    z_snap = []
    s_clean = []
    max_iv = Fraction(0)
    max_rv = Fraction(0)
    max_bv = Fraction(0)
    raw_obj = Fraction(0)
    ex_obj = Fraction(0)

    for j in range(n):
        zi = 1 if z_v[j] >= Fraction(1, 2) else 0
        iv = abs(z_v[j] - zi)
        need(iv < Fraction(1, 100000), f"Non-binary z_{j+1} in {sol_path}")
        if iv > max_iv:
            max_iv = iv
        lv1 = -(s_v[j] + u_v[j])
        lv2 = u_v[j] - s_v[j]
        if lv1 > max_rv:
            max_rv = lv1
        if lv2 > max_rv:
            max_rv = lv2
        for bv in (-s_v[j], -xi_v[j], xi_v[j] - 2, -z_v[j], z_v[j] - 1):
            if bv > max_bv:
                max_bv = bv
        z_snap.append(Fraction(zi))
        s_clean.append(Fraction(0) if s_v[j] < 0 else s_v[j])
        raw_obj += cs[j] * s_v[j] + cx[j] * xi_v[j] + cz[j] * z_v[j]
        ex_obj += cs[j] * abs(u_v[j]) + cz[j] * zi

    ex_feas = True
    for i in range(n):
        au = Fraction(0)
        for j, aij in AR[i]:
            au += aij * u_v[j]
        yb = b_v if y[i] > 0 else -b_v
        lhs = xi_v[i] + 100 * z_v[i] + au + yb
        rv = Fraction(1) - lhs
        if rv > max_rv:
            max_rv = rv
        need_xi = Fraction(1) - 100 * z_snap[i] - au - yb
        if need_xi < 0:
            need_xi = Fraction(0)
        if need_xi > 2:
            ex_feas = False
        ex_obj += cx[i] * need_xi

    return {
        "file": os.path.basename(sol_path),
        "s": s_clean,
        "xi": xi_v,
        "z_snap": z_snap,
        "raw_obj_q": raw_obj,
        "max_row_viol_q": max_rv,
        "max_bnd_viol_q": max_bv,
        "max_int_viol_q": max_iv,
        "raw_obj": float(raw_obj),
        "max_row_viol": float(max_rv),
        "max_bnd_viol": float(max_bv),
        "max_int_viol": float(max_iv),
        "exact_repaired_feas": ex_feas,
        "exact_repaired_obj_q": ex_obj,
        "exact_repaired_obj": float(ex_obj),
    }


def format_solutions_json(sols):
    return [
        {
            "file": sa["file"],
            "raw_obj": round(sa["raw_obj"], 9),
            "max_row_viol": float(f"{sa['max_row_viol']:.3e}"),
            "max_bnd_viol": float(f"{sa['max_bnd_viol']:.3e}"),
            "max_int_viol": float(f"{sa['max_int_viol']:.3e}"),
            "exact_repaired_feas": sa["exact_repaired_feas"],
            "exact_repaired_obj": round(sa["exact_repaired_obj"], 9),
            "exact_repaired_obj_num": str(sa["exact_repaired_obj_q"].numerator),
            "exact_repaired_obj_den": str(sa["exact_repaired_obj_q"].denominator),
            "raw_obj_num": str(sa["raw_obj_q"].numerator),
            "raw_obj_den": str(sa["raw_obj_q"].denominator),
            "max_row_viol_num": str(sa["max_row_viol_q"].numerator),
            "max_row_viol_den": str(sa["max_row_viol_q"].denominator),
            "max_bnd_viol_num": str(sa["max_bnd_viol_q"].numerator),
            "max_bnd_viol_den": str(sa["max_bnd_viol_q"].denominator),
            "max_int_viol_num": str(sa["max_int_viol_q"].numerator),
            "max_int_viol_den": str(sa["max_int_viol_q"].denominator),
        }
        for sa in sols
    ]


def verify_v1_cert(lines, mps_base, mps_sha, n, y, AR, cx, cz, cs, sols):
    idx = 1

    def next_toks():
        nonlocal idx
        while idx < len(lines) and lines[idx] == "":
            idx += 1
        need(idx < len(lines), "Unexpected EOF in certificate")
        toks = lines[idx].split()
        idx += 1
        return toks

    ti = next_toks()
    need(len(ti) == 3 and ti[0] == "INSTANCE", "Bad INSTANCE line")
    cert_k = parse_strict_int(ti[1])
    cert_n = parse_strict_int(ti[2])
    need(cert_n == n, "Certificate n != raw MPS n")
    need(mps_base == f"gsvm2rl{cert_k}.mps.gz", "Certificate k != MPS filename")

    tg = next_toks()
    need(len(tg) == 3 and tg[0] == "GLOBAL_LB", "Bad GLOBAL_LB line")
    claimed_global = parse_int_rat(tg[1], tg[2])

    tc = next_toks()
    need(len(tc) == 2 and tc[0] == "CUTS", "Bad CUTS line")
    num_cuts = parse_strict_int(tc[1])
    need(num_cuts >= 0, "Negative cut count")

    cuts_lam = []
    cuts_rz = []
    cuts_absg_int = []
    cuts_den = []
    min_sol_lhs = None

    for ci in range(num_cuts):
        t = next_toks()
        need(len(t) >= 3 and t[0] == "C", f"Bad C line at {ci}")
        cid = parse_strict_int(t[1])
        need(cid == ci, f"Out-of-order cut ID {cid} != {ci}")
        m_sup = parse_strict_int(t[2])
        need(m_sup >= 2 and len(t) == 3 + 3 * m_sup, f"Bad cut support length at {ci}")

        seen_i = set()
        lam_list = []
        rz_list = []
        sum_pos = Fraction(0)
        sum_neg = Fraction(0)
        g_vec = [Fraction(0)] * n
        for k_idx in range(m_sup):
            ri = parse_strict_int(t[3 + 3 * k_idx])
            need(0 <= ri < n and ri not in seen_i, f"Bad/duplicate cut index {ri} in cut {ci}")
            seen_i.add(ri)
            lv = parse_int_rat(t[4 + 3 * k_idx], t[5 + 3 * k_idx])
            need(lv > 0, f"Non-positive cut weight in cut {ci}")
            lam_list.append((ri, lv))
            rz_val = min(Fraction(1), 100 * lv)
            rz_list.append((ri, rz_val))
            if y[ri] > 0:
                sum_pos += lv
            else:
                sum_neg += lv
            for j, aij in AR[ri]:
                g_vec[j] += lv * aij

        need(sum_pos == Fraction(1, 2) and sum_neg == Fraction(1, 2),
             f"Cut {ci} fails y.lambda=0 or sum(lambda)=1")

        g_den = 1
        for j in range(n):
            if g_vec[j]:
                g_den = math.lcm(g_den, g_vec[j].denominator)
        absg_i = [abs(g_vec[j].numerator) * (g_den // g_vec[j].denominator) if g_vec[j] else 0 for j in range(n)]

        for sa in sols:
            lhs = Fraction(0)
            for ri, lv in lam_list:
                lhs += lv * sa["xi"][ri]
            for ri, rzv in rz_list:
                lhs += rzv * sa["z_snap"][ri]
            for j in range(n):
                if absg_i[j] and sa["s"][j]:
                    lhs += Fraction(absg_i[j], g_den) * sa["s"][j]
            need(lhs >= 1, f"Cut {ci} violated on {sa['file']}: lhs={fmt_rat_bounded(lhs)}")
            if min_sol_lhs is None or lhs < min_sol_lhs:
                min_sol_lhs = lhs

        cuts_lam.append(lam_list)
        cuts_rz.append(rz_list)
        cuts_absg_int.append(absg_i)
        cuts_den.append(g_den)

    ts_hdr = next_toks()
    need(len(ts_hdr) == 2 and ts_hdr[0] == "SPLITS", "Bad SPLITS line")
    num_splits = parse_strict_int(ts_hdr[1])
    need(num_splits >= 0, "Negative split count")
    splits = {}
    for _ in range(num_splits):
        ts = next_toks()
        need(len(ts) >= 6 and ts[0] == "S", "Bad S line")
        nid = parse_strict_int(ts[1])
        need(nid not in splits, f"Duplicate split {nid}")
        kind = ts[2]
        lid = parse_strict_int(ts[3])
        rid = parse_strict_int(ts[4])
        if kind == "var":
            need(len(ts) == 6, "Bad var split")
            v = parse_strict_int(ts[5])
            need(0 <= v < n, "var out of range")
            splits[nid] = ("var", lid, rid, v)
        elif kind in ("set0", "set1"):
            lenS = parse_strict_int(ts[5])
            need(lenS >= 2 and len(ts) == 6 + lenS, f"Bad {kind} split")
            S = [parse_strict_int(x) for x in ts[6:]]
            need(len(set(S)) == lenS and all(0 <= v < n for v in S), f"Bad S in {kind}")
            splits[nid] = (kind, lid, rid, S)
        elif kind == "setk":
            need(len(ts) >= 8, "Bad setk split")
            kv = parse_strict_int(ts[5])
            lenS = parse_strict_int(ts[6])
            need(lenS >= 2 and kv >= 0 and len(ts) == 7 + lenS, "Bad setk length")
            S = [parse_strict_int(x) for x in ts[7:]]
            need(len(set(S)) == lenS and all(0 <= v < n for v in S), "Bad S in setk")
            splits[nid] = ("setk", lid, rid, kv, S)
        else:
            fail(f"Unknown split kind {kind}")

    tl_hdr = next_toks()
    need(len(tl_hdr) == 2 and tl_hdr[0] == "LEAVES", "Bad LEAVES line")
    num_leaves = parse_strict_int(tl_hdr[1])
    need(num_leaves == num_splits + 1, "Binary tree invariant violated")
    leaves = {}
    for _ in range(num_leaves):
        tl = next_toks()
        need(len(tl) >= 6 and tl[0] == "L", "Bad L line")
        nid = parse_strict_int(tl[1])
        need(nid not in leaves and nid not in splits, f"Duplicate/colliding leaf {nid}")
        claimed_lb = parse_int_rat(tl[2], tl[3])
        n_ac = parse_strict_int(tl[4])
        need(n_ac >= 0, "Negative act_c")
        pos = 5
        need(pos + 3 * n_ac + 2 <= len(tl), f"Truncated L line {nid}")
        act_c = []
        for _ in range(n_ac):
            ci = parse_strict_int(tl[pos])
            mv = parse_int_rat(tl[pos + 1], tl[pos + 2])
            need(0 <= ci < num_cuts and mv >= 0, f"Bad act_c in leaf {nid}")
            act_c.append((ci, mv))
            pos += 3
        need(tl[pos] == "|", f"Missing | in leaf {nid}")
        pos += 1
        n_ab = parse_strict_int(tl[pos])
        pos += 1
        need(n_ab >= 0 and pos + 3 * n_ab == len(tl), f"Bad act_b in leaf {nid}")
        act_b = []
        for _ in range(n_ab):
            bi = parse_strict_int(tl[pos])
            mv = parse_int_rat(tl[pos + 1], tl[pos + 2])
            need(mv >= 0, f"Bad act_b in leaf {nid}")
            act_b.append((bi, mv))
            pos += 3
        leaves[nid] = (claimed_lb, act_c, act_b)

    te = next_toks()
    need(te == ["END"], "Missing END marker")
    while idx < len(lines):
        need(not lines[idx], "Trailing lines after END")
        idx += 1

    visited_nodes = set()
    visited_leaves = set()
    weight_sum = Fraction(0)
    global_min = None

    stack = [(0, frozenset(), frozenset(), (), 0)]
    while stack:
        nid, F0, F1, br_rows, depth = stack.pop()
        need(depth <= MAX_TREE_DEPTH, "Tree depth overflow")
        need(nid not in visited_nodes, f"Cycle or shared node {nid}")
        visited_nodes.add(nid)
        if nid in leaves:
            visited_leaves.add(nid)
            weight_sum += Fraction(1, 1 << depth)
            claimed_lb, act_c, act_b = leaves[nid]

            rx = [Fraction(0)] * n
            rz = [Fraction(0)] * n
            tot = Fraction(0)
            rs_den = 1
            for ci, mv in act_c:
                rs_den = math.lcm(rs_den, cuts_den[ci] * mv.denominator)
            rs_int = [0] * n

            for ci, mv in act_c:
                tot += mv
                for p, lp in cuts_lam[ci]:
                    rx[p] += mv * lp
                for p, rzp in cuts_rz[ci]:
                    rz[p] += mv * rzp
                scale_ci = (rs_den // (cuts_den[ci] * mv.denominator)) * mv.numerator
                absg_i = cuts_absg_int[ci]
                for j in range(n):
                    if absg_i[j]:
                        rs_int[j] += scale_ci * absg_i[j]

            for bi, mv in act_b:
                need(0 <= bi < len(br_rows), f"act_b index out of range in leaf {nid}")
                S, sgn, rhs_b = br_rows[bi]
                tot += mv * rhs_b
                ms = mv if sgn > 0 else -mv
                for p in S:
                    rz[p] += ms

            sc = Fraction(1)
            for j in range(n):
                if rs_int[j]:
                    ratio = Fraction(rs_int[j], rs_den) / cs[j]
                    if ratio > sc:
                        sc = ratio
            inv_sc = Fraction(1) / sc
            lb = tot * inv_sc
            for p in range(n):
                dx = cx[p] - rx[p] * inv_sc
                if dx < 0:
                    lb += 2 * dx
                dz = cz[p] - rz[p] * inv_sc
                if p in F1:
                    lb += dz
                elif p not in F0 and dz < 0:
                    lb += dz

            need(lb == claimed_lb,
                 f"Leaf {nid} bound mismatch: recomputed={fmt_rat_bounded(lb)} vs claimed={fmt_rat_bounded(claimed_lb)}")
            if global_min is None or lb < global_min:
                global_min = lb
        else:
            need(nid in splits, f"Missing node {nid}")
            sp = splits[nid]
            kind = sp[0]
            if kind == "var":
                _, lid, rid, v = sp
                need(v not in F0 and v not in F1, f"Re-branching fixed var {v}")
                stack.append((rid, F0, F1 | {v}, br_rows, depth + 1))
                stack.append((lid, F0 | {v}, F1, br_rows, depth + 1))
            elif kind == "set0":
                _, lid, rid, S = sp
                need(not any(v in F1 for v in S), "set0 conflicts with F1")
                stack.append((rid, F0, F1, br_rows + ((S, 1, 1),), depth + 1))
                stack.append((lid, F0 | set(S), F1, br_rows, depth + 1))
            elif kind == "set1":
                _, lid, rid, S = sp
                need(not any(v in F0 for v in S), "set1 conflicts with F0")
                stack.append((rid, F0, F1 | set(S), br_rows, depth + 1))
                stack.append((lid, F0, F1, br_rows + ((S, -1, -(len(S) - 1)),), depth + 1))
            elif kind == "setk":
                _, lid, rid, kv, S = sp
                stack.append((rid, F0, F1, br_rows + ((S, 1, kv + 1),), depth + 1))
                stack.append((lid, F0, F1, br_rows + ((S, -1, -kv),), depth + 1))

    need(len(visited_leaves) == num_leaves, "Unreached leaves in certificate")
    need(len(visited_nodes) == num_leaves + num_splits, "Unreached split nodes")
    need(weight_sum == Fraction(1), f"Partition weight sum {fmt_rat_bounded(weight_sum)} != 1")
    need(global_min == claimed_global,
         f"Global bound mismatch: {fmt_rat_bounded(global_min)} vs {fmt_rat_bounded(claimed_global)}")

    return {
        "verifier": "B_py_fraction",
        "cert_format": "v1_onefold",
        "instance": f"gsvm2rl{cert_k}",
        "n": n,
        "mps_sha256": mps_sha,
        "cuts": num_cuts,
        "splits": num_splits,
        "leaves": num_leaves,
        "global_lb_num": str(global_min.numerator),
        "global_lb_den": str(global_min.denominator),
        "global_lb_float": round(float(global_min), 9),
        "min_sol_lhs_num": str(min_sol_lhs.numerator) if min_sol_lhs is not None else "0",
        "min_sol_lhs_den": str(min_sol_lhs.denominator) if min_sol_lhs is not None else "1",
        "solutions": format_solutions_json(sols),
    }


def verify_v2_box_cert(lines, mps_base, mps_sha, n, y, AR, cx, cz, cs, sols):
    idx = 1

    def next_toks():
        nonlocal idx
        while idx < len(lines) and lines[idx] == "":
            idx += 1
        need(idx < len(lines), "Unexpected EOF in v2 certificate")
        toks = lines[idx].split()
        idx += 1
        return toks

    ti = next_toks()
    need(len(ti) == 4 and ti[0] == "INSTANCE", "Bad v2 INSTANCE line")
    cert_k = parse_strict_int(ti[1])
    cert_n = parse_strict_int(ti[2])
    r = parse_strict_int(ti[3])
    need(cert_n == n and 1 <= r <= 32, "Bad v2 instance dimensions")
    d = r + 1
    need(mps_base == f"gsvm2rl{cert_k}.mps.gz", "Certificate k != MPS filename")

    tsha = next_toks()
    need(len(tsha) == 2 and tsha[0] == "MPS_SHA256", "Bad MPS_SHA256 line")
    need(bool(STRICT_SHA_RE.match(tsha[1])) and tsha[1] == mps_sha, "Certificate MPS_SHA256 mismatch")

    tglb = next_toks()
    need(len(tglb) == 3 and tglb[0] == "GLOBAL_LB", "Bad GLOBAL_LB line")
    global_lb = parse_int_rat(tglb[1], tglb[2])
    need(global_lb >= 0, "Negative GLOBAL_LB")

    tpub = next_toks()
    need(len(tpub) == 3 and tpub[0] == "PRIMAL_UB", "Bad PRIMAL_UB line")
    primal_ub = parse_int_rat(tpub[1], tpub[2])
    need(global_lb <= primal_ub, "GLOBAL_LB > PRIMAL_UB")

    # 1. Exact primal witness verification directly against raw MPS
    tu = next_toks()
    need(len(tu) >= 2 and tu[0] == "PRIMAL_U", "Bad PRIMAL_U line")
    nnz_u = parse_strict_int(tu[1])
    need(0 <= nnz_u <= n and len(tu) == 2 + 3 * nnz_u, "Bad PRIMAL_U length")
    u_vec = [Fraction(0)] * n
    seen_u = set()
    for p_i in range(nnz_u):
        j = parse_strict_int(tu[2 + 3 * p_i])
        need(0 <= j < n and j not in seen_u, f"Bad/duplicate PRIMAL_U index {j}")
        seen_u.add(j)
        u_vec[j] = parse_int_rat(tu[3 + 3 * p_i], tu[4 + 3 * p_i])

    tb = next_toks()
    need(len(tb) == 3 and tb[0] == "PRIMAL_B", "Bad PRIMAL_B line")
    b_val = parse_int_rat(tb[1], tb[2])

    tz1 = next_toks()
    need(len(tz1) >= 2 and tz1[0] == "PRIMAL_Z1", "Bad PRIMAL_Z1 line")
    n_pz1 = parse_strict_int(tz1[1])
    need(0 <= n_pz1 <= n and len(tz1) == 2 + n_pz1, "Bad PRIMAL_Z1 length")
    pz1 = [0] * n
    seen_pz1 = set()
    for p_i in range(n_pz1):
        ri = parse_strict_int(tz1[2 + p_i])
        need(0 <= ri < n and ri not in seen_pz1, f"Bad/duplicate PRIMAL_Z1 index {ri}")
        seen_pz1.add(ri)
        pz1[ri] = 1

    primal_obj = Fraction(0)
    for j in range(n):
        primal_obj += cs[j] * abs(u_vec[j])
    for i in range(n):
        au = Fraction(0)
        for j, aij in AR[i]:
            if u_vec[j]:
                au += aij * u_vec[j]
        mi = au + (b_val if y[i] > 0 else -b_val)
        need_xi = Fraction(1) - 100 * pz1[i] - mi
        if need_xi < 0:
            need_xi = Fraction(0)
        need(need_xi <= 2, f"Primal witness infeasible on row {i}: xi > 2")
        primal_obj += cx[i] * need_xi + cz[i] * pz1[i]
    need(primal_obj == primal_ub,
         f"Primal witness objective mismatch: {fmt_rat_bounded(primal_obj)} vs {fmt_rat_bounded(primal_ub)}")

    # 2. Factor scale + P_ROW + Q_ROW
    tfs = next_toks()
    need(len(tfs) == 5 and tfs[0] == "FACTOR_SCALE", "Bad FACTOR_SCALE line")
    D = parse_strict_int(tfs[1])
    SV = parse_strict_int(tfs[2])
    delta_num = parse_strict_int(tfs[3])
    delta_den = parse_strict_int(tfs[4])
    need(D > 0 and SV > 0 and delta_num >= 0 and delta_den > 0, "Bad FACTOR_SCALE parameters")
    need((delta_num * D) % delta_den == 0, "delta must be an integer multiple of 1/D")
    DELTA_D = (delta_num * D) // delta_den
    delta_q = Fraction(delta_num, delta_den)

    P_int = []
    for i in range(n):
        tp = next_toks()
        need(len(tp) == 2 + r and tp[0] == "P_ROW", f"Bad P_ROW at {i}")
        ri = parse_strict_int(tp[1])
        need(ri == i, f"Out-of-order P_ROW {ri} != {i}")
        P_int.append([parse_strict_int(tp[2 + k]) for k in range(r)])

    Q_int = []
    for k in range(r):
        tq = next_toks()
        need(len(tq) == 2 + n and tq[0] == "Q_ROW", f"Bad Q_ROW at {k}")
        rk = parse_strict_int(tq[1])
        need(rk == k, f"Out-of-order Q_ROW {rk} != {k}")
        Q_int.append([parse_strict_int(tq[2 + j]) for j in range(n)])

    # 3. Exact raw-MPS rank-residual verification: eps = max_{i,j} |A_{i,j} - (PQ)_{i,j}|, eps * GLOBAL_LB <= delta
    A_scale = 1
    for i in range(n):
        for _, aij in AR[i]:
            A_scale = math.lcm(A_scale, aij.denominator)
    D2 = D * D
    M_den = math.lcm(A_scale, D2)
    mul_A = M_den // A_scale
    mul_PQ = M_den // D2

    max_e_num = 0
    for i in range(n):
        row_map = [0] * n
        for j, aij in AR[i]:
            row_map[j] = aij.numerator * (A_scale // aij.denominator)
        pi = P_int[i]
        for j in range(n):
            pq = 0
            for k in range(r):
                pq += pi[k] * Q_int[k][j]
            e_num = abs(row_map[j] * mul_A - pq * mul_PQ)
            if e_num > max_e_num:
                max_e_num = e_num

    eps_q = Fraction(max_e_num, M_den)
    need(eps_q * global_lb <= delta_q,
         f"Rank residual not absorbed: eps*LB={fmt_rat_bounded(eps_q * global_lb)} > delta={fmt_rat_bounded(delta_q)}")

    K_int = [P_int[i] + [y[i] * D] for i in range(n)]

    # 4. Exact Root Box & 2*d Root Dual certifications
    trb = next_toks()
    need(len(trb) == 2 * d + 2 and trb[0] == "ROOT_BOX" and trb[1 + d] == "|", "Bad ROOT_BOX line")
    root_lo = [parse_strict_int(trb[1 + j]) for j in range(d)]
    root_hi = [parse_strict_int(trb[2 + d + j]) for j in range(d)]
    for j in range(d):
        need(root_lo[j] < root_hi[j], f"Empty or inverted ROOT_BOX on coord {j}")

    seen_rduals = set()
    for _ in range(2 * d):
        trd = next_toks()
        need(len(trd) >= 4 and trd[0] == "ROOT_DUAL", "Bad ROOT_DUAL line")
        coord = parse_strict_int(trd[1])
        sgn = parse_strict_int(trd[2])
        k_act = parse_strict_int(trd[3])
        need(0 <= coord < d and sgn in (1, -1), "Bad ROOT_DUAL coord/sign")
        need((coord, sgn) not in seen_rduals, f"Duplicate ROOT_DUAL ({coord},{sgn})")
        seen_rduals.add((coord, sgn))
        need(k_act >= 1 and len(trd) == 4 + 3 * k_act, "Bad ROOT_DUAL length")

        seen_r = set()
        nu_sum = Fraction(0)
        acc_k = [Fraction(0)] * d
        for t_i in range(k_act):
            ri = parse_strict_int(trd[4 + 3 * t_i])
            need(0 <= ri < n and ri not in seen_r, f"Bad/duplicate row {ri} in ROOT_DUAL")
            seen_r.add(ri)
            nu = parse_int_rat(trd[5 + 3 * t_i], trd[6 + 3 * t_i])
            need(nu >= 0, "Negative multiplier in ROOT_DUAL")
            nu_sum += nu
            ki = K_int[ri]
            for k in range(d):
                acc_k[k] += nu * Fraction(ki[k], D)
        for k in range(d):
            target_k = Fraction(sgn) if k == coord else Fraction(0)
            need(acc_k[k] == target_k, f"ROOT_DUAL stationarity failed at coord={coord} sgn={sgn} k={k}")
        bound_q = (Fraction(-101) - delta_q) * nu_sum
        if sgn == 1:
            need(Fraction(root_lo[coord], SV) <= bound_q, f"ROOT_BOX lo[{coord}] too tight")
        else:
            need(Fraction(root_hi[coord], SV) >= -bound_q, f"ROOT_BOX hi[{coord}] too tight")
    need(len(seen_rduals) == 2 * d, "Incomplete ROOT_DUAL set")

    # 5. Exact Gauge vector check: |g^T Q_j| <= cs[j] for all j
    tgau = next_toks()
    need(len(tgau) == 2 + r and tgau[0] == "GAUGE", "Bad GAUGE line")
    G_den = parse_strict_int(tgau[1])
    need(G_den > 0, "Non-positive GAUGE denominator")
    G_num = [parse_strict_int(tgau[2 + k]) for k in range(r)]
    for j in range(n):
        gq_num = 0
        for k in range(r):
            gq_num += G_num[k] * Q_int[k][j]
        need(abs(Fraction(gq_num, G_den * D)) <= cs[j], f"GAUGE dual violated at column {j}")

    # 6. Exact Raw-MPS Incumbent Dual check
    tinc = next_toks()
    need(len(tinc) >= 4 and tinc[0] == "INCUMBENT_DUAL", "Bad INCUMBENT_DUAL line")
    n_iz1 = parse_strict_int(tinc[1])
    need(0 <= n_iz1 <= n and 2 + n_iz1 < len(tinc) and tinc[2 + n_iz1] == "|", "Bad INCUMBENT_DUAL Z1")
    inc_z1 = [0] * n
    seen_iz1 = set()
    for t_i in range(n_iz1):
        ri = parse_strict_int(tinc[2 + t_i])
        need(0 <= ri < n and ri not in seen_iz1, f"Bad/duplicate INCUMBENT_DUAL Z1 index {ri}")
        seen_iz1.add(ri)
        inc_z1[ri] = 1
    pos = 3 + n_iz1
    need(pos < len(tinc), "Truncated INCUMBENT_DUAL")
    n_ialpha = parse_strict_int(tinc[pos])
    pos += 1
    need(0 <= n_ialpha <= n and len(tinc) == pos + 3 * n_ialpha, "Bad INCUMBENT_DUAL alpha length")
    inc_alpha = [Fraction(0)] * n
    seen_ia = set()
    for t_i in range(n_ialpha):
        ri = parse_strict_int(tinc[pos + 3 * t_i])
        need(0 <= ri < n and ri not in seen_ia, f"Bad/duplicate INCUMBENT_DUAL alpha index {ri}")
        seen_ia.add(ri)
        av = parse_int_rat(tinc[pos + 3 * t_i + 1], tinc[pos + 3 * t_i + 2])
        need(0 <= av <= cx[ri], f"INCUMBENT_DUAL alpha[{ri}] out of [0, cx]")
        inc_alpha[ri] = av

    ay_sum = Fraction(0)
    aA_col = [Fraction(0)] * n
    inc_dual_val = Fraction(0)
    for i in range(n):
        ai = inc_alpha[i]
        if ai:
            ay_sum += ai if y[i] > 0 else -ai
            for j, aij in AR[i]:
                aA_col[j] += ai * aij
        if inc_z1[i]:
            inc_dual_val += cz[i] - 99 * ai
        else:
            inc_dual_val += ai
    need(ay_sum == 0, "INCUMBENT_DUAL fails alpha^T y == 0")
    for j in range(n):
        need(abs(aA_col[j]) <= cs[j], f"INCUMBENT_DUAL fails |alpha^T A_{j}| <= cs_{j}")
    need(inc_dual_val >= global_lb,
         f"INCUMBENT_DUAL value {fmt_rat_bounded(inc_dual_val)} < GLOBAL_LB {fmt_rat_bounded(global_lb)}")

    # 7. Exact integer scales for zero-division tree verification
    C_SCALE = 1
    for i in range(n):
        C_SCALE = math.lcm(C_SCALE, cx[i].denominator)
        C_SCALE = math.lcm(C_SCALE, cz[i].denominator)
    cx_int = [cx[i].numerator * (C_SCALE // cx[i].denominator) for i in range(n)]
    cz_int = [cz[i].numerator * (C_SCALE // cz[i].denominator) for i in range(n)]

    DS = D * SV
    DELTA_DS = DELTA_D * SV
    M101_DS = -101 * DS
    M99_DS = -99 * DS
    M1_DS = -1 * DS
    P1_DS = 1 * DS
    A_ONE_DS = P1_DS - DELTA_DS
    A_M99_DS = M99_DS - DELTA_DS
    A_M101_DS = M101_DS - DELTA_DS
    cz_DS = [cz_int[i] * DS for i in range(n)]
    G_num_D = [G_num[k] * D for k in range(r)]
    OPT_NUM = global_lb.numerator
    OPT_DEN = global_lb.denominator
    inc_alpha_num = [inc_alpha[i].numerator for i in range(n)]
    inc_alpha_den = [inc_alpha[i].denominator for i in range(n)]

    init_act = []
    init_Lt = []
    init_Ut = []
    init_base = 0
    for i in range(n):
        lt = 0
        ut = 0
        ki = K_int[i]
        for j in range(d):
            z = ki[j]
            if z > 0:
                lt += z * root_lo[j]
                ut += z * root_hi[j]
            elif z < 0:
                lt += z * root_hi[j]
                ut += z * root_lo[j]
        l_raw = lt - DELTA_DS
        u_raw = ut + DELTA_DS
        if l_raw >= P1_DS:
            continue
        if cx_int[i] * (P1_DS - u_raw) >= cz_DS[i] and l_raw >= M99_DS:
            init_base += cz_DS[i]
            continue
        init_act.append(i)
        init_Lt.append(lt)
        init_Ut.append(ut)

    # 8. Exact preorder binary box-partition tree verification
    tth = next_toks()
    need(len(tth) == 4 and tth[0] == "TREE_NODES" and tth[2] == "LEAVES", "Bad TREE_NODES header")
    num_nodes = parse_strict_int(tth[1])
    num_leaves = parse_strict_int(tth[3])
    need(num_leaves >= 1 and num_nodes == 2 * num_leaves - 1, "Invalid binary tree node/leaf counts")

    stack = [(root_lo, root_hi, init_act, init_Lt, init_Ut, init_base, 0)]
    visited_nodes = 0
    visited_leaves = 0
    n_env = 0
    n_inc = 0
    n_inf = 0
    weight_sum = Fraction(0)

    while stack:
        lo, hi, act, Lt, Ut, fbase, depth = stack.pop()
        need(depth <= MAX_TREE_DEPTH, "Tree depth overflow")
        toks = next_toks()
        visited_nodes += 1
        kind = toks[0]

        if kind == "S":
            need(len(toks) == 4, "Bad S node line")
            c = parse_strict_int(toks[1])
            sp_n = parse_strict_int(toks[2])
            sp_d = parse_strict_int(toks[3])
            need(0 <= c < d and sp_d > 0 and SV % sp_d == 0, "Bad S split coordinate or denominator")
            sp_int = sp_n * (SV // sp_d)
            need(lo[c] < sp_int < hi[c], "Split point outside open box interval (lo, hi)")
            dlo = sp_int - lo[c]
            dhi = sp_int - hi[c]

            r_act = []
            r_Lt = []
            r_Ut = []
            r_base = fbase
            l_act = []
            l_Lt = []
            l_Ut = []
            l_base = fbase

            for k_idx in range(len(act)):
                i = act[k_idx]
                lt = Lt[k_idx]
                ut = Ut[k_idx]
                kc = K_int[i][c]
                if kc > 0:
                    llt = lt
                    lut = ut + kc * dhi
                    rlt = lt + kc * dlo
                    rut = ut
                elif kc < 0:
                    llt = lt + kc * dhi
                    lut = ut
                    rlt = lt
                    rut = ut + kc * dlo
                else:
                    llt = lt
                    lut = ut
                    rlt = lt
                    rut = ut
                ll_r = llt - DELTA_DS
                lu_r = lut + DELTA_DS
                if ll_r < P1_DS:
                    if cx_int[i] * (P1_DS - lu_r) >= cz_DS[i] and ll_r >= M99_DS:
                        l_base += cz_DS[i]
                    else:
                        l_act.append(i)
                        l_Lt.append(llt)
                        l_Ut.append(lut)
                rl_r = rlt - DELTA_DS
                ru_r = rut + DELTA_DS
                if rl_r < P1_DS:
                    if cx_int[i] * (P1_DS - ru_r) >= cz_DS[i] and rl_r >= M99_DS:
                        r_base += cz_DS[i]
                    else:
                        r_act.append(i)
                        r_Lt.append(rlt)
                        r_Ut.append(rut)

            r_lo = lo[:]
            r_lo[c] = sp_int
            l_hi = hi[:]
            l_hi[c] = sp_int
            stack.append((r_lo, hi, r_act, r_Lt, r_Ut, r_base, depth + 1))
            stack.append((lo, l_hi, l_act, l_Lt, l_Ut, l_base, depth + 1))

        elif kind == "I":
            need(len(toks) == 2, "Bad I leaf line")
            visited_leaves += 1
            n_inf += 1
            weight_sum += Fraction(1, 1 << depth)
            ri = parse_strict_int(toks[1])
            need(0 <= ri < n, "I leaf row out of range")
            ki = K_int[ri]
            ut = 0
            for j in range(d):
                z = ki[j]
                ut += z * (hi[j] if z > 0 else lo[j])
            need(ut + DELTA_DS < M101_DS, f"I leaf row {ri} not strictly infeasible (U >= -101)")

        elif kind == "C":
            need(len(toks) == 2, "Bad C leaf line")
            visited_leaves += 1
            n_inc += 1
            weight_sum += Fraction(1, 1 << depth)
            inc_id = parse_strict_int(toks[1])
            need(inc_id == 0, "Unknown incumbent dual ID")
            for i in range(n):
                lt = 0
                ut = 0
                ki = K_int[i]
                for j in range(d):
                    z = ki[j]
                    if z > 0:
                        lt += z * lo[j]
                        ut += z * hi[j]
                    elif z < 0:
                        lt += z * hi[j]
                        ut += z * lo[j]
                if inc_z1[i]:
                    need(ut + DELTA_DS < M1_DS, f"C leaf fails forced z=1 on row {i} (U >= -1)")
                elif inc_alpha_num[i] > 0:
                    need(
                        inc_alpha_num[i] * (P1_DS - (lt - DELTA_DS)) * C_SCALE
                        <= cz_int[i] * inc_alpha_den[i] * DS,
                        f"C leaf fails alpha_i*(1-L_i) <= cz_i on row {i}",
                    )

        elif kind == "E":
            need(len(toks) >= 8, "Bad E leaf line")
            visited_leaves += 1
            n_env += 1
            weight_sum += Fraction(1, 1 << depth)
            qden = parse_strict_int(toks[1])
            gn = parse_strict_int(toks[2])
            need(qden > 0 and 0 <= gn <= qden, "Bad E leaf qden or gamma")

            n_el = parse_strict_int(toks[3])
            need(n_el >= 0, "Negative env count in E leaf")
            pos = 4
            need(pos + 2 * n_el < len(toks), "Truncated E leaf env list")
            env_m = {}
            for _ in range(n_el):
                ri = parse_strict_int(toks[pos])
                rv = parse_strict_int(toks[pos + 1])
                need(0 <= ri < n and ri not in env_m and rv >= 0, "Bad/duplicate env term in E leaf")
                env_m[ri] = rv
                pos += 2
            need(toks[pos] == "|", "Missing first | in E leaf")
            pos += 1

            need(pos < len(toks), "Truncated E leaf ex count")
            n_exl = parse_strict_int(toks[pos])
            pos += 1
            need(n_exl >= 0 and pos + 2 * n_exl < len(toks), "Truncated E leaf ex list")
            ex_m = {}
            for _ in range(n_exl):
                ri = parse_strict_int(toks[pos])
                rv = parse_strict_int(toks[pos + 1])
                need(0 <= ri < n and ri not in ex_m and rv >= 0, "Bad/duplicate ex term in E leaf")
                ex_m[ri] = rv
                pos += 2
            need(toks[pos] == "|", "Missing second | in E leaf")
            pos += 1

            need(pos < len(toks), "Truncated E leaf dom count")
            n_doml = parse_strict_int(toks[pos])
            pos += 1
            need(n_doml >= 0 and pos + 2 * n_doml == len(toks), "Bad E leaf dom list length")
            dom_m = {}
            for _ in range(n_doml):
                ri = parse_strict_int(toks[pos])
                rv = parse_strict_int(toks[pos + 1])
                need(0 <= ri < n and ri not in dom_m and rv >= 0, "Bad/duplicate dom term in E leaf")
                dom_m[ri] = rv
                pos += 2

            base_int = fbase
            dual_a = 0
            q_k = [0] * d
            used_env = 0
            used_ex = 0
            used_dom = 0

            for k_idx in range(len(act)):
                i = act[k_idx]
                l_raw = Lt[k_idx] - DELTA_DS
                u_raw = Ut[k_idx] + DELTA_DS
                l_cl = M101_DS if l_raw < M101_DS else l_raw
                lsum = 0
                if i in dom_m:
                    used_dom += 1
                    mu = dom_m[i]
                    dual_a += mu * A_M101_DS
                    lsum += mu
                if i in ex_m:
                    used_ex += 1
                    eta = ex_m[i]
                    need(eta * C_SCALE <= cx_int[i] * qden, f"E leaf excess cap violated on row {i}")
                    dual_a += eta * A_M99_DS
                    lsum += eta
                lhs_u = cx_int[i] * (P1_DS - u_raw)
                if lhs_u >= cz_DS[i]:
                    need(i not in env_m, f"E leaf env multiplier forbidden on full row {i}")
                    base_int += cz_DS[i]
                else:
                    lhs_l = cx_int[i] * (P1_DS - l_cl)
                    if lhs_l <= cz_DS[i]:
                        if i in env_m:
                            used_env += 1
                            lam = env_m[i]
                            need(lam * C_SCALE <= cx_int[i] * qden, f"E leaf hinge cap violated on row {i}")
                            dual_a += lam * A_ONE_DS
                            lsum += lam
                    elif u_raw >= P1_DS:
                        if i in env_m:
                            used_env += 1
                            lam = env_m[i]
                            need(lam * C_SCALE * (P1_DS - l_cl) <= cz_DS[i] * qden,
                                 f"E leaf chord1 cap violated on row {i}")
                            dual_a += lam * A_ONE_DS
                            lsum += lam
                    else:
                        base_int += lhs_u
                        if i in env_m:
                            used_env += 1
                            lam = env_m[i]
                            need(lam * C_SCALE * (u_raw - l_cl) <= (cz_DS[i] - lhs_u) * qden,
                                 f"E leaf chord2 cap violated on row {i}")
                            dual_a += lam * (u_raw - DELTA_DS)
                            lsum += lam
                if lsum:
                    ki = K_int[i]
                    for j in range(d):
                        q_k[j] += lsum * ki[j]

            need(used_env == len(env_m) and used_ex == len(ex_m) and used_dom == len(dom_m),
                 "E leaf cites inactive/fixed row multiplier")

            box_pen = 0
            for j in range(d):
                qj = q_k[j] * G_den - (gn * G_num_D[j] if j < r else 0)
                if qj > 0:
                    box_pen += qj * hi[j]
                elif qj < 0:
                    box_pen += qj * lo[j]

            lhs_val = (base_int * qden * G_den + dual_a * C_SCALE * G_den - box_pen * C_SCALE) * OPT_DEN
            rhs_val = OPT_NUM * C_SCALE * qden * DS * G_den
            need(lhs_val >= rhs_val, f"E leaf {visited_leaves} exact-Q bound below GLOBAL_LB")
        else:
            fail(f"Unknown tree node kind: {kind}")

    need(visited_nodes == num_nodes and visited_leaves == num_leaves, "Tree node/leaf count mismatch")
    need(weight_sum == Fraction(1), f"Box partition weight sum {fmt_rat_bounded(weight_sum)} != 1")

    te = next_toks()
    need(te == ["END"], "Missing END marker")
    while idx < len(lines):
        need(not lines[idx], "Trailing lines after END")
        idx += 1

    gap_q = primal_ub - global_lb
    return {
        "verifier": "B_py_fraction",
        "cert_format": "v2_box",
        "instance": f"gsvm2rl{cert_k}",
        "n": n,
        "mps_sha256": mps_sha,
        "cuts": 0,
        "splits": num_leaves - 1,
        "leaves": num_leaves,
        "leaf_counts": {"env": n_env, "inc": n_inc, "infeas": n_inf},
        "global_lb_num": str(global_lb.numerator),
        "global_lb_den": str(global_lb.denominator),
        "global_lb_float": round(float(global_lb), 9),
        "primal_ub_num": str(primal_ub.numerator),
        "primal_ub_den": str(primal_ub.denominator),
        "primal_ub_float": round(float(primal_ub), 9),
        "exact_optimal": (gap_q == 0),
        "gap_num": str(gap_q.numerator),
        "gap_den": str(gap_q.denominator),
        "eps_num": str(eps_q.numerator),
        "eps_den": str(eps_q.denominator),
        "delta_num": str(delta_q.numerator),
        "delta_den": str(delta_q.denominator),
        "min_sol_lhs_num": "1",
        "min_sol_lhs_den": "1",
        "solutions": format_solutions_json(sols),
    }


def parse_cli_args(argv):
    need(len(argv) >= 4, "Usage: verify_py.py <mps.gz> <cert.gz> (<pins.tsv> | --pins <pins.tsv> | --allow-unpinned) [sol.gz ...]")
    mps_path = argv[1]
    cert_path = argv[2]
    pins_path = None
    allow_unpinned = False
    sol_paths = []

    i = 3
    while i < len(argv):
        arg = argv[i]
        if arg == "--pins":
            need(pins_path is None, "Duplicate --pins argument")
            need(i + 1 < len(argv), "Missing value after --pins")
            pins_path = argv[i + 1]
            i += 2
        elif arg == "--allow-unpinned":
            need(not allow_unpinned, "Duplicate --allow-unpinned argument")
            allow_unpinned = True
            i += 1
        elif arg.startswith("--"):
            fail(f"Unknown CLI flag: {arg}")
        else:
            if i == 3 and pins_path is None and not allow_unpinned:
                pins_path = arg
            else:
                sol_paths.append(arg)
            i += 1

    need(not (pins_path is not None and allow_unpinned), "Cannot combine --pins with --allow-unpinned")
    need(pins_path is not None or allow_unpinned, "Must supply pins file or --allow-unpinned")
    return mps_path, cert_path, pins_path, allow_unpinned, sol_paths


def verify_main(argv):
    mps_path, cert_path, pins_path, allow_unpinned, sol_paths = parse_cli_args(argv)
    mps_base = os.path.basename(mps_path)
    mps_sha = sha256_file(mps_path)
    seen_sols = set()

    if not allow_unpinned:
        pins = parse_pins(pins_path)
        need(mps_base in pins and pins[mps_base] == mps_sha, f"MPS SHA-256 pin mismatch for {mps_base}")
        for sp in sol_paths:
            sb = os.path.basename(sp)
            need(sb not in seen_sols, f"Duplicate solution argument: {sb}")
            seen_sols.add(sb)
            need(sb in pins and pins[sb] == sha256_file(sp), f"Solution SHA-256 pin mismatch for {sb}")
    else:
        for sp in sol_paths:
            sb = os.path.basename(sp)
            need(sb not in seen_sols, f"Duplicate solution argument: {sb}")
            seen_sols.add(sb)

    n, y, AR, cx, cz, cs = parse_mps_exact(mps_path)
    sols = [audit_solution(sp, n, y, AR, cx, cz, cs) for sp in sol_paths]

    lines = read_strict_gz_lines(cert_path)
    need(len(lines) > 0, "Empty certificate")
    if lines[0] == "GSVM2RL_CERT_V1":
        return verify_v1_cert(lines, mps_base, mps_sha, n, y, AR, cx, cz, cs, sols)
    if lines[0] == "GSVM2RL_BOX_CERT_V2":
        return verify_v2_box_cert(lines, mps_base, mps_sha, n, y, AR, cx, cz, cs, sols)
    fail(f"Bad certificate header: {lines[0][:64]}")


def main():
    try:
        out = verify_main(sys.argv)
    except VerifyError as exc:
        sys.stderr.write(f"VERIFY_PY_FAIL: {exc}\n")
        sys.exit(1)
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
