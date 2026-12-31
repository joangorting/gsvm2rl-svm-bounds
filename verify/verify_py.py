"""
Independent pure-Python exact-Q verifier (Verifier B) for gsvm2rl-svm-bounds.
Standard library ONLY (fractions.Fraction, hashlib, json, math, os, re, sys, zlib).
Zero third-party imports, zero solver imports, zero shared parser code with C++.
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

STRICT_INT_RE = re.compile(r"^-?[0-9]+$")
FORBIDDEN_BYTE_RE = re.compile(rb"[^\t\x20-\x7e]")
STRICT_SHA_RE = re.compile(r"^[0-9a-f]{64}$")
STRICT_SLASH_RE = re.compile(r"^-?[0-9]+/[0-9]+$")
STRICT_DEC_RE = re.compile(r"^[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE]([+-]?[0-9]+))?$")


def parse_exact_rat(tok):
    if STRICT_SLASH_RE.match(tok):
        sn, sd = tok.split("/", 1)
        den = int(sd, 10)
        need(den > 0, f"Non-positive denominator: {tok}")
        return Fraction(int(sn, 10), den)
    m = STRICT_DEC_RE.match(tok)
    need(m is not None, f"Bad decimal rational token: {tok}")
    if m.group(1) is not None:
        exp_val = abs(int(m.group(1), 10))
        need(exp_val <= 100000, f"Exponent out of range: {tok}")
    return Fraction(tok)


def fail(msg):
    sys.stderr.write(f"VERIFY_PY_FAIL: {msg}\n")
    sys.exit(1)


def need(cond, msg):
    if not cond:
        fail(msg)


def parse_strict_int(tok):
    need(bool(STRICT_INT_RE.match(tok)), f"Bad strict base-10 integer: {tok}")
    return int(tok, 10)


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
        need(2 <= len(parts) <= 3, f"Bad pin line: {line}")
        need(bool(STRICT_SHA_RE.match(parts[1])), f"Bad SHA-256 hex in pin line: {line}")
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
    need("obj" not in cols["b"], "Column b has nonzero obj")

    y = []
    cx = []
    cz = []
    cs = []
    AR = [[] for _ in range(n)]

    for i in range(n):
        ri = f"R{i}"
        rni = f"R{n + i}"
        r2ni = f"R{2 * n + i}"
        xi_s = f"xi_{i + 1}"
        z_s = f"z_{i + 1}"
        s_s = f"s_{i + 1}"
        u_s = f"u_{i + 1}"

        need(rows.get(ri) == "G" and rhs.get(ri) == Fraction(1), f"Bad row {ri}")
        need(rows.get(rni) == "G" and rni not in rhs, f"Bad row {rni}")
        need(rows.get(r2ni) == "L" and r2ni not in rhs, f"Bad row {r2ni}")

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
        need(len(t) == 2, f"Malformed solution line in {sol_path}: {line}")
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
        # Linking rows R_{n+j}: s_j + u_j >= 0, and R_{2n+j}: -s_j + u_j <= 0
        lv1 = -(s_v[j] + u_v[j])
        lv2 = u_v[j] - s_v[j]
        if lv1 > max_rv:
            max_rv = lv1
        if lv2 > max_rv:
            max_rv = lv2
        # Variable bounds: s_j >= 0, 0 <= xi_j <= 2, 0 <= z_j <= 1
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


def main():
    if len(sys.argv) < 4:
        sys.stderr.write("Usage: verify_py.py <mps.gz> <cert.gz> <pins.tsv> [sol1.sol.gz ...]\n")
        sys.exit(1)

    mps_path = sys.argv[1]
    cert_path = sys.argv[2]
    pins_path = sys.argv[3]
    sol_paths = sys.argv[4:]

    pins = parse_pins(pins_path)
    mps_base = os.path.basename(mps_path)
    mps_sha = sha256_file(mps_path)
    need(mps_base in pins and pins[mps_base] == mps_sha, f"MPS SHA-256 pin mismatch for {mps_base}")
    seen_sols = set()
    for sp in sol_paths:
        sb = os.path.basename(sp)
        need(sb not in seen_sols, f"Duplicate solution argument: {sb}")
        seen_sols.add(sb)
        need(sb in pins and pins[sb] == sha256_file(sp), f"Solution SHA-256 pin mismatch for {sb}")

    n, y, AR, cx, cz, cs = parse_mps_exact(mps_path)
    sols = [audit_solution(sp, n, y, AR, cx, cz, cs) for sp in sol_paths]

    lines = read_strict_gz_lines(cert_path)
    need(len(lines) > 0 and lines[0] == "GSVM2RL_CERT_V1", "Bad certificate header")
    idx = 1

    def next_toks():
        nonlocal idx
        while idx < len(lines) and lines[idx] == "":
            idx += 1
        need(idx < len(lines), "Unexpected EOF in certificate")
        t = lines[idx].split()
        idx += 1
        return t

    ti = next_toks()
    need(len(ti) == 3 and ti[0] == "INSTANCE", "Bad INSTANCE line")
    cert_k = parse_strict_int(ti[1])
    cert_n = parse_strict_int(ti[2])
    need(cert_n == n, "Certificate n != raw MPS n")
    need(mps_base == f"gsvm2rl{cert_k}.mps.gz", "Certificate k != MPS filename")

    tg = next_toks()
    need(len(tg) == 3 and tg[0] == "GLOBAL_LB", "Bad GLOBAL_LB line")
    gnum = parse_strict_int(tg[1])
    gden = parse_strict_int(tg[2])
    need(gden > 0, "Non-positive GLOBAL_LB denominator")
    claimed_global = Fraction(gnum, gden)

    tc_hdr = next_toks()
    need(len(tc_hdr) == 2 and tc_hdr[0] == "CUTS", "Bad CUTS line")
    num_cuts = parse_strict_int(tc_hdr[1])
    need(num_cuts > 0, "Zero cuts in certificate")

    ar_den_lcm = 1
    for p in range(n):
        for _, v in AR[p]:
            ar_den_lcm = math.lcm(ar_den_lcm, v.denominator)
    AR_int = [[(j, int(v.numerator * (ar_den_lcm // v.denominator))) for j, v in AR[p]] for p in range(n)]

    cuts_lam = []
    cuts_rz = []
    cuts_absg_int = []
    cuts_den = []
    min_sol_lhs = None

    for ci in range(num_cuts):
        tc = next_toks()
        need(len(tc) >= 3 and tc[0] == "C" and parse_strict_int(tc[1]) == ci, f"Bad C line {ci}")
        ksup = parse_strict_int(tc[2])
        need(ksup >= 2 and len(tc) == 3 + 3 * ksup, f"Bad cut length {ci}")
        seen_p = set()
        sum_l = Fraction(0)
        y_dot_l = Fraction(0)
        lam_list = []
        rz_list = []
        lam_den_lcm = 1
        for s_i in range(ksup):
            p = parse_strict_int(tc[3 + 3 * s_i])
            need(0 <= p < n and p not in seen_p, f"Bad cut index {p} in cut {ci}")
            seen_p.add(p)
            num_l = parse_strict_int(tc[4 + 3 * s_i])
            den_l = parse_strict_int(tc[5 + 3 * s_i])
            need(den_l > 0 and num_l > 0, f"Non-positive lambda in cut {ci}")
            lp = Fraction(num_l, den_l)
            sum_l += lp
            y_dot_l += lp if y[p] > 0 else -lp
            rzp = min(Fraction(1), 100 * lp)
            lam_list.append((p, lp))
            rz_list.append((p, rzp))
            lam_den_lcm = math.lcm(lam_den_lcm, lp.denominator)
        need(sum_l == Fraction(1), f"Cut {ci}: sum(lambda) != 1")
        need(y_dot_l == Fraction(0), f"Cut {ci}: y.lambda != 0")

        g_int = [0] * n
        for p, lp in lam_list:
            l_sc = int(lp.numerator * (lam_den_lcm // lp.denominator))
            for j, a_sc in AR_int[p]:
                g_int[j] += l_sc * a_sc
        absg_i = [abs(v) for v in g_int]
        g_den = lam_den_lcm * ar_den_lcm

        for sa in sols:
            lhs = Fraction(0)
            for p, lp in lam_list:
                if sa["xi"][p]:
                    lhs += lp * sa["xi"][p]
            for p, rzp in rz_list:
                if sa["z_snap"][p]:
                    lhs += rzp * sa["z_snap"][p]
            s_dot = Fraction(0)
            for j in range(n):
                if absg_i[j] and sa["s"][j]:
                    s_dot += Fraction(absg_i[j], g_den) * sa["s"][j]
            lhs += s_dot
            need(lhs >= Fraction(1), f"Cut {ci} violated official solution {sa['file']}: lhs={float(lhs)}")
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
        lnum = parse_strict_int(tl[2])
        lden = parse_strict_int(tl[3])
        need(lden > 0, f"Non-positive leaf lb den {nid}")
        claimed_lb = Fraction(lnum, lden)
        n_ac = parse_strict_int(tl[4])
        need(n_ac >= 0, "Negative act_c")
        pos = 5
        need(pos + 3 * n_ac + 2 <= len(tl), f"Truncated L line {nid}")
        act_c = []
        for _ in range(n_ac):
            ci = parse_strict_int(tl[pos])
            mn = parse_strict_int(tl[pos + 1])
            md = parse_strict_int(tl[pos + 2])
            need(0 <= ci < num_cuts and md > 0 and mn >= 0, f"Bad act_c in leaf {nid}")
            act_c.append((ci, Fraction(mn, md)))
            pos += 3
        need(tl[pos] == "|", f"Missing | in leaf {nid}")
        pos += 1
        n_ab = parse_strict_int(tl[pos])
        pos += 1
        need(n_ab >= 0 and pos + 3 * n_ab == len(tl), f"Bad act_b in leaf {nid}")
        act_b = []
        for _ in range(n_ab):
            bi = parse_strict_int(tl[pos])
            mn = parse_strict_int(tl[pos + 1])
            md = parse_strict_int(tl[pos + 2])
            need(md > 0 and mn >= 0, f"Bad act_b in leaf {nid}")
            act_b.append((bi, Fraction(mn, md)))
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

            need(lb == claimed_lb, f"Leaf {nid} bound mismatch: recomputed={float(lb)} vs claimed={float(claimed_lb)}")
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
    need(weight_sum == Fraction(1), f"Partition weight sum {weight_sum} != 1")
    need(global_min == claimed_global, f"Global bound mismatch: {global_min} vs {claimed_global}")

    out = {
        "verifier": "B_py_fraction",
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
        "solutions": [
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
        ],
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()
