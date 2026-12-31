"""Reproducible HiGHS 1.16.1 baseline runner for gsvm2rl9, gsvm2rl11, and gsvm2rl12.

Optional dependency (NOT used by ./verify_all.sh): highspy, numpy.
Computes on unmodified raw MIPLIB 2017 .mps.gz files under OMP_NUM_THREADS=4:
  1. Raw LP relaxation optimum.
  2. Raw unmodified MPS MIP (4 threads, time limit default 300s).
  3. Projected near-zero-gradient (B_r^T lambda = 0, retaining numerical residual
     |A^T lambda| on s in the master LP) Benders root LP (default 120s, or deterministic
     cut cap via --max-cuts / --deterministic-cuts).
  4. Full-pool static MIP over ALL generated near-zero-gradient cuts (zero deleted rows
     by default, verifying 0 full-pool violations; 4 threads, time limit default 180s).

Usage:
  python3 scripts/run_baselines.py [--instances 9 11 12] [--raw-tl 300] [--zg-sep-tl 120] [--zg-mip-tl 180] [--max-cuts N | --deterministic-cuts] [--prune-inactive] [--out data/baselines.tsv]
"""

import argparse
import gzip
import os
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import highspy
import numpy as np


VALID_MIP_STATUSES = {"kOptimal", "kTimeLimit", "kIterationLimit", "kSolutionLimit"}


def need(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def load_mps_arrays(mps_path):
    rows = {}
    cols = {}
    rhs = {}
    ints = set()
    sec = None
    is_int = False
    with gzip.open(mps_path, "rt", encoding="latin1") as f:
        for line in f:
            if not line.strip() or line[0] == "*":
                continue
            if not line[0].isspace():
                sec = line.split()[0]
                continue
            t = line.split()
            if not t:
                continue
            if sec == "ROWS":
                rows[t[1]] = t[0]
            elif sec == "COLUMNS":
                if len(t) == 3 and t[1] == "\x27MARKER\x27" and t[2] in ("\x27INTORG\x27", "\x27INTEND\x27"):
                    is_int = (t[2] == "\x27INTORG\x27")
                    continue
                c = cols.setdefault(t[0], {})
                if is_int:
                    ints.add(t[0])
                for a, b in zip(t[1::2], t[2::2]):
                    c[a] = Fraction(b)
            elif sec == "RHS":
                for a, b in zip(t[1::2], t[2::2]):
                    rhs[a] = Fraction(b)
    n = len(ints)
    need(n > 0, f"No integer variables in {mps_path}")
    yQ = [cols["b"][f"R{i}"] for i in range(n)]
    AR = [{} for _ in range(n)]
    for j in range(n):
        for r, v in cols[f"u_{j+1}"].items():
            idx = int(r[1:])
            if idx < n:
                AR[idx][j] = v
    cxQ = [cols[f"xi_{i+1}"]["obj"] for i in range(n)]
    czQ = [cols[f"z_{i+1}"]["obj"] for i in range(n)]
    csQ = [cols[f"s_{j+1}"]["obj"] for j in range(n)]
    Af = np.array([[float(AR[i].get(j, 0)) for j in range(n)] for i in range(n)], dtype=np.float64)
    yf = np.array([float(v) for v in yQ], dtype=np.float64)
    cxf = np.array([float(v) for v in cxQ], dtype=np.float64)
    czf = np.array([float(v) for v in czQ], dtype=np.float64)
    csf = np.array([float(v) for v in csQ], dtype=np.float64)
    return n, yQ, Af, yf, cxf, czf, csf


def rationalize_lambda(lam_f, yQ, scale=10**9):
    L = [Fraction(round(float(a) * scale), scale) if a > 1e-11 else Fraction(0) for a in lam_f]
    pos_sum = sum(a for a, yy in zip(L, yQ) if yy > 0)
    neg_sum = sum(a for a, yy in zip(L, yQ) if yy < 0)
    if pos_sum <= 0 or neg_sum <= 0:
        return None
    half = Fraction(1, 2)
    return [a * half / pos_sum if yy > 0 else a * half / neg_sum for a, yy in zip(L, yQ)]


def run_instance(k, data_dir, tl_raw, tl_zg_sep, tl_zg_mip, threads, max_cuts=0, prune_inactive=False):
    need(tl_raw > 0 and tl_zg_sep > 0 and tl_zg_mip > 0, "Time limits must be strictly positive")
    mps_path = Path(data_dir) / f"gsvm2rl{k}.mps.gz"
    need(mps_path.is_file(), f"Missing raw MPS: {mps_path}")
    n, yQ, A, y, cx, cz, cs = load_mps_arrays(mps_path)

    with tempfile.NamedTemporaryFile(suffix=".mps", delete=False) as tf:
        mps_tmp = tf.name
    try:
        with gzip.open(mps_path, "rb") as fin, open(mps_tmp, "wb") as fout:
            fout.write(fin.read())

        # 1. Raw LP relaxation (load and validate before setting options/running)
        hlp = highspy.Highs()
        hlp.setOptionValue("output_flag", False)
        hlp.setOptionValue("threads", threads)
        st_lp = hlp.readModel(mps_tmp)
        need(st_lp == highspy.HighsStatus.kOk, f"HiGHS raw LP readModel failed ({st_lp}) on gsvm2rl{k}")
        need(
            hlp.getNumRow() == 3 * n and hlp.getNumCol() == 4 * n + 1,
            f"Unexpected raw LP dimensions ({hlp.getNumRow()}x{hlp.getNumCol()}) on gsvm2rl{k}",
        )
        for j in range(hlp.getLp().num_col_):
            hlp.changeColIntegrality(j, highspy.HighsVarType.kContinuous)
        t0 = time.time()
        run_lp = hlp.run()
        t_raw_lp = time.time() - t0
        need(run_lp == highspy.HighsStatus.kOk, f"HiGHS raw LP run failed ({run_lp}) on gsvm2rl{k}")
        need(
            hlp.getModelStatus() == highspy.HighsModelStatus.kOptimal,
            f"HiGHS raw LP non-optimal status ({hlp.getModelStatus()}) on gsvm2rl{k}",
        )
        raw_lp = hlp.getObjectiveValue()

        # 2. Raw MIP (load and validate dimensions BEFORE applying solve time limit)
        hr = highspy.Highs()
        hr.setOptionValue("output_flag", False)
        hr.setOptionValue("threads", threads)
        st_mip = hr.readModel(mps_tmp)
        need(st_mip == highspy.HighsStatus.kOk, f"HiGHS raw MIP readModel failed ({st_mip}) on gsvm2rl{k}")
        need(
            hr.getNumRow() == 3 * n and hr.getNumCol() == 4 * n + 1,
            f"Unexpected raw MIP dimensions ({hr.getNumRow()}x{hr.getNumCol()}) on gsvm2rl{k}",
        )
        hr.setOptionValue("time_limit", tl_raw)
        t0 = time.time()
        hr.run()
        t_raw_mip = time.time() - t0
        ir = hr.getInfo()
        raw_mip_dual = ir.mip_dual_bound
        raw_mip_primal = ir.objective_function_value
        raw_mip_nodes = ir.mip_node_count
        raw_mip_status = str(hr.getModelStatus()).split(".")[-1]
        need(raw_mip_status in VALID_MIP_STATUSES, f"Invalid raw MIP status on gsvm2rl{k}: {raw_mip_status}")
        need(raw_mip_nodes >= 0, f"Invalid raw MIP node count ({raw_mip_nodes}) on gsvm2rl{k}")
    finally:
        if os.path.exists(mps_tmp):
            os.unlink(mps_tmp)

    # 3. Projected near-zero-gradient (B_r^T lambda = 0) Benders root LP
    U, sg, _ = np.linalg.svd(A, full_matrices=False)
    rank_num = int((sg > 1e-9 * sg[0]).sum())
    B = U[:, :rank_num] * sg[:rank_num]

    inf = highspy.kHighsInf
    hm = highspy.Highs()
    hm.setOptionValue("output_flag", False)
    hm.setOptionValue("threads", threads)
    for j in range(n):
        hm.addCol(float(cs[j]), 0.0, inf, 0, [], [])
    for j in range(n):
        hm.addCol(float(cx[j]), 0.0, 2.0, 0, [], [])
    for j in range(n):
        hm.addCol(float(cz[j]), 0.0, 1.0, 0, [], [])

    sh = highspy.Highs()
    sh.setOptionValue("output_flag", False)
    sh.setOptionValue("threads", threads)
    for _ in range(n):
        sh.addCol(0.0, 0.0, 0.5, 0, [], [])
    sh.addRow(0.0, 0.0, n, np.arange(n, dtype=np.int32), y)
    sh.addRow(1.0, 1.0, n, np.arange(n, dtype=np.int32), np.ones(n))
    for d in range(rank_num):
        sh.addRow(0.0, 0.0, n, np.arange(n, dtype=np.int32), B[:, d])

    rng = np.random.default_rng(7)
    c_idx = np.arange(n, dtype=np.int32)
    cuts_Q = []
    seen = set()
    t_sep = time.time()
    stalls = 0

    hm.run()
    while (max_cuts > 0 and len(cuts_Q) < max_cuts) or (max_cuts <= 0 and time.time() - t_sep < tl_zg_sep):
        x = np.array(hm.getSolution().col_value)
        s_val = np.maximum(x[:n], 0.0)
        xi_val = np.maximum(x[n : 2 * n], 0.0)
        z_val = np.maximum(x[2 * n : 3 * n], 0.0)
        cands = []
        for rep in range(30):
            mode = rep % 3
            if mode == 0:
                c0 = xi_val + z_val / rng.uniform(0.02, 0.25, n) + 1e-6 * rng.random(n)
            elif mode == 1:
                prob_s = 1.0 / (z_val + 0.02)
                prob_s /= prob_s.sum()
                S = rng.choice(n, size=int(rng.integers(rank_num + 2, min(n, rank_num + 12))), replace=False, p=prob_s)
                c0 = xi_val + 100.0 * z_val + 1e-6 * rng.random(n)
                c0[S] = xi_val[S] + 1e-5 * z_val[S]
            else:
                c0 = xi_val + z_val * rng.uniform(1.0, 100.0, n) + 1e-6 * rng.random(n)
            best_v = 1e9
            best_lam = None
            for it in range(6):
                sh.changeColsCost(n, c_idx, c0)
                sh.run()
                if sh.getModelStatus() != highspy.HighsModelStatus.kOptimal:
                    break
                lam = np.maximum(np.array(sh.getSolution().col_value[:n]), 0.0)
                lam[lam < 1e-10] = 0.0
                if lam.sum() < 0.5:
                    break
                gr = A.T @ lam
                v = float(lam @ xi_val + np.abs(gr) @ s_val + np.minimum(1.0, 100.0 * lam) @ z_val)
                if v < best_v - 1e-7:
                    best_v = v
                    best_lam = lam.copy()
                if it < 3 and mode == 0:
                    c0 = xi_val + z_val * np.minimum(100.0, 1.0 / np.maximum(lam, 1e-4))
                else:
                    c0 = xi_val + z_val * np.where(lam >= 0.01, 1e-4, 100.0)
            if best_lam is not None and best_v < 1.0 - 2e-4:
                cands.append((best_v, best_lam))
        cands.sort(key=lambda t: t[0])
        added = 0
        for _, lam in cands[:20]:
            if max_cuts > 0 and len(cuts_Q) >= max_cuts:
                break
            L = rationalize_lambda(lam, yQ)
            if L is None:
                continue
            sup = tuple(i for i in range(n) if L[i] > 0)
            Lf = np.array([float(a) for a in L])
            key = tuple((i, round(Lf[i], 6)) for i in sup)
            if key in seen:
                continue
            seen.add(key)
            gf = np.abs(A.T @ Lf)
            sup_arr = np.array(sup, dtype=np.int32)
            idx = np.r_[np.arange(n, dtype=np.int32), n + sup_arr, 2 * n + sup_arr]
            val = np.r_[gf, Lf[sup_arr], np.minimum(1.0, 100.0 * Lf[sup_arr])]
            hm.addRow(1.0, inf, len(idx), idx, val)
            cuts_Q.append(L)
            added += 1
        if added == 0:
            stalls += 1
            if stalls >= 3:
                break
            continue
        stalls = 0
        hm.run()

    t_zg_sep = time.time() - t_sep
    need(hm.getModelStatus() == highspy.HighsModelStatus.kOptimal, f"Static root LP non-optimal: {hm.getModelStatus()}")
    zg_lp = hm.getObjectiveValue()
    need(len(cuts_Q) > 0, f"No near-zero-gradient cuts generated for gsvm2rl{k}")

    # 4. Static MIP over generated cut pool (full pool by default; optional --prune-inactive)
    if prune_inactive:
        rv = np.array(hm.getSolution().row_value)
        rd = np.array(hm.getSolution().row_dual)
        drop = np.array([i for i in range(len(rv)) if rd[i] <= 1e-10 and rv[i] > 1.08], dtype=np.int32)
        if len(drop):
            hm.deleteRows(len(drop), drop)
    else:
        need(hm.getNumRow() == len(cuts_Q), f"Row count mismatch before full-pool static MIP: {hm.getNumRow()} != {len(cuts_Q)}")

    for j in range(2 * n, 3 * n):
        hm.changeColIntegrality(j, highspy.HighsVarType.kInteger)
    hm.setOptionValue("time_limit", tl_zg_mip)
    t_mip = time.time()
    hm.run()
    t_zg_mip = time.time() - t_mip
    im = hm.getInfo()
    zg_mip_status = str(hm.getModelStatus()).split(".")[-1]
    need(zg_mip_status in VALID_MIP_STATUSES, f"Invalid static MIP status on gsvm2rl{k}: {zg_mip_status}")
    need(im.mip_node_count >= 0, f"Invalid static MIP node count ({im.mip_node_count}) on gsvm2rl{k}")

    # Explicitly verify full-pool cut feasibility of the returned static MIP incumbent
    sol_col = np.asarray(hm.getSolution().col_value, dtype=np.float64)
    need(len(sol_col) == 3 * n, f"Static MIP missing primal solution vector on gsvm2rl{k}")
    V = np.asarray([[float(a) for a in L] for L in cuts_Q], dtype=np.float64)
    G = np.abs(V @ A)
    RZ = np.minimum(1.0, 100.0 * V)
    lhs_raw = G @ sol_col[:n] + V @ sol_col[n : 2 * n] + RZ @ sol_col[2 * n : 3 * n]
    lhs_snap = (
        G @ np.maximum(sol_col[:n], 0.0)
        + V @ np.maximum(sol_col[n : 2 * n], 0.0)
        + RZ @ np.rint(sol_col[2 * n : 3 * n])
    )
    full_pool_viol = int(max(np.sum(lhs_raw < 1.0 - 1e-6), np.sum(lhs_snap < 1.0 - 1e-6)))
    if not prune_inactive:
        need(
            full_pool_viol == 0,
            f"Full-pool static MIP incumbent violated {full_pool_viol} cuts on gsvm2rl{k} "
            f"(min_lhs={min(float(lhs_raw.min()), float(lhs_snap.min())):.6g})",
        )

    return {
        "instance": f"gsvm2rl{k}",
        "threads": str(threads),
        "raw_lp": f"{raw_lp:.6f}",
        "raw_lp_sec": f"{t_raw_lp:.2f}",
        "raw_mip_dual": f"{raw_mip_dual:.6f}",
        "raw_mip_primal": f"{raw_mip_primal:.6f}",
        "raw_mip_sec": f"{t_raw_mip:.1f}",
        "raw_mip_nodes": str(raw_mip_nodes),
        "raw_mip_status": raw_mip_status,
        "zg_cuts": str(len(cuts_Q)),
        "zg_root_lp": f"{zg_lp:.6f}",
        "zg_sep_sec": f"{t_zg_sep:.1f}",
        "zg_mip_rows": str(hm.getNumRow()),
        "zg_mip_dual": f"{im.mip_dual_bound:.6f}",
        "zg_mip_primal_ceiling": f"{im.objective_function_value:.6f}",
        "zg_mip_sec": f"{t_zg_mip:.1f}",
        "zg_mip_nodes": str(im.mip_node_count),
        "zg_mip_status": zg_mip_status,
        "zg_full_pool_viol": str(full_pool_viol),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--instances", nargs="+", type=int, default=[9, 11, 12])
    ap.add_argument("--data-dir", default=os.environ.get("GSVM2RL_DATA_DIR", str(Path.home() / ".cache" / "gsvm2rl")))
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--raw-tl", type=float, default=300.0)
    ap.add_argument("--zg-sep-tl", type=float, default=120.0)
    ap.add_argument("--zg-mip-tl", type=float, default=180.0)
    ap.add_argument("--max-cuts", type=int, default=0, help="Deterministic cut-count cap (0 = time-limited via --zg-sep-tl)")
    ap.add_argument("--deterministic-cuts", action="store_true", help="Replay exact recorded cut counts (3325 / 4968 / 5357)")
    ap.add_argument("--prune-inactive", action="store_true", help="Optional reduced active-row static MIP (off by default: full pool enforced)")
    ap.add_argument("--out", default="")
    args = ap.parse_args()

    recorded_cuts = {9: 3325, 11: 4968, 12: 5357}
    cols = [
        "instance", "threads",
        "raw_lp", "raw_lp_sec",
        "raw_mip_dual", "raw_mip_primal", "raw_mip_sec", "raw_mip_nodes", "raw_mip_status",
        "zg_cuts", "zg_root_lp", "zg_sep_sec",
        "zg_mip_rows", "zg_mip_dual", "zg_mip_primal_ceiling", "zg_mip_sec", "zg_mip_nodes", "zg_mip_status",
        "zg_full_pool_viol",
    ]
    rows = []
    for k in args.instances:
        cap = recorded_cuts.get(k, 0) if args.deterministic_cuts else args.max_cuts
        r = run_instance(
            k, args.data_dir, args.raw_tl, args.zg_sep_tl, args.zg_mip_tl,
            args.threads, max_cuts=cap, prune_inactive=args.prune_inactive,
        )
        rows.append(r)
        print("\t".join(r[c] for c in cols), flush=True)

    if args.out:
        out_p = Path(args.out)
        with out_p.open("w", encoding="utf-8") as f:
            f.write("\t".join(cols) + "\n")
            for r in rows:
                f.write("\t".join(r[c] for c in cols) + "\n")


if __name__ == "__main__":
    main()
