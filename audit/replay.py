"""Run Verifier A (C++20/GMP), Verifier SA (ASan+UBSan), and Verifier B (pure Python)
on all three gsvm2rl instances and record exact rational JSON results with strictly
floored console displays."""
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

INSTANCES = [
    ("gsvm2rl9", 9, ["gsvm2rl9_sol1.sol.gz"]),
    ("gsvm2rl11", 11, ["gsvm2rl11_sol1.sol.gz", "gsvm2rl11_sol2.sol.gz"]),
    ("gsvm2rl12", 12, ["gsvm2rl12_sol1.sol.gz", "gsvm2rl12_sol2.sol.gz"]),
]


def floor_dec(q, digits):
    scale = 10 ** digits
    val = (q.numerator * scale) // q.denominator
    neg = val < 0
    val = abs(val)
    whole, frac = divmod(val, scale)
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def run_cmd(cmd):
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        sys.stderr.write(f"FAILED: {' '.join(map(str, cmd))}\n{proc.stderr}\n")
        sys.exit(1)
    lines = [ln for ln in proc.stdout.strip().splitlines() if ln.strip()]
    return json.loads(lines[-1])


def main():
    if len(sys.argv) < 5:
        sys.stderr.write("Usage: replay.py <out_dir> <data_dir> <mode> <verifiers...>\n")
        sys.exit(1)
    out_dir = Path(sys.argv[1])
    data_dir = Path(sys.argv[2])
    mode = sys.argv[3]
    verifiers = sys.argv[4:]

    root = Path(__file__).resolve().parent.parent
    pins = root / "data" / "miplib_pins.tsv"
    targets = INSTANCES[:1] if mode == "quick" else INSTANCES

    py_flags = ["-O", "-IB"] if not __debug__ else ["-IB"]

    for name, k, sol_files in targets:
        mps = data_dir / f"{name}.mps.gz"
        cert = root / "certs" / f"{name}.cert.gz"
        sol_args = [str(data_dir / sf) for sf in sol_files]
        for v in verifiers:
            if v == "A":
                cmd = [str(out_dir / "A"), str(mps), str(cert), "--pins", str(pins), *sol_args]
            elif v == "SA":
                cmd = [str(out_dir / "SA"), str(mps), str(cert), "--pins", str(pins), *sol_args]
            elif v == "B":
                cmd = [sys.executable, *py_flags, str(root / "verify" / "verify_py.py"), str(mps), str(cert), "--pins", str(pins), *sol_args]
            else:
                raise ValueError(f"Unknown verifier {v}")
            res = run_cmd(cmd)
            out_file = out_dir / f"replay_{v}_{name}.json"
            out_file.write_text(json.dumps(res, indent=2, sort_keys=True) + "\n", encoding="utf-8")
            lb_q = Fraction(int(res["global_lb_num"]), int(res["global_lb_den"]))
            if res.get("cert_format") == "v2_box":
                opt_tag = "EXACT_OPT (gap=0/1)" if res.get("exact_optimal") else f"gap={res['gap_num']}/{res['gap_den']}"
                lc = res["leaf_counts"]
                print(
                    f"[REPLAY {v:2s}] {name}: exact_Q_floor6={floor_dec(lb_q, 6)} "
                    f"({res['leaves']} leaves: env={lc['env']} inc={lc['inc']} infeas={lc['infeas']}, {opt_tag})",
                    flush=True,
                )
            else:
                lhs_q = Fraction(int(res["min_sol_lhs_num"]), int(res["min_sol_lhs_den"]))
                print(
                    f"[REPLAY {v:2s}] {name}: exact_Q_floor6={floor_dec(lb_q, 6)} "
                    f"({res['leaves']} leaves, {res['cuts']} cuts, "
                    f"min_lhs_floor9={floor_dec(lhs_q, 9)})",
                    flush=True,
                )


if __name__ == "__main__":
    main()
