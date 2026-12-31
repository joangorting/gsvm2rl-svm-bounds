#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
case "$#:$*" in
    0:) mode=full ;;
    1:--quick) mode=quick ;;
    *) echo 'Usage: ./verify_all.sh [--quick]' >&2; exit 1 ;;
esac
export TZ=UTC LC_ALL=C SOURCE_DATE_EPOCH=1798675200 PYTHONUTF8=1
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-4}" LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export OPENBLAS_NUM_THREADS="${OPENBLAS_NUM_THREADS:-1}" MKL_NUM_THREADS="${MKL_NUM_THREADS:-1}"
export VECLIB_MAXIMUM_THREADS="${VECLIB_MAXIMUM_THREADS:-1}" RAYON_NUM_THREADS="${RAYON_NUM_THREADS:-4}"
export TAMPER_WORKERS="${TAMPER_WORKERS:-4}"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONHOME PYTHONPATH PYTHONOPTIMIZE LEAN_PATH LEAN_SRC_PATH
export ASAN_OPTIONS=halt_on_error=1:abort_on_error=1:quarantine_size_mb=16:malloc_context_size=1
export UBSAN_OPTIONS=halt_on_error=1:abort_on_error=1
toolchain=leanprover--lean4---v4.36.0
for d in "${LEAN_BIN:-}" "$HOME/.elan/toolchains/$toolchain/bin"; do
    if [[ -n "$d" && -x "$d/nanoda_bin" ]]; then
        export PATH="$(cd "$d" && pwd):$PATH"
        break
    fi
done
export GSVM2RL_DATA_DIR="${GSVM2RL_DATA_DIR:-$HOME/.cache/gsvm2rl}"
out=$(mktemp -d "${TMPDIR:-/tmp}/gsvm2rl.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
echo "gsvm2rl-svm-bounds v2.0.0 ($mode)"
python3 -IB audit/guard.py inventory .
cp MANIFEST.sha256 "$out/original"
scripts/fetch_miplib.sh --offline
audit/build.sh "$out" "$mode"
if [[ $mode == full ]]; then
    audit/kernels.sh "$out" >"$out/kernels.log" 2>&1 &
    kernel_pid=$!
    audit/typeset.sh "$out" >"$out/print.log" 2>&1 &
    print_pid=$!
    python3 -IB audit/replay.py "$out" "$GSVM2RL_DATA_DIR" full A
    wait "$kernel_pid" || { cat "$out/kernels.log"; exit 1; }
    wait "$print_pid" || { cat "$out/print.log"; exit 1; }
    cat "$out/kernels.log" "$out/print.log"
    python3 -IB audit/tamper.py "$out" "$GSVM2RL_DATA_DIR" &
    standard=$!
    python3 -O -IB audit/tamper.py "$out" "$GSVM2RL_DATA_DIR" &
    optimized=$!
    python3 -IB audit/replay.py "$out" "$GSVM2RL_DATA_DIR" full SA B
    wait "$standard"
    wait "$optimized"
else
    python3 -IB audit/replay.py "$out" "$GSVM2RL_DATA_DIR" quick A B
fi
python3 -IB audit/guard.py parity . "$out" "$mode"
cmp "$out/original" MANIFEST.sha256
shasum -a 256 -c MANIFEST.sha256 >"$out/files"
echo "PASS $mode"
