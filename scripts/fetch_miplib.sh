#!/bin/bash
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
pins="$root/data/miplib_pins.tsv"
dest="${GSVM2RL_DATA_DIR:-$HOME/.cache/gsvm2rl}"
offline=0
if [[ "${1:-}" == "--offline" ]]; then
    offline=1
elif [[ $# -gt 0 ]]; then
    echo "Usage: $0 [--offline]" >&2
    exit 1
fi
mkdir -p "$dest"
while IFS=$'\t' read -r fname expected url; do
    [[ -z "$fname" || "$fname" == \#* ]] && continue
    target="$dest/$fname"
    if [[ ! -f "$target" ]]; then
        if [[ $offline -eq 1 ]]; then
            echo "MISSING (offline mode): $target" >&2
            exit 1
        fi
        tmp="$target.tmp.$$"
        curl -fsSL --retry 3 "$url" -o "$tmp"
        mv "$tmp" "$target"
    fi
    actual=$(shasum -a 256 "$target" | awk '{print $1}')
    if [[ "$actual" != "$expected" ]]; then
        echo "SHA-256 MISMATCH for $target: got $actual expected $expected" >&2
        exit 1
    fi
done < "$pins"
echo "MIPLIB pins verified OK in $dest"
