#!/bin/bash
set -euo pipefail
out=$1
mode=${2:-full}
cxx=${CXX:-clang++}
flags=(-std=c++20 -O2 -Wall -Wextra -Werror -fno-fast-math)
gmp_inc=()
gmp_link=()

if [[ -n "${GMP_INCLUDE:-}" ]]; then
    gmp_inc+=("-I$GMP_INCLUDE")
elif command -v pkg-config >/dev/null 2>&1 && pkg-config --exists gmp; then
    read -ra gmp_inc <<< "$(pkg-config --cflags gmp)"
else
    for d in /opt/homebrew/include /usr/local/include /usr/include "$HOME/.local/include"; do
        if [[ -f "$d/gmp.h" ]]; then
            gmp_inc+=("-I$d")
            break
        fi
    done
fi

if [[ -n "${GMP_LIB:-}" ]]; then
    if [[ -d "$GMP_LIB" ]]; then
        gmp_link+=("-L$GMP_LIB" "-Wl,-rpath,$GMP_LIB" -lgmp)
    else
        gmp_link+=("$GMP_LIB")
    fi
elif command -v pkg-config >/dev/null 2>&1 && pkg-config --exists gmp; then
    read -ra gmp_link <<< "$(pkg-config --libs gmp)"
else
    found_lib=0
    for d in /opt/homebrew/lib /usr/local/lib /usr/lib /usr/lib/x86_64-linux-gnu /usr/lib/aarch64-linux-gnu "$HOME/.local/lib"; do
        if [[ -f "$d/libgmp.dylib" || -f "$d/libgmp.so" || -f "$d/libgmp.a" ]]; then
            gmp_link+=("-L$d" "-Wl,-rpath,$d" -lgmp)
            found_lib=1
            break
        fi
    done
    if [[ $found_lib -eq 0 ]]; then
        gmp_link+=(-lgmp)
    fi
fi
gmp_link+=(-lz)

"$cxx" "${flags[@]}" -ftrapv verify/verify_gmp.cpp "${gmp_inc[@]}" "${gmp_link[@]}" -o "$out/A" &
pid_a=$!
if [[ "$mode" == "full" ]]; then
    "$cxx" "${flags[@]}" -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer verify/verify_gmp.cpp "${gmp_inc[@]}" "${gmp_link[@]}" -o "$out/SA"
fi
wait "$pid_a"
