#!/bin/sh
set -eu
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export ASAN_OPTIONS=halt_on_error=1:detect_leaks=1
export UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

oracle() {
    out="$work/$1"
    shift
    mkdir "$out"
    python3 "$@" proof.py "$out" > "$out/roots"
    cmp roots.txt "$out/roots"
    python3 "$@" controls.py "$out/local"
    python3 "$@" sweep.py > "$out/sweep"
    python3 "$@" traps.py > "$out/traps"
    for file in local global counts verdict boxes.json sweep traps; do
        cmp "$work/base/$file" "$out/$file"
    done
}
oracle base -I -B
oracle optimised -I -O -B
oracle warnings -I -B -W error
echo "Three Python modes agree on 51 brackets, 27 root counts, loop boxes, sweep and traps."

timed() {
    "$1" --bench > "$work/result" 2> "$work/timing" || {
        cat "$work/timing" >&2
        exit 1
    }
    cmp "$2" "$work/result"
    cat "$work/timing"
    awk '{for (i=2;i<=NF;i++) if ($i=="solves/s" && $(i-1)+0 >= 100000) ok=1}
         END {exit !ok}' "$work/timing"
}

build() {
    echo "GCC $*"
    set -- -std=c11 -Wall -Wextra -Werror -pedantic-errors "$@"
    gcc "$@" sweep.c -o "$work/sweep"
    gcc "$@" replay.c -o "$work/replay"
    gcc "$@" -ffp-contract=off traps.c contact_traps.c -lm -o "$work/traps"
    python3 -I -B -W error controls.py --c "$work/replay"
    "$work/traps" > "$work/result"
    cmp "$work/base/traps" "$work/result"
    "$work/replay" --count < "$work/base/global" > "$work/result"
    cmp "$work/base/counts" "$work/result"
    "$work/replay" < "$work/base/local" > "$work/result"
    cmp "$work/base/verdict" "$work/result"
    timed "$work/sweep" "$work/base/sweep"
    timed "$work/replay" "$work/contacts.out" < "$work/contacts.in"
}

# Time the seven contact certificates separately from the origami rows.
for file in local verdict; do
    grep -E '^(plane(-back)?|capsule(-back)?|entry|exit|tangent) ' "$work/base/$file" > "$work/$file"
    test "$(wc -l < "$work/$file")" -eq 7
done
mv "$work/local" "$work/contacts.in"
mv "$work/verdict" "$work/contacts.out"
build -O3
build -O1 -g -fno-omit-frame-pointer -fno-pie -no-pie -fsanitize=address,undefined
cat "$work/base/traps"
echo "Both strict C11 builds match the Python oracle byte for byte."
