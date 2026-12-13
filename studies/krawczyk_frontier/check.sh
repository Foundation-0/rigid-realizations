#!/bin/sh
# Reproduce the data in temporary storage and check every proof independently.
set -eu
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" WEIGHTS=0
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
cc=${CC:-cc}

"$cc" -std=c11 -O3 -Wall -Wextra -Werror -pedantic explore.c -lm -o "$scratch/explore"
"$scratch/explore" > "$scratch/seeds"
python3 -IB generate.py "$scratch" < "$scratch/seeds"
python3 -IB complex_seeds.py "$scratch/g160.json" > "$scratch/nonreal.json"
for side in low high
do
    python3 -IB fold_seed.py "$scratch/g640.json" "$side" > "$scratch/fold-$side.json"
done
for file in certificates/*.json
do
    cmp "$file" "$scratch/${file##*/}"
done

"$cc" -std=c11 -O1 -g -Wall -Wextra -Werror -pedantic -fsanitize=address,undefined \
    -fno-omit-frame-pointer -fno-sanitize-recover=all explore.c -lm -o "$scratch/sanitised"
ASAN_OPTIONS=detect_leaks=1:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 \
    "$scratch/sanitised" --sweep > "$scratch/sweep"

check_proofs() {
    python3 "$@" -m unittest discover -s .
    python3 "$@" audit.py --check-counts
    python3 "$@" nonreal.py
    python3 "$@" folds.py
}
check_proofs -I -B
check_proofs -I -O -B
check_proofs -I -B -W error
