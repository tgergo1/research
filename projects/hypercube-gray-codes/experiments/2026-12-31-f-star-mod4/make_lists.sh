#!/bin/sh
# Writes the lists of tau-invariant graphs with L^2 = 0 used by fstar_mod4.py and oddk.py.
# It compiles a copy of ../2026-12-08-top-tier-evenness/exhaust.c with one added line that,
# when the environment variable DUMP is set, prints each graph ("G" and the hexadecimal
# adjacency rows) instead of counting its paths. Usage: make_lists.sh OUTDIR
set -e
here=$(cd "$(dirname "$0")" && pwd); out=${1:?usage: make_lists.sh OUTDIR}; mkdir -p "$out"
tmp=$(mktemp -d)
sed 's|^    admissible++;$|    admissible++;\n    if (getenv("DUMP")) { printf("G"); for (int i = 0; i < K; i++) printf(" %x", A[i]); printf("\\n"); return; }|' \
    "$here/../2026-12-08-top-tier-evenness/exhaust.c" > "$tmp/dump.c"
grep -q 'getenv("DUMP")' "$tmp/dump.c"
cc -O2 -o "$tmp/dump" "$tmp/dump.c"
for kf in "7 3" "8 2" "8 4" "9 1" "9 3" "10 2" "10 4" "11 3" "11 5"; do
    set -- $kf
    DUMP=1 "$tmp/dump" rows "$1" "$2" | grep '^G' > "$out/g_$1_$2.txt"
    echo "K $1 f $2: $(wc -l < "$out/g_$1_$2.txt") graphs"
done
rm -r "$tmp"
