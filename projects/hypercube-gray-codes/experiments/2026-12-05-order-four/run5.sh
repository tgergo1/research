#!/bin/sh
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
#
# Run count5.c (README.md, "Third counter") on the jobs of prep4.py for n, one job at a time
# with T threads, in the order given (default: all jobs in order); resumable: a job is
# skipped only if its output is recorded (jobs.py stamp) as produced by the same program from
# the same elements file; otherwise its old output and key are removed before the job is
# recomputed. Then compare with count4_n<n>.txt (cmp5.py).
# Usage: run5.sh n outdir [T [job ...]]     (CFLAGS5=-DMODP for the residues modulo 65521)
set -eu
n=$1; out=$2; T=${3:-4}
[ $# -ge 3 ] && shift 3 || shift $#
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
CC=${CC:-cc}
$CC -O3 -Wall ${CFLAGS5:-} -o "$out/count5" "$here/count5.c" -lpthread
python3 "$here/prep4.py" "$n" --elements > "$out/elements.tmp"
if [ -f "$out/elements.txt" ] && ! cmp -s "$out/elements.tmp" "$out/elements.txt"; then
    echo "elements changed; outputs in $out are stale" >&2; exit 1
fi
mv "$out/elements.tmp" "$out/elements.txt"
k=$(head -1 "$out/elements.txt" | cut -d' ' -f2)
jobs=${*:-$(seq 0 $((k - 1)))}
for i in $jobs; do
    o=$(printf "%s/job_%03d.out" "$out" "$i")
    python3 "$here/jobs.py" fresh "$out/elements.txt" "$out/count5" "$o" && continue
    # a stale output must not survive a failed recomputation
    rm -f "$o" "${o%.out}.key"; s=$(date +%s)
    if "$out/count5" "$out/elements.txt" "$T" "$i" "$i" > "$o.tmp" 2> "${o%.out}.err" && [ -s "$o.tmp" ]; then
        mv "$o.tmp" "$o"; python3 "$here/jobs.py" stamp "$out/elements.txt" "$out/count5" "$o"
        echo "$(basename "$o") ok $(( $(date +%s) - s ))s $(cat "$o")" >> "$out/times.log"
    else
        rm -f "$o.tmp"; echo "$(basename "$o") FAIL" >> "$out/times.log"
    fi
done
python3 "$here/cmp5.py" "$here/count4_n$n.txt" "$out"
