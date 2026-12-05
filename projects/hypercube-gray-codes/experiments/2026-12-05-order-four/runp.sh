#!/bin/sh
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
#
# Run count4 modulo p = 2^61 - 1 (count4.c compiled with -DMODP) on every job of a jobs file,
# P jobs at a time; resumable. Combine with the modulo-2^64 counts by crt4.py.
# Usage: runp.sh jobs.txt outdir [P]
set -eu
jobs=$1; out=$2; P=${3:-2}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
CC=${CC:-cc}
[ -x "$out/count4p" ] || $CC -O3 -fopenmp -DMODP -o "$out/count4p" "$here/count4.c" 2>/dev/null ||
    $CC -O3 -Wno-unknown-pragmas -DMODP -o "$out/count4p" "$here/count4.c"
n=$(head -1 "$jobs" | cut -d' ' -f1)
awk -v n="$n" -v d="$out" 'NR == 1 { next } { i = int((NR - 2) / 4); f = sprintf("%s/job_%03d.in", d, i); if ((NR - 2) % 4 == 0) print n " 1" > f; print >> f }' "$jobs"
ls "$out"/job_*.in | xargs -P "$P" -n 1 sh -c '
  f=$1; o=${f%.in}.out; [ -s "$o" ] && exit 0
  d=$(dirname "$f"); s=$(date +%s)
  if "$d/count4p" < "$f" > "$o.tmp"; then mv "$o.tmp" "$o"; echo "$(basename "$f") ok $(( $(date +%s) - s ))s" >> "$d/times.log"
  else rm -f "$o.tmp"; echo "$(basename "$f") FAIL" >> "$d/times.log"; fi' sh
cat "$out"/job_*.out > "$out/all.txt"
echo "done: $(wc -l < "$out/all.txt") of $(ls "$out"/job_*.in | wc -l) jobs"
