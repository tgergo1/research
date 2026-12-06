#!/bin/sh
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
#
# Run count4 modulo p = 2^61 - 1 (count4.c compiled with -DMODP) on every job of a jobs file,
# P jobs at a time; resumable (see README.md, "Job identifiers"). Combine with the
# modulo-2^64 counts by crt4.py.
# Usage: runp.sh jobs.txt outdir [P]
set -eu
jobs=$1; out=$2; P=${3:-2}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
CC=${CC:-cc}
[ -x "$out/count4p" ] || $CC -O3 -fopenmp -DMODP -o "$out/count4p" "$here/count4.c" 2>/dev/null ||
    $CC -O3 -Wno-unknown-pragmas -DMODP -o "$out/count4p" "$here/count4.c"
python3 "$here/jobs.py" split "$jobs" "$out"
# A job is skipped only if its output is recorded (key file: SHA-256 of input, program and
# output) as produced by this program from this input; otherwise it is (re)run.
ls "$out"/job_*.in | xargs -P "$P" -n 1 sh -c '
  f=$1; o=${f%.in}.out; k=${f%.in}.key; d=$(dirname "$f")
  python3 "$0" fresh "$f" "$d/count4p" "$o" && exit 0
  rm -f "$o" "$k"; s=$(date +%s)
  if "$d/count4p" < "$f" > "$o.tmp"; then mv "$o.tmp" "$o"; python3 "$0" stamp "$f" "$d/count4p" "$o"; echo "$(basename "$f") ok $(( $(date +%s) - s ))s" >> "$d/times.log"
  else rm -f "$o.tmp"; echo "$(basename "$f") FAIL" >> "$d/times.log"; fi' "$here/jobs.py"
# all.txt: every job exactly once, in job order, with its identifier; fails otherwise.
python3 "$here/jobs.py" collect "$jobs" "$out" > "$out/all.txt"
echo "done: all $(wc -l < "$out/all.txt") jobs"
