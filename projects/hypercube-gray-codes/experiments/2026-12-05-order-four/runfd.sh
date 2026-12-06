#!/bin/sh
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
#
# Run fdp on every job of a jobs file (prep4.py or prep2.py output), P jobs at a time;
# resumable (see README.md, "Job identifiers"). A job whose frontier is too wide for 64-bit
# keys is rerun with fdpw.
# Usage: runfd.sh jobs.txt outdir [P]
set -eu
jobs=$1; out=$2; P=${3:-2}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
[ -x "$out/fdp" ] || c++ -O3 -o "$out/fdp" "$here/fdp.cpp"
[ -x "$out/fdpw" ] || c++ -O3 -DWIDE -o "$out/fdpw" "$here/fdp.cpp"
python3 "$here/jobs.py" split "$jobs" "$out"
ls "$out"/job_*.in | xargs -P "$P" -n 1 sh -c '
  f=$1; o=${f%.in}.out; k=${f%.in}.key; d=$(dirname "$f")
  python3 "$0" fresh "$f" "$d/fdp" "$o" && exit 0
  rm -f "$o" "$k"; s=$(date +%s)
  if "$d/fdp" < "$f" > "$o.tmp" 2> "${o%.out}.err"; then r=0; else r=$?; fi
  if [ "$r" = 3 ]; then if "$d/fdpw" < "$f" > "$o.tmp" 2>> "${o%.out}.err"; then r=0; else r=$?; fi; fi
  if [ "$r" = 0 ]; then mv "$o.tmp" "$o"; python3 "$0" stamp "$f" "$d/fdp" "$o"; echo "$(basename "$f") ok $(( $(date +%s) - s ))s" >> "$d/times.log"
  else rm -f "$o.tmp"; echo "$(basename "$f") FAIL $r" >> "$d/times.log"; fi' "$here/jobs.py"
python3 "$here/jobs.py" collect "$jobs" "$out" > "$out/all.txt"
echo "done: all $(wc -l < "$out/all.txt") jobs"
