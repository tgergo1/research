#!/bin/sh
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
# Usage: ./run4.sh n [P]
# Writes output/jobs_n.txt and output/n/in_*.txt (one job each), runs count4 on every job
# whose output output/n/job_*.txt does not exist yet (so an interrupted run can be resumed),
# P jobs at a time (default 1; each job uses all cores through OpenMP when the compiler
# supports it), and prints the combination with combine4.py.
set -e
n=$1
P=${2:-1}
cd "$(dirname "$0")"
mkdir -p output/$n
CC=${CC:-cc}
if ! $CC -O3 -march=native -fopenmp -Wall -o output/count4 count4.c 2>/dev/null; then
    echo "compiling without OpenMP" >&2
    $CC -O3 -march=native -Wall -Wno-unknown-pragmas -o output/count4 count4.c 2>/dev/null ||
        $CC -O3 -Wall -Wno-unknown-pragmas -o output/count4 count4.c
fi
[ -s output/jobs_$n.txt ] || python3 prep4.py $n > output/jobs_$n.txt
python3 - "$n" <<'PY'
import sys
n = sys.argv[1]
lines = open(f"output/jobs_{n}.txt").read().split("\n")
head, jobs = lines[0], lines[1:]
k = int(head.split()[1])
for i in range(k):
    with open(f"output/{n}/in_{i:03d}.txt", "w") as f:
        f.write(f"{n} 1\n" + "\n".join(jobs[4 * i:4 * i + 4]) + "\n")
PY
ls output/$n/in_*.txt | xargs -P "$P" -I{} sh -c '
    f={}; o=$(dirname $f)/job_${f##*/in_}
    [ -s "$o" ] && exit 0
    start=$(date +%s)
    output/count4 < "$f" > "$o.tmp" && mv "$o.tmp" "$o"
    echo "$(cat "$o")  [$(( $(date +%s) - start )) s]"'
cat output/$n/job_*.txt > output/count4_n$n.txt
python3 combine4.py $n output/count4_n$n.txt ../2026-12-05-symmetric-cycles/result_n$n.txt
