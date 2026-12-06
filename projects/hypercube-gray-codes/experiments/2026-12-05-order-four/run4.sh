#!/bin/sh
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
# Usage: ./run4.sh n [P]
# Writes output/jobs_n.txt and output/n/job_XXX.in (one job each), runs count4 on every job
# that has no output output/n/job_XXX.out from the same input and program yet (so an
# interrupted run can be resumed; see README.md, "Job identifiers"), P jobs at a time
# (default 1; each job uses all cores through OpenMP when the compiler supports it), checks
# that every job has exactly one output, and prints the combination with combine4.py.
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
# The jobs are always regenerated, so that a stale jobs file is never used.
python3 prep4.py $n > output/jobs_$n.txt.tmp && mv output/jobs_$n.txt.tmp output/jobs_$n.txt
python3 jobs.py split output/jobs_$n.txt output/$n
ls output/$n/job_*.in | xargs -P "$P" -n 1 sh -c '
    f=$1; o=${f%.in}.out; k=${f%.in}.key
    python3 jobs.py fresh "$f" output/count4 "$o" && exit 0
    rm -f "$o" "$k"; start=$(date +%s)
    output/count4 < "$f" > "$o.tmp" && mv "$o.tmp" "$o" && python3 jobs.py stamp "$f" output/count4 "$o"
    echo "$(cat "$o")  [$(( $(date +%s) - start )) s]"' sh
python3 jobs.py collect output/jobs_$n.txt output/$n > output/count4_n$n.txt
python3 combine4.py $n output/count4_n$n.txt ../2026-12-05-symmetric-cycles/result_n$n.txt \
    output/jobs_$n.txt
