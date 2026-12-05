#!/bin/sh
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
#
# Usage: ./run.sh n [jobs-in-parallel]
# Writes output/jobs_n<n>/ (not committed), output/raw_n<n>.txt and result_n<n>.txt.
set -eu
n=$1
p=${2:-4}
cd "$(dirname "$0")"
mkdir -p output
gcc -O2 -Wall -o output/symcycles symcycles.c
python3 prep.py "$n" > "output/jobs_n$n.txt"
rm -rf "output/jobs_n$n" && mkdir "output/jobs_n$n"
# one file per job, so that the jobs can run in parallel
python3 - "$n" <<'PY'
import sys
n = sys.argv[1]
lines = open(f"output/jobs_n{n}.txt").read().split("\n")
nj = int(lines[0].split()[1])
i = 1
for k in range(nj):
    kind, name, nh, ns = lines[i].split()
    cnt = 2 + (1 if kind == "C8" else 0) + int(ns)
    with open(f"output/jobs_n{n}/{k:02d}.txt", "w") as f:
        f.write(f"{n} 1\n" + "\n".join(lines[i:i + cnt]) + "\n")
    i += cnt
PY
ls "output/jobs_n$n"/*.txt | xargs -P "$p" -I{} sh -c 'output/symcycles < {} > {}.out'
cat "output/jobs_n$n"/*.out > "output/raw_n$n.txt"
python3 combine.py "$n" < "output/raw_n$n.txt" | tee "result_n$n.txt"
