#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Compare the residues of count5.c (outdir/job_XXX.out; modulo 2^14, 2^16 or, with -DMODP,
the prime 65521) with the counts of count4.c.

Usage: cmp5.py count4_n<n>.txt outdir   (exit 1 on any disagreement)
"""
import os
import sys

A = [line.split() for line in open(sys.argv[1]) if line.strip()]
agree, missing, bad = 0, [], []
for i, a in enumerate(A):
    fn = os.path.join(sys.argv[2], f"job_{i:03d}.out")
    if not os.path.exists(fn):
        missing.append(i)
        continue
    b = open(fn).read().split()
    if len(b) != 5 or b[:3] != a[:3]:
        bad.append((i, "job mismatch", b[:3], a[:3]))
    else:
        m = int(b[4][1:]) if b[4].startswith("p") else 1 << int(b[4])
        ms = b[4] if b[4].startswith("p") else f"2^{b[4]}"
        if int(a[3]) % m != int(b[3]):
            bad.append((i, f"count4 {a[3]} mod {ms} = {int(a[3]) % m}, count5 {b[3]}"))
        else:
            agree += 1
            print(f"{i:03d} {' '.join(a[:3])} {a[3]} = {b[3]} (mod {ms.lstrip('p')})")
for x in bad:
    print("DISAGREE", *x)
print(f"# {len(A)} jobs: {agree} agree, {len(bad)} disagree, {len(missing)} not run"
      + (f" ({' '.join(f'{i:03d}' for i in missing)})" if missing else ""))
sys.exit(1 if bad else 0)
