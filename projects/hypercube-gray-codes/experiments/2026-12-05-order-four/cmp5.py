#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Compare the residues of count5.c (outdir/job_XXX.out; modulo 2^14 for C jobs and 2^16 for
P jobs, or, with -DMODP, modulo the prime 65521) with the counts of count4.c.

Usage: cmp5.py count4_n<n>.txt outdir
Exit status 0 only if every job has an output, all outputs use the expected modulus (the same
kind for all jobs) and all agree. For the 2-adic residues it also prints the certificate
sum_j q_j (F_j mod 2^10) of README.md, "Parity", computed from count5.c alone, when every
coefficient q_j has 2-adic valuation at least -9 (as for n = 7).
"""
import os
import sys
from fractions import Fraction

A = [line.split() for line in open(sys.argv[1]) if line.strip()]
agree, missing, bad, mods = 0, [], [], set()
cert = Fraction(0)
min_v2 = 0


def v2(q):
    e, a, b = 0, q.numerator, q.denominator
    while a % 2 == 0:
        a, e = a // 2, e + 1
    while b % 2 == 0:
        b, e = b // 2, e - 1
    return e


for i, a in enumerate(A):
    fn = os.path.join(sys.argv[2], f"job_{i:03d}.out")
    if not os.path.exists(fn):
        missing.append(i)
        continue
    b = open(fn).read().split()
    if len(b) != 5 or b[:3] != a[:3]:
        bad.append((i, "job mismatch", b[:3], a[:3]))
        continue
    expected = ("p65521", "14" if a[0] == "C" else "16")
    if b[4] not in expected:
        bad.append((i, f"unexpected modulus {b[4]}"))
        continue
    mods.add("p" if b[4].startswith("p") else "2")
    m = int(b[4][1:]) if b[4].startswith("p") else 1 << int(b[4])
    ms = b[4][1:] if b[4].startswith("p") else f"2^{b[4]}"
    if int(a[3]) % m != int(b[3]):
        bad.append((i, f"count4 {a[3]} mod {ms} = {int(a[3]) % m}, count5 {b[3]}"))
        continue
    agree += 1
    print(f"{i:03d} {' '.join(a[:3])} {a[3]} = {b[3]} (mod {ms})")
    if not b[4].startswith("p"):
        q = Fraction(4, int(a[2])) if a[0] == "C" else Fraction(2 * int(a[2].split("/")[0]), int(a[2].split("/")[1]))
        cert += q * (int(b[3]) % 1024)
        min_v2 = min(min_v2, v2(q))
if len(mods) > 1:
    bad.append(("-", "outputs mix moduli"))
for x in bad:
    print("DISAGREE", *x)
print(f"# {len(A)} jobs: {agree} agree, {len(bad)} disagree, {len(missing)} not run"
      + (f" ({' '.join(f'{i:03d}' for i in missing)})" if missing else ""))
if not bad and not missing and mods == {"2"} and min_v2 >= -9:
    # each q_j (F_j - (F_j mod 2^10)) lies in 2 Z_(2), so this sum is congruent to
    # sum_j q_j F_j modulo 2 (README.md, "Parity"; for n = 7 the certificate is 154)
    print(f"# certificate from count5.c: sum_j q_j (F_j mod 2^10) = {cert}")
sys.exit(1 if bad or missing else 0)
