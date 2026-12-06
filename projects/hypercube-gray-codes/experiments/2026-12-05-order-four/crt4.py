#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Exact counts from two residues (see README.md, "Exactness").

count4 (modulo 2^64) gives a C count modulo 2^62 (after the division by 4) and a P count
modulo 2^64; count4p (compiled with -DMODP) gives both modulo p = 2^61 - 1. The Chinese
remainder theorem gives the count modulo 2^62 p (C) or 2^64 p (P), both above 2^122. A count is
at most the number of walks that could realize it: a C count is at most the number of
closed walks of length M from vertex 0, at most d^M, and a P count at most M d^(M-1), where
d <= n is the largest vertex degree of the quotient (with multiplicities) and M <= 32 its
number of vertices; for n <= 7 both are below 2^93. So the result is the exact count.

Usage: crt4.py n count4_n<n>.txt count4p_n<n>.txt [fdp results]  (prints the exact counts;
lines of the optional fdp file, in the same order, are compared unless their count is "-")
"""
import sys

n = int(sys.argv[1])
p = (1 << 61) - 1


def read(fn):
    return [line.split() for line in open(fn) if line.strip()]


A = read(sys.argv[2])
B = read(sys.argv[3])
FD = read(sys.argv[4]) if len(sys.argv) > 4 else None
assert len(A) == len(B) and all(x[:3] == y[:3] for x, y in zip(A, B)), "different job lists"
if FD is not None:
    assert len(FD) == len(A) and all(x[:3] == y[:3] for x, y in zip(A, FD)), "different job lists"
M, dmax = 32, n
bound = {"C": dmax ** M, "P": M * dmax ** (M - 1)}
agree = 0
for i, (x2, xp) in enumerate(zip(A, B)):
    kind = x2[0]
    m2 = 1 << (62 if kind == "C" else 64)
    r2, rp = int(x2[3]), int(xp[3])
    # x = r2 + m2 * t with x = rp (mod p)
    t = (rp - r2) * pow(m2, -1, p) % p
    x = r2 + m2 * t
    assert x < bound[kind] < m2 * p
    note = ""
    if FD is not None and FD[i][3] != "-":
        assert int(FD[i][3]) == x, (i, FD[i], x)
        note = "(= fdp)"
        agree += 1
    print(*x2[:3], x, *([note] if note else []))
print(f"# {len(A)} counts, exact; {agree} also computed exactly by fdp and equal", file=sys.stderr)
