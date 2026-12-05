#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Combine the output of symcycles.c into orbit counts and the residue of a(n).

Usage: combine.py n < out.txt
"""
import sys
from fractions import Fraction
from math import factorial

n = int(sys.argv[1])
G = 2 ** n * factorial(n)
v = (G & -G).bit_length() - 1
odd = G >> v
o3 = Fraction(0)
o4 = Fraction(0)
for line in sys.stdin:
    f = line.split()
    if not f:
        continue
    kind, name, nh = f[0], f[1], int(f[2])
    if kind == "C8":
        c8, c16 = int(f[3]), int(f[4])
        x3, x4 = Fraction(8 * c8, nh), Fraction(16 * c16, nh)
        assert x3.denominator == 1 and x4.denominator == 1, line
        o3 += x3
        o4 += x4
        print(f"C8 {name:>16} |N(H)|={nh:6d} cycles |Stab|=8: {c8:9d} |Stab|=16: {c16:9d}"
              f"  orbits: {x3}, {x4}")
    else:
        exact, allh = int(f[3]), int(f[4])
        assert exact % 8 == 0, line
        x3 = Fraction(exact // 8 * 8, nh)
        assert x3.denominator == 1, line
        o3 += x3
        print(f"D4 {name:>16} |N(H)|={nh:6d} cycles with stabiliser <h,sigma>: {exact // 8:9d}"
              f"  (triples {allh})  orbits: {x3}")
print(f"orbits with |Stab| = 16: {o4}   orbits with |Stab| = 8: {o3}")
assert o3.denominator == 1 and o4.denominator == 1
d = odd * 2 ** (v - 4)
print(f"a({n}) is divisible by {d}; a({n})/{d} == {(int(o4) + 2 * int(o3)) % 4} (mod 4)")
