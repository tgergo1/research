#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Combine the output of sym_enum.c (for a given n and rot_ord = 2^r) into exact orbit
counts for stabilizer orders c_ord = 2*rot_ord (C_{c_ord} and D_{rot_ord}) and 2*c_ord
(D_{c_ord}), checking integrality of every single class contribution.

Usage: combine_gen.py <n> <rot_ord> < sym_enum_output.txt
"""
from __future__ import annotations
import sys
from fractions import Fraction
from math import factorial

n = int(sys.argv[1])
rot_ord = int(sys.argv[2])
c_ord = 2 * rot_ord
top_ord = 2 * c_ord

G = (1 << n) * factorial(n)
v = (G & -G).bit_length() - 1
odd = G >> v

o_cyc = Fraction(0)
o_dih = Fraction(0)
o_top = Fraction(0)

for line in sys.stdin:
    f = line.split()
    if not f:
        continue
    kind, name, nh = f[0], f[1], int(f[2])
    if kind.startswith("C"):
        c_only, c_top = int(f[3]), int(f[4])
        xc = Fraction(c_ord * c_only, nh)
        xt = Fraction(top_ord * c_top, nh)
        assert xc.denominator == 1 and xt.denominator == 1, f"Non-integer C orbit: {line}"
        o_cyc += xc
        o_top += xt
        print(
            f"{kind:<4} {name:>20} |N(H)|={nh:8d} cycles |Stab|={c_ord}: {c_only:10d}"
            f" |Stab|={top_ord}: {c_top:10d}  orbits: {xc}, {xt}"
        )
    elif kind.startswith("D"):
        exact, allh = int(f[3]), int(f[4])
        assert exact % c_ord == 0, f"exact {exact} not divisible by {c_ord}: {line}"
        xd = Fraction((exact // c_ord) * c_ord, nh)
        assert xd.denominator == 1, f"Non-integer D orbit: {line}"
        o_dih += xd
        print(
            f"{kind:<4} {name:>20} |N(H)|={nh:8d} cycles with stab <h,sigma>: {exact // c_ord:10d}"
            f"  (tuples {allh})  orbits: {xd}"
        )

o_mid = o_cyc + o_dih
print(
    f"orbits with |Stab| = {top_ord}: {o_top}   "
    f"orbits with |Stab| = {c_ord}: {o_mid} ({o_cyc} cyclic, {o_dih} dihedral)"
)
assert o_top.denominator == 1 and o_mid.denominator == 1
