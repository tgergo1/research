#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Combine the output of count4.c with the orbit counts of the symmetric-cycles experiment
into the number of orbits with stabiliser of order 4 and the residue of a(n)/(|B_n|/16)
modulo 8 (see README.md for the formula).

Usage: combine4.py n count4_output.txt ../2026-12-05-symmetric-cycles/result_n<n>.txt
"""
import sys
from fractions import Fraction
from math import factorial

n = int(sys.argv[1])
T = Fraction(0)
for line in open(sys.argv[2]):
    f = line.split()
    if not f:
        continue
    kind, label, weight, F = f[0], f[1], f[2], int(f[3])
    if kind == "C":
        x = Fraction(4 * F, int(weight))
    else:
        w, cg = map(int, weight.split("/"))
        x = Fraction(2 * w * F, cg)
    T += x
    print(f"{kind} {label:>40} {weight:>12} F = {F:>16}  contribution {x}")
o8c = o8d = o16 = 0
for line in open(sys.argv[3]):
    f = line.split()
    if not f or f[0] not in ("C8", "D4"):
        continue
    orb = line.split("orbits:")[1].replace(",", " ").split()
    if f[0] == "C8":
        o8c += int(orb[0])
        o16 += int(orb[1])
    else:
        o8d += int(orb[0])
o8 = o8c + o8d
o4 = T - o8d - o16 - Fraction(o8, 2) - Fraction(o16, 4)
print(f"sum of contributions: {T}")
print(f"orbits with |Stab| = 16: {o16}; |Stab| = 8: {o8} ({o8c} rotation, {o8d} dihedral)")
print(f"orbits with |Stab| = 4: {o4}")
assert o4.denominator == 1 and o4 >= 0
G = 2 ** n * factorial(n)
r = (o16 + 2 * o8 + 4 * int(o4)) % 8
print(f"a({n}) / {G // 16} == {r} (mod 8)")
