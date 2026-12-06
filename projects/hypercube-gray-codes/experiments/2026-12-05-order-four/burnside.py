#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Burnside test: the number of orbits of B_n on the Hamiltonian cycles of Q_n is
(1/|B_n|) * sum over g of Fix(g), with

  Fix(1) = a(n)                                   (given),
  g a free involution: Fix(g) = F_half + F_refl/2  (prep2.py jobs, counted),
  g of order 4:        Fix(g) = F(<g>)             (prep4.py C jobs, counted),
  g of order 8:        Fix(g) = cycles with <g> <= Stab, from result_n<n>.txt of
                       ../2026-12-05-symmetric-cycles (orbits with |Stab| = 8 and 16 of
                       the class, converted back to cycles),

and Fix(g) = 0 for every other g (R1; an involution with a fixed vertex fixes no cycle for
n >= 3). Prints the sum, its quotient by |B_n|, and the orbit numbers by stabilizer order
2 and 1 that follow, given the orders 4, 8, 16.

Usage: burnside.py n a(n) counts_involutions counts_order4 result_n<n>.txt result4_n<n>.txt
"""
import sys
from fractions import Fraction
from math import factorial

n, an = int(sys.argv[1]), int(sys.argv[2])
G = 2 ** n * factorial(n)
total = an
half = refl = 0
for line in open(sys.argv[3]):
    f = line.split()
    kind, cls, F = f[0], int(f[2]), int(f[3])
    if kind == "C":
        half += cls * F
    else:
        assert F % 2 == 0
        refl += cls * (F // 2)
total += half + refl
o4 = 0
for line in open(sys.argv[4]):
    f = line.split()
    if f[0] != "C":
        continue
    nh, F = int(f[2]), int(f[3])
    o4 += 2 * (G // nh) * F          # 2 generators per subgroup, G/|N(H)| conjugates
total += o4
o8 = 0
for line in open(sys.argv[5]):
    f = line.split()
    if not f or f[0] != "C8":
        continue
    nh = int(line.split("|N(H)|=")[1].split()[0])
    c8 = int(line.split("|Stab|=8:")[1].split()[0])
    c16 = int(line.split("|Stab|=16:")[1].split()[0])
    o8 += 4 * (G // nh) * (c8 + c16)  # 4 generators per cyclic subgroup of order 8
total += o8
print(f"sum of Fix(g): {total}")
print(f"  identity {an}; involutions as half-turn {half}, as reflection {refl}; order 4 {o4}; order 8 {o8}")
q = Fraction(total, G)
print(f"number of orbits = sum / {G} = {q}")
# orbits by stabilizer order from the sums of Fix over elements of each order
m = {}
for line in open(sys.argv[6]):
    if line.startswith("orbits with |Stab| = 16"):
        w = line.replace(";", "").replace("(", "").split()
        m[16] = int(w[5]); m[8] = int(w[9])
    if line.startswith("orbits with |Stab| = 4:"):
        m[4] = int(line.split()[-1])
# sum over g != 1 of Fix(g) = sum over orbits of |B| (|Stab| - 1) / |Stab| * ... per cycle:
# sum_C (|Stab(C)| - 1) = sum_O (|B|/s)(s - 1)
rest = Fraction(total - an, G)   # = sum_O (s - 1)/s
known = sum(Fraction(s - 1, s) * m[s] for s in (4, 8, 16))
o2 = (rest - known) * 2           # (2 - 1)/2 per orbit with s = 2
print(f"orbits with |Stab| = 2: {o2}")
if q.denominator == 1 and o2.denominator == 1:
    o1 = q - o2 - sum(m.values())
    print(f"orbits with |Stab| = 1: {o1}")
