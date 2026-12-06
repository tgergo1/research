#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Combine the output of count4.c with the orbit counts of the symmetric-cycles experiment
into the number of orbits with stabiliser of order 4 and the residue of a(n)/(|B_n|/16)
modulo 8 (see README.md for the formula).

Usage: combine4.py n count4_output.txt ../2026-12-05-symmetric-cycles/result_n<n>.txt [jobs.txt]

With a jobs file (prep4.py output), first checks with jobs.py that the counts file has exactly
one line for each job, in job order.
"""
import sys
from fractions import Fraction
from math import factorial

n = int(sys.argv[1])
if len(sys.argv) > 4:
    import subprocess
    subprocess.run([sys.executable, __file__.replace("combine4.py", "jobs.py"), "check",
                    sys.argv[4], sys.argv[2]], check=True, stdout=sys.stderr)
T = Fraction(0)
coef = []  # coefficient of F in the sum
counts = []
odd_zero = []  # C jobs whose generator has odd translation weight: F must be 0
for line in open(sys.argv[2]):
    f = line.split()
    if not f:
        continue
    kind, label, weight, F = f[0], f[1], f[2], int(f[3])
    if kind == "C":
        c = Fraction(4, int(weight))
        # The number of negative cycles of the signed cycle type of h has the parity of the
        # weight of its translation part; if it is odd, h exchanges the two colour classes of
        # Q_n and cannot act as a rotation by an even number of positions (README.md).
        if label.count("-") % 2 == 1:
            odd_zero.append(F)
    else:
        w, cg = map(int, weight.split("/"))
        c = Fraction(2 * w, cg)
    x = c * F
    coef.append(c)
    counts.append(F)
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
assert all(F == 0 for F in odd_zero)
print(f"C jobs with odd translation weight: {len(odd_zero)}, all with F = 0 as they must be")


def v2(q):
    e, a, b = 0, q.numerator, q.denominator
    while a % 2 == 0:
        a, e = a // 2, e + 1
    while b % 2 == 0:
        b, e = b // 2, e - 1
    return e


corr = T - o4
if corr.denominator == 1 and corr % 2 == 0:
    k = max(1 - v2(c) for c in coef)
    print(f"correction {corr} is even, so #O4 = sum (mod 2); the counts F modulo 2^{k} "
          f"determine the parity of #O4")
    cert = sum(c * (F % (1 << k)) for c, F in zip(coef, counts))
    print(f"certificate: sum of q_j (F_j mod 2^{k}) = {cert}; #O4 is "
          f"{'even' if cert.denominator == 1 and cert % 2 == 0 else 'odd or undetermined'}")
G = 2 ** n * factorial(n)
r = (o16 + 2 * o8 + 4 * int(o4)) % 8
# Substituting #O4 = T - #O8(C8)/2 - 3 #O8(D4)/2 - 5 #O16/4 into the class equation gives
# a(n)/(|B_n|/16) == 4 (T - #O8(D4) - #O16) (mod 8): the count #O8(C8) cancels, and the
# residue depends only on T, #O8(D4) and #O16 modulo 2 (README.md, "Parity").
r2 = 4 * (T - o8d - o16)
assert r2.denominator == 1 and r2 % 8 == r
print(f"a({n}) / {G // 16} == {r} == 4 (T - #O8(D4) - #O16) (mod 8)")
