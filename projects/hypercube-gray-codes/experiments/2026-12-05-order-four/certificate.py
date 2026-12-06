#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Print the parity certificate of README.md, "Parity": for every job its index, identifier,
kind, label, coefficient q_j and residue r_j = F_j mod 2^10, then the sum of q_j r_j.

Usage: certificate.py jobs_n<n>.ids count4_n<n>.txt [--latex]

The counts file must list the jobs of the ids file in the same order (checked). Only the
residues r_j are used. With --latex, prints the rows of the table in the paper.
"""
import sys
from fractions import Fraction

ids = [line.split() for line in open(sys.argv[1]) if line.strip()]
counts = [line.split() for line in open(sys.argv[2]) if line.strip()]
latex = "--latex" in sys.argv[3:]
if len(ids) != len(counts):
    sys.exit("ids and counts differ in length")


def v2(q):
    e, a, b = 0, q.numerator, q.denominator
    while a % 2 == 0:
        a, e = a // 2, e + 1
    while b % 2 == 0:
        b, e = b // 2, e - 1
    return e


total = Fraction(0)
min_v2 = 0
for (i, jid, kind, label, weight), (k2, l2, w2, F) in zip(ids, counts):
    if (kind, label, weight) != (k2, l2, w2):
        sys.exit(f"job {i}: ids and counts disagree")
    if kind == "C":
        q = Fraction(4, int(weight))
    else:
        w, cg = map(int, weight.split("/"))
        q = Fraction(2 * w, cg)
    r = int(F) % 1024
    total += q * r
    min_v2 = min(min_v2, v2(q))
    if latex:
        lab = label.replace("/", ", ")
        print(f"{int(i)} & \\texttt{{{jid[:8]}}} & {kind} & \\texttt{{{lab}}} & "
              f"${q.numerator}/{q.denominator}$ & {r} \\\\")
    else:
        print(f"{i} {jid} {kind} {label} {q} {r}")
print(("% " if latex else "# ") + f"sum of q_j r_j = {total}; "
      f"minimum 2-adic valuation of q_j: {min_v2}")
