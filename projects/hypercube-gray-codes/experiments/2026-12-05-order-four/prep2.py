#!/usr/bin/env python3
# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Jobs for the cycles fixed by a single free involution g of Aut(Q_n), one conjugacy class
at a time, in the format of prep4.py (for count4.c and fdp.cpp):

  C job: Hamiltonian cycles of Q_n/<g> with holonomy g (g acts as the half-turn);
  P job: Hamiltonian paths of Q_n/<g> from an orbit {x, g(x)} with x ~ g(x) to another
         such orbit, counted in both directions (g acts as a reflection; the number of
         cycles is half the count).

The weight field is |class of g| = |B_n| / |C(g)|. Used by burnside.py.
Usage: prep2.py n > jobs2.txt
"""
import sys
import prep4 as P

n = P.n
N = P.N


def main():
    reps = {}
    for g in P.ELEMS:
        st = P.signed_type(g)
        if st not in reps:
            reps[st] = g
    jobs = []
    for st, g in sorted(reps.items()):
        if P.order(g) != 2:
            continue
        tg = P.mk_apply(*g)
        if P.nfix(tg):
            continue
        cg = sum(1 for b in P.ELEMS if P.comp(b, g) == P.comp(g, b))
        cls = len(P.ELEMS) // cg
        tabs = [tuple(range(N)), tg]
        orb, reps_ = P.orbits_of(tabs)
        expo = [0] * N
        for r in reps_:
            expo[tg[r]] = 1
        M = len(reps_)
        A = {}
        for i, r in enumerate(reps_):
            for j in range(n):
                y = r ^ (1 << j)
                if orb[y] == i:
                    continue
                a, b = A.get((i, orb[y]), (0, 0))
                A[(i, orb[y])] = (a + 1, b + (-1) ** expo[y])
        edges = [(u, v, a, b) for (u, v), (a, b) in sorted(A.items())]
        jobs.append(("C", P.name(st), cls, M, edges, [0], [0], M))
        ends = [i for i, r in enumerate(reps_) if P.adjacent(r, tg[r])]
        if ends:
            pedges = [(u, v, a, a) for u, v, a, b in edges]
            jobs.append(("P", P.name(st), cls, M, pedges, ends, ends, M - 1))
    print(n, len(jobs))
    for j in jobs:
        P.emit(*j)


if __name__ == "__main__":
    main()
