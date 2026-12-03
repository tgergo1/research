# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
#
# Copied on 2026-12-03 from the repository tgergo1/hamiltonian-cycle-in-polynomial-time
# (commit 27c0831, file experiments/mod4_reduction.py). Only this header and the import lines were changed.
# The numbering of statements in the comments is that of the research note of that
# repository; README.md in this directory maps it to the result identifiers of this project.
"""Round 11: the number of Hamiltonian cycles modulo 4, through edge 3-colourings.

Usage:  python3 experiments/mod4_reduction.py NMAX_COLOURINGS NMAX_MATCHINGS

G is a connected cubic bipartite graph with n = 2m vertices and H Hamiltonian cycles.
A perfect matching has a sign (the sign of the permutation it defines between the two
colour classes).  For a partition of the edges into three perfect matchings let F_eq
count those whose three matchings have the same sign and F_ne the others.

  I   (proved, papers/three-path-parity.md, section 6)
      m even:  H = 2 F_ne           (mod 4)
      m odd:   H = 3 F_eq + F_ne    (mod 4)
      checked for n <= NMAX_COLOURINGS.
  II  (proved, same section) m even: for every edge c, H/2 has the parity of the number
      Q(c) of perfect matchings through c whose complement consists of exactly two
      cycles, both of length divisible by 4.  Checked for n <= NMAX_MATCHINGS.

The last column shows how often Q(c) is odd, by pi(G): the open formula (M) says that
for m even Q(c) is odd exactly when pi(G) = 1 and n is divisible by 8.
"""
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from pathparity import (complement_cycle_lengths, hamiltonian_cycles, matching_sign,
                        one_factorizations, path_parity, perfect_matchings)
from three_path_parity import cubic_bipartite_graphs, graph6_to_adj


def run(n, do_colourings, do_matchings):
    m = n // 2
    graphs = bad1 = bad2 = edges_checked = 0
    q_odd = Counter()
    for line in cubic_bipartite_graphs(n):
        adj = graph6_to_adj(line)
        graphs += 1
        cycles = hamiltonian_cycles(adj)
        h = len(cycles)
        pi = path_parity(adj, cycles)
        if do_colourings:
            f_eq = f_ne = 0
            for triple in one_factorizations(adj):
                if len({matching_sign(adj, mm) for mm in triple}) == 1:
                    f_eq += 1
                else:
                    f_ne += 1
            want = 2 * f_ne if m % 2 == 0 else 3 * f_eq + f_ne
            bad1 += (h - want) % 4 != 0
        if do_matchings and m % 2 == 0:
            q = Counter()
            for mm in perfect_matchings(adj):
                ls = complement_cycle_lengths(adj, mm)
                if len(ls) == 2 and ls[0] % 4 == 0 and ls[1] % 4 == 0:
                    for e in mm.items():
                        q[e] += 1
            for x in adj:
                for y in adj[x]:
                    if x < y:
                        e = (x, y) if (x, y) in q or (y, x) not in q else (y, x)
                        edges_checked += 1
                        bad2 += (q[e] - h // 2) % 2 != 0
            q_odd[(pi, (h // 2) % 2)] += 1
    line = "n = %2d: %5d graphs" % (n, graphs)
    if do_colourings:
        line += "   I: %d failures" % bad1
    if do_matchings and m % 2 == 0:
        line += "   II: %d edges checked, %d failures;  graphs by (pi, Q(c) mod 2): %s" % (
            edges_checked, bad2, dict(sorted(q_odd.items())))
    print(line)
    sys.stdout.flush()
    return bad1 + bad2


if __name__ == "__main__":
    n1, n2 = int(sys.argv[1]), int(sys.argv[2])
    bad = 0
    for n in range(6, max(n1, n2) + 1, 2):
        bad += run(n, n <= n1, n <= n2)
    print("failures of the proved statements (I, II): %d" % bad)
