# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
#
# Copied on 2026-12-03 from the repository tgergo1/hamiltonian-cycle-in-polynomial-time
# (commit 27c0831, file experiments/three_path_parity.py). Only this header and the import lines were changed.
# The numbering of statements in the comments is that of the research note of that
# repository; README.md in this directory maps it to the result identifiers of this project.
"""Round 11: the three-edge-path parity of cubic bipartite graphs, checked by exhaustive search.

Usage:  python3 experiments/three_path_parity.py NMIN NMAX [LEMMA_MAX [CUT_MAX]]

For every connected cubic bipartite graph with NMIN <= n <= NMAX vertices (listed by
nauty's geng, package "nauty"; the program is called nauty-geng or geng) it checks

  T  all three-edge paths lie on the same number of Hamiltonian cycles modulo 2
     (the theorem; the common parity is pi);
  L  for n <= LEMMA_MAX: for every three-edge path s0 s1 s2 s3, the number of
     Hamiltonian cycles through it and the numbers of Hamiltonian cycles of
     G - s0 - s1 and of G - s2 - s3 have the same parity (the prefix lemma);
  C  for n <= CUT_MAX: a graph with pi = 1 has no 2-edge cut and no 3-edge cut
     with more than one vertex on each side (the corollary);
  M  observed pattern, not proved: H = 2 pi (1 + T(n/2)) modulo 4, where H is the
     number of Hamiltonian cycles and T(m) = m(m+1)/2;
  P  observed pattern, not proved: a planar graph with n = 2 modulo 4 has pi = 0
     (needs networkx for the planarity test);
  B  for the Barnette graphs (planar and 3-connected, needs networkx): pi, the
     number of Hamiltonian cycles, and the smallest number of Hamiltonian cycles
     through a three-edge path.

It ends with the named graphs of hamcycle/pathparity.py.
"""
import multiprocessing
import os
import shutil
import subprocess
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from pathparity import (cube, deleted_edge_count, desargues, has_small_cyclic_cut,
                        hamiltonian_cycles, heawood, k33, moebius_kantor, pappus,
                        path_count, prism, three_edge_paths)

try:
    import networkx as nx
except ImportError:                                    # pragma: no cover
    nx = None


def graph6_to_adj(line):
    data = [ord(c) - 63 for c in line.strip()]
    n = data[0]
    assert n < 63
    bits = []
    for d in data[1:]:
        bits += [(d >> k) & 1 for k in range(5, -1, -1)]
    adj = {v: [] for v in range(n)}
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i].append(j)
                adj[j].append(i)
            k += 1
    return adj


def cubic_bipartite_graphs(n):
    """The graph6 strings of all connected cubic bipartite graphs on n vertices."""
    geng = shutil.which("nauty-geng") or shutil.which("geng")
    if geng is None:
        raise SystemExit("nauty's geng was not found (install the package nauty)")
    return subprocess.run([geng, "-cb", "-d3", "-D3", str(n)], capture_output=True, text=True).stdout.split()


def T(m):
    return m * (m + 1) // 2


def check_graph(job):
    """All checks for one graph.  Returns (paths, mixed, pi, mod4_bad, lemma_paths, lemma_bad,
    cut_checked, cut_bad, planar, barnette row or None)."""
    line, do_lemma, do_cut = job
    adj = graph6_to_adj(line)
    n = len(adj)
    cycles = hamiltonian_cycles(adj)
    counts = {p: path_count(cycles, p) for p in three_edge_paths(adj)}
    par = {c % 2 for c in counts.values()}
    if len(par) != 1:
        return (len(counts), 1, 0, 0, 0, 0, 0, 0, 0, None)
    pi = par.pop()
    mod4_bad = int(len(cycles) % 4 != (2 * pi * (1 + T(n // 2))) % 4)
    lemma_paths = lemma_bad = cut_checked = cut_bad = planar = 0
    row = None
    if do_lemma:
        kappa = {}
        for p, h in counts.items():
            for a, b in ((p[0], p[1]), (p[3], p[2])):
                if (a, b) not in kappa:
                    kappa[(a, b)] = kappa[(b, a)] = deleted_edge_count(adj, a, b)
                lemma_paths += 1
                if (h - kappa[(a, b)]) % 2:
                    lemma_bad += 1
    if pi == 1 and do_cut:
        cut_checked = 1
        cut_bad = int(has_small_cyclic_cut(adj))
    if nx is not None:
        g = nx.Graph(adj)
        if nx.check_planarity(g)[0]:
            planar = 1
            if nx.node_connectivity(g) >= 3:
                row = (pi, len(cycles), min(counts.values()), max(counts.values()))
    return (len(counts), 0, pi, mod4_bad, lemma_paths, lemma_bad, cut_checked, cut_bad, planar, row)


def run(n, lemma_max, cut_max, pool):
    graphs = paths = mixed = odd = lemma_bad = lemma_paths = cut_bad = cut_checked = mod4_bad = 0
    planar = planar_odd = 0
    barnette = []
    jobs = [(line, n <= lemma_max, n <= cut_max) for line in cubic_bipartite_graphs(n)]
    for r in pool.imap_unordered(check_graph, jobs, chunksize=8):
        graphs += 1
        paths += r[0]
        mixed += r[1]
        if r[1]:
            continue
        odd += r[2]
        mod4_bad += r[3]
        lemma_paths += r[4]
        lemma_bad += r[5]
        cut_checked += r[6]
        cut_bad += r[7]
        planar += r[8]
        planar_odd += r[8] * r[2]
        if r[9] is not None:
            barnette.append(r[9])
    print("n = %d: %d graphs, %d three-edge paths" % (n, graphs, paths))
    print("   T  graphs with paths of both parities: %d   (pi = 1: %d graphs, pi = 0: %d graphs)" % (mixed, odd, graphs - mixed - odd))
    if n <= lemma_max:
        print("   L  prefix lemma: %d (path, end edge) pairs checked, %d failures" % (lemma_paths, lemma_bad))
    if n <= cut_max:
        print("   C  graphs with pi = 1 checked for small cuts: %d, with such a cut: %d" % (cut_checked, cut_bad))
    print("   M  graphs where H mod 4 differs from 2 pi (1 + T(n/2)): %d" % mod4_bad)
    if nx is not None:
        print("   P  planar graphs: %d, of them with pi = 1: %d" % (planar, planar_odd))
        if barnette:
            for pi in (1, 0):
                rows = [r for r in barnette if r[0] == pi]
                if rows:
                    print("   B  Barnette graphs with pi = %d: %d; Hamiltonian cycles %d to %d; "
                          "fewest cycles through a three-edge path: %d" % (
                              pi, len(rows), min(r[1] for r in rows), max(r[1] for r in rows), min(r[2] for r in rows)))
        else:
            print("   B  no Barnette graph")
    sys.stdout.flush()
    return mixed + lemma_bad + cut_bad


def named():
    print("named graphs: name, vertices, Hamiltonian cycles, pi, counts through three-edge paths")
    items = [("K33", k33()), ("cube", cube())] + [("prism over C%d" % m, prism(m)) for m in (6, 8, 10, 12, 14)]
    items += [("Heawood", heawood()), ("Moebius-Kantor", moebius_kantor()), ("Pappus", pappus()), ("Desargues", desargues())]
    for name, adj in items:
        cycles = hamiltonian_cycles(adj)
        counts = Counter(path_count(cycles, p) for p in three_edge_paths(adj))
        par = {c % 2 for c in counts}
        assert len(par) == 1
        print("   %-16s n = %2d  H = %3d  pi = %d  counts %s" % (name, len(adj), len(cycles), par.pop(), dict(sorted(counts.items()))))


if __name__ == "__main__":
    nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
    lemma_max = int(sys.argv[3]) if len(sys.argv) > 3 else 18
    cut_max = int(sys.argv[4]) if len(sys.argv) > 4 else 18
    bad = 0
    with multiprocessing.Pool() as pool:                 # one worker per processor
        for n in range(nmin + nmin % 2, nmax + 1, 2):
            bad += run(n, lemma_max, cut_max, pool)
    if nmin <= 6:
        named()
    print("failures of the proved statements (T, L, C): %d" % bad)
