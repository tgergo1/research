# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
#
# Copied on 2026-12-03 from the repository tgergo1/hamiltonian-cycle-in-polynomial-time
# (commit 27c0831, file experiments/mod4_induction.py). Only this header and the import lines were changed.
# The numbering of statements in the comments is that of the research note of that
# repository; README.md in this directory maps it to the result identifiers of this project.
"""Round 12: every step of the proofs of Theorem 7 and Theorem 14, by exhaustive search.

Usage:  python3 experiments/mod4_induction.py NMAX [NMAX_PAIRS [NMAX_STEP]]

Statements (papers/three-path-parity.md, section 6).  G is a connected cubic bipartite
graph with n = 2m vertices, HC is the number of Hamiltonian cycles, pi(G) the parity of
Theorem 2.

  Theorem 7.   HC(G) = pi(G) (m^2 + m + 2)  (mod 4).
  Theorem 14.  HC(G - x - y) = pi(G)  (mod 2) for all vertices x, y of different colours.

Both proofs are inductions on m that use the two reductions of G at an edge uv.  Let
y1, y2 be the other neighbours of u, x1, x2 the other neighbours of v, W = G - u - v,
G1 = W + x1y1 + x2y2 and G2 = W + x1y2 + x2y1 (the new edges may double an old edge,
and Gi may be disconnected).  Hamiltonian cycles of a multigraph are counted as sets of
edges.  For every graph with n <= NMAX and every edge uv the program checks

  R  Lemma 8:  HC(G) = HC(G1) + HC(G2) - 2 HC(W) - 2 D, where D counts the perfect
     matchings through uv whose complement is two cycles, one through u, one through v;
  D  Lemma 9:  D = (m + 1) pi(G) (mod 2), and the Hamiltonian cycles avoiding uv are of
     two kinds (after u, y2 the cycle reaches x2 first, or x1 first), each kind has
     m pi(G) (mod 2) members;
  Z  Lemma 10:  HC(Gi) = 0 (mod 4) if Gi has a double edge or is disconnected;
  P  Lemma 11:  if n >= 8, pi(G) = pi*(G1) + pi*(G2) (mod 2), where pi* is pi for a
     simple connected graph and 0 otherwise (false for K33, the base of the induction);
  Q  the steps of the proof of Lemma 11: (1) if n >= 8, W has a three-edge path
     a t t' d with t, t' outside {u, v, x1, x2, y1, y2}; (2) Lemma 8 for the cycles
     through any three-edge path S of W:
     h_G(S) = h_G1(S) + h_G2(S) - 2 h_W(S) - 2 D(S); (3) if Gi has a double edge and S
     does not contain it, h_Gi(S) is even;
  E  Lemma 13:  HC(G - s0 - s3) = pi(G) (mod 2) for every three-edge path s0 s1 s2 s3;
  M  Theorem 7.

For n <= NMAX_PAIRS:
  A  Theorem 14 on all pairs x, y of different colours.
For n <= NMAX_STEP:
  S  the steps of the proof of Theorem 14: (1) if n <= 10, any two vertices of
     different colours are at distance 1 or 3; (2) if n >= 12, every non-adjacent pair
     x, y of different colours has an edge uv with u, v not in {x, y}, u not adjacent
     to y, v not adjacent to x; (3) for every such edge
     HC(G - x - y) = HC(G1 - x - y) + HC(G2 - x - y) (mod 2), and HC(Gi - x - y) is
     even if Gi has a double edge or is disconnected.
"""
import multiprocessing
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from pathparity import (colour_classes, complement_cycle_lengths, deleted_edge_count,
                        hamiltonian_cycles, path_count, path_parity, perfect_matchings,
                        three_edge_paths)
from three_path_parity import cubic_bipartite_graphs, graph6_to_adj

CHECKS = "RDZPQEMAS"
COUNTS = ("edges", "paths", "wpaths", "pairs", "steps", "multi", "disc")


def connected(adj):
    start = next(iter(adj))
    seen = {start}
    stack = [start]
    while stack:
        v = stack.pop()
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == len(adj)


def reduction(adj, u, v, pairs):
    """G - u - v with the two new edges.  Returns (adjacency of the underlying simple
    graph, dict doubled edge -> 2)."""
    new = {w: [z for z in ws if z not in (u, v)] for w, ws in adj.items() if w not in (u, v)}
    mult = {}
    for a, b in pairs:
        if b in new[a]:
            mult[frozenset((a, b))] = 2
        else:
            new[a].append(b)
            new[b].append(a)
    return new, mult


def weight(cycle, mult, fixed=()):
    """Number of Hamiltonian cycles of the multigraph that lie over a cycle of the
    underlying simple graph and contain the edges in `fixed` (edges of W, so of a doubled
    edge only the old copy)."""
    w = 1
    for e in cycle:
        if e not in fixed:
            w *= mult.get(e, 1)
    return w


def through(cycles, mult, edges):
    """Number of Hamiltonian cycles of the multigraph that contain the given edges of W."""
    return sum(weight(c, mult, edges) for c in cycles if all(e in c for e in edges))


def cycle_through(adj, matching, start):
    """Vertices of the cycle of E - matching that contains start, in cyclic order."""
    rest = {v: list(ws) for v, ws in adj.items()}
    for x, y in matching.items():
        rest[x].remove(y)
        rest[y].remove(x)
    out, prev, cur = [], None, start
    while True:
        out.append(cur)
        nxt = rest[cur][0] if rest[cur][0] != prev else rest[cur][1]
        prev, cur = cur, nxt
        if cur == start:
            return out


def distances(adj, s):
    dist = {s: 0}
    queue = [s]
    for v in queue:
        for w in adj[v]:
            if w not in dist:
                dist[w] = dist[v] + 1
                queue.append(w)
    return dist


def check_graph(job):
    line, do_pairs, do_step = job
    adj = graph6_to_adj(line)
    n = len(adj)
    m = n // 2
    xs, ys = colour_classes(adj)
    cycles = hamiltonian_cycles(adj)
    hc = len(cycles)
    pi = path_parity(adj, cycles)
    bad = dict.fromkeys(CHECKS, 0)
    count = dict.fromkeys(COUNTS, 0)
    bad["M"] += (hc - pi * (m * m + m + 2)) % 4 != 0
    pms = [(mm, complement_cycle_lengths(adj, mm)) for mm in perfect_matchings(adj)]
    paths = three_edge_paths(adj)
    pair_hc = {}
    if do_pairs or do_step:
        for x in xs:
            for y in ys:
                pair_hc[x, y] = len(hamiltonian_cycles(adj, removed=(x, y)))
    usable = dict.fromkeys(pair_hc, 0)
    for u in xs:
        for v in adj[u]:
            count["edges"] += 1
            y1, y2 = [w for w in adj[u] if w != v]
            x1, x2 = [w for w in adj[v] if w != u]
            k = deleted_edge_count(adj, u, v)
            d = r1 = r2 = 0
            dsets = []
            for mm, ls in pms:
                if mm[u] != v:
                    continue
                if len(ls) == 2 and v not in cycle_through(adj, mm, u):
                    d += 1
                    dsets.append({frozenset(e) for e in mm.items()})
                if len(ls) == 1:
                    cyc = cycle_through(adj, mm, u)
                    if cyc[1] != y2:
                        cyc = [cyc[0]] + cyc[:0:-1]
                    if cyc.index(x2) < cyc.index(x1):
                        r1 += 1
                    else:
                        r2 += 1
            bad["D"] += (d - (m + 1) * pi) % 2 + (r1 - m * pi) % 2 + (r2 - m * pi) % 2 != 0
            total = stars = 0
            reds = []
            for pairs in (((x1, y1), (x2, y2)), ((x1, y2), (x2, y1))):
                g, mult = reduction(adj, u, v, pairs)
                gc = hamiltonian_cycles(g)
                h = sum(weight(c, mult) for c in gc)
                total += h
                proper = not mult and connected(g)
                if proper:
                    stars += path_parity(g, gc)
                else:
                    count["multi" if mult else "disc"] += 1
                    bad["Z"] += h % 4 != 0
                reds.append((g, gc, mult, proper))
            bad["R"] += hc != total - 2 * k - 2 * d
            bad["P"] += n >= 8 and (pi - stars) % 2 != 0
            # the proof of Lemma 11
            core = {u, v, x1, x2, y1, y2}
            wcycles = hamiltonian_cycles(adj, removed=(u, v))
            good = 0
            for p in paths:
                if u in p or v in p:
                    continue
                es = [frozenset((p[i], p[i + 1])) for i in range(3)]
                count["wpaths"] += 1
                good += p[1] not in core and p[2] not in core
                hs = [through(gc, mult, es) for g, gc, mult, proper in reds]
                hw = sum(1 for c in wcycles if all(e in c for e in es))
                hd = sum(1 for ms in dsets if not any(e in ms for e in es))
                bad["Q"] += path_count(cycles, p) != hs[0] + hs[1] - 2 * hw - 2 * hd
                for (g, gc, mult, proper), h in zip(reds, hs):
                    if mult and not any(e in mult for e in es):
                        bad["Q"] += h % 2 != 0
            bad["Q"] += n >= 8 and good == 0
            # the induction step of Theorem 14
            if do_step and n >= 12:
                for x in xs:
                    if x in (u, x1, x2):
                        continue
                    for y in ys:
                        if y in (v, y1, y2) or y in adj[x]:
                            continue
                        usable[x, y] += 1
                        count["steps"] += 1
                        hs = []
                        for g, gc, mult, proper in reds:
                            h = sum(weight(c, mult) for c in hamiltonian_cycles(g, removed=(x, y)))
                            hs.append(h)
                            bad["S"] += not proper and h % 2 != 0
                        bad["S"] += (pair_hc[x, y] - hs[0] - hs[1]) % 2 != 0
    for p in paths:
        count["paths"] += 1
        bad["E"] += (len(hamiltonian_cycles(adj, removed=(p[0], p[3]))) - pi) % 2 != 0
    if do_pairs:
        for x in xs:
            for y in ys:
                count["pairs"] += 1
                bad["A"] += (pair_hc[x, y] - pi) % 2 != 0
    if do_step:
        for x in xs:
            dist = distances(adj, x)
            for y in ys:
                if n <= 10:
                    bad["S"] += dist[y] not in (1, 3)
                elif y not in adj[x]:
                    bad["S"] += usable[x, y] == 0
    return bad, count


if __name__ == "__main__":
    nmax = int(sys.argv[1])
    pairs_max = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    step_max = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    failures = 0
    with multiprocessing.Pool() as pool:
        for n in range(6, nmax + 1, 2):
            bad = dict.fromkeys(CHECKS, 0)
            count = dict.fromkeys(COUNTS, 0)
            graphs = 0
            jobs = [(line, n <= pairs_max, n <= step_max) for line in cubic_bipartite_graphs(n)]
            for b, c in pool.imap_unordered(check_graph, jobs, chunksize=4):
                graphs += 1
                for key in b:
                    bad[key] += b[key]
                for key in c:
                    count[key] += c[key]
            print("n = %d: %d graphs, %d edges, %d three-edge paths; reductions with a double edge: %d, simple and disconnected: %d"
                  % (n, graphs, count["edges"], count["paths"], count["multi"], count["disc"]))
            print("   (edge, three-edge path of W) pairs checked for Q: %d" % count["wpaths"])
            print("   failures  R: %d  D: %d  Z: %d  P: %d  Q: %d  E: %d  M: %d" % tuple(bad[k] for k in "RDZPQEM"))
            if n <= pairs_max:
                print("   A: %d pairs of vertices of different colours, %d failures" % (count["pairs"], bad["A"]))
            if n <= step_max:
                print("   S: %d (edge, pair) steps, %d failures" % (count["steps"], bad["S"]))
            sys.stdout.flush()
            failures += sum(bad.values())
    print("failures in total: %d" % failures)
