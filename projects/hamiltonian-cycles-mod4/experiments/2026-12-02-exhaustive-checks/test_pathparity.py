# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
#
# Copied on 2026-12-03 from the repository tgergo1/hamiltonian-cycle-in-polynomial-time
# (commit 27c0831, file tests/test_pathparity.py). Only this header and the import lines were changed.
# The numbering of statements in the comments is that of the research note of that
# repository; README.md in this directory maps it to the result identifiers of this project.
"""Tests for hamcycle/pathparity.py.  Run: python3 tests/test_pathparity.py"""
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from pathparity import (avoiding_cycle_kinds, colour_classes, complement_cycle_lengths,
                        cube, deleted_edge_count, desargues, edge_reductions,
                        has_small_cyclic_cut, hamiltonian_cycles, heawood, is_connected,
                        k33, lollipop_graph, matching_sign, moebius_kantor,
                        multigraph_cycle_count, one_factorizations, pappus, path_count,
                        path_counts, path_parity, perfect_matchings, prism,
                        random_cubic_bipartite, separating_matchings, three_edge_paths)


def _is_cubic_bipartite(adj):
    if any(len(set(ws)) != 3 for ws in adj.values()):
        return False
    colour = {}
    for s in adj:
        if s in colour:
            continue
        colour[s] = 0
        stack = [s]
        while stack:
            v = stack.pop()
            for w in adj[v]:
                if w not in colour:
                    colour[w] = 1 - colour[v]
                    stack.append(w)
                elif colour[w] == colour[v]:
                    return False
    return True


def _samples():
    rng = random.Random(11)
    out = [("K33", k33()), ("cube", cube()), ("prism6", prism(6)), ("prism8", prism(8)),
           ("Heawood", heawood()), ("Moebius-Kantor", moebius_kantor())]
    for m in (5, 6, 7, 7, 8, 8):
        out.append(("random%d" % (2 * m), random_cubic_bipartite(m, rng)))
    return out


def test_families_are_cubic_bipartite():
    for name, adj in _samples() + [("Pappus", pappus()), ("Desargues", desargues())]:
        assert _is_cubic_bipartite(adj), name


def test_known_counts():
    assert len(hamiltonian_cycles(k33())) == 6
    assert len(hamiltonian_cycles(cube())) == 6
    assert len(hamiltonian_cycles(heawood())) == 24
    for m in (4, 6, 8, 10):
        assert len(hamiltonian_cycles(prism(m))) == m + 2
    assert len(three_edge_paths(cube())) == 6 * 8


def test_theorem_all_paths_same_parity():
    """All three-edge paths lie on the same number of Hamiltonian cycles modulo 2."""
    for name, adj in _samples():
        path_parity(adj)          # raises if the parities differ
    assert path_parity(k33()) == 1 and path_parity(cube()) == 1
    assert path_parity(heawood()) == 0
    for m in (4, 6, 8, 10):
        assert path_parity(prism(m)) == 1


def test_prefix_lemma():
    """Cycles through s0 s1 s2 s3 and cycles of G - s0 - s1 have the same parity."""
    for name, adj in _samples():
        cycles = hamiltonian_cycles(adj)
        kappa = {}
        for p in three_edge_paths(adj):
            h = path_count(cycles, p)
            for a, b in ((p[0], p[1]), (p[3], p[2])):
                if (a, b) not in kappa:
                    kappa[(a, b)] = kappa[(b, a)] = deleted_edge_count(adj, a, b)
                assert (h - kappa[(a, b)]) % 2 == 0, (name, p)


def test_lollipop_graph_is_the_proof():
    """The exchange graph has the degrees the proof says, and its odd vertices are
    the cycles through the prefix and the cycles of G - s0 - s1."""
    for name, adj in _samples():
        if len(adj) > 14:
            continue
        cycles = hamiltonian_cycles(adj)
        for p in three_edge_paths(adj)[::5]:
            for prefix in (p, p[::-1]):
                s0, s1, s2, s3 = prefix
                paths, degree, kinds = lollipop_graph(adj, prefix)
                for q, d in zip(paths, degree):
                    y = q[-1]
                    assert s1 not in adj[y]
                    assert d == 2 - (s0 in adj[y]) - (s2 in adj[y])
                t = [x for x in adj[s2] if x not in (s1, s3)][0]
                a = sum(1 for k in kinds.values() if k == 'A')
                b = sum(1 for k in kinds.values() if k == 'B')
                assert (a + b) % 2 == 0
                through = path_count(cycles, prefix)
                through_t = path_count(cycles, (t,) + prefix) if t in adj[s0] else 0
                assert a == through - through_t
                assert b == (0 if t in adj[s0] else deleted_edge_count(adj, s0, s1))
                if t in adj[s0]:
                    assert through_t == deleted_edge_count(adj, s0, s1)


def test_odd_parity_consequences():
    """pi = 1: every three-edge path is on a Hamiltonian cycle, G - u - v is Hamiltonian
    for every edge, and there is no small cyclic edge cut."""
    for name, adj in _samples():
        if path_parity(adj) != 1:
            continue
        assert min(path_counts(adj).values()) >= 1
        for u in adj:
            for v in adj[u]:
                assert deleted_edge_count(adj, u, v) % 2 == 1
        if len(adj) <= 12:
            assert not has_small_cyclic_cut(adj), name


def test_cut_gives_even_parity():
    """A graph with a 3-edge cut that has several vertices on both sides has pi = 0."""
    # two copies of K33 minus a vertex, joined by three edges
    e = []
    for c in (0, 10):
        e += [(c + i, c + 3 + j) for i in range(3) for j in range(2)]      # K33 without vertex c+5
    e += [(0, 10), (1, 11), (2, 12)]
    adj = {}
    for v, w in e:
        adj.setdefault(v, []).append(w)
        adj.setdefault(w, []).append(v)
    assert _is_cubic_bipartite(adj) and has_small_cyclic_cut(adj)
    assert path_parity(adj) == 0


def test_theorem_7_modulo_four():
    """Theorem 7: HC = pi (m^2 + m + 2) modulo 4, which is 2 pi (1 + T(m)), T(m) = m(m+1)/2."""
    for name, adj in _samples() + [("Pappus", pappus()), ("Desargues", desargues())]:
        cycles = hamiltonian_cycles(adj)
        m = len(adj) // 2
        pi = path_parity(adj, cycles)
        assert (len(cycles) - pi * (m * m + m + 2)) % 4 == 0, name
        assert (m * m + m + 2 - 2 * (1 + m * (m + 1) // 2)) % 4 == 0
        if len(adj) % 8 in (2, 4):
            assert len(cycles) % 4 == 0, name
        else:
            assert len(cycles) % 4 == 2 * pi, name


def _star_parity(adj, doubled):
    """pi of a reduction if it is simple and connected, 0 otherwise."""
    return path_parity(adj) if not doubled and is_connected(adj) else 0


def test_reduction_lemmas():
    """Lemmas 8 to 11 at every edge: the reduction formula (for all cycles and for the
    cycles through a three-edge path of W), the parity of the number of matchings whose
    complement is two cycles separating u and v, the degenerate reductions, and
    pi(G) = pi*(G1) + pi*(G2)."""
    checked = degenerate = 0
    for name, adj in _samples():
        n = len(adj)
        m = n // 2
        cycles = hamiltonian_cycles(adj)
        pi = path_parity(adj, cycles)
        xs, _ = colour_classes(adj)
        paths = three_edge_paths(adj)
        for u in xs:
            for v in adj[u]:
                reds = edge_reductions(adj, u, v)
                sep = separating_matchings(adj, u, v)
                k = deleted_edge_count(adj, u, v)
                # Lemma 8
                assert len(cycles) == sum(multigraph_cycle_count(g, d) for g, d in reds) - 2 * k - 2 * len(sep), name
                # Lemma 9
                assert (len(sep) - (m + 1) * pi) % 2 == 0, name
                assert all((r - m * pi) % 2 == 0 for r in avoiding_cycle_kinds(adj, u, v, cycles)), name
                # Lemma 10
                for g, d in reds:
                    if d or not is_connected(g):
                        degenerate += 1
                        assert multigraph_cycle_count(g, d) % 4 == 0, name
                # Lemma 11
                if n >= 8:
                    assert (pi - sum(_star_parity(g, d) for g, d in reds)) % 2 == 0, name
                # Lemma 8 for the cycles through a path, and the proof of Lemma 11
                core = {u, v} | set(adj[u]) | set(adj[v])
                wcycles = hamiltonian_cycles(adj, removed=(u, v))
                good = 0
                for p in paths[::7]:
                    if u in p or v in p:
                        continue
                    es = [frozenset((p[i], p[i + 1])) for i in range(3)]
                    hs = [multigraph_cycle_count(g, d, through=es) for g, d in reds]
                    hw = sum(1 for c in wcycles if all(e in c for e in es))
                    hd = sum(1 for mm in sep if not any(mm.get(a) == b or mm.get(b) == a for a, b in map(tuple, es)))
                    assert path_count(cycles, p) == hs[0] + hs[1] - 2 * hw - 2 * hd, (name, u, v, p)
                    for (g, d), h in zip(reds, hs):
                        if d and not any(e in d for e in es):
                            assert h % 2 == 0, (name, u, v, p)
                    checked += 1
                for p in paths:
                    good += u not in p and v not in p and p[1] not in core and p[2] not in core
                assert good > 0 or n < 8, name
    assert checked > 1000 and degenerate > 100


def test_two_vertices_of_different_colours():
    """Lemma 13 and Theorem 14: G - x - y has pi(G) Hamiltonian cycles modulo 2 for all
    x, y of different colours; and one induction step of the proof for each pair."""
    steps = 0
    for name, adj in _samples() + [("Pappus", pappus())]:
        pi = path_parity(adj)
        xs, ys = colour_classes(adj)
        count = {(x, y): len(hamiltonian_cycles(adj, removed=(x, y))) for x in xs for y in ys}
        assert all((c - pi) % 2 == 0 for c in count.values()), name
        for p in three_edge_paths(adj):
            a, b = (p[0], p[3]) if p[0] in xs else (p[3], p[0])
            assert (count[a, b] - pi) % 2 == 0, name
        if len(adj) < 12:
            continue
        for x in xs:
            for y in ys:
                if y in adj[x]:
                    continue
                edge = [(u, v) for u in xs if u != x and y not in adj[u]
                        for v in adj[u] if v != y and x not in adj[v]]
                assert edge, (name, x, y)
                u, v = edge[0]
                total = 0
                for g, d in edge_reductions(adj, u, v):
                    h = multigraph_cycle_count(g, d, removed=(x, y))
                    total += h
                    if d or not is_connected(g):
                        assert h % 2 == 0, (name, x, y)
                    else:
                        assert (h - path_parity(g)) % 2 == 0, (name, x, y)
                assert (count[x, y] - total) % 2 == 0, (name, x, y)
                steps += 1
    assert steps > 200


def test_general_prefix_lemma():
    """General form of the lemma: G bipartite, every vertex of the colour class of s1 has
    odd degree.  Then the Hamiltonian cycles through s0 s1 s2 s3 and the Hamiltonian
    cycles of G - s0 - s1 through s2 s3 have the same parity."""
    rng = random.Random(5)
    checked = 0
    for _ in range(400):
        m = rng.choice([4, 5, 5, 6, 6, 7])
        while True:                # classes 0..m-1 (any degree >= 2) and m..2m-1 (degree 3 or 5)
            nb = {v: set() for v in range(2 * m)}
            for y in range(m, 2 * m):
                for x in rng.sample(range(m), rng.choice([3, 3, 5]) if m >= 5 else 3):
                    nb[x].add(y)
                    nb[y].add(x)
            if all(len(nb[x]) >= 2 for x in range(m)):
                break
        adj = {v: sorted(ws) for v, ws in nb.items()}
        cycles = hamiltonian_cycles(adj)
        for s1 in range(m, 2 * m):
            for s0 in adj[s1]:
                reduced = hamiltonian_cycles(adj, removed=(s0, s1))
                for s2 in adj[s1]:
                    for s3 in adj[s2]:
                        if s2 == s0 or s3 == s1:
                            continue
                        h = path_count(cycles, (s0, s1, s2, s3))
                        k = sum(1 for c in reduced if frozenset((s2, s3)) in c)
                        assert (h - k) % 2 == 0, (adj, (s0, s1, s2, s3))
                        checked += 1
    assert checked == 69844


def test_proposition_6_modulo_four():
    """HC = 2 F_ne (m even) or 3 F_eq + F_ne (m odd) modulo 4; for m even HC/2 has the
    parity of the number of perfect matchings through any edge whose complement is two
    cycles of lengths divisible by 4."""
    for name, adj in _samples() + [("Pappus", pappus()), ("Desargues", desargues())]:
        h = len(hamiltonian_cycles(adj))
        m = len(adj) // 2
        f_eq = f_ne = 0
        for triple in one_factorizations(adj):
            for mm in triple:
                assert sum(complement_cycle_lengths(adj, mm)) == len(adj)
            if len({matching_sign(adj, mm) for mm in triple}) == 1:
                f_eq += 1
            else:
                f_ne += 1
        assert (h - (2 * f_ne if m % 2 == 0 else 3 * f_eq + f_ne)) % 4 == 0, name
        if m % 2 == 0:
            q = {}
            for mm in perfect_matchings(adj):
                ls = complement_cycle_lengths(adj, mm)
                if len(ls) == 2 and ls[0] % 4 == 0 and ls[1] % 4 == 0:
                    for e in mm.items():
                        q[e] = q.get(e, 0) + 1
            for x in perfect_matchings(adj)[0]:
                for y in adj[x]:
                    assert (q.get((x, y), 0) - h // 2) % 2 == 0, (name, x, y)


if __name__ == "__main__":
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name)
    print("all tests passed")
