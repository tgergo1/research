# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
#
# Copied on 2026-12-03 from the repository tgergo1/hamiltonian-cycle-in-polynomial-time
# (commit 27c0831, file hamcycle/pathparity.py). Only this header and the import lines were changed.
# The numbering of statements in the comments is that of the research note of that
# repository; README.md in this directory maps it to the result identifiers of this project.
"""The three-edge-path parity of a cubic bipartite graph.

Setting.  G is a connected simple cubic bipartite graph, given as a dict
adj[v] = list of the three neighbours of v.  A three-edge path is a sequence
(s0, s1, s2, s3) with consecutive vertices adjacent and s0 != s2, s1 != s3
(in a bipartite graph the four vertices are then distinct).

Facts (papers/three-path-parity.md):

  * prefix lemma: the number of Hamiltonian cycles of G through the path
    s0 s1 s2 s3 has the parity of the number of Hamiltonian cycles of
    G - s0 - s1;
  * theorem: this parity is the same for all three-edge paths and all edges
    of G.  It is called pi(G) here (path_parity);
  * if pi(G) = 1, every three-edge path lies on a Hamiltonian cycle and G has
    no 2-edge cut and no 3-edge cut with more than one vertex on each side.

The proof is a lollipop argument on the Hamiltonian paths that start with
s0 s1 s2 s3; lollipop_graph builds the exchange graph of that argument so that
the proof can be checked step by step on small graphs.

Round 12 (section 6 of the note), with n = 2m vertices:

  * Theorem 7: the number of Hamiltonian cycles is pi(G) (m^2 + m + 2) modulo 4;
  * Theorem 14: G - x - y has pi(G) Hamiltonian cycles modulo 2 for all vertices
    x, y of different colours.

Both are proved by induction with the two reductions of G at an edge
(edge_reductions, multigraph_cycle_count, separating_matchings).

Pure Python, no dependencies.  Everything here is exhaustive search, meant for
small graphs.
"""
import random


def hamiltonian_cycles(adj, removed=()):
    """All Hamiltonian cycles of adj minus the vertices in `removed`, each as a
    frozenset of edges (an edge is a frozenset of two vertices)."""
    removed = set(removed)
    nodes = [v for v in sorted(adj) if v not in removed]
    n = len(nodes)
    if n < 3:
        return []
    s = nodes[0]
    res = []
    path = [s]
    used = {s} | removed

    def rec():
        v = path[-1]
        if len(path) == n:
            if s in adj[v] and path[1] < path[-1]:
                res.append(frozenset(frozenset((path[i], path[(i + 1) % n])) for i in range(n)))
            return
        for w in adj[v]:
            if w not in used:
                used.add(w)
                path.append(w)
                rec()
                path.pop()
                used.remove(w)

    rec()
    return res


def three_edge_paths(adj):
    """Every three-edge path once (the reverse of a listed path is not listed)."""
    out = []
    for s1 in sorted(adj):
        for s2 in adj[s1]:
            if s1 > s2:
                continue
            for s0 in adj[s1]:
                if s0 == s2:
                    continue
                for s3 in adj[s2]:
                    if s3 != s1:
                        out.append((s0, s1, s2, s3))
    return out


def path_count(cycles, path):
    """Number of the given Hamiltonian cycles that contain every edge of the path."""
    es = [frozenset((path[i], path[i + 1])) for i in range(len(path) - 1)]
    return sum(1 for c in cycles if all(e in c for e in es))


def path_counts(adj, cycles=None):
    """dict path -> number of Hamiltonian cycles through it, for all three-edge paths."""
    if cycles is None:
        cycles = hamiltonian_cycles(adj)
    return {p: path_count(cycles, p) for p in three_edge_paths(adj)}


def path_parity(adj, cycles=None):
    """pi(G): the common parity of the numbers of Hamiltonian cycles through the
    three-edge paths.  Raises AssertionError if the parities differ (the theorem
    says they never do in a connected cubic bipartite graph)."""
    par = {c % 2 for c in path_counts(adj, cycles).values()}
    assert len(par) == 1, "three-edge paths with different parities"
    return par.pop()


def deleted_edge_count(adj, u, v):
    """Number of Hamiltonian cycles of G - u - v."""
    return len(hamiltonian_cycles(adj, removed=(u, v)))


def lollipop_graph(adj, prefix):
    """The exchange graph of the proof, for prefix = (s0, s1, s2, s3).

    Its vertices are the Hamiltonian paths of G that start with the prefix.  Two
    of them are joined when one arises from the other by a rotation at the last
    vertex y that keeps the prefix: for a neighbour z = u_j of y with j >= 3,
    replace the path u_0 .. u_j u_{j+1} .. y by u_0 .. u_j y .. u_{j+1}.

    Returns (paths, degree, kinds): the list of paths, the list of their degrees
    and, for each path of odd degree, 'A' if its last vertex is adjacent to s0
    (it closes to a Hamiltonian cycle through the prefix) or 'B' if it is
    adjacent to s2 (it closes to a Hamiltonian cycle of G - s0 - s1)."""
    s0, s1, s2, s3 = prefix
    n = len(adj)
    paths = []
    path = list(prefix)
    used = set(prefix)

    def rec():
        if len(path) == n:
            paths.append(tuple(path))
            return
        for w in adj[path[-1]]:
            if w not in used:
                used.add(w)
                path.append(w)
                rec()
                path.pop()
                used.remove(w)

    rec()
    index = {p: i for i, p in enumerate(paths)}
    degree = []
    kinds = {}
    for i, p in enumerate(paths):
        y = p[-1]
        pos = {v: k for k, v in enumerate(p)}
        d = 0
        for z in adj[y]:
            j = pos[z]
            if j == n - 2 or j < 3:
                continue
            q = p[:j + 1] + tuple(reversed(p[j + 1:]))
            assert q in index and q != p
            d += 1
        degree.append(d)
        if d % 2 == 1:
            kinds[i] = 'A' if s0 in adj[y] else 'B'
            assert (s0 in adj[y]) != (s2 in adj[y])
    return paths, degree, kinds


def has_small_cyclic_cut(adj):
    """True if the cubic graph has a bridge, a 2-edge cut, or a 3-edge cut that
    leaves more than one vertex on both sides."""
    edges = sorted({tuple(sorted((v, w))) for v in adj for w in adj[v]})
    n = len(adj)

    def sides(cut):
        cut = set(cut)
        start = next(iter(adj))
        seen = {start}
        stack = [start]
        while stack:
            v = stack.pop()
            for w in adj[v]:
                if w not in seen and tuple(sorted((v, w))) not in cut:
                    seen.add(w)
                    stack.append(w)
        return len(seen)

    m = len(edges)
    for i in range(m):
        if sides((edges[i],)) < n:
            return True
        for j in range(i + 1, m):
            if sides((edges[i], edges[j])) < n:
                return True
            for k in range(j + 1, m):
                a = sides((edges[i], edges[j], edges[k]))
                if a < n and 1 < a < n - 1:
                    return True
    return False


# ---------------------------------------------------------------- perfect matchings

def colour_classes(adj):
    """The two colour classes (sorted lists) of a connected bipartite graph."""
    start = min(adj)
    col = {start: 0}
    stack = [start]
    while stack:
        v = stack.pop()
        for w in adj[v]:
            if w not in col:
                col[w] = 1 - col[v]
                stack.append(w)
    return sorted(v for v in adj if col[v] == 0), sorted(v for v in adj if col[v] == 1)


def perfect_matchings(adj):
    """All perfect matchings of a bipartite graph, each as a dict x -> y from the first
    colour class to the second."""
    xs, _ = colour_classes(adj)
    res, used, cur = [], set(), {}

    def rec(i):
        if i == len(xs):
            res.append(dict(cur))
            return
        x = xs[i]
        for y in adj[x]:
            if y not in used:
                used.add(y)
                cur[x] = y
                rec(i + 1)
                used.remove(y)
                del cur[x]

    rec(0)
    return res


def matching_sign(adj, matching):
    """Sign of the permutation that the perfect matching defines between the two colour
    classes, each taken in increasing order."""
    xs, ys = colour_classes(adj)
    index = {y: i for i, y in enumerate(ys)}
    perm = [index[matching[x]] for x in xs]
    seen = [False] * len(perm)
    sign = 1
    for i in range(len(perm)):
        length = 0
        while not seen[i]:
            seen[i] = True
            i = perm[i]
            length += 1
        if length and length % 2 == 0:
            sign = -sign
    return sign


def complement_cycle_lengths(adj, matching):
    """Lengths of the cycles of the 2-factor that is left when the perfect matching is
    removed from a cubic graph."""
    rest = {v: list(ws) for v, ws in adj.items()}
    for x, y in matching.items():
        rest[x].remove(y)
        rest[y].remove(x)
    seen, out = set(), []
    for v in sorted(adj):
        if v in seen:
            continue
        length, prev, cur = 0, None, v
        while True:
            seen.add(cur)
            length += 1
            nxt = rest[cur][0] if rest[cur][0] != prev else rest[cur][1]
            prev, cur = cur, nxt
            if cur == v:
                break
        out.append(length)
    return out


def one_factorizations(adj):
    """All partitions of the edge set of a cubic bipartite graph into three perfect
    matchings (edge 3-colourings up to the names of the colours), each as a triple of
    perfect matchings."""
    xs, _ = colour_classes(adj)
    pms = perfect_matchings(adj)
    index = {tuple(sorted(m.items())): i for i, m in enumerate(pms)}
    out = []
    for i, m1 in enumerate(pms):
        for j in range(i + 1, len(pms)):
            m2 = pms[j]
            if any(m1[x] == m2[x] for x in xs):
                continue
            m3 = {x: [y for y in adj[x] if y != m1[x] and y != m2[x]][0] for x in xs}
            k = index.get(tuple(sorted(m3.items())))
            if k is not None and k > j:
                out.append((m1, m2, m3))
    return out


# ---------------------------------------------------------------- reductions at an edge

def is_connected(adj):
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


def edge_reductions(adj, u, v):
    """The two reductions of a cubic graph at the edge uv.

    Let y1, y2 be the other neighbours of u, x1, x2 the other neighbours of v and
    W = G - u - v.  Then G1 = W + x1y1 + x2y2 and G2 = W + x1y2 + x2y1, where a new edge
    is added also when its two ends are adjacent already (it is then a double edge).
    Returns [(adj1, doubled1), (adj2, doubled2)]: the adjacency of the underlying simple
    graph and the set of its double edges (frozensets of two vertices)."""
    y1, y2 = [w for w in adj[u] if w != v]
    x1, x2 = [w for w in adj[v] if w != u]
    out = []
    for pairs in (((x1, y1), (x2, y2)), ((x1, y2), (x2, y1))):
        new = {w: [z for z in ws if z not in (u, v)] for w, ws in adj.items() if w not in (u, v)}
        doubled = set()
        for a, b in pairs:
            if b in new[a]:
                doubled.add(frozenset((a, b)))
            else:
                new[a].append(b)
                new[b].append(a)
        out.append((new, doubled))
    return out


def multigraph_cycle_count(adj, doubled, removed=(), through=()):
    """Number of Hamiltonian cycles, counted as sets of edges, of the multigraph with
    underlying simple graph adj and double edges `doubled`, minus the vertices in
    `removed`, that contain every edge in `through`.  An edge in `through` that is
    double stands for one fixed copy of it."""
    through = set(through)
    total = 0
    for c in hamiltonian_cycles(adj, removed):
        if through <= c:
            weight = 1
            for e in c:
                if e in doubled and e not in through:
                    weight *= 2
            total += weight
    return total


def complement_cycle_of(adj, matching, start):
    """The vertices, in cyclic order, of the cycle through `start` in the 2-factor that
    is left when the perfect matching is removed from a cubic graph."""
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


def separating_matchings(adj, u, v):
    """The perfect matchings through the edge uv whose complement consists of exactly
    two cycles, one through u and the other through v."""
    xs, _ = colour_classes(adj)
    x, y = (u, v) if u in xs else (v, u)
    out = []
    for mm in perfect_matchings(adj):
        if mm[x] == y and len(complement_cycle_lengths(adj, mm)) == 2:
            if y not in complement_cycle_of(adj, mm, x):
                out.append(mm)
    return out


def avoiding_cycle_kinds(adj, u, v, cycles=None):
    """The Hamiltonian cycles that avoid the edge uv, split into two kinds.  Such a
    cycle passes y1 u y2 and x1 v x2 (names as in edge_reductions); walking from u
    through y2 it reaches x2 first (first kind) or x1 first (second kind).  Returns the
    two numbers."""
    if cycles is None:
        cycles = hamiltonian_cycles(adj)
    y1, y2 = [w for w in adj[u] if w != v]
    x1, x2 = [w for w in adj[v] if w != u]
    kinds = [0, 0]
    uv = frozenset((u, v))
    for c in cycles:
        if uv in c:
            continue
        nxt = {}
        for e in c:
            a, b = tuple(e)
            nxt.setdefault(a, []).append(b)
            nxt.setdefault(b, []).append(a)
        prev, cur = u, y2
        while cur not in (x1, x2):
            step = nxt[cur][0] if nxt[cur][0] != prev else nxt[cur][1]
            prev, cur = cur, step
        kinds[0 if cur == x2 else 1] += 1
    return tuple(kinds)


# ---------------------------------------------------------------- graph families

def from_edges(edges):
    adj = {}
    for v, w in edges:
        adj.setdefault(v, []).append(w)
        adj.setdefault(w, []).append(v)
    return {v: sorted(ws) for v, ws in adj.items()}


def k33():
    return from_edges([(i, 3 + j) for i in range(3) for j in range(3)])


def prism(m):
    """The prism over a cycle of even length m (n = 2m vertices); prism(4) is the cube."""
    assert m % 2 == 0 and m >= 4
    e = []
    for i in range(m):
        e += [(i, (i + 1) % m), (m + i, m + (i + 1) % m), (i, m + i)]
    return from_edges(e)


def cube():
    return prism(4)


def lcf(n, pattern):
    """Cubic Hamiltonian graph in LCF notation: vertex i is joined to i + 1 and to i + pattern[i mod len]."""
    e = set()
    for i in range(n):
        e.add(tuple(sorted((i, (i + 1) % n))))
        e.add(tuple(sorted((i, (i + pattern[i % len(pattern)]) % n))))
    return from_edges(sorted(e))


def heawood():
    return lcf(14, [5, -5])


def pappus():
    return lcf(18, [5, 7, -7, 7, -7, -5])


def moebius_kantor():
    return lcf(16, [5, -5])


def desargues():
    return lcf(20, [5, -5, 9, -9])


def random_cubic_bipartite(m, rng=None):
    """A random connected simple cubic bipartite graph on 2m vertices: the union of three
    random perfect matchings between 0..m-1 and m..2m-1, redrawn until simple and connected."""
    rng = rng or random.Random()
    while True:
        perms = [list(range(m)) for _ in range(3)]
        for p in perms:
            rng.shuffle(p)
        if any(len({perms[0][i], perms[1][i], perms[2][i]}) < 3 for i in range(m)):
            continue
        adj = from_edges([(i, m + p[i]) for p in perms for i in range(m)])
        seen = {0}
        stack = [0]
        while stack:
            v = stack.pop()
            for w in adj[v]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        if len(seen) == 2 * m:
            return adj
