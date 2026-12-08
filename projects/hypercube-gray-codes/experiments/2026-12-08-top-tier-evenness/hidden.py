#!/usr/bin/env python3
"""Automorphisms of Gamma_odd that do not come from N(D) (follow-up, 2026-12-08).

For every class with A_odd and B_odd non-empty: the order of the image of W in Sym(V(Gamma)) and of
Aut(Gamma_odd) (backtracking search); and for the pairs (U, V), U in A_odd, V in B_odd, U != V:
the 2-parts of the pointwise stabilizers in both groups, the number of automorphisms that exchange
U and V, the number of those that could map a Hamiltonian U-V path to its reverse (involutions
without fixed vertex that map some edge to itself), and v_2 of the number of Hamiltonian paths of
Gamma_odd (99 = none). K <= 16, so N <= 9.

Usage: hidden.py N
"""
import os, sys
import numpy as np
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import quotient as q
from oddpart import ham_all, v2, two
def classes(nn):
    q.setup(nn)
    L = 1 << ((nn - 1).bit_length() - 1)
    for rt in q.partitions(nn - L, [l for l in (1, 2, 4, 8, 16) if l <= L]):
        ctype = [(L, 1)] + rt
        h, cycles = q.make_h(ctype)
        good = q.find_s(h, cycles)
        seen = set(); reps = []
        for s in good:
            D = q.Dih(h, s)
            key = frozenset(D.elems)
            if key in seen: continue
            seen.add(key)
            R = D.R
            if any(q.conjugators([h, s], [q.power(h, j), q.mul(q.power(h, k), s2)])
                   for s2 in reps for j in range(1, R, 2) for k in range(R)):
                continue
            reps.append(s)
            yield ctype, h, s, D

def wperms(h, s, D):
    R = D.R; repv = np.array(D.reps)
    N = []
    for j in range(1, R, 2):
        hj = q.power(h, j)
        for i in range(R):
            N.extend(q.conjugators([h, s], [hj, q.mul(q.power(h, i), s)]))
    return set(tuple(int(x) for x in D.orb[q.vmap(g)[repv]]) for g in N), len(N) // (2 * R)

def automorphisms(adj, limit=10**6):
    """All automorphisms of a simple graph (adjacency as list of sets), by backtracking."""
    K = len(adj)
    # order vertices by BFS for early pruning
    order = []; seen = set()
    for r in range(K):
        if r in seen: continue
        seen.add(r); qu = [r]
        while qu:
            x = qu.pop(0); order.append(x)
            for y in sorted(adj[x]):
                if y not in seen: seen.add(y); qu.append(y)
    deg = [len(a) for a in adj]
    # invariant: sorted degrees of neighbours
    inv = [(deg[v], tuple(sorted(deg[w] for w in adj[v]))) for v in range(K)]
    res = []
    img = [-1] * K; used = [False] * K
    def rec(i):
        if len(res) >= limit: return
        if i == K:
            res.append(tuple(img)); return
        v = order[i]
        prev = [w for w in order[:i]]
        nb = [w for w in prev if w in adj[v]]
        cand = set(adj[img[nb[0]]]) if nb else range(K)
        for c in cand:
            if used[c] or inv[c] != inv[v]: continue
            ok = True
            for w in prev:
                if (c in adj[img[w]]) != (v in adj[w]): ok = False; break
            if ok:
                img[v] = c; used[c] = True
                rec(i + 1)
                used[c] = False; img[v] = -1
    rec(0)
    return res

nn = int(sys.argv[1])
for ctype, h, s, D in classes(nn):
    K = D.K
    perms, W = wperms(h, s, D)
    M = [[int(D.M[a][b]) for b in range(K)] for a in range(K)]
    adj = [set(b for b in range(K) if M[a][b] % 2) for a in range(K)]
    lamA = [int(x) for x in D.lamA]; lamB = [int(x) for x in D.lamB]
    Ao = [u for u in range(K) if lamA[u] % 2]; Bo = [u for u in range(K) if lamB[u] % 2]
    A = automorphisms(adj, limit=200000)
    Ho = ham_all([[1 if b in adj[a] else 0 for b in range(K)] for a in range(K)]) if K <= 16 else None
    st = Counter()
    for u in Ao:
        for v in Bo:
            if u == v: continue
            fix = [g for g in A if g[u] == u and g[v] == v]
            swp = [g for g in A if g[u] == v and g[v] == u]
            # swapping elements that could fix a path: involutions without fixed vertices mapping some edge to itself
            bad = [g for g in swp if all(g[g[x]] == x and g[x] != x for x in range(K)) and any(g[x] in adj[x] for x in range(K))]
            wfix = sum(1 for p in perms if p[u] == u and p[v] == v)
            key = (two(wfix), two(len(fix)), len(swp), len(bad), v2(Ho[u][v]) if Ho is not None else -1)
            st[key] += 1
    print("n", nn, "h", ctype, "K", K, "|W-bar|", len(perms), "|Aut(Gamma_odd)|", len(A), flush=True)
    for k, c in sorted(st.items()):
        print("    pairs %4d: |Stab_W|_2 %d, |Stab_Aut(U,V)|_2 %d, swaps %d, swaps that can fix a path %d, v2 Ham_odd %d" % ((c,) + k))
