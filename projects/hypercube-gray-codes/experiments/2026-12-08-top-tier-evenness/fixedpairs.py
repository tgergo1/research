#!/usr/bin/env python3
"""Test of Conjecture F (fourth attempt, 2026-12-08) on random graphs.

Random simple graphs on K vertices with Laplacian L, L^2 = 0 (mod 2), invariant under an involution
tau with F fixed vertices (0, ..., F-1; the other vertices are swapped in pairs). For every graph:
the minimum 2-adic valuation of Ham(u, v) over pairs u != v of fixed vertices, and over pairs
(fixed u, moved v). Conjecture F says that the first is at least 2 (for K >= 10).
Counts are taken modulo 2^64; valuation 99 means that all counts are 0.

Usage: fixedpairs.py K F TRIALS SEED [show]
With "show", the first sampled graph that has a count between two fixed vertices not divisible by 4
is printed (edges, the pair, the count).
"""
import os, random, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from oddpart import ham_all, v2

def pc(x): return bin(x).count("1")

def rank2(rows):
    rows = list(rows); r = 0
    for b in range(max(rows + [1]).bit_length()):
        piv = next((i for i in range(r, len(rows)) if (rows[i] >> b) & 1), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and (rows[i] >> b) & 1: rows[i] ^= rows[r]
        r += 1
    return r

def span(b):
    S = {0}
    for v in b: S |= {s ^ v for s in S}
    return S

def apply(p, x, K):
    y = 0
    for i in range(K):
        if (x >> i) & 1: y |= 1 << p[i]
    return y

def gen(K, f, target):
    """L = U S U^T: the columns of U span a tau-invariant self-orthogonal even code, S is symmetric and
    invariant under the action of tau on the basis."""
    p = list(range(K))
    for i in range(f, K, 2): p[i], p[i+1] = i+1, i
    basis = []; act = []
    tries = 0
    while len(basis) < target and tries < 5000:
        tries += 1
        c = random.getrandbits(K)
        if random.random() < 0.4: c = c & apply(p, c, K) | (c & ((1 << f) - 1))
        tc = apply(p, c, K)
        if pc(c) % 2: continue
        if any(pc(c & b) % 2 for b in basis): continue
        sp = span(basis)
        if tc == c:
            if c in sp: continue
            basis.append(c); act.append(len(basis) - 1)
        else:
            if pc(c & tc) % 2: continue
            if any(pc(tc & b) % 2 for b in basis): continue
            if c in sp or tc in sp or (c ^ tc) in sp: continue
            basis += [c, tc]; m = len(basis); act += [m - 1, m - 2]
    r = len(basis)
    S = [[0]*r for _ in range(r)]
    for i in range(r):
        for j in range(i, r):
            if S[i][j] == 0 and random.getrandbits(1):
                for (a, b) in {(i, j), (j, i), (act[i], act[j]), (act[j], act[i])}: S[a][b] = 1
    rows = [0]*K
    for a in range(K):
        sa = [0]*r
        for i in range(r):
            if (basis[i] >> a) & 1:
                for j in range(r): sa[j] ^= S[i][j]
        row = 0
        for j in range(r):
            if sa[j]: row ^= basis[j]
        rows[a] = row
    return rows, p

if __name__ == "__main__":
    K, f, trials, seed = (int(x) for x in sys.argv[1:5])
    random.seed(seed); st = Counter(); shown = False
    for t in range(trials):
        rows, p = gen(K, f, K // 2)
        assert all(pc(rows[a] & rows[b]) % 2 == 0 for a in range(K) for b in range(K))
        assert all(pc(rows[a]) % 2 == 0 for a in range(K))
        assert all(((rows[a] >> b) & 1) == ((rows[p[a]] >> p[b]) & 1) for a in range(K) for b in range(K))
        M = [[(rows[i] >> j) & 1 if i != j else 0 for j in range(K)] for i in range(K)]
        H = ham_all(M, starts=list(range(f)))
        fixed = min(v2(H[u][v]) for u in range(f) for v in range(f) if u != v)
        moved = min(v2(H[u][v]) for u in range(f) for v in range(f, K))
        st[(rank2(rows), fixed, moved)] += 1
        if fixed < 2 and len(sys.argv) > 5 and not shown:
            shown = True
            u, v = next((u, v) for u in range(f) for v in range(f) if u != v and v2(H[u][v]) < 2)
            print("example: K %d, tau fixes 0..%d and swaps %s; edges %s; Ham(%d, %d) = %d"
                  % (K, f - 1, " ".join("(%d %d)" % (i, i + 1) for i in range(f, K, 2)),
                     " ".join("%d-%d" % (a, b) for a in range(K) for b in range(a + 1, K) if M[a][b]), u, v, int(H[u][v])))
    byrank = {}
    for (rk, a, b), c in st.items():
        d = byrank.setdefault(rk, [0, 99, 99, 0]); d[0] += c; d[1] = min(d[1], a); d[2] = min(d[2], b)
        if a < 2: d[3] += c
    for rk in sorted(byrank):
        d = byrank[rk]
        print("K %d fixed %d rank %d: graphs %d, min v2 fixed-fixed %d, min v2 fixed-moved %d, graphs with a fixed-fixed count not divisible by 4: %d"
              % (K, f, rk, d[0], d[1], d[2], d[3]))
