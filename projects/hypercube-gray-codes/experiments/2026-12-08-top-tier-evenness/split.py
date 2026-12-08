#!/usr/bin/env python3
"""Split of Conjecture F into two statements (follow-up to the fourth attempt, 2026-12-08).

For a tau-invariant simple graph with L^2 = 0 (mod 2) and fixed vertices u != v (sampled as in
fixedpairs.py), the tree formula Ham(u,v) = sum_Y (-1)^(K-|Y|) t(Y) is evaluated exactly, and
  free = number of pairs {Y, tau Y}, Y != tau Y, with t(Y) odd,
  I4   = sum over the tau-invariant Y of (-1)^(K-|Y|) t(Y)
are reported: Ham = 2 free + I4 (mod 4). The program checks the tree formula against a direct count
(modulo 2^64) for every pair.

Usage: split.py K F TRIALS SEED
"""
import os, random, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from oddpart import ham_all
from fixedpairs import gen, rank2
def det_int(M):
    n = len(M)
    if n == 0: return 1
    A = [row[:] for row in M]; sign = 1; prev = 1
    for i in range(n - 1):
        if A[i][i] == 0:
            sw = next((r for r in range(i + 1, n) if A[r][i] != 0), None)
            if sw is None: return 0
            A[i], A[sw] = A[sw], A[i]; sign = -sign
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                A[r][c] = (A[r][c] * A[i][i] - A[r][i] * A[i][c]) // prev
        prev = A[i][i]
    return sign * A[n - 1][n - 1]
def trees(adj, Y):
    Y = list(Y)
    if len(Y) == 1: return 1
    idx = {y: i for i, y in enumerate(Y)}
    n = len(Y)
    Lm = [[0] * n for _ in range(n)]
    for y in Y:
        for z in adj[y]:
            if z in idx:
                Lm[idx[y]][idx[z]] -= 1; Lm[idx[y]][idx[y]] += 1
    return det_int([row[1:] for row in Lm[1:]])
if __name__ == "__main__":
    K, f, trials, seed = (int(x) for x in sys.argv[1:5])
    random.seed(seed); st = Counter()
    for t in range(trials):
        rows, p = gen(K, f, K // 2)
        adj = [set(b for b in range(K) if b != a and (rows[a] >> b) & 1) for a in range(K)]
        M = [[1 if b in adj[a] else 0 for b in range(K)] for a in range(K)]
        H = ham_all(M, starts=[0])
        u = 0
        for v in range(1, f):
            others = [w for w in range(K) if w not in (u, v)]
            tot = 0; free2 = 0; I4 = 0
            for mask in range(1, 1 << len(others)):
                Y = [others[i] for i in range(len(others)) if (mask >> i) & 1]
                Ys = set(Y)
                prod = 1
                for w in range(K):
                    if w not in Ys:
                        prod *= len(adj[w] & Ys)
                        if prod == 0: break
                if prod == 0: continue
                tv = trees(adj, Y) * prod
                sgn = -1 if (K - len(Y)) % 2 else 1
                tot += sgn * tv
                inv = all(p[y] in Ys for y in Y)
                if inv: I4 += sgn * tv
                elif tv % 2: free2 += 1
            assert tot % (1 << 64) == int(H[0][v]) % (1 << 64), (tot, H[0][v])
            assert free2 % 2 == 0
            st[(rank2(rows), (free2 // 2) % 2, I4 % 4, tot % 4)] += 1
    for k, c in sorted(st.items()):
        print("K %d fixed %d rank %d: free orbits mod 2 = %d, invariant sum mod 4 = %d, Ham mod 4 = %d : %d pairs" % ((K, f) + k + (c,)))
