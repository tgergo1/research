#!/usr/bin/env python3
"""Lemma 3a/3b of the attempt of 2026-12-31: for random self-dual codes C_Q of length 2s with generator B and
random symmetric invertible S, Q = B^T S B; prints n_Q (number of information sets), n_Q mod 4, and whether
beta = sum over information sets P of Q[P]^-1 (padded) vanishes.  Usage: betacheck.py s SEED"""
import random, itertools, sys
import numpy as np
def rank2(M):
    M = M.copy() % 2; r = 0; R, C = M.shape
    for c in range(C):
        p = next((i for i in range(r, R) if M[i, c]), None)
        if p is None: continue
        M[[r, p]] = M[[p, r]]
        for i in range(R):
            if i != r and M[i, c]: M[i] ^= M[r]
        r += 1
    return r
def inv2(M):
    n = len(M); A = np.concatenate([M % 2, np.eye(n, dtype=np.int64)], 1)
    for c in range(n):
        p = next((i for i in range(c, n) if A[i, c]), None)
        if p is None: return None
        A[[c, p]] = A[[p, c]]
        for i in range(n):
            if i != c and A[i, c]: A[i] ^= A[c]
    return A[:, n:]
def selfdual(r):
    m = 2 * r
    while True:
        rows = []
        tries = 0
        while len(rows) < r and tries < 1000:
            tries += 1
            c = np.random.randint(0, 2, m)
            if c.sum() % 2: continue
            if any((c @ b) % 2 for b in rows): continue
            if rank2(np.array(rows + [c])) == len(rows) + 1: rows.append(c)
        if len(rows) == r: return np.array(rows)
np.random.seed(int(sys.argv[2]))
r = int(sys.argv[1]); m = 2 * r
bad = 0
for trial in range(30):
    B = selfdual(r)
    while True:
        S = np.random.randint(0, 2, (r, r)); S = (np.triu(S) + np.triu(S, 1).T) % 2
        Si = inv2(S)
        if Si is not None: break
    Q = (B.T @ S @ B) % 2
    assert ((Q @ Q) % 2 == 0).all()
    tot = np.zeros((m, m), dtype=np.int64); n = 0
    for P in itertools.combinations(range(m), r):
        P = list(P)
        Qi = inv2(Q[np.ix_(P, P)])
        if Qi is None: continue
        Pc = [x for x in range(m) if x not in P]
        assert inv2(Q[np.ix_(Pc, Pc)]) is not None
        n += 1
        E = np.zeros((m, m), dtype=np.int64); E[np.ix_(P, P)] = Qi
        tot = (tot + E) % 2
    if tot.any(): bad += 1
    print(n, n % 4, 'beta zero' if not tot.any() else 'beta NONZERO, rank %d' % rank2(tot))
