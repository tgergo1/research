#!/usr/bin/env python3
"""Involutions acting on the quotient graphs Gamma_odd of the hypercube question (2026-12-31).

For every B_n-conjugacy class of maximal free dihedral groups D (as in
../2026-12-08-top-tier-evenness/oddpart.py, whose class enumeration is reused), Gamma_odd is the
graph of edges of odd multiplicity of Gamma = Q_n/D, with Laplacian L modulo 2. The program prints
  K      number of vertices, rho = rank of L over F_2, whether L^2 = 0,
  twins  the largest number of equal columns of L (1: the code C = row space of L has no word
         of weight 2),
  |A_odd|, |B_odd| as in oddpart.py,
and, for the involutions in the image of W = N(D)/D in Sym(V(Gamma)) that fix some pair (u, v)
with u in A_odd, v in B_odd, u != v: a histogram of (number of moved vertices, number of fixed
vertices, rank of C restricted to the fixed vertices).

Usage: quotient_involutions.py N
"""
import os, sys
from collections import Counter
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '2026-12-08-top-tier-evenness'))
import quotient as q


def rank2(rows):
    basis = []
    for r in rows:
        x = int("".join(str(int(b)) for b in r), 2) if len(r) else 0
        for b in basis:
            x = min(x, x ^ b)
        if x:
            basis.append(x)
    return len(basis)


def classes(nn):
    """yields, for every class: (cycle type, L as a 0/1 numpy matrix, A_odd, B_odd, and the list of
    the involutions (as tuples) in the image of W that fix a pair (u, v), u in A_odd, v in B_odd)"""
    q.setup(nn)
    Lc = 1 << ((nn - 1).bit_length() - 1)
    for rt in q.partitions(nn - Lc, [l for l in (1, 2, 4, 8, 16) if l <= Lc]):
        ctype = [(Lc, 1)] + rt
        h, cycles = q.make_h(ctype)
        good = q.find_s(h, cycles)
        seen = set(); reps = []
        for s in good:
            D = q.Dih(h, s); key = frozenset(D.elems)
            if key in seen:
                continue
            seen.add(key); R = D.R
            if any(q.conjugators([h, s], [q.power(h, j), q.mul(q.power(h, k), s2)])
                   for s2 in reps for j in range(1, R, 2) for k in range(R)):
                continue
            reps.append(s)
            K = D.K; orb = D.orb; repv = np.array(D.reps)
            Ng = []
            for j in range(1, R, 2):
                hj = q.power(h, j)
                for i in range(R):
                    Ng.extend(q.conjugators([h, s], [hj, q.mul(q.power(h, i), s)]))
            perms = set(tuple(int(x) for x in orb[q.vmap(g)[repv]]) for g in Ng)
            Ao = [u for u in range(K) if int(D.lamA[u]) % 2]
            Bo = [u for u in range(K) if int(D.lamB[u]) % 2]
            Mo = np.array([[int(D.M[a][b]) % 2 for b in range(K)] for a in range(K)])
            assert not np.diag(Mo).any()
            L = Mo.copy()
            for a in range(K):
                L[a][a] = Mo[a].sum() % 2
            idx = tuple(range(K)); invs = []
            for p in sorted(perms):
                if p == idx or any(p[p[i]] != i for i in range(K)):
                    continue
                if not any(u != v for u in Ao for v in Bo if p[u] == u and p[v] == v):
                    continue
                invs.append(p)
            yield ctype, L, Ao, Bo, invs


def run(nn):
    for ctype, L, Ao, Bo, invs in classes(nn):
        K = len(L)
        sq0 = not ((L @ L) % 2).any()
        rho = rank2(L)
        twins = max(Counter(tuple(L[:, x]) for x in range(K)).values())
        out = Counter()
        for p in invs:
            F = [i for i in range(K) if p[i] == i]
            out[(K - len(F), len(F), rank2(L[:, F].T))] += 1
        print("n %d h %s K %d rho %d L2=0 %s twins %d |A_odd| %d |B_odd| %d involutions (moved, fixed, rank C|F): %s"
              % (nn, ctype, K, rho, sq0, twins, len(Ao), len(Bo), dict(sorted(out.items()))), flush=True)


if __name__ == "__main__":
    run(int(sys.argv[1]))
