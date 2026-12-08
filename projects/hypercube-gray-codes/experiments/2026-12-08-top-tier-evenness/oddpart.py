#!/usr/bin/env python3
"""Reduction of the parity of O_D to the odd part of Gamma = Q_n/D (fourth attempt, 2026-12-08).

Uses quotient.py (same directory). For every B_n-conjugacy class of maximal free dihedral groups D:

  |W|, |W+|   W = N(D)/D and its subgroup W+ of elements that preserve the two classes of reflections
              of D ("swap" if W+ != W)
  |W0|        order of the kernel of the action of W on the vertices of Gamma
  comps       number of connected components of Gamma_odd (edges of odd multiplicity)
  degs        vertex degrees of Gamma_odd, as {degree: number of vertices}
  |A_odd|     number of vertices with an odd number of type-A semi-edges; likewise |B_odd|
  pair stabs  for the pairs (U, V), U in A_odd, V in B_odd: 2-part of the order of the pointwise
              stabilizer of {U, V} in the image of W in Sym(V(Gamma)), as {2-part: number of pairs}
  verdict     which criterion of the attempt record (points 11-13) gives the evenness of O_D, if any

Modes:
  classes N   the data above
  check N     in addition (K <= 16, so N <= 9), with counts taken modulo 2^64:
              T = sum lamA(U) H(U,V) lamB(V) and T_odd = sum over A_odd x B_odd of the numbers of
              Hamiltonian paths of Gamma_odd, both modulo 2|W_2|; and the minimum 2-adic valuation of
              the path counts of Gamma_odd over the pairs, by 2-part of the pair stabilizer
"""
import os, sys
import numpy as np
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import quotient as q

def two(x):
    k = 1
    while x % 2 == 0: x //= 2; k *= 2
    return k

def v2(x):
    x = int(x)
    if x == 0: return 99
    k = 0
    while x % 2 == 0: x //= 2; k += 1
    return k

def ham_all(M, starts=None):
    """H[u][v] = number of Hamiltonian paths from u to v (edge sequences), modulo 2^64.
    With starts, only these rows are computed (the other rows are zero)."""
    K = len(M)
    Mu = np.array(M, dtype=np.uint64)
    masks = np.arange(1 << K, dtype=np.int64)
    pop = np.zeros(1 << K, dtype=np.int64)
    for b in range(K): pop += (masks >> b) & 1
    layers = [masks[pop == s] for s in range(K + 1)]
    H = np.zeros((K, K), dtype=np.uint64)
    for u in (range(K) if starts is None else starts):
        dp = np.zeros((1 << K, K), dtype=np.uint64)
        dp[1 << u, u] = 1
        for s in range(1, K):
            S = layers[s]; S = S[(S >> u) & 1 == 1]
            for v in range(K):
                Sv = S[(S >> v) & 1 == 0]
                if len(Sv) == 0: continue
                dp[Sv | (1 << v), v] = dp[Sv] @ Mu[:, v]
        H[u] = dp[(1 << K) - 1]
    return H

def run(mode, nn):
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
            K = D.K; orb = D.orb; repv = np.array(D.reps)
            Nplus = []; Nswap = []
            for j in range(1, R, 2):
                hj = q.power(h, j)
                for i in range(R):
                    (Nplus if i % 2 == 0 else Nswap).extend(q.conjugators([h, s], [hj, q.mul(q.power(h, i), s)]))
            W = (len(Nplus) + len(Nswap)) // (2 * R); Wp = len(Nplus) // (2 * R)
            perms = set(tuple(int(x) for x in orb[q.vmap(g)[repv]]) for g in Nplus + Nswap)
            W0 = W // len(perms)
            lamA = [int(x) for x in D.lamA]; lamB = [int(x) for x in D.lamB]
            Ao = [u for u in range(K) if lamA[u] % 2]; Bo = [u for u in range(K) if lamB[u] % 2]
            M = [[int(D.M[a][b]) for b in range(K)] for a in range(K)]
            Mo = [[M[a][b] % 2 for b in range(K)] for a in range(K)]
            comp = [-1] * K; c = 0
            for a in range(K):
                if comp[a] >= 0: continue
                comp[a] = c; st = [a]
                while st:
                    x = st.pop()
                    for y in range(K):
                        if Mo[x][y] and comp[y] < 0: comp[y] = c; st.append(y)
                c += 1
            cnt = np.zeros((K, K), dtype=np.int64)
            ia = np.zeros(K, dtype=np.int64); ia[Ao] = 1
            ib = np.zeros(K, dtype=np.int64); ib[Bo] = 1
            idx = np.arange(K)
            for p in perms:
                fx = (np.array(p) == idx).astype(np.int64)
                cnt += np.outer(fx * ia, fx * ib)
            stab = {(u, v): two(int(cnt[u][v])) for u in Ao for v in Bo}
            hist = sorted(Counter(stab.values()).items())
            r = q.analyse(h, s)
            freeA = all(k % 2 for k in r['stabA']); freeB = all(k % 2 for k in r['stabB'])
            k0 = v2(W0)
            if Wp != W:
                verdict = "not covered (an element of N(D) exchanges the reflection classes)"
            elif (c - 1) + (0 if Ao else 1) + (0 if Bo else 1) > k0:
                verdict = "even by point 13(b) (every vertex path has weight divisible by 2|W0|_2)"
            elif K < 5:
                verdict = "open (K < 5, Theorem T does not apply)"
            elif freeA or freeB:
                verdict = "even by point 11 (free action on semi-edges) and Theorem T"
            elif k0 == 0 and all(k == 1 for k, _ in hist):
                verdict = "even by point 13(c) (pair stabilizers of odd order) and Theorem T"
            else:
                verdict = "open"
            degs = dict(sorted(Counter(sum(row) for row in Mo).items()))
            line = ("n %d h %s K %d |W| %d |W+| %d |W0| %d comps %d degs %s |A_odd| %d |B_odd| %d stab A %s stab B %s pair stabs %s"
                    % (nn, ctype, K, W, Wp, W0, c, degs, len(Ao), len(Bo), r['stabA'], r['stabB'], dict(hist)))
            if mode == "check":
                H = ham_all(M); Ho = ham_all(Mo)
                m = 2 * two(W)
                T = 0; To = 0
                for u in range(K):
                    for v in range(K):
                        T = (T + lamA[u] * int(H[u][v]) * lamB[v]) % m
                        if lamA[u] % 2 and lamB[v] % 2: To = (To + int(Ho[u][v])) % m
                mv = {}
                for (u, v), k in stab.items():
                    mv[k] = min(mv.get(k, 99), v2(Ho[u][v]))
                line += " | 2|W_2| %d T mod %d T_odd mod %d min v2 Ham_odd by pair stab %s" % (m, T, To, dict(sorted(mv.items())))
            print(line)
            print("    " + verdict, flush=True)

if __name__ == "__main__":
    run(sys.argv[1], int(sys.argv[2]))
