#!/usr/bin/env python3
"""Pair matrices of the involutions of the hypercube quotient graphs (2026-12-31, section 15).

For every class of quotient graph Gamma_odd of the hypercube question (enumeration of
quotient_involutions.py) and every involution tau in the image of W = N(D)/D that fixes a pair
(u, v) with u in A_odd, v in B_odd, u != v, the program prints
  K, rho = rank of L over F_2, m = number of moved pairs,
  rank Q for the pair matrix Q[r][s] = L[r][s] + L[r][tau s] (r, s representatives of the pairs),
  and whether 2 rank Q < m - 1 (then Theorem 15.4 applies: the tau-invariant index sets
  contribute 0 to Theta).
With the argument `split` (feasible for K = 16, that is n = 8) the graph is relabelled so that
the fixed vertices come first, and inv_split.analyse is called. It asserts Proposition 15.1 and
Lemma 15.2 and reports, for every pair u < v of fixed vertices, Theta_inv, G mod 4 and
Ham(u, v) mod 4, and whether Phi = 0.

Usage: quotient_pair_rank.py N [split]
"""
import sys
from collections import Counter
import quotient_involutions as qi
from inv_split import analyse, rank2_rows


def main():
    nn = int(sys.argv[1]); split = 'split' in sys.argv[2:]
    for ctype, L, Ao, Bo, invs in qi.classes(nn):
        K = len(L); rho = qi.rank2(L)
        if not invs:
            print("n %d h %s K %d rho %d: no involution fixing a relevant pair" % (nn, ctype, K, rho), flush=True)
            continue
        for p in invs:
            F = [i for i in range(K) if p[i] == i]
            reps = [i for i in range(K) if p[i] > i]
            m = len(reps)
            Q = [[int(L[r][s] ^ L[r][p[s]]) for s in reps] for r in reps]
            for i in range(m):
                for j in range(m):
                    assert Q[i][j] == Q[j][i]
                    assert sum(Q[i][k] & Q[k][j] for k in range(m)) % 2 == 0, "Q^2 != 0"
            rQ = rank2_rows([sum(Q[i][j] << j for j in range(m)) for i in range(m)])
            rel = sum(1 for u in Ao for v in Bo if u != v and p[u] == u and p[v] == v)
            print("n %d h %s K %d rho %d m %d fixed %d rank Q %d (m/2 = %s) 2 rank Q < m - 1: %s relevant pairs %d"
                  % (nn, ctype, K, rho, m, len(F), rQ, m / 2, 2 * rQ < m - 1, rel), flush=True)
            if split:
                order = F + [x for r in reps for x in (r, p[r])]
                A = [[int(L[order[i]][order[j]]) if i != j else 0 for j in range(K)] for i in range(K)]
                M = [[int(L[order[i]][order[j]]) for j in range(K)] for i in range(K)]
                st = Counter()
                analyse(A, M, K, len(F), st, True)
                for k, c in sorted(st.items(), key=str):
                    print('  ', k, c, flush=True)
    print('all assertions passed')


if __name__ == '__main__':
    main()
