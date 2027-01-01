#!/usr/bin/env python3
"""Observation (13.4): the parts of Theta_L(a, tau a) for K = 2 rho with an involution.

Random tau-invariant self-dual codes of length K = 2 rho with f fixed coordinates and
a random tau-invariant form are generated with lift_k2r.gen_code and lift_k2r.rand_S
(tau = (f, f+1)(f+2, f+3)...). For a = f, b = tau a = f + 1 and every pair u < v of
fixed coordinates, the two sums of (13.1), restricted to closed index sets as in
(13.2), are each split into the terms whose index set is tau-invariant and the
others. The program prints how often each combination of the four parts

    (first sum, invariant; first sum, not invariant;
     second sum, invariant; second sum, not invariant)

occurs. Theta_L(a, tau a) is the sum of the four parts.

Usage: even_tau_split.py K F CODES SEED [d4]     (d4: codes without words of weight 2)
"""
import itertools
import random
import sys
from collections import Counter

from even_graph_theta import annihilator, inverse
from lift_k2r import gen_code, rand_S
from selfdual_theta import Code, reduce_rows


def main():
    K, f, ncodes, seed = map(int, sys.argv[1:5])
    d4 = "d4" in sys.argv
    random.seed(seed)
    rho, m = K // 2, (K - f) // 2
    stats = Counter()
    codes = 0
    for _ in range(ncodes):
        g = gen_code(K, f, d4)
        if g is None:
            continue
        codes += 1
        B, act, tau = g
        Sinv = inverse(rand_S(act), rho)
        C = Code([sum(bit << x for x, bit in enumerate(row)) for row in B], K)
        col = C.col
        srow = [sum(Sinv[i][j] << j for j in range(rho)) for i in range(rho)]

        def sigma(lam, mu):
            t = 0
            for i in range(rho):
                if lam >> i & 1:
                    t ^= bin(srow[i] & mu).count("1") & 1
            return t

        def closed(J):
            basis_j = reduce_rows([col[x] for x in J])
            if len(basis_j) != len(J):
                return False
            for x in range(K):
                if x not in J:
                    y = col[x]
                    for bb in basis_j:
                        y = min(y, y ^ bb)
                    if not y:
                        return False
            return True

        a, b = f, f + 1
        for u in range(f):
            for v in range(u + 1, f):
                W0 = [x for x in range(K) if x not in (u, v, a, b)]
                parts = [0, 0, 0, 0]
                for J in itertools.combinations(W0, rho - 3):
                    mk = sum(1 << x for x in J)
                    if (C.isb(mk | 1 << b | 1 << u | 1 << v) and C.isb(mk | 1 << a | 1 << u | 1 << v)
                            and closed(J)):
                        cj = [col[x] for x in J]
                        term = sigma(annihilator(cj + [col[b], col[u]], rho),
                                     annihilator(cj + [col[a], col[v]], rho))
                        parts[0 if all(tau[x] in J for x in J) else 1] ^= term
                for I in itertools.combinations(W0, rho - 2):
                    mk = sum(1 << x for x in I)
                    if C.isb(mk | 1 << a | 1 << v) and C.isb(mk | 1 << b | 1 << u) and closed(I):
                        ci = [col[x] for x in I]
                        term = sigma(annihilator(ci + [col[a]], rho), annihilator(ci + [col[b]], rho))
                        parts[2 if all(tau[x] in I for x in I) else 3] ^= term
                stats[tuple(parts)] += 1
    print(f"K = {K}, {f} fixed, m = {m}, {'no words of weight 2' if d4 else 'any code'}: {codes} codes, "
          f"{sum(stats.values())} pairs (u, v); parts: {dict(sorted(stats.items()))}", flush=True)


if __name__ == "__main__":
    main()
