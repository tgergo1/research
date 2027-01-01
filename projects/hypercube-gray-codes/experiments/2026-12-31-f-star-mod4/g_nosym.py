#!/usr/bin/env python3
"""The count |G| of Proposition 15.1 modulo 4 without an automorphism (2026-12-31, section 15).

A random self-dual code C of length K = 2 rho (selfdual_theta.rand_selfdual; with MIND = 4
without words of weight 2) and a random nondegenerate symmetric form sigma on C are generated;
no automorphism is imposed. For random distinct coordinates u, v, a, b, with
W0 = V - {u, v, a, b}:

  G2 = {I in W0 : |I| = rho - 2, [I a b][I u v] sigma(c_{Ia}, c_{Ib}) = 1},
  G1 = {J in W0 : |J| = rho - 3, [J a u v][J b u v] sigma(c_{Jab}, c_{Juv}) = 1}.

These are the two parts of the set G of Proposition 15.1 for the graph with Laplacian
L = B^T S B (Corollary 15.5 (a)), which here has no automorphism exchanging a and b. The program
reports the residues of |G2|, |G1| and |G2| + |G1| modulo 4. It makes no assertion; it shows
that |G| = 0 (mod 4) fails without the automorphism (compare x_nosym.py for the set X).

Usage: g_nosym.py RHO SEED CODES QUADS [MIND]
"""
import itertools
import random
import sys
from collections import Counter

from even_graph_theta import annihilator, inverse
from selfdual_theta import Code, rand_selfdual, pc


def main():
    rho, seed, ncodes, nquads = map(int, sys.argv[1:5])
    mind = int(sys.argv[5]) if len(sys.argv) > 5 else None
    rng = random.Random(seed)
    K = 2 * rho
    st = Counter()
    for _ in range(ncodes):
        basis = rand_selfdual(K, rng, mind) if mind else rand_selfdual(K, rng)
        C = Code(basis, K)
        col = C.col
        while True:
            S = [[0] * rho for _ in range(rho)]
            for i in range(rho):
                for j in range(i, rho):
                    S[i][j] = S[j][i] = rng.randrange(2)
            Sinv = inverse(S, rho)
            if Sinv:
                break
        srow = [sum(Sinv[i][j] << j for j in range(rho)) for i in range(rho)]

        def sigma(lam, mu):
            t = 0
            for i in range(rho):
                if lam >> i & 1:
                    t ^= pc(srow[i] & mu) & 1
            return t

        def bit(*xs):
            return sum(1 << x for x in xs)

        for _q in range(nquads):
            u, v, a, b = rng.sample(range(K), 4)
            W0 = [x for x in range(K) if x not in (u, v, a, b)]
            g2 = 0
            for I in itertools.combinations(W0, rho - 2):
                mk = bit(*I)
                if C.isb(mk | bit(a, b)) and C.isb(mk | bit(u, v)):
                    ci = [col[x] for x in I]
                    g2 += sigma(annihilator(ci + [col[a]], rho), annihilator(ci + [col[b]], rho))
            g1 = 0
            for J in itertools.combinations(W0, rho - 3):
                mk = bit(*J)
                if C.isb(mk | bit(a, u, v)) and C.isb(mk | bit(b, u, v)):
                    cj = [col[x] for x in J]
                    g1 += sigma(annihilator(cj + [col[a], col[b]], rho),
                                annihilator(cj + [col[u], col[v]], rho))
            st[("|G2| mod 4", g2 % 4)] += 1
            st[("|G1| mod 4", g1 % 4)] += 1
            st[("|G| mod 4", (g1 + g2) % 4)] += 1
    print(f"rho = {rho}, K = {K}, {ncodes} codes, {nquads} quadruples per code, seed {seed}, "
          f"{'no words of weight < ' + str(mind) if mind else 'any code'}")
    for key, c in sorted(st.items(), key=str):
        print("  ", key, c)


if __name__ == "__main__":
    main()
