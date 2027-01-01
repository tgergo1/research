#!/usr/bin/env python3
"""Check of (13.1): the form of Theta_L(a,b) for K = 2 rho (rank L = K/2).

A random self-dual code C of length K = 2 rho is generated, B is a basis of C, S is
a random invertible symmetric matrix and L = B^T S B over F_2 (symmetric, zero row
sums, L^2 = 0, row space C). sigma is the symmetric bilinear form on C with matrix
S^{-1} in the basis B. For an independent set R of rho - 1 coordinates, c_R is the
nonzero word of C that vanishes on R. For random distinct u, v, a, b the program
compares Theta_L(a,b) (sum of products of minors, theta_order.theta) with

    sum over J in W0, |J| = rho - 3, of [J b u v][J a u v] sigma(c_{Jbu}, c_{Jav})
  + sum over I in W0, |I| = rho - 2, of [I a v][I b u] sigma(c_{Ia}, c_{Ib}),

where W0 is the set of vertices other than u, v, a, b. It also checks (13.2): the
two sums do not change modulo 2 when they are restricted to the closed sets J and I
(sets that are the whole zero set of the subcode vanishing on them), and that the
second sum vanishes for odd rho; and Lemma 13.3: for a closed independent set J of
rho - 3 coordinates, the classes of the other coordinates modulo the span of the
columns of J all have size congruent to rho + 1 modulo 2. No automorphism is
imposed; the run reports how often Theta_L(a,b) = 1.

Usage: even_graph_theta.py RHO SEED GRAPHS QUADS
"""
import itertools
import random
import sys

from selfdual_theta import Code, rand_selfdual, reduce_rows
from theta_order import det2, theta


def inverse(S, r):
    """Inverse over F_2 of an r x r matrix (list of lists), or None."""
    M = [sum(S[i][j] << j for j in range(r)) | 1 << (r + i) for i in range(r)]
    for c in range(r):
        p = next((i for i in range(c, r) if M[i] >> c & 1), None)
        if p is None:
            return None
        M[c], M[p] = M[p], M[c]
        for i in range(r):
            if i != c and M[i] >> c & 1:
                M[i] ^= M[c]
    return [[M[i] >> (r + j) & 1 for j in range(r)] for i in range(r)]


def annihilator(vecs, r):
    """The nonzero r-bit mask orthogonal to all vecs if they span a hyperplane, else 0."""
    rows = []
    for x in vecs:
        for p, b in rows:
            if x >> p & 1:
                x ^= b
        if not x:
            return 0
        p = x.bit_length() - 1
        rows = [(q, b ^ x if b >> p & 1 else b) for q, b in rows] + [(p, x)]
    if len(rows) != r - 1:
        return 0
    free = next(i for i in range(r) if all(i != p for p, _ in rows))
    lam = 1 << free
    for p, b in rows:
        if b >> free & 1:
            lam |= 1 << p
    return lam


def main():
    rho, seed, graphs, quads = map(int, sys.argv[1:5])
    rng = random.Random(seed)
    K = 2 * rho
    cases = ones = ones_second = 0
    for _ in range(graphs):
        basis = rand_selfdual(K, rng)
        C = Code(basis, K)
        B = [[x >> y & 1 for y in range(K)] for x in basis]
        while True:
            S = [[0] * rho for _ in range(rho)]
            for i in range(rho):
                for j in range(i, rho):
                    S[i][j] = S[j][i] = rng.randrange(2)
            Sinv = inverse(S, rho)
            if Sinv:
                break
        Srow = [sum(Sinv[i][j] << j for j in range(rho)) for i in range(rho)]

        def sigma(lam, mu):
            t = 0
            for i in range(rho):
                if lam >> i & 1:
                    t ^= bin(Srow[i] & mu).count("1") & 1
            return t

        SB = [[sum(S[i][j] * B[j][y] for j in range(rho)) % 2 for y in range(K)] for i in range(rho)]
        L = [[sum(B[i][x] * SB[i][y] for i in range(rho)) % 2 for y in range(K)] for x in range(K)]
        assert all(sum(row) % 2 == 0 for row in L)
        assert all(sum(L[x][z] * L[z][y] for z in range(K)) % 2 == 0 for x in range(K) for y in range(K))
        col = C.col
        closed_cache = {}

        def closed(J):
            """J independent and equal to the zero set of the subcode vanishing on J."""
            key = sum(1 << x for x in J)
            if key not in closed_cache:
                basis_j = reduce_rows([col[x] for x in J])
                ok = len(basis_j) == len(J)
                classes = {}
                if ok:
                    for x in range(K):
                        if key >> x & 1:
                            continue
                        y = col[x]
                        for bb in basis_j:
                            y = min(y, y ^ bb)
                        if not y:
                            ok = False
                            break
                        classes[y] = classes.get(y, 0) + 1
                if ok and len(J) == rho - 3:
                    assert len(classes) <= 7
                    assert all(m % 2 == (rho + 1) % 2 for m in classes.values()), "Lemma 13.3 fails"
                closed_cache[key] = ok
            return closed_cache[key]

        for _ in range(quads):
            u, v, a, b = rng.sample(range(K), 4)
            W0 = [x for x in range(K) if x not in (u, v, a, b)]
            first = second = first_closed = second_closed = 0
            for J in itertools.combinations(W0, rho - 3):
                m = sum(1 << x for x in J)
                if C.isb(m | 1 << b | 1 << u | 1 << v) and C.isb(m | 1 << a | 1 << u | 1 << v):
                    cj = [col[x] for x in J]
                    term = sigma(annihilator(cj + [col[b], col[u]], rho),
                                 annihilator(cj + [col[a], col[v]], rho))
                    first ^= term
                    if closed(J):
                        first_closed ^= term
            for I in itertools.combinations(W0, rho - 2):
                m = sum(1 << x for x in I)
                if C.isb(m | 1 << a | 1 << v) and C.isb(m | 1 << b | 1 << u):
                    ci = [col[x] for x in I]
                    term = sigma(annihilator(ci + [col[a]], rho), annihilator(ci + [col[b]], rho))
                    second ^= term
                    if closed(I):
                        second_closed ^= term
            val = first ^ second
            assert val == theta(L, K, u, v, a, b), "(13.1) fails"
            assert (first, second) == (first_closed, second_closed), "(13.2) fails"
            if rho % 2:
                assert second == 0, "second sum nonzero for odd rho"
            cases += 1
            ones += val
            ones_second += second
    print(f"rho = {rho}, K = {K}: {graphs} graphs, {cases} cases, (13.1), (13.2) and Lemma 13.3 "
          f"hold in all; Theta = 1 in {ones}, second sum = 1 in {ones_second} "
          f"(no automorphism imposed)", flush=True)


if __name__ == "__main__":
    main()
