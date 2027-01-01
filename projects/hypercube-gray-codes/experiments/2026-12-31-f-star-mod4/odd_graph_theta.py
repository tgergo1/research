#!/usr/bin/env python3
"""Check of (12.1): for a graph with K = 2 rho + 1 vertices and L^2 = 0 (mod 2),
Theta_L(a,b) equals the sum over the self-dual code D+ of length K + 1.

A random self-dual code D+ of length 2s is generated; w is its last coordinate,
C is the set of its words that vanish at w (with w deleted), B is a basis of C
(rho = s - 1 rows, K = 2s - 1 columns), S is a random invertible symmetric matrix
and L = B^T S B over F_2. Then L is symmetric with zero row sums and L^2 = 0, so it
is the Laplacian modulo 2 of the simple graph with adjacency matrix A = L off the
diagonal. For random distinct u, v, a, b the program compares

    Theta_L(a,b) = sum over I in V minus {u,v,a,b} of
                   det L[I+a; I+b] det L[I'+b+u; I'+a+v]        (theta_order.theta)
with
    sum over I, |I| = s - 2, of [I a w][I b w][I a v][I b u]    (in D+),

and checks Lemma H' on the same graph.

Usage: odd_graph_theta.py S SEED GRAPHS QUADS
"""
import itertools
import random
import sys

from selfdual_theta import Code, rand_selfdual, reduce_rows
from theta_order import det2, ham, theta


def main():
    s, seed, graphs, quads = map(int, sys.argv[1:5])
    rng = random.Random(seed)
    n, K, rho = 2 * s, 2 * s - 1, s - 1
    w = n - 1
    cases = ones = 0
    for _ in range(graphs):
        basis = rand_selfdual(n, rng)
        C = Code(basis, n)
        sub = reduce_rows([x for x in C.words if x and not x >> w & 1])
        assert len(sub) == rho
        B = [[x >> y & 1 for y in range(K)] for x in sub]
        while True:
            S = [[0] * rho for _ in range(rho)]
            for i in range(rho):
                for j in range(i, rho):
                    S[i][j] = S[j][i] = rng.randrange(2)
            if det2([sum(S[i][j] << j for j in range(rho)) for i in range(rho)], rho):
                break
        SB = [[sum(S[i][j] * B[j][y] for j in range(rho)) % 2 for y in range(K)] for i in range(rho)]
        L = [[sum(B[i][x] * SB[i][y] for i in range(rho)) % 2 for y in range(K)] for x in range(K)]
        assert all(L[x][y] == L[y][x] for x in range(K) for y in range(K))
        assert all(sum(row) % 2 == 0 for row in L)
        assert all(sum(L[x][z] * L[z][y] for z in range(K)) % 2 == 0 for x in range(K) for y in range(K))
        A = [[L[x][y] if x != y else 0 for y in range(K)] for x in range(K)]
        for _ in range(quads):
            u, v, a, b = rng.sample(range(K), 4)
            th = theta(L, K, u, v, a, b)
            W0 = [x for x in range(K) if x not in (u, v, a, b)]
            code_sum = 0
            for I in itertools.combinations(W0, s - 2):
                m = sum(1 << x for x in I)
                if (C.isb(m | 1 << a | 1 << w) and C.isb(m | 1 << b | 1 << w)
                        and C.isb(m | 1 << a | 1 << v) and C.isb(m | 1 << b | 1 << u)):
                    code_sum ^= 1
            assert th == code_sum, "(12.1) fails"
            rest = [x for x in range(K) if x not in (a, b)]
            nab = ham(A, range(K), u, v, a, b)
            assert (nab - th - A[a][b] * ham(A, rest, u, v)) % 2 == 0, "Lemma H' fails"
            cases += 1
            ones += th
    print(f"s = {s}, K = {K}, rank L = {rho}: {graphs} graphs, {cases} cases, (12.1) and Lemma H' "
          f"hold in all; Theta = 1 in {ones}", flush=True)


if __name__ == "__main__":
    main()
