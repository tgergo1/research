#!/usr/bin/env python3
"""Checks of Lemma H, Lemma H' and Theorem H (attempt record, section 11).

Part 1 (Lemma H'): for random simple graphs G on K vertices, random diagonals and
distinct vertices u, v, a, b, with M = (adjacency matrix) + (diagonal) over F_2:

    N(a<b) = Theta_M(a,b) + A_ab * Ham_{G-a-b}(u,v)   (mod 2),

where N(a<b) is the number of Hamiltonian u-v paths in which a comes before b and

    Theta_M(a,b) = sum over I subset of W0 = V minus {u,v,a,b} of
                   det M[I+a; I+b] * det M[I'+b+u; I'+a+v],   I' = W0 minus I.

Part 2 (Lemma H, Theorem H): for random graphs with an involutive automorphism tau
(f fixed vertices, m moved pairs), fixed u != v and a moved vertex a:

    Ham(u,v) = 2 N(a < tau a),
    Ham(u,v) = 2 Theta_M(a, tau a) + 2 A_{a,tau a} Ham_{G-a-tau a}(u,v)   (mod 4),
    Ham(u,v) = 2 Theta_M(a, tau a)   (mod 4)   if m >= 2.

No hypothesis on the Laplacian is used.

Usage: theta_order.py SEED
"""
import itertools
import random
import sys


def det2(rows, n):
    """Determinant over F_2 of an n x n matrix given as row bitmasks."""
    rows = list(rows)
    for c in range(n):
        p = next((i for i in range(c, n) if rows[i] >> c & 1), None)
        if p is None:
            return 0
        rows[c], rows[p] = rows[p], rows[c]
        for i in range(c + 1, n):
            if rows[i] >> c & 1:
                rows[i] ^= rows[c]
    return 1


def minor(M, R, C):
    return det2([sum((M[x][y] & 1) << j for j, y in enumerate(C)) for x in R], len(R))


def theta(M, K, u, v, a, b):
    W0 = [x for x in range(K) if x not in (u, v, a, b)]
    tot = 0
    for k in range(len(W0) + 1):
        for I in itertools.combinations(W0, k):
            I = list(I)
            J = [x for x in W0 if x not in I]
            if minor(M, I + [a], I + [b]) and minor(M, J + [b, u], J + [a, v]):
                tot ^= 1
    return tot


def ham(A, verts, u, v, a=None, b=None):
    """Number of Hamiltonian u-v paths of the induced subgraph on verts; if a, b are
    given, only the paths in which a comes before b are counted."""
    verts = list(verts)
    pos = {x: i for i, x in enumerate(verts)}
    n = len(verts)
    nb = {x: [y for y in verts if A[x][y]] for x in verts}
    dp = {(1 << pos[u], u): 1}
    for _ in range(n - 1):
        nd = {}
        for (S, x), c in dp.items():
            for y in nb[x]:
                if S >> pos[y] & 1:
                    continue
                if a is not None and y == b and not S >> pos[a] & 1:
                    continue
                key = (S | 1 << pos[y], y)
                nd[key] = nd.get(key, 0) + c
        dp = nd
    return dp.get(((1 << n) - 1, v), 0)


def part1(rng, K, graphs, quads):
    n = 0
    for _ in range(graphs):
        p = rng.choice([0.3, 0.5, 0.7])
        A = [[0] * K for _ in range(K)]
        for x in range(K):
            for y in range(x + 1, K):
                A[x][y] = A[y][x] = int(rng.random() < p)
        M = [row[:] for row in A]
        for x in range(K):
            M[x][x] = rng.randrange(2)
        for _ in range(quads):
            u, v, a, b = rng.sample(range(K), 4)
            nab = ham(A, range(K), u, v, a, b)
            rest = [x for x in range(K) if x not in (a, b)]
            corr = A[a][b] * ham(A, rest, u, v)
            assert (nab - theta(M, K, u, v, a, b) - corr) % 2 == 0, (A, M, u, v, a, b)
            n += 1
    return n


def part2(rng, f, m, graphs):
    K = f + 2 * m
    tau = list(range(f)) + [x ^ 1 if f % 2 == 0 else ((x - f) ^ 1) + f for x in range(f, K)]
    assert all(tau[tau[x]] == x for x in range(K))
    n = 0
    hist = {}
    for _ in range(graphs):
        p = rng.choice([0.4, 0.6, 0.8])
        A = [[0] * K for _ in range(K)]
        for x in range(K):
            for y in range(x + 1, K):
                tx, ty = sorted((tau[x], tau[y]))
                if (tx, ty) < (x, y):
                    continue
                e = int(rng.random() < p)
                A[x][y] = A[y][x] = A[tx][ty] = A[ty][tx] = e
        M = [row[:] for row in A]
        for x in range(K):
            M[x][x] = rng.randrange(2)
        for u in range(f):
            for v in range(u + 1, f):
                H = ham(A, range(K), u, v)
                for a in range(f, K):
                    b = tau[a]
                    assert H == 2 * ham(A, range(K), u, v, a, b)
                    rest = [x for x in range(K) if x not in (a, b)]
                    corr = A[a][b] * ham(A, rest, u, v)
                    th = theta(M, K, u, v, a, b)
                    assert (H - 2 * th - 2 * corr) % 4 == 0
                    if m >= 2:
                        assert corr % 2 == 0 and (H - 2 * th) % 4 == 0
                    n += 1
                hist[H % 4] = hist.get(H % 4, 0) + 1
    return n, hist


def main():
    seed = int(sys.argv[1])
    rng = random.Random(seed)
    for K, graphs, quads in [(5, 300, 20), (6, 300, 20), (7, 200, 20), (8, 100, 20), (9, 40, 10)]:
        n = part1(rng, K, graphs, quads)
        print(f"Lemma H': K = {K}: {n} cases (random graph, random diagonal, random u, v, a, b), all hold")
    for f, m, graphs in [(2, 1, 100), (3, 1, 100), (2, 2, 200), (3, 2, 200), (2, 3, 100), (3, 3, 60), (4, 2, 100), (2, 4, 30)]:
        n, hist = part2(rng, f, m, graphs)
        print(f"Lemma H, Theorem H: {f} fixed vertices, {m} moved pairs: {n} cases, all hold; "
              f"Ham(u,v) mod 4 over pairs u, v: {dict(sorted(hist.items()))}")


if __name__ == "__main__":
    main()
