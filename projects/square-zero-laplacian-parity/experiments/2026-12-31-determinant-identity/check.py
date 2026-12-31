"""Numerical checks for background.md (2026-12-31). Usage: python3 check.py

(1) Identity over F_2, M symmetric with arbitrary diagonal, u != v, Z = V - I:
      Ham(u,v) = sum over I in V-{u,v} of det M[I] * det M[Z-v ; Z-u].
(2) Symmetric L with L^2 = 0 and row sums 0, J = I + L, P = (Ham(u,v)) over F_2:
    dimension of the space of symmetric zero-diagonal matrices P that satisfy the linear
    conditions obtained by differentiating "ham(A) = 0 for A^2 = I" and
    "ham(A) = det(A + I + C)^2 for A A^T = I" at J, and P e = 0 for the indicator e of the
    even-degree vertices (Cameron-Edmonds, Theorem 0'). A positive dimension means that
    these conditions alone do not force P = 0.
(3) B * diag(B^-1) = diag(B) for nonsingular symmetric B (used in background.md).
(4) Alternative proof of R1 (proof.md), L of rank r = floor(K/2): the partial sums of (1) over
    |I| = k, and for K = 2r the sums P_i and P_ij of Step 7, vanish.
(5) A symmetric matrix N over GF(4) with N^2 = 0 and row sums 0 and a nonzero path sum.
(6) A graph with K = 7 and L^2 = 0 for which no pair u, v satisfies any of the six conditions
    b, c in {0, e}, c = b, c = b + e of background.md.
"""
import itertools
import random
from collections import Counter

import numpy as np

random.seed(20261231)
rng = np.random.default_rng(20261231)


def echelon(M):
    M = M.copy() % 2
    piv = []
    for c in range(M.shape[1]):
        r = len(piv)
        p = [i for i in range(r, M.shape[0]) if M[i, c]]
        if not p:
            continue
        M[[r, p[0]]] = M[[p[0], r]]
        for i in range(M.shape[0]):
            if i != r and M[i, c]:
                M[i] ^= M[r]
        piv.append(c)
    return M, piv


def rank(M):
    return len(echelon(M)[1])


def det(M):
    return int(M.shape[0] == 0 or rank(M) == M.shape[0])


def kernel(M):
    E, piv = echelon(M)
    out = []
    for f in range(M.shape[1]):
        if f not in piv:
            x = np.zeros(M.shape[1], int)
            x[f] = 1
            for i, c in enumerate(piv):
                x[c] = E[i, f]
            out.append(x)
    return out


def symmetric(n):
    M = rng.integers(0, 2, (n, n))
    return np.triu(M) + np.triu(M, 1).T


def ham(M, u, v):
    """Parity of the number of Hamiltonian u-v paths, by direct enumeration."""
    W = [w for w in range(len(M)) if w not in (u, v)]
    return sum(all(M[a, b] for a, b in zip((u, *p), (*p, v)))
               for p in itertools.permutations(W)) % 2


def identity_rhs(M, u, v):
    n, s = len(M), 0
    W = [w for w in range(n) if w not in (u, v)]
    for k in range(len(W) + 1):
        for I in itertools.combinations(W, k):
            Z = [w for w in range(n) if w not in I]
            s ^= det(M[np.ix_(I, I)]) & det(
                M[np.ix_([z for z in Z if z != v], [z for z in Z if z != u])])
    return s


def square_zero(n, r):
    B = []
    while len(B) < r:
        x = rng.integers(0, 2, n)
        if x.sum() % 2 == 0 and all(x @ b % 2 == 0 for b in B) and rank(np.array(B + [x])) > len(B):
            B.append(x)
    U = np.array(B).T
    while rank(S := symmetric(r)) < r:
        pass
    L = U @ S @ U.T % 2
    assert not (L @ L % 2).any() and not (L.sum(0) % 2).any()
    return L


def free_dimension(L):
    n = len(L)
    pairs = {p: k for k, p in enumerate(itertools.combinations(range(n), 2))}
    J, rows = (L + np.eye(n, dtype=int)) % 2, []

    def add(C):  # condition: sum of C_ij P_ij = 0
        r = np.zeros(len(pairs), int)
        for i, j in itertools.permutations(range(n), 2):
            r[pairs[min(i, j), max(i, j)]] ^= C[i, j] % 2
        rows.append(r)

    unit = np.eye(n * n, dtype=int).reshape(n * n, n, n)
    for x in kernel(np.array([((L @ E + E @ L) % 2).ravel() for E in unit]).T):
        add(x.reshape(n, n))                      # tangent space of A^2 = I
    for a in range(n):
        for b in range(a, n):
            S = np.zeros((n, n), int)
            S[a, b] = S[b, a] = 1
            add(S @ J)                            # tangent space of A A^T = I
    even = (L.sum(1) - L.diagonal() + 1) % 2
    for a in range(n):
        C = np.zeros((n, n), int)
        C[a] = even
        add(C)
    return len(pairs) - rank(np.array(rows))


bad = odd = 0
for _ in range(200):
    n = random.randint(3, 7)
    M, (u, v) = symmetric(n), random.sample(range(n), 2)
    h = ham(M, u, v)
    odd += h
    bad += h != identity_rhs(M, u, v)
print(f"(1) 200 random matrices, K = 3..7: {bad} mismatches, {odd} odd counts")
for n in (6, 8):
    for r in range(1, n // 2 + 1):
        dims = Counter(free_dimension(square_zero(n, r)) for _ in range(12))
        print(f"(2) K = {n}, rank {r}: dimensions (count of samples) {dict(sorted(dims.items()))}")

# (3) For B symmetric and nonsingular over F_2: B * diag(B^-1) = diag(B) (as vectors).
bad = done = 0
while done < 200:
    B = symmetric(random.randint(2, 8))
    n = len(B)
    E, piv = echelon(np.hstack([B, np.eye(n, dtype=int)]))
    if piv[:n] != list(range(n)):
        continue
    done += 1
    bad += bool(((B @ E[:, n:].diagonal() + B.diagonal()) % 2).any())
print(f"(3) 200 random nonsingular symmetric matrices, size 2..8: {bad} mismatches")

# (4) Intermediate claims of the alternative proof, for u, v = 0, 1.
C = itertools.combinations
for K, samples in ((5, 15), (6, 15), (7, 15), (8, 15), (9, 5), (10, 5)):
    r, bad = K // 2, Counter(partial=0, P_i=0, P_ij=0)
    for _ in range(samples):
        L = square_zero(K, r)
        for k in range(K - 1):
            s = 0
            for I in C(range(2, K), k):
                T = [w for w in range(2, K) if w not in I]
                s ^= det(L[np.ix_(I, I)]) & det(L[np.ix_(T + [0], T + [1])])
            bad["partial"] += s
        if K % 2:
            continue
        E, piv = echelon(L)
        B = E[:len(piv)]                          # rows: a basis of the row space of L
        minor = {X: det(B[:, list(X)]) for X in C(range(K), r)}

        def m(T, x, y):
            X = {*T, x, y}
            return minor[tuple(sorted(X))] if len(X) == r else 0
        sets = list(C(range(2, K), r - 2))
        for i in range(K):
            bad["P_i"] += sum(m(T, 0, 1) & m(T, 0, i) & m(T, 1, i) for T in sets) % 2
        for i, j in C(range(K), 2):
            bad["P_ij"] += sum(m(T, 0, 1) & ((m(T, 1, i) & m(T, 0, j)) ^ (m(T, 1, j) & m(T, 0, i)))
                               for T in sets) % 2
    print(f"(4) K = {K}, rank {r}, {samples} samples: nonzero values {dict(bad)}")

# (5) GF(4) = {0, 1, w, w + 1} encoded as 0, 1, 2, 3; addition is XOR.
N = ((0, 3, 2, 1, 0), (3, 0, 3, 1, 1), (2, 3, 0, 2, 3), (1, 1, 2, 0, 2), (0, 1, 3, 2, 0))


def mul(a, b):
    return 0 if a == 0 or b == 0 else (a - 1 + b - 1) % 3 + 1


def xor(values):
    s = 0
    for x in values:
        s ^= x
    return s


def weight(path):
    q = 1
    for a, b in zip(path, path[1:]):
        q = mul(q, N[a][b])
    return q


R5 = range(5)
square = all(xor(mul(N[i][k], N[k][j]) for k in R5) == 0 for i in R5 for j in R5)
print("(5) GF(4) example: symmetric", all(N[i][j] == N[j][i] for i in R5 for j in R5),
      "| N^2 = 0", square, "| row sums 0", all(xor(row) == 0 for row in N),
      "| path sum between vertices 1 and 2:",
      xor(weight((0, *p, 1)) for p in itertools.permutations((2, 3, 4))))

# (6) The K = 7 example.
A = np.zeros((7, 7), int)
for edge in "01 02 03 14 15 24 26 35 36 45 46 56".split():
    i, j = map(int, edge)
    A[i, j] = A[j, i] = 1
L = (A + np.diag(A.sum(0))) % 2
hits = nonzero = 0
for u, v in C(range(7), 2):
    W = [w for w in range(7) if w not in (u, v)]
    b, c, e = A[W, u], A[W, v], (A[np.ix_(W, W)].sum(1) + 1) % 2
    hits += any(not (x % 2).any() for x in (b, c, b + e, c + e, b + c, b + c + e))
    nonzero += ham(A, u, v)
print("(6) K = 7 example: L^2 = 0", not (L @ L % 2).any(),
      f"| pairs satisfying a condition: {hits} of 21 | odd path counts: {nonzero}")
