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
