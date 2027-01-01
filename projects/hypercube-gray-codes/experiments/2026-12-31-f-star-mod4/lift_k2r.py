#!/usr/bin/env python3
"""Factorised integer lifts for the case K = 2 rank L of Conjecture F* (2026-12-31, section 10).

Setting: C is a self-dual binary code of length K = 2r, invariant under the involution tau that
fixes 0..f-1 and exchanges f+2i <-> f+2i+1 (m = (K-f)/2 pairs). B is an r x K basis matrix of C
whose rows are permuted by tau (row i goes to row act[i]); S is a symmetric r x r matrix,
invertible over F_2 and invariant under act. Then L = B^T S B (mod 2) is the Laplacian modulo 2 of
a graph with L^2 = 0, rank r, invariant under tau, and every such graph arises this way.

Lifts: Bt is an integer matrix with Bt = B (mod 2). "tau" lift: rows permuted by tau exactly as in
B; "free" lift: random. St = S (0/1 entries). N = Bt^T St Bt.

For every generated code, lift and pair u < v of fixed vertices the program computes
  P    = sum over I in W = V - {u,v} of det N[I] * det N[I'u; I'v]   (exact integers),
  Phi  = the r x r integer matrix with P = det St * <adj St, Phi> (Cauchy-Binet; levels |I| = r-1, r),
  psi  = Phi_aa / 2 on the diagonal and (Phi_ab + Phi_ba) / 2 above it, modulo 2,
and checks (assertions):
  (a) Phi_aa and Phi_ab + Phi_ba are even, and P = 2 <S^{-1}, psi> (mod 4);
  (b) for the tau lift: psi is invariant under act, and P = Ham(u, v) (mod 4)   (Lemma 9).
It records: Ham(u,v) mod 4, P mod 4 for the free lift, whether psi = 0, and whether psi vanishes
on the index pairs {a, b} with {act a, act b} = {a, b} (statement (10.2) of the attempt record).

Usage: lift_k2r.py K f CODES SEED [d4] [MAXPAIRS]
  d4: only codes without words of weight 2.
"""
import itertools, random, sys
from collections import Counter


def detZ(M):
    """exact integer determinant (Bareiss)"""
    n = len(M)
    if n == 0:
        return 1
    A = [list(r) for r in M]; sign = 1; prev = 1
    for i in range(n - 1):
        if A[i][i] == 0:
            sw = next((r for r in range(i + 1, n) if A[r][i] != 0), None)
            if sw is None:
                return 0
            A[i], A[sw] = A[sw], A[i]; sign = -sign
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                A[r][c] = (A[r][c] * A[i][i] - A[r][i] * A[i][c]) // prev
        prev = A[i][i]
    return sign * A[n - 1][n - 1]


def rank2(vecs):
    basis = []
    for x in vecs:
        for b in basis:
            x = min(x, x ^ b)
        if x:
            basis.append(x)
    return len(basis)


def toint(c):
    return sum(b << i for i, b in enumerate(c))


def gen_code(K, f, d4, tries=400):
    tau = list(range(f)) + [f + ((x - f) ^ 1) for x in range(f, K)]
    r = K // 2
    for _ in range(tries):
        basis = []; act = []; span = {0}

        def extend(vs):
            new = set(span)
            for c in vs:
                ci = toint(c); new |= {s ^ ci for s in new}
            if len(new) != len(span) << len(vs):
                return None
            if d4 and any(bin(w).count("1") == 2 for w in new):
                return None
            return new
        for _ in range(3000):
            if len(basis) == r:
                break
            c = [random.getrandbits(1) for _ in range(K)]
            if random.random() < 0.5:
                c = [c[x] & c[tau[x]] if x >= f else c[x] for x in range(K)]
            tc = [c[tau[x]] for x in range(K)]
            if sum(c) % 2 or (d4 and sum(c) < 4):
                continue
            dot = lambda a, b: sum(x & y for x, y in zip(a, b)) % 2
            if any(dot(c, b) for b in basis):
                continue
            if tc == c:
                nw = extend([c])
                if nw is None:
                    continue
                basis.append(c); act.append(len(basis) - 1); span = nw
            else:
                if dot(c, tc) or any(dot(tc, b) for b in basis) or len(basis) + 2 > r:
                    continue
                nw = extend([c, tc])
                if nw is None:
                    continue
                basis += [c, tc]; n = len(basis); act += [n - 1, n - 2]; span = nw
        if len(basis) == r:
            return basis, act, tau
    return None


def lift(B, act, tau, mode):
    r, K = len(B), len(B[0]); Bt = [list(row) for row in B]
    for i in range(r):
        if mode == 'free':
            Bt[i] = [B[i][x] + 2 * random.getrandbits(1) for x in range(K)]
        elif act[i] == i:
            d = [random.getrandbits(1) for _ in range(K)]
            d = [max(d[x], d[tau[x]]) for x in range(K)]
            Bt[i] = [B[i][x] + 2 * d[x] for x in range(K)]
        elif act[i] > i:
            Bt[i] = [B[i][x] + 2 * random.getrandbits(1) for x in range(K)]
            Bt[act[i]] = [Bt[i][tau[x]] for x in range(K)]
    return Bt


def inv2(S):
    n = len(S); A = [list(S[i]) + [int(i == j) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next((i for i in range(c, n) if A[i][c] % 2), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        for i in range(n):
            if i != c and A[i][c] % 2:
                A[i] = [(x + y) % 2 for x, y in zip(A[i], A[c])]
    return [[A[i][n + j] % 2 for j in range(n)] for i in range(n)]


def rand_S(act):
    r = len(act)
    while True:
        S = [[0] * r for _ in range(r)]
        for i in range(r):
            for j in range(i, r):
                if random.getrandbits(1):
                    for (a, b) in {(i, j), (j, i), (act[i], act[j]), (act[j], act[i])}:
                        S[a][b] = 1
        if inv2(S) is not None:
            return S


def ham_mod4(A, K, u, v):
    """number of Hamiltonian u-v paths modulo 4 (bitmask DP)"""
    nb = [sum(1 << y for y in range(K) if A[x][y]) for x in range(K)]
    dp = {(1 << u, u): 1}
    for _ in range(K - 1):
        nd = {}
        for (S, x), c in dp.items():
            m = nb[x] & ~S
            while m:
                y = (m & -m).bit_length() - 1; m &= m - 1
                k = (S | 1 << y, y); nd[k] = (nd.get(k, 0) + c) % 4
        dp = nd
    return dp.get(((1 << K) - 1, v), 0)


def cols(Bt, cs, drop=None):
    rows = [a for a in range(len(Bt)) if a != drop]
    return [[Bt[a][x] for x in cs] for a in rows]


def omega(Bt, cs):
    return [(-1) ** a * detZ(cols(Bt, cs, a)) for a in range(len(Bt))]


def phi(Bt, u, v):
    r, K = len(Bt), len(Bt[0])
    W = [x for x in range(K) if x not in (u, v)]
    Phi = [[0] * r for _ in range(r)]
    for I in itertools.combinations(W, r):
        dI = detZ(cols(Bt, list(I)))
        if dI == 0:
            continue
        Ip = [x for x in W if x not in I]
        wu, wv = omega(Bt, Ip + [u]), omega(Bt, Ip + [v])
        for a in range(r):
            for b in range(r):
                Phi[a][b] += dI * dI * wu[a] * wv[b]
    for I in itertools.combinations(W, r - 1):
        Ip = [x for x in W if x not in I]
        c = detZ(cols(Bt, Ip + [u])) * detZ(cols(Bt, Ip + [v]))
        if c == 0:
            continue
        w = omega(Bt, list(I))
        for a in range(r):
            for b in range(r):
                Phi[a][b] += c * w[a] * w[b]
    return Phi


def P_direct(N, K, u, v):
    W = [x for x in range(K) if x not in (u, v)]; r = K // 2; tot = 0
    for k in (r - 1, r):
        for I in itertools.combinations(W, k):
            a = detZ([[N[i][j] for j in I] for i in I])
            if a:
                Ip = [x for x in W if x not in I]
                tot += a * detZ([[N[i][j] for j in Ip + [v]] for i in Ip + [u]])
    return tot


def main():
    K, f, T, seed = map(int, sys.argv[1:5]); random.seed(seed)
    d4 = 'd4' in sys.argv[5:]
    maxpairs = int(sys.argv[6]) if len(sys.argv) > 6 else 10 ** 9
    r = K // 2; m = (K - f) // 2; st = Counter(); codes = 0
    for t in range(T):
        g = gen_code(K, f, d4)
        if g is None:
            st['code generation failed'] += 1; continue
        B, act, tau = g; codes += 1
        span = {0}
        for c in B:
            ci = toint(c); span |= {s ^ ci for s in span}
        A4 = sum(1 for w in span if bin(w).count("1") == 4)
        A2 = sum(1 for w in span if bin(w).count("1") == 2)
        S = rand_S(act); Si = inv2(S)
        Lm = [[sum(B[a][x] * S[a][b] * B[b][y] for a in range(r) for b in range(r)) % 2
               for y in range(K)] for x in range(K)]
        Adj = [[Lm[x][y] if x != y else 0 for y in range(K)] for x in range(K)]
        pairs = [(u, v) for u in range(f) for v in range(u + 1, f)][:maxpairs]
        lifts = {mode: lift(B, act, tau, mode) for mode in ('tau', 'free')}
        for (u, v) in pairs:
            H = ham_mod4(Adj, K, u, v)
            for mode, Bt in lifts.items():
                N = [[sum(Bt[a][x] * S[a][b] * Bt[b][y] for a in range(r) for b in range(r))
                      for y in range(K)] for x in range(K)]
                P = P_direct(N, K, u, v)
                Ph = phi(Bt, u, v)
                assert all(Ph[a][a] % 2 == 0 for a in range(r))
                assert all((Ph[a][b] + Ph[b][a]) % 2 == 0 for a in range(r) for b in range(r))
                psi = [[(Ph[a][a] // 2 if a == b else (Ph[a][b] + Ph[b][a]) // 2) % 2 if b >= a else 0
                        for b in range(r)] for a in range(r)]
                pair = sum(Si[a][b] * psi[a][b] for a in range(r) for b in range(a, r)) % 2
                assert P % 4 == 2 * pair, (P, pair)
                fixed = [(a, b) for a in range(r) for b in range(a, r) if {act[a], act[b]} == {a, b}]
                fix0 = all(psi[a][b] == 0 for (a, b) in fixed)
                if mode == 'tau':
                    assert all(psi[a][b] == psi[min(act[a], act[b])][max(act[a], act[b])]
                               for a in range(r) for b in range(a, r))
                    assert P % 4 == H, (P, H)
                st[('A2', A2, 'A4', A4, 'Ham%4', H, 'lift', mode, 'P%4', P % 4,
                    'psi=0', all(psi[a][b] == 0 for a in range(r) for b in range(r)),
                    'psi=0 on fixed index pairs', fix0)] += 1
    print('K', K, 'f', f, 'm', m, 'codes', codes, 'seed', seed, 'd4' if d4 else '')
    for k, c in sorted(st.items(), key=str):
        print(k, c)
    print('all assertions passed')


if __name__ == '__main__':
    main()
