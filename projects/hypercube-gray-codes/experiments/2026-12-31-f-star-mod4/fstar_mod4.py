#!/usr/bin/env python3
"""Checks of the modulo 4 form of the minor-product identity for Conjecture F* (2026-12-31).

Setting: simple graph G on K vertices, Laplacian L with L^2 = 0 over F_2, involution tau fixing
0..f-1 and exchanging f+2i <-> f+2i+1 (m = (K-f)/2 pairs), u != v fixed. N is the integer
matrix with the adjacency matrix off the diagonal and N_xx = L_xx in {0,1}. W = V - {u,v};
for I in W, I' = W - I, and M[I'+m] is the square matrix with rows I'+u and columns I'+v.

For every (graph, u, v) the program checks:
 (A) sum_I det N[I] det M[I'+m]  =  (-1)^K Ham(u,v) + 2 Ham_{G[F]}(u,v) c_tau   (mod 4),
     c_tau = number of directed Hamiltonian cycles of G[M] on which tau is the half turn,
     and c_tau is even when m >= 2;
 (B) for tau-invariant I: det N[I] = det N+[I] * det N-[I] (integers);
 (C) X = #{I : det_2 L[I] = det_2 L[I'u; I'v] = 1}, X_tau = its tau-invariant part:
     X_tau = #{I_F good} * n_Q with n_Q = #{P : det_2 Q[P] = det_2 Q[P^c] = 1};
     n_Q = 0 mod 4 when m >= 3; the sum over P of the invariant terms is 0 mod 4 for every I_F
     when m >= 3 and m != 4 (Lemma 3), recorded separately for m = 4;
     Ham = X (mod 4) when m >= 3 and m != 4 (Theorem 4), recorded for m = 4;
 (D) for K = 2r+1, r = rank L: X = (r+1) * #Z_r (mod 4) (Proposition 6).
It also records whether Ham = 0 (mod 4) (Conjecture F*).

Input: lines "G a_0 ... a_{K-1}" (hex adjacency rows) as written by exhaust.c with DUMP=1, or
random graphs (mode "random K f trials seed", generator of fixedpairs.py).
Mode "nosym K TRIALS SEED": random graphs with L^2 = 0 and no involution imposed; reports
Ham(u,v) mod 4 and |X| mod 4 for all pairs (to show that |X| = 0 mod 4 needs the involution).
Usage: fstar_mod4.py file PATH K f [STEP] | fstar_mod4.py random K f TRIALS SEED | fstar_mod4.py nosym K TRIALS SEED
"""
import itertools, os, random, sys
FULL = bool(os.environ.get('FULL'))
from collections import Counter

def detZ(M):
    n = len(M)
    if n == 0: return 1
    A = [list(r) for r in M]; sign = 1; prev = 1
    for i in range(n - 1):
        if A[i][i] == 0:
            sw = next((r for r in range(i + 1, n) if A[r][i] != 0), None)
            if sw is None: return 0
            A[i], A[sw] = A[sw], A[i]; sign = -sign
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                A[r][c] = (A[r][c] * A[i][i] - A[r][i] * A[i][c]) // prev
        prev = A[i][i]
    return sign * A[n - 1][n - 1]

def det2_rows(rows):
    rows = list(rows); n = len(rows)
    for c in range(n):
        p = next((i for i in range(c, n) if rows[i] >> c & 1), None)
        if p is None: return 0
        rows[c], rows[p] = rows[p], rows[c]
        for i in range(c + 1, n):
            if rows[i] >> c & 1: rows[i] ^= rows[c]
    return 1

def det2(M, R, C):
    return det2_rows([sum((M[x][y] & 1) << j for j, y in enumerate(C)) for x in R])

def rank2_rows(rows):
    basis = []
    for x in rows:
        for b in basis: x = min(x, x ^ b)
        if x: basis.append(x)
    return len(basis)

def ham_from(A, K, s, verts=None):
    """number of Hamiltonian paths from s to each t in the induced subgraph on verts"""
    verts = list(range(K)) if verts is None else list(verts)
    pos = {x: i for i, x in enumerate(verts)}; n = len(verts)
    dp = {(1 << pos[s], s): 1}
    for _ in range(n - 1):
        nd = {}
        for (S, x), c in dp.items():
            for y in verts:
                if A[x][y] and not S >> pos[y] & 1:
                    k = (S | 1 << pos[y], y); nd[k] = nd.get(k, 0) + c
        dp = nd
    out = Counter()
    for (S, x), c in dp.items(): out[x] += c
    if n == 1: out[s] = 1
    return out

def ctau(A, tau, Mv):
    if not Mv: return 0
    reps = sorted({min(a, tau[a]) for a in Mv}); m = len(reps); a0 = reps[0]; cnt = 0
    def rec(last, used, k):
        nonlocal cnt
        if k == m:
            if A[last][tau[a0]]: cnt += 1
            return
        for b in Mv:
            p = min(b, tau[b])
            if p not in used and A[last][b]: rec(b, used | {p}, k + 1)
    rec(a0, {a0}, 1)
    return cnt

def analyse(A, K, f, st):
    tau = list(range(K))
    for i in range(f, K, 2): tau[i], tau[i + 1] = i + 1, i
    for i in range(K):
        for j in range(K):
            assert A[i][j] == A[j][i] == A[tau[i]][tau[j]] and A[i][i] == 0
    d = [sum(r) for r in A]
    N = [[A[i][j] if i != j else d[i] % 2 for j in range(K)] for i in range(K)]
    for i in range(K):
        for j in range(K):
            assert sum(N[i][k] * N[k][j] for k in range(K)) % 2 == 0, "L^2 != 0"
    m = (K - f) // 2; reps = list(range(f, K, 2)); Fv = list(range(f)); Mv = list(range(f, K))
    rank = rank2_rows([sum(N[i][j] << j for j in range(K)) for i in range(K)])
    Q = [[(N[b][a] + N[b][a + 1]) % 2 for a in reps] for b in reps]
    rQ = rank2_rows([sum(Q[i][j] << j for j in range(m)) for i in range(m)])
    adm = [P for k in range(m + 1) for P in itertools.combinations(range(m), k)
           if det2(Q, P, P) and det2(Q, [x for x in range(m) if x not in P], [x for x in range(m) if x not in P])]
    nQ = len(adm)
    if m >= 3: assert nQ % 4 == 0, "n_Q"
    ct = ctau(A, tau, Mv)
    if m >= 2: assert ct % 2 == 0, "c_tau odd"
    st[('m', m, 'rank', rank, 'rankQ', rQ, 'nQ mod 4', nQ % 4)] += 1
    for u in range(f):
        H = ham_from(A, K, u)
        HF = ham_from(A, K, u, Fv)
        for v in range(u + 1, f):
            h = H[v]; hF = HF[v]
            W = [x for x in range(K) if x not in (u, v)]
            def ment(x, y):
                return N[u if x == 'm' else x][v if y == 'm' else y]
            S = 0; X = 0; Xt = 0; INV = Counter()
            for k in range(len(W) + 1):
                for I in itertools.combinations(W, k):
                    Ic = [x for x in W if x not in I]
                    a2 = det2(N, I, I); b2 = det2(N, Ic + [u], Ic + [v])
                    inv = {tau[x] for x in I} == set(I)
                    # integer determinants are needed only modulo 4 and only where both are odd,
                    # or for invariant I; elsewhere the product is 0 mod 2 and pairs up
                    if a2 and b2: X += 1; Xt += inv
                    if inv:
                        a = detZ([[N[x][y] for y in I] for x in I])
                        b = detZ([[ment(x, y) for y in Ic + ['m']] for x in Ic + ['m']])
                        IF = tuple(x for x in I if x < f)
                        INV[IF] += a * b; S += a * b
                        # (B) factorisation for invariant I
                        P = [x for x in I if x >= f and x == min(x, tau[x])]
                        IFl = list(IF)
                        Np = [[N[x][y] for y in IFl] + [2 * N[x][p] for p in P] for x in IFl] + \
                             [[N[q][y] for y in IFl] + [N[q][p] + N[q][tau[p]] for p in P] for q in P]
                        Nm = [[N[q][p] - N[q][tau[p]] for p in P] for q in P]
                        assert a == detZ(Np) * detZ(Nm), "N = N+ N-"
                    elif FULL:
                        a = detZ([[N[x][y] for y in I] for x in I])
                        b = detZ([[ment(x, y) for y in Ic + ['m']] for x in Ic + ['m']])
                        assert (a * b - a2 * b2) % 2 == 0
                        S += a * b
                    elif a2 and b2:
                        S += 1   # a*b is odd; the term of tau(I) is equal, so the pair gives 2 mod 4
            S_mod = S % 4
            assert (S_mod - ((-1) ** K * h + 2 * hF * ct)) % 4 == 0, "identity (A)"
            fgood = sum(1 for k in range(f - 1) for IF in itertools.combinations([x for x in W if x < f], k)
                        if det2(N, IF, IF) and det2(N, [x for x in W if x < f and x not in IF] + [u],
                                                    [x for x in W if x < f and x not in IF] + [v]))
            assert Xt == fgood * nQ, "X_tau"
            invbad = sum(1 for s in INV.values() if s % 4)
            if m >= 3 and m != 4: assert invbad == 0, "Lemma 3"
            if m >= 3 and m != 4: assert (h - X) % 4 == 0, "Theorem 4"
            st[('m', m, 'Ham mod 4', h % 4, 'X mod 4', X % 4, 'I_F sums nonzero mod 4', invbad)] += 1
            if K % 2 == 1 and 2 * rank + 1 == K:
                st[('K odd, r mod 4', rank % 4, 'X mod 4', X % 4)] += 1

def main():
    st = Counter()
    if sys.argv[1] == 'file':
        path, K, f = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
        step = int(sys.argv[5]) if len(sys.argv) > 5 else 1
        n = 0
        for i, line in enumerate(open(path)):
            if i % step: continue
            rows = [int(x, 16) for x in line.split()[1:]]
            A = [[rows[a] >> b & 1 for b in range(K)] for a in range(K)]
            analyse(A, K, f, st); n += 1
        print('graphs analysed', n, 'from', path, 'step', step)
    elif sys.argv[1] == 'nosym':
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                        '..', '2026-12-08-top-tier-evenness'))
        from fixedpairs import gen
        K, trials, seed = map(int, sys.argv[2:5]); random.seed(seed)
        for t in range(trials):
            rows, p = gen(K, K, K // 2)
            A = [[1 if b != a and rows[a] >> b & 1 else 0 for b in range(K)] for a in range(K)]
            N = [[A[i][j] if i != j else sum(A[i]) % 2 for j in range(K)] for i in range(K)]
            for u in range(K):
                H = ham_from(A, K, u)
                for v in range(u + 1, K):
                    W = [x for x in range(K) if x not in (u, v)]
                    X = sum(1 for k in range(len(W) + 1) for I in itertools.combinations(W, k)
                            if det2(N, I, I) and det2(N, [x for x in W if x not in I] + [u], [x for x in W if x not in I] + [v]))
                    st[('no involution', 'Ham mod 4', H[v] % 4, 'X mod 4', X % 4)] += 1
        print('random graphs without involution', trials, 'K', K, 'seed', seed)
    else:
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                        '..', '2026-12-08-top-tier-evenness'))
        from fixedpairs import gen
        K, f, trials, seed = map(int, sys.argv[2:6]); random.seed(seed)
        for t in range(trials):
            rows, p = gen(K, f, K // 2)
            A = [[1 if b != a and rows[a] >> b & 1 else 0 for b in range(K)] for a in range(K)]
            analyse(A, K, f, st)
        print('random graphs', trials, 'K', K, 'f', f, 'seed', seed)
    for k, c in sorted(st.items(), key=str): print(k, c)
    print('all assertions passed')

if __name__ == '__main__':
    main()
