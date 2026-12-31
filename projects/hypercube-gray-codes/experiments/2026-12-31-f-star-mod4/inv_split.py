#!/usr/bin/env python3
"""The split of Theta into tau-invariant and other index sets (2026-12-31, section 15).

Setting: simple graph G on K vertices with the involution tau that fixes 0..f-1 and exchanges
f+2i <-> f+2i+1 (m = (K-f)/2 pairs); M symmetric over F_2, tau-invariant, with the adjacency
matrix off the diagonal (M = L, the Laplacian modulo 2, except in mode "general", where the
diagonal is random); u < v fixed vertices, a = f, b = f+1, W0 = V - {u,v,a,b}; for I in W0,
I' = W0 - I and
  t(I) = det M[I+a; I+b] * det M[I'+b+u; I'+a+v],
  g(I) = det M[I+a; I+b] * det M[I'+u+v; I'+a+b]       (determinants over F_2).
Theta_inv = sum of t(I) over the tau-invariant I, G = number of I with g(I) = 1.
Q is the pair matrix, Q[r][s] = M[r][s] + M[r][tau s] for the representatives r, s = f, f+2, ...

For every graph and every pair u < v the program asserts
 (1) t(I) + t(tau I) = g(I), g(tau I) = g(I), and g(I) = 0 if tau I = I   (Proposition 15.1);
 (2) Ham(u,v) = 2 Theta_inv + G (mod 4) if m >= 2                          (Proposition 15.1);
 (3) for every tau-invariant I = I_F + pairs of P the two factorisations of Lemma 15.2;
 (4) if M^2 = 0: Q^2 = 0; if moreover m is odd and m >= 3: Phi = 0 (Lemma 15.3) and
     Theta_inv = 0 (Theorem 15.4), where Phi(x,y,x',y') is the sum over P of
     kappa(P;x) kappa(P;y) kappa(P';x') kappa(P';y').
It reports, per (m, rank M, rank Q): Theta_inv, G mod 4, Ham mod 4, and whether Phi = 0.

Usage:
  inv_split.py file PATH K f [STEP]      graphs with L^2 = 0 from a list (make_lists.sh)
  inv_split.py random K f TRIALS SEED    random graphs with L^2 = 0 (generator of fixedpairs.py)
  inv_split.py code K f CODES SEED [d4] [full]
                                         random graphs with K = 2 rank L (generator of lift_k2r.py);
                                         with "full" only those whose pair matrix has rank m/2
  inv_split.py general K f TRIALS SEED   random tau-invariant graphs, no condition on M
"""
import itertools, os, random, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', '2026-12-08-top-tier-evenness'))
from fstar_mod4 import ham_from, rank2_rows


def det2(rows, n):
    """determinant over F_2 of an n x n matrix given as n integers (bit c = column c)"""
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
    return det2([sum(M[x][y] << j for j, y in enumerate(C)) for x in R], len(R))


def analyse(A, M, K, f, st, square_zero):
    m = (K - f) // 2
    tau = list(range(K))
    for i in range(f, K, 2):
        tau[i], tau[i + 1] = i + 1, i
    for i in range(K):
        for j in range(K):
            assert M[i][j] == M[j][i] == M[tau[i]][tau[j]]
            assert i == j or M[i][j] == A[i][j]
    reps = list(range(f, K, 2))                      # representatives; reps[0] = a
    a, b = f, f + 1
    Q = [[M[r][s] ^ M[r][s + 1] for s in reps] for r in reps]
    rank = rank2_rows([sum(M[i][j] << j for j in range(K)) for i in range(K)])
    rQ = rank2_rows([sum(Q[i][j] << j for j in range(m)) for i in range(m)])
    if square_zero:
        for i in range(m):
            for j in range(m):
                assert sum(Q[i][k] & Q[k][j] for k in range(m)) % 2 == 0, "Q^2 != 0"
    # Phi and the minors kappa(P; x) = det Q[(P + alpha) - x; P], alpha = index 0
    R0 = list(range(1, m)); kap = {}; phi_nonzero = 0
    for p in range(m):
        for P in itertools.combinations(R0, p):
            kap[P] = {x: minor(Q, [r for r in (0,) + P if r != x], list(P)) for x in (0,) + P}
    phi = Counter()
    for P in kap:
        P2 = tuple(r for r in R0 if r not in P)
        k1 = [x for x, val in kap[P].items() if val]; k2 = [x for x, val in kap[P2].items() if val]
        for x in k1:
            for y in k1:
                for x2 in k2:
                    for y2 in k2:
                        phi[(x, y, x2, y2)] ^= 1
    phi_nonzero = sum(phi.values())
    if square_zero and m % 2 == 1 and m >= 3:
        assert phi_nonzero == 0, "Phi != 0 for odd m"
    for u in range(f):
        H = ham_from(A, K, u)
        for v in range(u + 1, f):
            W0 = [x for x in range(K) if x not in (u, v, a, b)]
            F0 = [x for x in range(f) if x not in (u, v)]
            idx = {x: i for i, x in enumerate(W0)}
            tval = {}; gval = {}; theta_inv = 0; G = 0
            for mask in range(1 << len(W0)):
                I = [x for x in W0 if mask >> idx[x] & 1]; I2 = [x for x in W0 if not mask >> idx[x] & 1]
                d1 = minor(M, I + [a], I + [b])
                tval[mask] = d1 & minor(M, I2 + [b, u], I2 + [a, v]) if d1 else 0
                gval[mask] = d1 & minor(M, I2 + [u, v], I2 + [a, b]) if d1 else 0
            for mask in range(1 << len(W0)):
                tm = sum(1 << idx[tau[x]] for x in W0 if mask >> idx[x] & 1)
                assert tval[mask] ^ tval[tm] == gval[mask] or tm == mask, "t(I) + t(tau I) != g(I)"
                assert gval[mask] == gval[tm], "g not invariant"
                if tm == mask:
                    assert gval[mask] == 0, "g != 0 on an invariant set"
                    theta_inv ^= tval[mask]
                    # Lemma 15.2
                    IF = [x for x in F0 if mask >> idx[x] & 1]; IF2 = [x for x in F0 if x not in IF]
                    P = tuple(j for j in R0 if mask >> idx[reps[j]] & 1)
                    P2 = tuple(j for j in R0 if j not in P)
                    I = [x for x in W0 if mask >> idx[x] & 1]; I2 = [x for x in W0 if x not in I]
                    s1 = 0
                    for x, kx in kap[P].items():
                        if kx:
                            for y, ky in kap[P].items():
                                if ky:
                                    s1 ^= minor(M, IF + [reps[x]], IF + [b if y == 0 else reps[y]])
                    assert s1 == minor(M, I + [a], I + [b]), "Lemma 15.2, first minor"
                    s2 = 0
                    for x, kx in kap[P2].items():
                        if kx:
                            for y, ky in kap[P2].items():
                                if ky:
                                    s2 ^= minor(M, IF2 + [u, b if x == 0 else reps[x]], IF2 + [v, reps[y]])
                    assert s2 == minor(M, I2 + [b, u], I2 + [a, v]), "Lemma 15.2, second minor"
                G += gval[mask]
            if m >= 2:
                assert (H[v] - 2 * theta_inv - G) % 4 == 0, "Ham != 2 Theta_inv + G (mod 4)"
            if square_zero and m % 2 == 1 and m >= 3:
                assert theta_inv == 0, "Theta_inv != 0 for odd m"
            st[('m', m, 'rank', rank, 'rank Q', rQ, 'Phi = 0', phi_nonzero == 0,
                'Theta_inv', theta_inv, 'G mod 4', G % 4, 'Ham mod 4', H[v] % 4)] += 1


def main():
    st = Counter(); mode = sys.argv[1]
    if mode == 'file':
        path, K, f = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
        step = int(sys.argv[5]) if len(sys.argv) > 5 else 1
        n = 0
        for i, line in enumerate(open(path)):
            if i % step:
                continue
            rows = [int(x, 16) for x in line.split()[1:]]
            A = [[rows[x] >> y & 1 for y in range(K)] for x in range(K)]
            M = [[A[x][y] if x != y else sum(A[x]) % 2 for y in range(K)] for x in range(K)]
            analyse(A, M, K, f, st, True); n += 1
        print('graphs analysed', n, 'from', os.path.basename(path), 'step', step)
    elif mode == 'random':
        from fixedpairs import gen
        K, f, trials, seed = map(int, sys.argv[2:6]); random.seed(seed)
        for _ in range(trials):
            rows, p = gen(K, f, K // 2)
            A = [[1 if y != x and rows[x] >> y & 1 else 0 for y in range(K)] for x in range(K)]
            M = [[A[x][y] if x != y else sum(A[x]) % 2 for y in range(K)] for x in range(K)]
            analyse(A, M, K, f, st, True)
        print('random graphs with L^2 = 0:', trials, 'K', K, 'f', f, 'seed', seed)
    elif mode == 'code':
        from lift_k2r import gen_code, rand_S
        K, f, codes, seed = map(int, sys.argv[2:6]); d4 = 'd4' in sys.argv[6:]; full = 'full' in sys.argv[6:]
        random.seed(seed); r = K // 2; n = 0; rejected = 0; m = (K - f) // 2
        while n < codes:
            got = gen_code(K, f, d4)
            if got is None:
                sys.exit('the generator found no code')
            B, act, tau = got
            S = rand_S(act)
            M =[[sum(B[i][x] * S[i][j] * B[j][y] for i in range(r) for j in range(r)) % 2
                  for y in range(K)] for x in range(K)]
            if full:                                 # keep only pair matrices of rank m/2
                Q = [sum((M[x][y] ^ M[x][y + 1]) << j for j, y in enumerate(range(f, K, 2))) for x in range(f, K, 2)]
                if 2 * rank2_rows(Q) != m:
                    rejected += 1
                    continue
            A = [[M[x][y] if x != y else 0 for y in range(K)] for x in range(K)]
            for x in range(K):
                assert M[x][x] == sum(A[x]) % 2
            analyse(A, M, K, f, st, True); n += 1
        tail = ['only pair matrices of rank m/2; candidates rejected: %d' % rejected] if full else []
        print('random graphs with K = 2 rank L:', codes, 'K', K, 'f', f, 'seed', seed, 'd4' if d4 else '', *tail)
    elif mode == 'general':
        K, f, trials, seed = map(int, sys.argv[2:6]); rng = random.Random(seed)
        tau = list(range(K))
        for i in range(f, K, 2):
            tau[i], tau[i + 1] = i + 1, i
        for _ in range(trials):
            p = rng.choice([0.4, 0.6, 0.8]); A = [[0] * K for _ in range(K)]
            for x in range(K):
                for y in range(x + 1, K):
                    tx, ty = sorted((tau[x], tau[y]))
                    if (tx, ty) < (x, y):
                        continue
                    A[x][y] = A[y][x] = A[tx][ty] = A[ty][tx] = int(rng.random() < p)
            M = [row[:] for row in A]
            for x in range(K):
                if tau[x] >= x:
                    M[x][x] = M[tau[x]][tau[x]] = rng.randrange(2)
            analyse(A, M, K, f, st, False)
        print('random tau-invariant graphs, random diagonal:', trials, 'K', K, 'f', f, 'seed', seed)
    else:
        sys.exit(__doc__)
    for k, c in sorted(st.items(), key=str):
        print(k, c)
    print('all assertions passed')


if __name__ == '__main__':
    main()
