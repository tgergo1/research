#!/usr/bin/env python3
"""The pair-code sum Phi of section 15 (2026-12-31).

Q is a symmetric m x m matrix over F_2 with Q^2 = 0 (the pair matrix of a graph with L^2 = 0
and an involution with m moved pairs); index 0 is the pair alpha of a, R0 = {1..m-1}. For
P in R0 and x in P + 0, kappa(P; x) = det Q[(P + 0) - x; P]; with P' = R0 - P,
  Phi(x, y, x', y') = sum over P of kappa(P;x) kappa(P;y) kappa(P';x') kappa(P';y').

The program asserts
 (a) Phi = 0 if 2 rank Q < m - 1 (every term has a minor larger than the rank);
 (b) for odd m >= 3: Phi = 0 (Lemma 15.3); and for rank Q = (m-1)/2 the two steps of its proof:
     Phi(x,y,x',y') = sum over P of c_P(0) c_P(w) c_P'(x) c_P'(y) c_P(x') c_P(y') in the
     self-dual extension E+ of the row space E of Q (new coordinate w), and the number of P
     with a given pair (c_P, c_P') and c_P(0) = c_P(w) = 1 is even;
 (c) for even m and rank Q = m/2: Phi(x,y,x',y') = Phi1(x,y;x',y') + Phi1(x',y';x,y) with
     Phi1(x,y;x',y') = sum over the information sets B of E containing 0 of
     d_B(x) d_B(y) c_B(x') c_B(y'), where c_B is the word of E equal to e_0 on B and d_B is
     the vector supported in B with Q d_B = c_B; and, for m >= 4, the number of B with a
     given word c_B is even.
It reports how many matrices have Phi != 0 (this happens for even m only).

Usage: pair_phi.py all M                every symmetric M x M matrix Q with Q^2 = 0 (M <= 6)
       pair_phi.py random M CODES SEED  random Q = N^T S N of rank floor(M/2)
"""
import itertools, random, sys
from collections import Counter


def det2(rows, n):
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


def minor(Q, R, C):
    return det2([sum((Q[x] >> y & 1) << j for j, y in enumerate(C)) for x in R], len(R))


def basis_of(rows):
    """reduced basis of the span of the integers in rows"""
    basis = []
    for x in rows:
        for b in basis:
            x = min(x, x ^ b)
        if x:
            basis.append(x)
    return basis


def span(basis):
    words = [0]
    for b in basis:
        words += [w ^ b for w in words]
    return words


def pc(x):
    return bin(x).count('1')


def phi_of(Q, m):
    R0 = list(range(1, m)); kap = {}
    for p in range(m):
        for P in itertools.combinations(R0, p):
            kap[P] = [x for x in (0,) + P if minor(Q, [r for r in (0,) + P if r != x], list(P))]
    phi = Counter()
    for P, k1 in kap.items():
        k2 = kap[tuple(r for r in R0 if r not in P)]
        for x in k1:
            for y in k1:
                for x2 in k2:
                    for y2 in k2:
                        phi[(x, y, x2, y2)] ^= 1
    return {key for key, val in phi.items() if val}


def check_odd(Q, m, phi):
    """the proof of Lemma 15.3 for rank Q = (m-1)/2: E+ on coordinates 0..m-1 and w = m"""
    k = (m - 1) // 2; E = basis_of(Q); assert len(E) == k
    full = (1 << m) - 1
    Eplus = span(E + [full | 1 << m])
    for c in Eplus:
        for d in Eplus:
            assert pc(c & d) % 2 == 0
    R0 = list(range(1, m)); phi2 = Counter(); groups = Counter()
    cw = {}
    for P in itertools.combinations(R0, k):
        mask = sum(1 << x for x in P)
        van = [c for c in Eplus if c and not c & mask]
        cw[P] = van[0] if len(van) == 1 else 0
    for P in itertools.combinations(R0, k):
        P2 = tuple(r for r in R0 if r not in P); c, c2 = cw[P], cw[P2]
        if not (c & 1 and c >> m & 1):
            continue
        assert c2 & 1 and c2 >> m & 1
        groups[(c, c2)] += 1
        s1 = [x for x in range(m) if c2 >> x & 1]; s2 = [x for x in range(m) if c >> x & 1]
        for x in s1:
            for y in s1:
                for x2 in s2:
                    for y2 in s2:
                        phi2[(x, y, x2, y2)] ^= 1
    assert {key for key, val in phi2.items() if val} == phi, "E+ form of Phi"
    assert all(n % 2 == 0 for n in groups.values()), "odd group"


def check_even(Q, m, phi):
    """statement (c) for rank Q = m/2"""
    k = m // 2; E = basis_of(Q); assert len(E) == k
    words = span(E); phi1 = Counter(); nb = 0; fibre = Counter()
    for P in itertools.combinations(range(1, m), k - 1):
        B = (0,) + P; mask = sum(1 << x for x in B)
        if len({w & mask for w in words}) != len(words):
            continue                                   # B is not an information set
        nb += 1
        c = next(w for w in words if w & mask == 1)
        fibre[c] += 1
        sols = [d for d in range(1 << m) if not d & ~mask
                and all((pc(Q[r] & d) & 1) == (c >> r & 1) for r in range(m))]
        assert len(sols) == 1
        d = sols[0]
        sd = [x for x in range(m) if d >> x & 1]; sc = [x for x in range(m) if c >> x & 1]
        for x in sd:
            for y in sd:
                for x2 in sc:
                    for y2 in sc:
                        phi1[(x, y, x2, y2)] ^= 1
    p1 = {key for key, val in phi1.items() if val}
    sym = p1 ^ {(x2, y2, x, y) for (x, y, x2, y2) in p1}
    assert sym == phi, "Phi = Phi1 + Phi1 transposed"
    if k >= 2:
        assert all(n % 2 == 0 for n in fibre.values()), "odd number of B with the same c_B"
    return nb


def handle(Q, m, st):
    rk = len(basis_of(Q)); phi = phi_of(Q, m)
    if 2 * rk < m - 1:
        assert not phi
    if m % 2 == 1 and m >= 3:
        assert not phi, "Phi != 0 for odd m"
        if 2 * rk == m - 1:
            check_odd(Q, m, phi)
    if m % 2 == 0 and 2 * rk == m:
        check_even(Q, m, phi)
    st[('m', m, 'rank Q', rk, 'Phi = 0', not phi)] += 1


def main():
    st = Counter(); m = int(sys.argv[2])
    if sys.argv[1] == 'all':
        pos = [(i, j) for i in range(m) for j in range(i, m)]
        for bits in range(1 << len(pos)):
            Q = [0] * m
            for t, (i, j) in enumerate(pos):
                if bits >> t & 1:
                    Q[i] |= 1 << j; Q[j] |= 1 << i
            if any(pc(Q[i] & Q[j]) & 1 for i in range(m) for j in range(i, m)):
                continue                                # Q^2 != 0
            handle(Q, m, st)
        print('all symmetric matrices with Q^2 = 0, m =', m)
    else:
        codes, seed = int(sys.argv[3]), int(sys.argv[4]); rng = random.Random(seed); k = m // 2
        n = 0
        while n < codes:
            rows = []
            for _ in range(4000):
                if len(rows) == k:
                    break
                c = rng.getrandbits(m)
                if pc(c) % 2 or any(pc(c & r) % 2 for r in rows) or len(basis_of(rows + [c])) == len(rows):
                    continue
                rows.append(c)
            if len(rows) < k:
                continue
            while True:
                S = [[0] * k for _ in range(k)]
                for i in range(k):
                    for j in range(i, k):
                        S[i][j] = S[j][i] = rng.getrandbits(1)
                if det2([sum(S[i][j] << j for j in range(k)) for i in range(k)], k):
                    break
            Q = [0] * m
            for x in range(m):
                for y in range(m):
                    if sum((rows[i] >> x & 1) & S[i][j] & (rows[j] >> y & 1)
                           for i in range(k) for j in range(k)) % 2:
                        Q[x] |= 1 << y
            assert all(pc(Q[i] & Q[j]) % 2 == 0 for i in range(m) for j in range(m))
            handle(Q, m, st); n += 1
        print('random Q = N^T S N of rank', k, 'm =', m, 'codes', codes, 'seed', seed)
    for key, c in sorted(st.items(), key=str):
        print(key, c)
    print('all assertions passed')


if __name__ == '__main__':
    main()
