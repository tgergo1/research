#!/usr/bin/env python3
"""Steps of Theorem 15.8 and Proposition 15.10 of the attempt record: |X_rho| over coordinate forms (2026-12-31).

C is a random self-dual code of length K = 2 rho (selfdual_theta.rand_selfdual; MIND = 4:
without words of weight 2), u != v are random coordinates, W = V - {u, v}. For a bilinear form
beta on C,
    X(beta) = {J in W : |J| = rho - 2, [J u v] = 1, beta(c_{Ju}, c_{Jv}) = 1}
(c_T: the nonzero word of C vanishing on an independent set T of rho - 1 coordinates). The
coordinate forms are sigma_x(c, c') = c(x) c'(x) and
sigma_xy(c, c') = c(x) c'(y) + c(y) c'(x), for x, y in W.

Assertions, for every code and every pair (u, v) with [J u v] = 1 for some J:
 (1) the columns of W have rank rho; Y is an information set inside W;
 (2) for every x in W:  X(sigma_x) = {J : [J u v][J u x][J v x] = 1}, its size equals the number
     of sets J' of rho - 1 coordinates outside u, v, x with [J' u][J' v][J' x] = 1, and
     |X(sigma_x)| = rho N3(x) (mod 4), N3(x) the number of minimal words of C of weight rho
     through u, v, x (none for odd rho);
 (3) for all x < y in W:  X(sigma_xy) = {J not containing x, y : [J u v][J x y] = 1}, and
     |X(sigma_xy)| = 0 (mod 4) for rho >= 4 (Lemma 15.7 applied to the code of the words
     vanishing at u, v);
 (4) for random symmetric forms sigma (matrix T in a basis of C; any rank), written as a sum of
     the forms sigma_x, sigma_xy with x, y in Y: X(sigma) is the symmetric difference of the
     sets of the summands, and with s_J the number of summands containing J,
         |X(sigma)| = sum_J s_J - 2 #{J : s_J = 2, 3 (mod 4)}   (mod 4);
 (5) for all pairs of the generators sigma_x, sigma_xy (x, y in Y): the intersection of their
     sets has the parity of the number of closed sets J in it (closed: the common zero set
     of c_{Ju}, c_{Jv} is J); for odd rho no J is closed, so every intersection is even and
     |X(sigma)| is additive modulo 4; for rho >= 4 and x != y in Y the intersection of the
     sets of sigma_x and sigma_y has the parity of the path sum
     #{J : [J x u][J u v][J v y] = 1}  (Proposition 15.10 (c));
 (6) for odd rho >= 5: |X(sigma)| = 0 (mod 4) for every sigma of (4); for even rho:
     |X(sigma)| = number of closed J in X(sigma) (mod 4).
 (7) X_{rho-1}(sigma) = {I in W : |I| = rho - 1 independent, c_I(u) = c_I(v) = 1,
     sigma(c_I, c_I) = 1} has |X_{rho-1}| = rho #{minimal words c of weight rho through u, v
     with sigma(c, c) = 1} (mod 4), which is 0 for odd rho.
Reported: residues modulo 4 of |X(sigma)|; for even rho, the number of pairs of generators
with an odd intersection, by the kind of the pair, and the parity of N3.

Usage: x_forms.py RHO SEED CODES PAIRS FORMS [MIND]
"""
import itertools
import random
import sys
from collections import Counter

from even_graph_theta import annihilator, inverse
from selfdual_theta import Code, rand_selfdual, reduce_rows, span, pc


def main():
    rho, seed, ncodes, npairs, nforms = map(int, sys.argv[1:6])
    mind = int(sys.argv[6]) if len(sys.argv) > 6 else None
    rng = random.Random(seed)
    K = 2 * rho
    full = (1 << K) - 1
    st = Counter()
    used = 0
    for _ in range(ncodes):
        basis = rand_selfdual(K, rng, mind) if mind else rand_selfdual(K, rng)
        C = Code(basis, K)
        col = C.col
        words = [w for w in span(basis) if w]

        def word_of(lam):
            w = 0
            for i in range(rho):
                if lam >> i & 1:
                    w ^= basis[i]
            return w

        def rank_of(coords):
            return len(reduce_rows([col[x] for x in coords]))

        coeff = {word_of(lam): lam for lam in range(1 << rho)}

        # minimal words of weight rho: the zero set has rank rho - 1
        half = [w for w in words if pc(w) == rho
                and rank_of([x for x in range(K) if not w >> x & 1]) == rho - 1]
        allpairs = list(itertools.combinations(range(K), 2))
        rng.shuffle(allpairs)
        for u, v in allpairs[:npairs]:
            W = [x for x in range(K) if x not in (u, v)]
            # the sets J with [J u v] = 1, with the words c_{Ju}, c_{Jv}
            Js = []
            for J in itertools.combinations(W, rho - 2):
                mk = sum(1 << x for x in J)
                if C.isb(mk | 1 << u | 1 << v):
                    cj = [col[x] for x in J]
                    lam = annihilator(cj + [col[u]], rho)
                    mu = annihilator(cj + [col[v]], rho)
                    Js.append((mk, word_of(lam), word_of(mu), lam, mu))
            if not Js:
                st[("pairs (u, v) with equal columns", True)] += 1
                continue
            used += 1
            n = len(Js)
            closed = sum(1 << i for i, (mk, c, c2, _, _) in enumerate(Js)
                         if pc(full & ~(c | c2)) == rho - 2)
            if rho % 2:
                assert closed == 0
            # (1)
            assert rank_of(W) == rho
            Y = []
            for x in W:
                if rank_of(Y + [x]) == len(Y) + 1:
                    Y.append(x)
            assert len(Y) == rho
            mu_ = {x: sum(1 << i for i, e in enumerate(Js) if e[1] >> x & 1) for x in W}
            mv_ = {x: sum(1 << i for i, e in enumerate(Js) if e[2] >> x & 1) for x in W}
            inJ = {x: sum(1 << i for i, e in enumerate(Js) if e[0] >> x & 1) for x in W}
            isbxy = {}
            # (2)
            A = {}
            for x in W:
                A[x] = mu_[x] & mv_[x]
                direct = sum(1 << i for i, e in enumerate(Js) if not e[0] >> x & 1
                             and C.isb(e[0] | 1 << u | 1 << x) and C.isb(e[0] | 1 << v | 1 << x))
                assert A[x] == direct
                rest = [z for z in W if z != x]
                star = 0
                for J2 in itertools.combinations(rest, rho - 1):
                    mk = sum(1 << z for z in J2)
                    if C.isb(mk | 1 << u) and C.isb(mk | 1 << v) and C.isb(mk | 1 << x):
                        star += 1
                assert star == pc(A[x])
                n3 = sum(1 for w in half if w >> u & 1 and w >> v & 1 and w >> x & 1)
                assert (pc(A[x]) - rho * n3) % 4 == 0
                if rho % 2 == 0:
                    st[("N3 is odd", n3 % 2 == 1)] += 1
            # (3)
            Axy = {}
            for x, y in itertools.combinations(W, 2):
                s = (mu_[x] & mv_[y]) ^ (mu_[y] & mv_[x])
                direct = sum(1 << i for i, e in enumerate(Js) if not e[0] >> x & 1 and not e[0] >> y & 1
                             and C.isb(e[0] | 1 << x | 1 << y))
                assert s == direct
                if rho >= 4:
                    assert pc(s) % 4 == 0, "|X(sigma_xy)| is not divisible by 4"
                Axy[(x, y)] = s
            # (5) pairs of generators
            gens = [("x", (x,), A[x]) for x in Y] + \
                   [("xy", (x, y), Axy[(min(x, y), max(x, y))]) for x, y in itertools.combinations(Y, 2)]
            for (k1, p1, g1), (k2, p2, g2) in itertools.combinations(gens, 2):
                inter = g1 & g2
                assert (pc(inter) - pc(inter & closed)) % 2 == 0
                if k1 == "x" and k2 == "x" and rho >= 4:
                    assert (pc(inter) - pc(mu_[p1[0]] & mv_[p2[0]])) % 2 == 0
                    assert (pc(inter) - pc(mu_[p2[0]] & mv_[p1[0]])) % 2 == 0
                if rho % 2:
                    assert pc(inter) % 2 == 0
                else:
                    kind = k1 + "," + k2 + (" sharing a coordinate" if set(p1) & set(p2) else "")
                    st[("odd intersection", kind, pc(inter) % 2 == 1)] += 1
            # (4), (6), (7)
            BY = [[basis[i] >> x & 1 for x in Y] for i in range(rho)]
            BYinv = inverse(BY, rho)
            assert BYinv
            for _f in range(nforms):
                T = [[0] * rho for _ in range(rho)]
                for i in range(rho):
                    for j in range(i, rho):
                        T[i][j] = T[j][i] = rng.randrange(2)
                trow = [sum(T[i][j] << j for j in range(rho)) for i in range(rho)]

                def sigma(lam, mu):
                    t = 0
                    for i in range(rho):
                        if lam >> i & 1:
                            t ^= pc(trow[i] & mu) & 1
                    return t

                X = sum(1 << i for i, e in enumerate(Js) if sigma(e[3], e[4]))
                # coefficient matrix on Y: a = BY^{-1} T BY^{-T}
                M1 = [[sum(BYinv[i][k] * T[k][j] for k in range(rho)) % 2 for j in range(rho)] for i in range(rho)]
                a = [[sum(M1[i][k] * BYinv[j][k] for k in range(rho)) % 2 for j in range(rho)] for i in range(rho)]
                assert all(a[i][j] == a[j][i] for i in range(rho) for j in range(rho))
                acc = 0
                for i in range(rho):
                    if a[i][i]:
                        acc ^= A[Y[i]]
                    for j in range(i + 1, rho):
                        if a[i][j]:
                            acc ^= Axy[(min(Y[i], Y[j]), max(Y[i], Y[j]))]
                assert acc == X, "X(sigma) is not the symmetric difference of the generator sets"
                tot = 0
                high = 0
                for idx, e in enumerate(Js):
                    cy = [e[1] >> x & 1 for x in Y]
                    cy2 = [e[2] >> x & 1 for x in Y]
                    s = sum(a[i][j] * cy[i] * cy2[j] for i in range(rho) for j in range(rho))
                    assert s % 2 == (X >> idx & 1)
                    tot += s
                    high += s % 4 >= 2
                assert (pc(X) - tot + 2 * high) % 4 == 0
                if rho % 2:
                    assert high % 2 == 0
                    if rho >= 5:
                        assert tot % 4 == 0
                        assert pc(X) % 4 == 0, "|X_rho| is not divisible by 4"
                else:
                    assert (pc(X) - pc(X & closed)) % 4 == 0
                st[("|X_rho(sigma)| mod 4", pc(X) % 4)] += 1
                # (7)
                cnt = 0
                for I in itertools.combinations(W, rho - 1):
                    lam = annihilator([col[x] for x in I], rho)
                    if lam and sigma(lam, lam):
                        c = word_of(lam)
                        if c >> u & 1 and c >> v & 1:
                            cnt += 1
                nh = 0
                for w in half:
                    if w >> u & 1 and w >> v & 1:
                        nh += sigma(coeff[w], coeff[w])
                assert (cnt - rho * nh) % 4 == 0
                if rho % 2:
                    assert nh == 0 and cnt % 4 == 0
                st[("|X_{rho-1}(sigma)| mod 4", cnt % 4)] += 1
    print(f"rho = {rho}, K = {K}, {ncodes} codes, {used} pairs (u, v) with unequal columns, "
          f"{nforms} forms per pair, seed {seed}, "
          f"{'no words of weight < ' + str(mind) if mind else 'any code'}")
    for key, c in sorted(st.items(), key=str):
        print("  ", key, c)
    print("all assertions passed", flush=True)


if __name__ == "__main__":
    main()
