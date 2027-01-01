#!/usr/bin/env python3
"""The steps of the proof of Theorem 1 of the attempt record of 2027-01-01 (rho >= 6).

C is a binary self-dual code of length 2 rho (rho even, rho >= 6), M the set of its
minimal words of weight rho, mu_{pq,rs}(d) the bordered rank indicator of bordered.py
(for pairs of points), and for a word d in {0, 1} the value of mu is the value of the
polynomial of Lemma 10 at 0: 0 for rho >= 8, and for rho = 6 the constant value of mu
on the other words of its domain. S = {u, v, x, y, z, w}; "d meets S in {..}" refers to
these six points. The tags are those of the output; in the record, (G) is Step 2, (C)
Step 3, (D) Step 4, (B1) steps (5.1) and (5.2), (B2) step (5.3), (B3) step (5.4), (B4)
steps (5.5) and (5.6), (B5) step (5.7), (B6) step (5.8) and (B7) step (5.9). Asserted for
every code and every random 6-tuple (all congruences modulo 2):

  (G)   Gamma(xy; uv) is even (four point conditions), and so are Gamma(xy; uv; z out)
        and Gamma(xy; uv; z in);
  (C)   Gamma(xy; uv; z in) + Gamma(yz; uv; x in) + Gamma(xz; uv; y in) is even, and the
        three numbers N_C with centres x, y, z are even;
  (D)   N_D = Gamma(ux; yz; v out) + Gamma(vx; yz; u out) is even;
  (B1)  T1 equals the sum of mu_{uv,xy} mu_{uv,zw} over the words meeting S in {u, v};
        that product vanishes on the words meeting S in {u, v, z, w}; the sum over
        {d : d(u) = d(v) = 1, d(x) = d(y) = 0, d(z) = d(w)} is even; so T1 is even;
  (B2)  the sum of mu_{vx,vy} mu_{vz,vw} over the words meeting S in {u} equals
        m2 + T2, where m2 is the number of d in M meeting S in {u}; the same with u and
        v exchanged (m3 + T3);
  (B3)  the sums of mu_{vx,vy} mu_{vz,vw} and of mu_{ux,uy} mu_{uz,uw} over the words
        avoiding S are congruent to m2 + T2 and to m3 + T3;
  (B4)  over the words avoiding S: the sum of mu_{uv,xy} mu_{uv,zw} is congruent to T1,
        the sum of mu_{vx,vy} mu_{uv,zw} to Gamma(zw; uv; x, y out), the sum of
        mu_{uv,xy} mu_{vz,vw} to Gamma(xy; uv; z, w out); and the sum of the two
        products of (B3) is congruent to the sum of these three;
  (B5)  N_B = m2 + m3 + Gamma(zw; uv; x, y out) + Gamma(xy; uv; z, w out);
  (B6)  Gamma(zw; uv; x, y out) = Gamma(zw; uv; x, y in), and the same for (xy; zw);
        with Omega = #{d in M : x, y, z, w in d; u, v not in d; mu_{xyzw,uv}(d) = 1}:
        Omega = Gamma(zw; uv; x, y in) + Gamma(xy; uv; z, w in), and N_B = m2 + m3 + Omega;
  (B7)  the three numbers N_B for the three ways to split {x, y, z, w} into two pairs
        are congruent to each other, their sum is even, and each is even.

Usage: chain.py RHO SEED CODES TUPLES MIND [NAMES]
"""
import random
import sys
from collections import Counter

from five_types import t_terms
from sdcode import code_list, mk, pc


class Mu:
    """mu for pairs of even sets, with the polynomial value at the words 0 and 1"""

    def __init__(self, C):
        self.C = C
        self.cache = {}
        self.const = {}

    def __call__(self, d, a, b):
        C = self.C
        assert pc(d & a) % 2 == 0 and pc(d & b) % 2 == 0
        if d in (0, C.full):
            if C.rho >= 8:
                return 0
            key = (a, b)
            if key not in self.const:               # rho = 6: the constant value on the domain
                self.const[key] = next(C.mu(e, a, b) for e in C.words
                                       if e not in (0, C.full) and pc(e & a) % 2 == 0 and pc(e & b) % 2 == 0)
            return self.const[key]
        key = (d, a, b)
        if key not in self.cache:
            self.cache[key] = C.mu(d, a, b)
        return self.cache[key]


def check(C, tup, stat):
    u, v, x, y, z, w = tup
    S = mk(*tup)
    M = set(C.minimal())
    mu = Mu(C)
    uv, xy, zw = mk(u, v), mk(x, y), mk(z, w)
    vx, vy, vz, vw = mk(v, x), mk(v, y), mk(v, z), mk(v, w)
    ux, uy, uz, uw = mk(u, x), mk(u, y), mk(u, z), mk(u, w)
    meet = {}
    for d in C.words:
        meet.setdefault(d & S, []).append(d)
    at = lambda *pts: meet.get(mk(*pts), [])

    # (G)
    assert C.gamma(x, y, u, v) % 2 == 0, "G"
    assert C.gamma(x, y, u, v, out=(z,)) % 2 == 0 and C.gamma(x, y, u, v, ins=(z,)) % 2 == 0, "G"
    # (C)
    g3 = C.gamma(x, y, u, v, ins=(z,)) + C.gamma(y, z, u, v, ins=(x,)) + C.gamma(x, z, u, v, ins=(y,))
    assert g3 % 2 == 0, "C"
    for c, p, q in ((x, y, z), (y, x, z), (z, x, y)):
        assert C.jsum((u, v, x, y, z), [(u, v), (c, p), (c, q)]) % 2 == 0, "C"
    # (D)
    ND = C.jsum((u, v, x, y, z), [(u, v), (u, x), (v, x), (y, z)])
    gD = C.gamma(u, x, y, z, out=(v,)) + C.gamma(v, x, y, z, out=(u,))
    assert (ND - gD) % 2 == 0 and ND % 2 == 0, "D"
    # (B1)
    T0, T1, T2, T3 = t_terms(C, u, v, x, y, z, w)
    assert T0 == 0
    assert sum(mu(d, uv, xy) * mu(d, uv, zw) for d in at(u, v)) == T1, "B1"
    assert all(mu(d, uv, xy) * mu(d, uv, zw) == 0 for d in at(u, v, z, w)), "B1"
    assert T1 % 2 == 0, "B1"
    # (B2)
    m2 = sum(1 for d in at(u) if d in M)
    m3 = sum(1 for d in at(v) if d in M)
    s2 = sum(mu(d, vx, vy) * mu(d, vz, vw) for d in at(u))
    s3 = sum(mu(d, ux, uy) * mu(d, uz, uw) for d in at(v))
    assert s2 == m2 + T2 and s3 == m3 + T3, "B2"
    # (B3), (B4)
    R = at()
    rv = sum(mu(d, vx, vy) * mu(d, vz, vw) for d in R)
    ru = sum(mu(d, ux, uy) * mu(d, uz, uw) for d in R)
    assert (rv - s2) % 2 == 0 and (ru - s3) % 2 == 0, "B3"
    g_zw = C.gamma(z, w, u, v, out=(x, y))
    g_xy = C.gamma(x, y, u, v, out=(z, w))
    r1 = sum(mu(d, uv, xy) * mu(d, uv, zw) for d in R)
    r2 = sum(mu(d, vx, vy) * mu(d, uv, zw) for d in R)
    r3 = sum(mu(d, uv, xy) * mu(d, vz, vw) for d in R)
    assert (r1 - T1) % 2 == 0 and (r2 - g_zw) % 2 == 0 and (r3 - g_xy) % 2 == 0, "B4"
    assert (rv + ru - r1 - r2 - r3) % 2 == 0, "B4"
    # (B5)
    NB = C.jsum(tup, [(u, v), (x, y), (z, w)])
    assert (NB - (m2 + m3 + g_zw + g_xy)) % 2 == 0, "B5"
    # (B6)
    gi_zw = C.gamma(z, w, u, v, ins=(x, y))
    gi_xy = C.gamma(x, y, u, v, ins=(z, w))
    assert (g_zw - gi_zw) % 2 == 0 and (g_xy - gi_xy) % 2 == 0, "B6"
    omega = sum(mu(d, mk(x, y, z, w), uv) for d in at(x, y, z, w) if d in M)
    assert (omega - gi_zw - gi_xy) % 2 == 0 and (NB - (m2 + m3 + omega)) % 2 == 0, "B6"
    # (B7)
    NB2 = C.jsum(tup, [(u, v), (x, z), (y, w)])
    NB3 = C.jsum(tup, [(u, v), (x, w), (y, z)])
    assert NB % 2 == NB2 % 2 == NB3 % 2 and (NB + NB2 + NB3) % 2 == 0 and NB % 2 == 0, "B7"
    stat["tuples"] += 1
    for key, val in (("T2", T2), ("m2", m2), ("m2+m3", m2 + m3), ("Gamma(zw;uv;xy out)", g_zw),
                     ("Omega", omega), ("sum over R(S) of mu_{vx,vy} mu_{vz,vw}", rv)):
        stat[key + " odd"] += val % 2


def main():
    rho, seed, ncodes, ntup, mind = (int(a) for a in sys.argv[1:6])
    names = sys.argv[6].split(",") if len(sys.argv) > 6 else []
    assert rho >= 6
    rng = random.Random(seed)
    stat = Counter()
    labels = []
    for label, C in code_list(rho, seed, ncodes, mind, names):
        labels.append("%s(d=%d,|M|=%d)" % (label, C.minimum_weight, len(C.minimal())))
        for _ in range(ntup):
            check(C, tuple(rng.sample(range(C.n), 6)), stat)
    print("chain rho=%d seed=%d codes=%d tuples/code=%d mind=%d" % (rho, seed, len(labels), ntup, mind))
    print("  codes: " + " ".join(labels))
    print("  " + ", ".join("%s %d" % (k, stat[k]) for k in sorted(stat)))
    print("  all assertions passed")


if __name__ == "__main__":
    main()
