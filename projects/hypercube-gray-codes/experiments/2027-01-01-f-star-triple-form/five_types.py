#!/usr/bin/env python3
"""Theorem 1 of the attempt record of 2027-01-01 and the reductions of its Lemma 6.

For a binary self-dual code C of length 2 rho (rho even) and six distinct coordinates
u, v, x, y, z, w, with J running over the sets of rho - 2 coordinates that avoid the
coordinates named in the sum:

  N_A = #{J : [Jxu][Juv][Jvy] = 1}            N_B = #{J : [Juv][Jxy][Jzw] = 1}
  N_C = #{J : [Juv][Jxy][Jxz] = 1}            N_D = #{J : [Juv][Jux][Jvx][Jyz] = 1}
  N_E = #{J : [Juv][Jux][Jvx][Jxy] = 1}

With M the set of the minimal words of weight rho, m(in; out) the number of d in M that
contain the points `in` and avoid the points `out`, and
Gamma(pq; rs; ...) = #{d in M : p, q in d; r, s not in d; ...; [d - p - q + r + s] = 1},
the program asserts, for every sample,

  (R-A) N_A = m(uv; xy)                            (R-E) N_E = m(ux; vy) + m(vx; uy)
  (R-C) N_C = Gamma(xy; uv; z not in d)            (R-D) N_D = Gamma(ux; yz; v out) + Gamma(vx; yz; u out)
  (R-B) N_B = T0 + T1 + T2 + T3                    (all modulo 2),

where T1 is the sum of [d-u-v+x+y][d-u-v+z+w] over the words d of weight rho that meet
the six points in {u, v}, T2 the sum of [d-u+v+x+y][d-u+v+z+w] over the words of weight
rho - 2 that meet them in {u}, T3 the same with u and v exchanged, and T0 = [xyuv][zwuv]
for rho = 4, T0 = 0 otherwise;

  (15.10c) #{J : [Juv][Jux][Jvx][Juy][Jvy] = 1} = N_A (mod 2)   (Proposition 15.10 (c) of
           the record of 2026-12-31: the left side is |X(sigma_x) meet X(sigma_y)|);
  (12.4)   Theta = Gamma(aw; bu; v out) + Gamma(bw; av; u out) (mod 2) for
           Theta = #{I : [Iaw][Ibw][Iav][Ibu] = 1} (I of rho - 2 coordinates outside
           a, b, u, v, w), with (a, b, u, v, w) = (x, y, u, v, z)   (Lemma 12.4 there);

and, for rho >= 6 only (Theorem 1 and Corollary 3 of the record):

  (T)  N_A, N_B, N_C, N_D, N_E are even, and so is Theta.

It reports how often each number is odd (for rho = 4 odd values occur).

Usage: five_types.py RHO SEED CODES TUPLES MIND [NAMES]
  CODES random codes (MIND = 4: without words of weight 2; MIND = 0: any), after the
  named codes of the comma-separated list NAMES (e.g. d12,i2+i2+e8), TUPLES random
  6-tuples of coordinates for each code.
"""
import random
import sys
from collections import Counter

from sdcode import code_list, mk, pc


def t_terms(C, u, v, x, y, z, w):
    rho = C.rho
    S = mk(u, v, x, y, z, w)
    T1 = T2 = T3 = 0
    for d in C.words:
        ds, wt = d & S, pc(d)
        if wt == rho and ds == mk(u, v):
            Y = d ^ mk(u, v)
            T1 += C.bracket(Y | mk(x, y)) * C.bracket(Y | mk(z, w))
        elif wt == rho - 2 and ds == mk(u):
            Y = d ^ mk(u)
            T2 += C.bracket(Y | mk(v, x, y)) * C.bracket(Y | mk(v, z, w))
        elif wt == rho - 2 and ds == mk(v):
            Y = d ^ mk(v)
            T3 += C.bracket(Y | mk(u, x, y)) * C.bracket(Y | mk(u, z, w))
    T0 = C.bracket(mk(x, y, u, v)) * C.bracket(mk(z, w, u, v)) if rho == 4 else 0
    return T0, T1, T2, T3


def check(C, tup, stat):
    u, v, x, y, z, w = tup
    NA = C.jsum((u, v, x, y), [(x, u), (u, v), (v, y)])
    NE = C.jsum((u, v, x, y), [(u, v), (u, x), (v, x), (x, y)])
    NC = C.jsum((u, v, x, y, z), [(u, v), (x, y), (x, z)])
    ND = C.jsum((u, v, x, y, z), [(u, v), (u, x), (v, x), (y, z)])
    NB = C.jsum((u, v, x, y, z, w), [(u, v), (x, y), (z, w)])
    assert (NA - C.mcount((u, v), (x, y))) % 2 == 0, "R-A"
    assert (NE - C.mcount((u, x), (v, y)) - C.mcount((v, x), (u, y))) % 2 == 0, "R-E"
    assert (NC - C.gamma(x, y, u, v, out=(z,))) % 2 == 0, "R-C"
    assert (ND - C.gamma(u, x, y, z, out=(v,)) - C.gamma(v, x, y, z, out=(u,))) % 2 == 0, "R-D"
    T0, T1, T2, T3 = t_terms(C, u, v, x, y, z, w)
    assert (NB - T0 - T1 - T2 - T3) % 2 == 0, "R-B"
    inter = C.jsum((u, v, x, y), [(u, v), (u, x), (v, x), (u, y), (v, y)])
    assert (inter - NA) % 2 == 0, "15.10c"
    a, b, ww = x, y, z
    theta = C.jsum((a, b, u, v, ww), [(a, ww), (b, ww), (a, v), (b, u)])
    gA, gB = C.gamma(a, ww, b, u, out=(v,)), C.gamma(b, ww, a, v, out=(u,))
    assert (theta - gA - gB) % 2 == 0, "12.4"
    if C.rho >= 6:
        assert NA % 2 == NB % 2 == NC % 2 == ND % 2 == NE % 2 == 0, "Theorem 1"
        assert theta % 2 == 0 and gA % 2 == 0 and gB % 2 == 0, "Corollary 3"
    stat["tuples"] += 1
    for key, val in (("N_A", NA), ("N_B", NB), ("N_C", NC), ("N_D", ND), ("N_E", NE),
                     ("Theta", theta), ("T1", T1), ("T2", T2), ("T3", T3)):
        stat[key + " odd"] += val % 2


def main():
    rho, seed, ncodes, ntup, mind = (int(a) for a in sys.argv[1:6])
    names = sys.argv[6].split(",") if len(sys.argv) > 6 else []
    rng = random.Random(seed)
    stat = Counter()
    labels = []
    for label, C in code_list(rho, seed, ncodes, mind, names):
        labels.append("%s(d=%d,|M|=%d)" % (label, C.minimum_weight, len(C.minimal())))
        for _ in range(ntup):
            check(C, tuple(rng.sample(range(C.n), 6)), stat)
    keys = ["tuples", "N_A odd", "N_B odd", "N_C odd", "N_D odd", "N_E odd", "Theta odd", "T1 odd", "T2 odd", "T3 odd"]
    print("five_types rho=%d seed=%d codes=%d tuples/code=%d mind=%d" % (rho, seed, len(labels), ntup, mind))
    print("  codes: " + " ".join(labels))
    print("  " + ", ".join("%s %d" % (k, stat[k]) for k in keys))
    print("  all assertions passed" + (" (including the evenness of the five numbers and of Theta)" if rho >= 6 else " (reductions only; rho = 4)"))


if __name__ == "__main__":
    main()
