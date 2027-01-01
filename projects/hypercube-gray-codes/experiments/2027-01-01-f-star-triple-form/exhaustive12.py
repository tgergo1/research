#!/usr/bin/env python3
"""Theorem 1 of the attempt record of 2027-01-01 for rho = 6, by complete enumeration.

The program lists all binary self-dual codes of length 12 (as reduced echelon bases),
starting from the sum of six copies of i2 and closing under the neighbour relation
C -> (C meet a-perp) + <a> (a of even weight, a not in C; every code has 62 neighbours).
It asserts that the number of codes found is 75735 = 3 * 5 * 9 * 17 * 33, the number of
self-dual codes of length 12 (classical count, product of 2^i + 1 for i = 1, ..., 5),
and that each of SAMPLES self-dual codes built in a different way (a random chain of
self-orthogonal codes <1> = D_1 < D_2 < ... < D_6) is in the list.

For every code in the list it asserts:

  (i)   for the coordinates (u, v, x, y, z, w) = (0, 1, 2, 3, 4, 5), the five numbers N_A,
        N_B, N_C, N_D, N_E of five_types.py are even (Theorem 1 (i));
  (ii)  for (p, q, r, s, t) = (0, 1, 2, 3, 4), the numbers Gamma(pq; rs | t) and
        Gamma(pq; rs | not t) are even, hence also their sum Gamma(pq; rs) (Theorem 1 (ii));
  (iii) the indicator function of the set M of the minimal words of weight 6, as a
        function of the coordinate vector of the word, has degree at most 1; this is
        Theorem 1 (iii) for rho = 6 (a function on F_2^6 has an even number of points
        with value 1 on every affine plane exactly when its degree is at most 1);
  (Theta) Theta = #{I : [Iaw][Ibw][Iav][Ibu] = 1} is even for (a, b, u, v, w) =
        (0, 1, 2, 3, 4) (Corollary 3).

The set of all codes is invariant under the permutations of the coordinates, so (i),
(ii) and (Theta) hold for every self-dual code of length 12 with every choice of distinct
coordinates.

Usage: exhaustive12.py [SAMPLES]      (default 2000)
"""
import random
import sys
from collections import Counter

from sdcode import Code, anf_degree, bits, pc, rank, reduce_rows, reduce_vec

N, RHO = 12, 6
FULL = (1 << N) - 1


def rref(vecs):
    """the reduced echelon basis of the span, as a tuple in decreasing order"""
    basis = reduce_rows(vecs)
    for i in range(len(basis) - 1, -1, -1):          # from the lowest leading bit upwards
        for k in range(i + 1, len(basis)):
            lead = 1 << (basis[k].bit_length() - 1)
            if basis[i] & lead:
                basis[i] ^= basis[k]
    return tuple(basis)


def neighbours(basis):
    """the 62 neighbours of the self-dual code with the given basis"""
    cols = [sum(((basis[i] >> p) & 1) << i for i in range(RHO)) for p in range(N)]
    info, piv = [], []                               # an information set, greedily
    for p in range(N):
        v = reduce_vec(cols[p], piv)
        if v:
            info.append(p)
            piv = sorted(piv + [v], reverse=True)
    assert len(info) == RHO
    out = []
    for sub in range(1, 1 << RHO):                   # coset representatives supported on `info`
        if pc(sub) % 2:
            continue
        a = sum(1 << info[i] for i in bits(sub))
        odd = [b for b in basis if pc(b & a) % 2]
        assert odd                                   # a is not in the code
        even = [b for b in basis if pc(b & a) % 2 == 0]
        hyper = even + [odd[0] ^ o for o in odd[1:]]
        out.append(rref(hyper + [a]))
        out.append(rref(hyper + [a ^ odd[0]]))
    return out


def random_chain_code(rng):
    basis = [FULL]
    while len(basis) < RHO:
        a = rng.getrandbits(N)
        if pc(a) % 2 or any(pc(a & b) % 2 for b in basis) or rank(basis + [a]) == len(basis):
            continue
        basis.append(a)
    return rref(basis)


def main():
    samples = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    start = rref([3 << (2 * i) for i in range(RHO)])
    seen = {start}
    frontier = [start]
    while frontier:
        new = []
        for basis in frontier:
            nb = neighbours(basis)
            assert len(set(nb)) == 62 and basis not in nb
            for c in nb:
                if c not in seen:
                    seen.add(c)
                    new.append(c)
        frontier = new
    assert len(seen) == 75735 == 3 * 5 * 9 * 17 * 33, len(seen)
    rng = random.Random(1)
    assert all(random_chain_code(rng) in seen for _ in range(samples))

    stat = Counter()
    u, v, x, y, z, w = range(6)
    for basis in sorted(seen):
        C = Code(list(basis), N)
        NA = C.jsum((u, v, x, y), [(x, u), (u, v), (v, y)])
        NE = C.jsum((u, v, x, y), [(u, v), (u, x), (v, x), (x, y)])
        NC = C.jsum((u, v, x, y, z), [(u, v), (x, y), (x, z)])
        ND = C.jsum((u, v, x, y, z), [(u, v), (u, x), (v, x), (y, z)])
        NB = C.jsum((u, v, x, y, z, w), [(u, v), (x, y), (z, w)])
        a, b, uu, vv, ww = range(5)
        theta = C.jsum((a, b, uu, vv, ww), [(a, ww), (b, ww), (a, vv), (b, uu)])
        assert NA % 2 == NB % 2 == NC % 2 == ND % 2 == NE % 2 == 0 and theta % 2 == 0, basis
        g_in = C.gamma(0, 1, 2, 3, ins=(4,))
        g_out = C.gamma(0, 1, 2, 3, out=(4,))
        assert g_in % 2 == 0 and g_out % 2 == 0, basis
        minimal = C.minimal()
        degree = anf_degree([int(C.is_minimal(d)) for d in C.words])
        assert degree <= 1 and len(minimal) in (0, 32) and (degree == 1) == (len(minimal) == 32), basis
        stat["minimum weight %d" % C.minimum_weight] += 1
        stat["number of minimal words of weight 6 is %d" % len(minimal)] += 1
        for key, val in (("N_A", NA), ("N_B", NB), ("N_C", NC), ("N_D", ND), ("N_E", NE), ("Theta", theta),
                         ("Gamma(01; 23 | 4)", g_in), ("Gamma(01; 23 | not 4)", g_out)):
            stat[key + " nonzero"] += (val > 0)
            stat[key + " = 2 mod 4"] += (val % 4 == 2)
    print("exhaustive12: %d self-dual codes of length 12 (closed under neighbours; %d random chain codes all in the list)" % (len(seen), samples))
    for key in sorted(stat):
        print("  %s: %d" % (key, stat[key]))
    print("  N_A, N_B, N_C, N_D, N_E, Theta and the two numbers Gamma are even for every code,")
    print("  and the indicator of the minimal words of weight 6 has degree at most 1 for every code;")
    print("  all assertions passed")


if __name__ == "__main__":
    main()
