#!/usr/bin/env python3
"""Lemmas 10 and 11 of the attempt record of 2027-01-01: the bordered forms.

C is a binary self-dual code of length 2 rho (rho even), B_d(a, b) = |a & b & d| mod 2,
M the set of the minimal words of weight rho. For a set A of even size, l_A is the
functional c -> |c & A| mod 2 on C. For d in C other than 0 and 1 and even sets A, A'
that meet d in sets of even size,

  mu_{A,A'}(d) = 1 if the matrix of B_d bordered by l_A and l_A' has rank rho, else 0.

The tags (10a), (11a), ... are those of the output; the statement of the record is
named with each. Asserted for every code, for PAIRS random pairs (A, A') of each of three kinds (two
disjoint pairs of points, two pairs of points with a common point, two random even
sets), and all d in H = ker l_A meet ker l_A' other than 0 and 1:

  (10a) Lemma 10 (b): mu(d) = mu(1 + d);
  (10p) Lemma 10 (c): in a basis g_1 = 1, ..., with the bordered matrix taken without the row and
        column of g_1 (size rho + 1): for every index i, the determinant of the matrix
        without row and column i equals mu(d) x_i, where x = (coordinates of d without
        the first, 0, 0)   (the pointwise form of p = mu x);
  (10s) Lemma 10 (a): with r = rho - 2 - rank B_d:  r is even;
        r = 0: mu(d) = l_A(c) for a word c with B_d(c, .) = l_A';
        r = 2: mu(d) = 1 exactly when l_A, l_A' are linearly independent on the radical
               C_d + C_(1+d) of B_d;
        r >= 4: mu(d) = 0;
  (10d) Lemma 10 (c): for rho >= 8 the function on H/<1> that is mu outside 0 and 0 at 0 has degree
        at most rho/2 - 3; for rho = 6, mu is constant on H minus {0, 1}
        (reported: the degrees, or the constants).

Asserted for every code and every d other than 0 and 1, for POINTS random choices of
points each (skipped when d or its complement has too few points):

  (11a) Lemma 11 (a): d in M, pairs A, A' of points both inside d or both outside d:
        mu = |A meet A'| mod 2;
  (11b) Lemma 11 (b): p, q in d and r, s outside d:
        mu_{pq,rs}(d) = [wt(d) = rho] [d - p - q + r + s];
  (11c) Lemma 11 (c): d not in M, u in d and v, x, y outside d:
        mu_{vx,vy}(d) = [wt(d) = rho - 2] [d - u + v + x + y];
        d not in M, pairs A, A' outside d: mu = 0 unless d is a minimal word of weight rho - 2;
        d not in M, pairs A, A' inside d:  mu = 0 unless wt(d) = rho + 2;
  (11d) the identity of step (5.5), at the words other than 0 and 1:
        d(u) = d(v) = d(x) = d(y):  mu_{ux,uy}(d) = mu_{uv,xy}(d) + mu_{vx,vy}(d) (mod 2).

Usage: bordered.py RHO SEED CODES PAIRS POINTS MIND [NAMES]
"""
import random
import sys
from collections import Counter

from sdcode import anf_degree, bits, code_list, mk, pc, rank, reduce_rows


def solve(rows, rhs, n):
    """x with sum_j rows[i][j] x_j = rhs_i for all i (free variables 0), or None"""
    ech = []
    for i in range(n):
        v = rows[i] | (((rhs >> i) & 1) << n)
        for c, r in ech:
            if (v >> c) & 1:
                v ^= r
        low = v & ((1 << n) - 1)
        if low == 0:
            if v >> n:
                return None
            continue
        c = low.bit_length() - 1
        ech = [(cc, rr ^ v if (rr >> c) & 1 else rr) for cc, rr in ech]
        ech.append((c, v))
    x = 0
    for c, r in ech:
        if (r >> n) & 1:
            x |= 1 << c
    return x


def drop_index(rows, i):
    """the matrix without row and column i"""
    low = (1 << i) - 1
    return [((r >> (i + 1)) << i) | (r & low) for j, r in enumerate(rows) if j != i]


def check_pair(C, a, b, stat, kind):
    rho, full = C.rho, C.full
    fa, fb = C.functional(a), C.functional(b)
    H = [d for d in C.words if pc(d & a) % 2 == 0 and pc(d & b) % 2 == 0]
    M = set(C.minimal())
    val = {}
    for d in H:
        if d in (0, full):
            continue
        rows = C.bmat(d)
        bord = C.bordered(d, [fa, fb])
        m = 1 if rank(bord) == rho else 0
        val[d] = m
        # (10p)
        small = drop_index(bord, 0)                 # without g_1: size rho + 1
        x = C.coord[d] >> 1                         # the two border coordinates of x are 0
        for i in range(rho + 1):
            minor = 1 if rank(drop_index(small, i)) == rho else 0
            assert minor == m * ((x >> i) & 1), "Lemma 10 (c), pointwise"
        # (10s)
        rk = rank(rows)
        r = rho - 2 - rk
        assert r >= 0 and r % 2 == 0
        if r == 0:
            assert d in M
            c = solve(rows, fb, rho)
            assert c is not None
            assert m == pc(fa & c) % 2, "Lemma 10 (a), r = 0"
        elif r == 2:
            rad = [w for w in C.words if w & ~d == 0 or w & d == 0]
            assert len(reduce_rows(rad)) == 4
            vals2 = [(pc(w & a) & 1) | ((pc(w & b) & 1) << 1) for w in rad]
            assert m == (1 if rank(vals2) == 2 else 0), "Lemma 10 (a), r = 2"
        else:
            assert m == 0, "Lemma 10 (a), r >= 4"
        stat["(10) words d"] += 1
    for d in val:
        assert val[d] == val[d ^ full], "Lemma 10 (b): mu(d) = mu(1 + d)"
    # (10d): a complement of <1> in H
    comp, cur = [], [full]
    for w in reduce_rows(H):
        if rank(cur + [w]) > len(cur):
            cur.append(w)
            comp.append(w)
    pts = [0]
    for w in comp:
        pts += [p ^ w for p in pts]
    if rho == 6:
        consts = {val[p] for p in pts if p}
        assert len(consts) <= 1, "Lemma 10 (c): mu is not constant for rho = 6"
        stat["(10d) %s: constant %s" % (kind, consts.pop() if consts else "-")] += 1
    else:
        deg = anf_degree([val[p] if p else 0 for p in pts])
        assert deg <= rho // 2 - 3, ("Lemma 10 (c), degree", deg)
        stat["(10d) %s: degree %d" % (kind, deg)] += 1


def check_points(C, rng, stat, npoints):
    rho, full = C.rho, C.full
    M = set(C.minimal())
    for d in C.words:
        if d in (0, full):
            continue
        ins, outs = bits(d), bits(full ^ d)
        wt = len(ins)
        minimal_small = wt == rho - 2 and C.sub_dim(d) == 1
        for _ in range(npoints):
            # (11a), and the two statements of (11c) on pairs on one side
            for side, other in ((ins, outs), (outs, ins)):
                if len(side) < 2:
                    continue
                A = rng.sample(side, 2)
                A2 = rng.sample(side, 2)
                m = C.mu(d, mk(*A), mk(*A2))
                if d in M:
                    assert m == len(set(A) & set(A2)) % 2, "Lemma 11 (a)"
                    stat["(11a)"] += 1
                elif side is outs:
                    assert m == 0 or minimal_small, "Lemma 11 (c), pairs outside"
                    stat["(11c) one side"] += 1
                else:
                    assert m == 0 or wt == rho + 2, "Lemma 11 (c), pairs inside"
                    stat["(11c) one side"] += 1
            # (11b)
            if len(ins) >= 2 and len(outs) >= 2:
                p, q = rng.sample(ins, 2)
                r, s = rng.sample(outs, 2)
                m = C.mu(d, mk(p, q), mk(r, s))
                expect = C.bracket((d ^ mk(p, q)) | mk(r, s)) if wt == rho else 0
                assert m == expect, "Lemma 11 (b)"
                stat["(11b)"] += 1
                stat["(11b) value 1"] += m
            # (11c) with a common point
            if d not in M and len(outs) >= 3:
                u = rng.choice(ins)
                v, x, y = rng.sample(outs, 3)
                m = C.mu(d, mk(v, x), mk(v, y))
                expect = C.bracket((d ^ mk(u)) | mk(v, x, y)) if wt == rho - 2 else 0
                assert m == expect, "Lemma 11 (c)"
                stat["(11c)"] += 1
                stat["(11c) value 1"] += m
            # (11d)
            for side in (ins, outs):
                if len(side) >= 4:
                    u, v, x, y = rng.sample(side, 4)
                    lhs = C.mu(d, mk(u, x), mk(u, y))
                    rhs = C.mu(d, mk(u, v), mk(x, y)) ^ C.mu(d, mk(v, x), mk(v, y))
                    assert lhs == rhs, "identity (5.5)"
                    stat["(11d)"] += 1


def main():
    rho, seed, ncodes, npairs, npoints, mind = (int(a) for a in sys.argv[1:7])
    names = sys.argv[7].split(",") if len(sys.argv) > 7 else []
    rng = random.Random(seed)
    stat = Counter()
    labels = []
    for label, C in code_list(rho, seed, ncodes, mind, names):
        labels.append("%s(d=%d,|M|=%d)" % (label, C.minimum_weight, len(C.minimal())))
        for _ in range(npairs):
            p, q, r, s = rng.sample(range(C.n), 4)
            check_pair(C, mk(p, q), mk(r, s), stat, "disjoint pairs")
            check_pair(C, mk(p, q), mk(p, r), stat, "pairs with a common point")
            while True:
                a, b = rng.getrandbits(C.n), rng.getrandbits(C.n)
                if pc(a) % 2 == 0 and pc(b) % 2 == 0:
                    break
            check_pair(C, a, b, stat, "random even sets")
        check_points(C, rng, stat, npoints)
    print("bordered rho=%d seed=%d codes=%d pairs/code=%d points/word=%d mind=%d" % (rho, seed, len(labels), npairs, npoints, mind))
    print("  codes: " + " ".join(labels))
    for key in sorted(stat):
        print("  %s: %d" % (key, stat[key]))
    print("  all assertions passed")


if __name__ == "__main__":
    main()
