#!/usr/bin/env python3
"""Lemmas 4, 7, 9 of the attempt record of 2027-01-01: the forms B_c and the minimal words.

For a binary self-dual code C of length 2 rho (rho even) and c in C, B_c is the
alternating bilinear form B_c(a, b) = |a & b & c| mod 2 on C. C_c denotes the subcode of
the words supported inside c, and M the set of the minimal words of weight rho.
The tags (4), (7a), ... are those of the output; the statement of the record is named
with each. Asserted for every code:

  (4)   Lemma 4 (b), (c): for d of weight rho, p in d and q not in d: [d - p + q] = 1
        exactly when d is in M (all d of weight rho, up to PQ random pairs (p, q) each);
        M is closed under complements;
  (7a)  Lemma 7 (b), (c) and Lemma 4 (a): for every c other than 0 and the all-ones word:
        rank B_c = rho - dim C_c - dim C_(1+c),  dim C_c - dim C_(1+c) = wt(c) - rho;
        rank B_c = 0 for c = 0 and c = 1;
  (7b)  Lemma 7 (c): rank B_c = rho - 2 exactly when c is in M;
  (9p)  Lemma 9: in a basis g_1 = 1, g_2, ..., g_rho, with B'(c) the matrix of B_c without the row
        and column of g_1 and x' the coordinates of c without the first: for every c and
        every i, the determinant of B'(c) without row and column i equals [c in M] x'_i
        (the pointwise form of p = lambda x'; over F_2 a Pfaffian equals its determinant);
  (9d)  Lemma 9: for rho >= 6, the indicator function of M, as a function of the coordinates
        x' of C/<1>, has degree at most rho/2 - 2 (reported: the degree);
  (9e)  Theorem 1 (iii): for rho >= 6 and k <= rho/2 + 1 random conditions d(p_i) = e_i, the number of
        d in M that satisfy them is even (reported: how often it is odd for
        k = rho/2 + 2).

Usage: triple_form.py RHO SEED CODES MIND [NAMES]
"""
import random
import sys
from collections import Counter

from sdcode import anf_degree, bits, code_list, mk, pc, rank


def check(C, rng, stat, pq=4, conds=60):
    rho, full = C.rho, C.full
    M = set(C.minimal())
    # (4)
    assert all((full ^ d) in M for d in M), "M is not closed under complements"
    for d in C.words:
        if pc(d) != rho:
            continue
        ins, outs = bits(d), bits(full ^ d)
        for _ in range(pq):
            p, q = rng.choice(ins), rng.choice(outs)
            assert C.bracket(d ^ mk(p, q)) == (1 if d in M else 0), "Lemma 4"
            stat["(4) brackets"] += 1
    # (7a), (7b), (9p)
    for c in C.words:
        rows = C.bmat(c)
        rk = rank(rows)
        if c in (0, full):
            assert rk == 0
        else:
            dc, dz = C.sub_dim(c), C.sub_dim(full ^ c)
            assert rk == rho - dc - dz and dc - dz == pc(c) - rho, "Lemma 7 (b), (c) and Lemma 4 (a): rank formula"
        assert (rk == rho - 2) == (c in M), "Lemma 7 (c): rank rho - 2 exactly on M"
        assert all(r & 1 == 0 for r in rows) and rows[0] == 0      # g_1 = 1 lies in the radical
        x = C.coord[c]
        for i in range(1, rho):
            sub = [(rows[j] >> 1) for j in range(1, rho) if j != i]
            drop = i - 1
            sub = [((r >> (drop + 1)) << drop) | (r & ((1 << drop) - 1)) for r in sub]
            minor = 1 if rank(sub) == rho - 2 else 0
            assert minor == ((x >> i) & 1) * (1 if c in M else 0), "Lemma 9, pointwise"
        stat["words"] += 1
    # (9d): words[2 x'] has the coordinates x' (first coordinate 0)
    vals = [1 if C.words[2 * xp] in M else 0 for xp in range(1 << (rho - 1))]
    deg = anf_degree(vals)
    if rho >= 6:
        assert deg <= rho // 2 - 2, ("Lemma 9, degree", deg)
    stat["degree of the indicator of M: %d" % deg] += 1
    # (9e)
    if rho >= 6:
        for k in list(range(1, rho // 2 + 2)) + [rho // 2 + 2]:
            for _ in range(conds):
                pts = rng.sample(range(C.n), k)
                inside = [p for p in pts if rng.random() < 0.5]
                outside = [p for p in pts if p not in inside]
                m = C.mcount(inside, outside)
                if k <= rho // 2 + 1:
                    assert m % 2 == 0, "Theorem 1 (iii), point conditions"
                    stat["(9e) counts with k <= rho/2+1"] += 1
                else:
                    stat["(9e) k = rho/2+2: odd"] += m % 2
                    stat["(9e) k = rho/2+2: samples"] += 1


def main():
    rho, seed, ncodes, mind = (int(a) for a in sys.argv[1:5])
    names = sys.argv[5].split(",") if len(sys.argv) > 5 else []
    rng = random.Random(seed)
    stat = Counter()
    labels = []
    for label, C in code_list(rho, seed, ncodes, mind, names):
        labels.append("%s(d=%d,|M|=%d)" % (label, C.minimum_weight, len(C.minimal())))
        check(C, rng, stat)
    print("triple_form rho=%d seed=%d codes=%d mind=%d" % (rho, seed, len(labels), mind))
    print("  codes: " + " ".join(labels))
    print("  " + ", ".join("%s: %d" % kv for kv in sorted(stat.items())))
    print("  all assertions passed")


if __name__ == "__main__":
    main()
