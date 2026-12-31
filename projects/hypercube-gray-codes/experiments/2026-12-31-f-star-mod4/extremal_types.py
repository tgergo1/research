#!/usr/bin/env python3
"""Observation (12.7): parities of the numbers of extremal subcodes of a given type.

For a random self-dual code of length 2s without words of weight 2 and a random
k-tuple of distinct coordinates, the extremal subcodes (selfdual_theta.Code.extremal)
are classified by the type of the tuple: for each point, 0 if it lies in the zero
set, otherwise the number of its block, the blocks being numbered in the order of
their first appearance in the tuple. The program counts the tuples for which some
type occurs an odd number of times, and separately those for which a type using at
least two blocks does.

Usage: extremal_types.py S SEED CODES TUPLES KMAX
"""
import random
import sys
from collections import Counter

from selfdual_theta import Code, rand_selfdual


def ktype(X, pts):
    lab, res = {}, []
    for x in pts:
        j = next((j for j in range(3) if X[j] >> x & 1), None)
        if j is None:
            res.append(0)
        else:
            lab.setdefault(j, len(lab) + 1)
            res.append(lab[j])
    return tuple(res)


def main():
    s, seed, ncodes, ntup, kmax = map(int, sys.argv[1:6])
    n = 2 * s
    rng = random.Random(seed)
    for c in range(ncodes):
        ext = Code(rand_selfdual(n, rng, 4), n).extremal()
        row = []
        for k in range(1, kmax + 1):
            any_odd = two_block_odd = 0
            for _ in range(ntup):
                pts = rng.sample(range(n), k)
                cnt = Counter(ktype(X, pts) for X in ext)
                odd = [t for t, m in cnt.items() if m % 2]
                any_odd += bool(odd)
                two_block_odd += any(max(t) >= 2 for t in odd)
            row.append(f"k={k}: {any_odd}/{two_block_odd}")
        print(f"s = {s}, code {c}: {len(ext)} extremal subcodes; tuples (of {ntup}) with an odd type / "
              f"with an odd type using two or three blocks: " + ", ".join(row), flush=True)


if __name__ == "__main__":
    main()
