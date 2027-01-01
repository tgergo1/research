#!/usr/bin/env python3
"""Larger direct test of observation (12.5): Theta for random self-dual codes.

Generates random self-dual codes of length 2s with selfdual_theta.rand_selfdual and
evaluates Theta for random tuples (a, b, u, v, w) with the C program theta_direct
(build: cc -O2 -o theta_direct theta_direct.c).

Usage: theta_direct.py S SEED CODES TUPLES MIND      (MIND = 0: no restriction;
       MIND = 4: only codes without words of weight 2)
"""
import os
import random
import subprocess
import sys
from collections import Counter

from selfdual_theta import pc, rand_selfdual, span

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    s, seed, ncodes, ntup, mind = map(int, sys.argv[1:6])
    n = 2 * s
    rng = random.Random(seed)
    ones = total = 0
    profiles = Counter()
    for _ in range(ncodes):
        basis = rand_selfdual(n, rng, mind or None)
        wd = Counter(pc(w) for w in span(basis))
        profiles[(wd[2], wd[4], wd[6])] += 1
        lines = [f"{n} {s}"] + [f"{b:x}" for b in basis] + [str(ntup)]
        lines += [" ".join(map(str, rng.sample(range(n), 5))) for _ in range(ntup)]
        out = subprocess.run([os.path.join(HERE, "theta_direct")], input="\n".join(lines) + "\n",
                             capture_output=True, text=True, check=True).stdout.split()
        ones += int(out[0])
        total += int(out[1])
    print(f"s = {s} (K = {2 * s - 1}): {ncodes} codes, (A2, A4, A6) profiles "
          f"{dict(sorted(profiles.items()))}; {total} samples, Theta = 1 in {ones}", flush=True)


if __name__ == "__main__":
    main()
