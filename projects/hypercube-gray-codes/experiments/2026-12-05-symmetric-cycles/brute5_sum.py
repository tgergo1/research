# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Licensed under the Apache License, Version 2.0 (see LICENSE and LICENSING.md).
# SPDX-License-Identifier: Apache-2.0
"""Add up the outputs of the parallel brute5 runs (one per prefix 0, c1, c2) and print the
numbers of cycles and of orbits of Aut(Q_5) (order 3840) by stabiliser order.
Usage: python3 brute5_sum.py output/brute5_*.txt"""
import sys
from collections import Counter
cyc = Counter()
for f in sys.argv[1:]:
    for line in open(f):
        w = line.split()
        if w[:2] == ["stabiliser", "order"]:
            cyc[int(w[2].rstrip(":"))] += int(w[3])
tot = sum(cyc.values())
for s in sorted(cyc):
    assert cyc[s] * s % 3840 == 0
    print(f"stabiliser order {s:2d}: {cyc[s]} cycles, {cyc[s] * s // 3840} orbits")
print(f"total {tot} cycles, {sum(cyc[s] * s // 3840 for s in cyc)} orbits")
