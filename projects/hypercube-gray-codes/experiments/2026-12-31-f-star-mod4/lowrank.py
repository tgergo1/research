#!/usr/bin/env python3
"""Rank of L and Ham(u, v) mod 4 for all pairs of fixed vertices, from a graph list of make_lists.sh
(checks Corollary 10 of the attempt record: K - 1 > 2 rank L and m >= 2 => 4 | Ham(u, v)).
Usage: lowrank.py PATH K f [STEP]"""
import sys
from collections import Counter
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fstar_mod4 import rank2_rows, ham_from
path, K, f = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
step = int(sys.argv[4]) if len(sys.argv) > 4 else 1
st = Counter()
for i, line in enumerate(open(path)):
    if i % step: continue
    rows = [int(x, 16) for x in line.split()[1:]]
    A = [[rows[a] >> b & 1 for b in range(K)] for a in range(K)]
    N = [sum((A[a][b] if a != b else sum(A[a]) % 2) << b for b in range(K)) for a in range(K)]
    rho = rank2_rows(N)
    for u in range(f):
        H = ham_from(A, K, u)
        for v in range(u + 1, f):
            st[('rho', rho, 'K-1>2rho', K - 1 > 2 * rho, 'Ham%4', H[v] % 4)] += 1
print('list', os.path.basename(path), 'K', K, 'f', f, 'step', step)
for k, c in sorted(st.items(), key=str): print(k, c)
m = (K - f) // 2
if m >= 2: assert all(k[5] == 0 for k in st if k[3]), 'Corollary 10 fails'
print('Corollary 10 holds on this list' if m >= 2 else 'm < 2: Corollary 10 does not apply')
