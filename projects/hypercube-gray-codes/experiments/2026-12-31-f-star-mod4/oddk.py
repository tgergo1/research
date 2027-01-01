#!/usr/bin/env python3
"""Check of Proposition 6 (odd K) of the attempt of 2026-12-31 on Conjecture F*.

For K = 2r + 1 with r = rank_F2 L: X = (r + 1) z (mod 4), where X is the number of I in
V - {u, v} with det_2 L[I] = det_2 L[I'u; I'v] = 1 and z is the number of minimal codewords of
weight r + 1 of the row space C of L that vanish at u and v. All pairs u != v of vertices are
checked (the statement does not need an involution). Input as for fstar_mod4.py.
Usage: oddk.py PATH K [STEP [f]]  (with f, pairs of vertices fixed by tau are reported separately)
"""
import itertools, sys
from collections import Counter
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from fstar_mod4 import det2, rank2_rows

def main():
    path, K = sys.argv[1], int(sys.argv[2]); step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    f = int(sys.argv[4]) if len(sys.argv) > 4 else None
    st = Counter(); n = 0
    for i, line in enumerate(open(path)):
        if i % step: continue
        rows = [int(x, 16) for x in line.split()[1:]]
        A = [[rows[a] >> b & 1 for b in range(K)] for a in range(K)]
        L = [[A[x][y] if x != y else sum(A[x]) % 2 for y in range(K)] for x in range(K)]
        Lr = [sum(L[x][y] << y for y in range(K)) for x in range(K)]
        r = rank2_rows(Lr)
        if 2 * r + 1 != K: st['rank below (K-1)/2'] += 1; continue
        n += 1
        code = {0}
        for x in Lr: code |= {c ^ x for c in code}
        minimal = [c for c in code if c and not any(d and d != c and d & ~c == 0 for d in code)]
        for u, v in itertools.combinations(range(K), 2):
            W = [x for x in range(K) if x not in (u, v)]
            X = 0
            for k in range(len(W) + 1):
                for I in itertools.combinations(W, k):
                    Ic = [x for x in W if x not in I]
                    if det2(L, I, I) and det2(L, Ic + [u], Ic + [v]): X += 1
            z = sum(1 for c in minimal if bin(c).count('1') == r + 1 and not (c >> u & 1) and not (c >> v & 1))
            assert (X - (r + 1) * z) % 4 == 0, (line, u, v, X, z)
            st[('u, v fixed' if f is not None and v < f else 'other pair', 'r mod 4', r % 4, 'z mod 2', z % 2, 'X mod 4', X % 4)] += 1
    print('graphs of rank (K-1)/2 analysed', n, 'from', path, 'step', step)
    for k, c in sorted(st.items(), key=str): print(k, c)
    print('all assertions passed')

if __name__ == '__main__':
    main()
