#!/usr/bin/env python3
"""Checks for section 12 of the attempt record (odd number of vertices, K = 2 rho + 1).

For a random binary self-dual code D of length n = 2s and five distinct coordinates
a, b, u, v, w, with [J] = 1 if the columns J of a generator matrix are a basis:

  Theta = sum over I in W0 = (coordinates other than a, b, u, v, w), |I| = s - 2, of
          [I a w] [I b w] [I a v] [I b u]            (mod 2).

Checked here, for every sample:

  (1) Theta = number of extremal subcodes of type P5 (mod 2). An extremal subcode is
      a 2-dimensional subcode R whose support has s + 2 elements and whose zero set
      is independent. Its blocks X1, X2, X3 are the classes of the support on which
      the words of R agree; type P5 means that a, b, u, v, w lie in the support and
      the pairs (v,a), (a,w), (w,b), (b,u) lie in different blocks.
  (2) every block of an extremal subcode is nonempty and of even size; for odd s
      there is no extremal subcode;
  (3) the expansion (E2): Theta = sum over pairs (d, d') of codewords with
      d meet S inside {a,w}, d' meet S inside {b,w} (S = {a,b,u,v,w}),
      Y = (d union d') minus S, of
        [Y a v][Y b u]      if |Y| = s - 2,
        [Y a v w][Y b u w]  if |Y| = s - 3,      0 otherwise;
  (4) for even s: Theta = #A + #B (mod 2), where A is the set of minimal codewords d
      of weight s with d meet S = {a,w} and [d - a - w + b + u] = 1, and B is the set
      of minimal codewords d of weight s with d meet S = {b,w} and
      [d - b - w + a + v] = 1.

The run also reports how often Theta = 1 and how often #A is odd (observation (12.6)
of the record).

Usage: selfdual_theta.py S SEED CODES TUPLES [MIND]
  MIND = 4 restricts to codes without words of weight 2.
"""
import itertools
import random
import sys
from collections import Counter


def pc(x):
    return bin(x).count("1")


def reduce_rows(rows):
    basis = []
    for x in rows:
        for b in basis:
            x = min(x, x ^ b)
        if x:
            basis.append(x)
    return basis


def kernel(rows, n):
    """Basis of the vectors orthogonal to all rows (bitmasks of length n)."""
    piv = {}
    for r in rows:
        for p, b in piv.items():
            if r >> p & 1:
                r ^= b
        if r:
            p = r.bit_length() - 1
            for q in list(piv):
                if piv[q] >> p & 1:
                    piv[q] ^= r
            piv[p] = r
    ker = []
    for f in (x for x in range(n) if x not in piv):
        v = 1 << f
        for p, b in piv.items():
            if b >> f & 1:
                v |= 1 << p
        ker.append(v)
    return ker


def rand_selfdual(n, rng, mind=None):
    """A random self-dual code of length n (basis as bitmasks): start from the
    all-ones word and add random words orthogonal to the words chosen so far."""
    s = n // 2
    while True:
        basis = [(1 << n) - 1]
        while len(basis) < s:
            ker = kernel(basis, n)
            v = 0
            for k in ker:
                if rng.random() < 0.5:
                    v ^= k
            if len(reduce_rows(basis + [v])) > len(basis):
                basis.append(v)
        if mind:
            if any(0 < pc(w) < mind for w in span(basis)):
                continue
        return basis


def span(basis):
    words = [0]
    for b in basis:
        words += [w ^ b for w in words]
    return words


class Code:
    def __init__(self, basis, n):
        self.n, self.s = n, len(basis)
        self.words = span(basis)
        for x in self.words:
            for y in basis:
                assert pc(x & y) % 2 == 0
        self.col = [sum(((basis[k] >> x) & 1) << k for k in range(self.s)) for x in range(n)]
        self.cache = {}

    def independent(self, mask):
        cols = [self.col[x] for x in range(self.n) if mask >> x & 1]
        return len(reduce_rows(cols)) == len(cols)

    def isb(self, mask):
        v = self.cache.get(mask)
        if v is None:
            v = int(pc(mask) == self.s and self.independent(mask))
            self.cache[mask] = v
        return v

    def extremal(self):
        """Blocks (X1, X2, X3) of all extremal 2-dimensional subcodes."""
        res = []
        nz = sorted(w for w in self.words if w)
        full = (1 << self.n) - 1
        for i, c1 in enumerate(nz):
            for c2 in nz[i + 1:]:
                if c1 ^ c2 < c2:        # each subcode once: c1 < c2 < c1 ^ c2
                    continue
                supp = c1 | c2
                if pc(supp) == self.s + 2 and self.independent(full & ~supp):
                    res.append((c1 & ~c2, c2 & ~c1, c1 & c2))
        return res

    def half_circuits(self):
        """Minimal codewords of weight s."""
        nz = [w for w in self.words if w]
        return [d for d in nz if pc(d) == self.s
                and not any(e != d and e & ~d == 0 for e in nz)]


def run(s, seed, ncodes, ntup, mind):
    rng = random.Random(seed)
    n = 2 * s
    profiles = Counter()
    ext_counts = []
    samples = ones = odd_a = 0
    for _ in range(ncodes):
        C = Code(rand_selfdual(n, rng, mind), n)
        wd = Counter(pc(w) for w in C.words)
        profiles[(wd[2], wd[4], wd[6])] += 1
        ext = C.extremal()
        ext_counts.append(len(ext))
        for X in ext:
            assert all(x and pc(x) % 2 == 0 for x in X), "block empty or odd"
        if s % 2:
            assert not ext, "extremal subcode for odd s"
        circ = C.half_circuits()
        for _ in range(ntup):
            a, b, u, v, w = rng.sample(range(n), 5)
            A, B, U, V, W = (1 << x for x in (a, b, u, v, w))
            S = A | B | U | V | W
            W0 = [x for x in range(n) if not S >> x & 1]
            th = 0
            for I in itertools.combinations(W0, s - 2):
                m = sum(1 << x for x in I)
                if C.isb(m | A | W) and C.isb(m | B | W) and C.isb(m | A | V) and C.isb(m | B | U):
                    th ^= 1
            # (1) extremal subcodes of type P5
            def blk(X, x):
                return next((j + 1 for j in range(3) if X[j] >> x & 1), 0)
            p5 = 0
            for X in ext:
                kv, ka, kw, kb, ku = (blk(X, x) for x in (v, a, w, b, u))
                if kv and ka and kw and kb and ku and kv != ka and ka != kw and kw != kb and kb != ku:
                    p5 += 1
            assert p5 % 2 == th, "extremal reduction fails"
            # (3) expansion (E2)
            D1 = [d for d in C.words if d & S & ~(A | W) == 0]
            D2 = [d for d in C.words if d & S & ~(B | W) == 0]
            e2 = 0
            for d in D1:
                for e in D2:
                    Y = (d | e) & ~S
                    k = pc(Y)
                    if k == s - 2:
                        e2 ^= C.isb(Y | A | V) & C.isb(Y | B | U)
                    elif k == s - 3:
                        e2 ^= C.isb(Y | A | V | W) & C.isb(Y | B | U | W)
            assert e2 == th, "expansion (E2) fails"
            # (4) minimal codewords of weight s
            if s % 2 == 0:
                nA = sum(1 for d in circ if d & S == A | W and C.isb(d & ~(A | W) | B | U))
                nB = sum(1 for d in circ if d & S == B | W and C.isb(d & ~(B | W) | A | V))
                assert (nA + nB) % 2 == th, "Theta = #A + #B fails"
                odd_a += nA % 2
            samples += 1
            ones += th
    print(f"s = {s} (K = {2 * s - 1}), min. distance {'>= 4' if mind else 'any'}: {ncodes} codes, "
          f"(A2, A4, A6) profiles {dict(profiles)}, extremal subcodes per code "
          f"min {min(ext_counts)} max {max(ext_counts)}; {samples} samples, "
          f"checks (1)-(4) hold in all; Theta = 1 in {ones}"
          + (f", #A odd in {odd_a}" if s % 2 == 0 else ""), flush=True)


if __name__ == "__main__":
    s, seed, ncodes, ntup = map(int, sys.argv[1:5])
    mind = int(sys.argv[5]) if len(sys.argv) > 5 else None
    run(s, seed, ncodes, ntup, mind)
