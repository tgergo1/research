#!/usr/bin/env python3
"""Quotients Gamma = Q_n/D for the maximal free dihedral groups D = <h, s> (third attempt, 2026-12-08).

For every cycle type of h (longest cycle of length 2^(r-1), negative) and every group D found:
the number K of vertices of Gamma, whether E^2 = 0 (mod 2) for E = (looped adjacency of Gamma) + n,
the rank of E over F_2, the order of W = N(D)/D, and the orders of the stabilizers in W of the
type-A and type-B semi-edges (as a dictionary: stabilizer order -> number of W-orbits).
One line per B_n-conjugacy class of groups D (identical lines are merged, "xM" = M classes).

Modes:
  classes N     the data above
  counts N      in addition the weighted Hamiltonian path counts H(u,v) of Gamma (K <= 16, so N <= 9):
                the minimum 2-adic valuation, the total number of semi-paths from a type-A to a
                type-B semi-edge, and O_D = total / |W|
"""
import itertools, sys
import numpy as np
from collections import Counter, defaultdict

def setup(nn):
    global n, N, ID
    n = nn; N = 1 << n; ID = (0, tuple(range(n)))

def P(p, x):
    y = 0
    for i in range(n):
        if (x >> i) & 1: y |= 1 << p[i]
    return y
def mul(g, k):
    return (g[0] ^ P(g[1], k[0]), tuple(g[1][k[1][i]] for i in range(n)))
def inv(g):
    q = [0]*n
    for i in range(n): q[g[1][i]] = i
    q = tuple(q)
    return (P(q, g[0]), q)
def power(g, k):
    r = ID
    for _ in range(k): r = mul(g, r)
    return r
def vmap(g):
    # vectorised: returns numpy array of images
    xs = np.arange(N, dtype=np.int64); y = np.zeros(N, dtype=np.int64)
    for i in range(n):
        y |= ((xs >> i) & 1) << g[1][i]
    return y ^ g[0]
def order(g):
    k, x = 1, g
    while x != ID: x = mul(g, x); k += 1
    return k
def isfree(g):
    m = vmap(g); return not np.any(m == np.arange(N))

def make_h(ctype):
    """ctype: list of (len, neg). cycles on consecutive coordinates; neg -> flip first coordinate."""
    p = list(range(n)); t = 0; pos = 0; cycles = []
    for L, neg in ctype:
        c = list(range(pos, pos + L)); cycles.append(c)
        for k in range(L): p[c[k]] = c[(k+1) % L]
        if neg: t |= 1 << c[0]
        pos += L
    assert pos == n
    return (t, tuple(p)), cycles

def gen_group(gens):
    G = {ID}; fr = [ID]
    while fr:
        nx = []
        for x in fr:
            for g in gens:
                y = mul(g, x)
                if y not in G: G.add(y); nx.append(y)
        fr = nx
    return G

def minus_coords(g):
    t, p = g
    return [i for i in range(n) if p[i] == i and (t >> i) & 1]
def ntrans(g):
    return sum(1 for i in range(n) if g[1][i] != i) // 2

class Dih:
    def __init__(self, h, s):
        self.h, self.s = h, s
        self.R = order(h)
        R = self.R
        self.rots = [power(h, k) for k in range(R)]
        self.refl = [mul(x, s) for x in self.rots]
        self.elems = self.rots + self.refl
        self.maps = [vmap(d) for d in self.elems]
        orb = -np.ones(N, dtype=np.int64); K = 0; reps = []
        for x in range(N):
            if orb[x] < 0:
                for m in self.maps: orb[m[x]] = K
                reps.append(x); K += 1
        self.orb, self.K, self.reps = orb, K, reps
        assert K * 2 * R == N
        # multigraph
        M = np.zeros((K, K), dtype=object)
        lamA = np.zeros(K, dtype=object); lamB = np.zeros(K, dtype=object); lrot = np.zeros(K, dtype=object)
        for a, x in enumerate(reps):
            for i in range(n):
                y = x ^ (1 << i); b = orb[y]
                if b != a: M[a][b] += 1
                else:
                    idx = [j for j, m in enumerate(self.maps) if m[x] == y][0]
                    if idx < R: lrot[a] += 1
                    elif (idx - R) % 2 == 0: lamA[a] += 1
                    else: lamB[a] += 1
        self.M, self.lamA, self.lamB, self.lrot = M, lamA, lamB, lrot

def ham_from(M, u0):
    """f[v] = number of Hamiltonian paths (edge sequences) from u0 ending at v."""
    K = len(M)
    full = (1 << K) - 1
    f = {1 << u0: np.array([1 if v == u0 else 0 for v in range(K)], dtype=object)}
    # process by popcount layers
    layer = f
    for size in range(1, K):
        nxt = {}
        for S, vec in layer.items():
            g = vec.dot(M)
            for v in range(K):
                if not (S >> v) & 1 and g[v]:
                    T = S | (1 << v)
                    w = nxt.get(T)
                    if w is None:
                        w = np.zeros(K, dtype=object); nxt[T] = w
                    w[v] += g[v]
        layer = nxt
    return layer.get(full, np.zeros(K, dtype=object))

def rank2(rows):
    rows = list(rows); r = 0
    while rows:
        p = rows.pop()
        if p == 0: continue
        r += 1; lb = p & -p
        rows = [x ^ p if x & lb else x for x in rows]
    return r
def partitions(total, parts):
    # multisets of (len, sign) with lengths from parts summing to total, canonical order
    opts = [(L, sg) for L in parts for sg in (0, 1)]
    res = []
    def rec(i, rem, cur):
        if rem == 0: res.append(list(cur)); return
        for j in range(i, len(opts)):
            if opts[j][0] <= rem:
                cur.append(opts[j]); rec(j, rem - opts[j][0], cur); cur.pop()
    rec(0, total, [])
    return res
def find_s(h, cycles):
    R = order(h); L = max(len(c) for c in cycles)
    Omax = [c for c in cycles if len(c) == L][0]
    res = []
    def rec(idx, used, cur):
        if idx == len(cycles):
            res.append(dict(cur)); return
        c = cycles[idx]
        for j, d in enumerate(cycles):
            if j in used or len(d) != len(c): continue
            for off in range(len(d)):
                m = {c[k]: d[(off - k) % len(d)] for k in range(len(c))}
                cur.update(m); rec(idx + 1, used | {j}, cur)
    rec(0, frozenset(), {})
    perms = [tuple(m[i] for i in range(n)) for m in res]
    hinv = inv(h); good = []
    for p in perms:
        if any(p[p[i]] != i for i in range(n)): continue
        fixed = [i for i in range(n) if p[i] == i]
        fo = [i for i in fixed if i in Omax]
        if len(fo) != 2: continue
        # t must be pair-symmetric, with exactly one 1 on fixed coords (in Omax): enumerate pair patterns
        pairs = [(i, p[i]) for i in range(n) if i < p[i]]
        for i0 in fo:
            for bits in range(1 << len(pairs)):
                t = 1 << i0
                for b, (i, j) in enumerate(pairs):
                    if (bits >> b) & 1: t |= (1 << i) | (1 << j)
                s = (t, p)
                if mul(mul(s, h), s) != hinv: continue
                if len(minus_coords(mul(h, s))) != 1: continue
                good.append(s)
    return good

def solve_affine(eqs, nvar):
    # eqs: list of (mask, rhs). returns (particular, kernel basis) or None
    piv = {}
    for r, b in eqs:
        for p, (pr, pb) in piv.items():
            if (r >> p) & 1: r ^= pr; b ^= pb
        if r:
            p = (r & -r).bit_length() - 1
            for p2 in list(piv):
                if (piv[p2][0] >> p) & 1: piv[p2] = (piv[p2][0] ^ r, piv[p2][1] ^ b)
            piv[p] = (r, b)
        elif b: return None
    x0 = 0
    for p, (pr, pb) in piv.items():
        if pb: x0 |= 1 << p
    free = [j for j in range(nvar) if j not in piv]
    basis = []
    for fcol in free:
        x = 1 << fcol
        for p, (pr, pb) in piv.items():
            if (pr >> fcol) & 1: x |= 1 << p
        basis.append(x)
    return x0, basis
def conjugators(src, dst):
    """all g in B_n with g src[i] g^-1 = dst[i] for all i."""
    ps = [g[1] for g in src]; pd = [g[1] for g in dst]
    # orbits of <ps> on coordinates
    seen = [False] * n; orbs = []
    for i in range(n):
        if seen[i]: continue
        o = [i]; seen[i] = True
        for x in o:
            for p in ps:
                y = p[x]
                if not seen[y]: seen[y] = True; o.append(y)
        orbs.append(o)
    res = []
    def extend(pm, used, base, img):
        # propagate pm from base->img along generators; return new dict or None
        new = {base: img}; stack = [base]
        while stack:
            x = stack.pop()
            for p, pp in zip(ps, pd):
                y = p[x]; yi = pp[new[x]]
                if y in new:
                    if new[y] != yi: return None
                else:
                    new[y] = yi; stack.append(y)
        vals = list(new.values())
        if len(set(vals)) != len(vals) or any(v in used for v in vals): return None
        return new
    def rec(k, pm, used):
        if k == len(orbs):
            p = tuple(pm[i] for i in range(n))
            # translation: t + P_{pd}(t) = t_d + P_p(t_s) for each generator
            eqs = []
            for gs, gd in zip(src, dst):
                rhs = gd[0] ^ P(p, gs[0])
                for j in range(n):
                    # coordinate j of t + P_pd(t): t_j + t_{pd^{-1}(j)}
                    mask = 1 << j
                    pj = gd[1].index(j)
                    mask ^= 1 << pj
                    eqs.append((mask, (rhs >> j) & 1))
            sol = solve_affine(eqs, n)
            if sol is None: return
            x0, basis = sol
            ts = [x0]
            for b in basis: ts += [t ^ b for t in ts]
            for t in ts: res.append((t, p))
            return
        base = orbs[k][0]
        for img in range(n):
            if img in used: continue
            new = extend(pm, used, base, img)
            if new is None: continue
            pm.update(new)
            rec(k + 1, pm, used | set(new.values()))
            for x in new: del pm[x]
    rec(0, {}, frozenset())
    return res
def analyse(h, s, verbose=False):
    D = Dih(h, s); R = D.R; K = D.K; orb = D.orb
    Dset = set(D.elems)
    # normalizer
    NDl = []
    for j in range(1, R, 2):
        hj = power(h, j)
        for i in range(R):
            NDl += conjugators([h, s], [hj, mul(power(h, i), s)])
    for g in NDl[:50]:
        assert mul(mul(g, h), inv(g)) in Dset and mul(mul(g, s), inv(g)) in Dset
    Wsize = len(NDl) // (2 * R)
    assert len(NDl) % (2 * R) == 0
    # semi-edges: D-orbits of edges (x, i) fixed by a reflection; canonical label = frozenset of (vertex-orbit, ...)
    # label an edge-orbit by the minimum over D of (min endpoint, direction)
    def edge_orbit(x, i):
        best = None
        for d, m in zip(D.elems, D.maps):
            y = int(m[x]); j = d[1][i]; z = y ^ (1 << j)
            lab = (min(y, z), j)
            if best is None or lab < best: best = lab
        return best
    EA = {}; EB = {}
    for a, x in enumerate(D.reps):
        for i in range(n):
            y = x ^ (1 << i)
            if orb[y] != a: continue
            idx = [jj for jj, m in enumerate(D.maps) if m[x] == y][0]
            if idx < R: continue
            lab = edge_orbit(x, i)
            (EA if (idx - R) % 2 == 0 else EB)[lab] = (x, i)
    def act(g, lab):
        x, i = lab
        y = g[0] ^ P(g[1], x); j = g[1][i]
        return edge_orbit(y, j)
    def stab_orbits(Eset):
        labs = list(Eset); out = Counter(); seen = set()
        for lab in labs:
            if lab in seen: continue
            st = 0; o = set()
            for g in NDl:
                l2 = act(g, lab)
                o.add(l2)
                if l2 == lab: st += 1
            seen |= o
            assert st % (2 * R) == 0
            ws = st // (2 * R)
            assert len(o) * ws == Wsize
            out[ws] += 1
        return out
    sa = stab_orbits(EA); sb = stab_orbits(EB)
    return dict(K=K, W=Wsize, nEA=len(EA), nEB=len(EB), stabA=dict(sa), stabB=dict(sb), mA=ntrans(s), mB=ntrans(mul(h, s)))

def v2(x):
    if x == 0: return 99
    k = 0
    while x % 2 == 0: x //= 2; k += 1
    return k

if __name__ == "__main__":
    mode = sys.argv[1]; nn = int(sys.argv[2]); setup(nn)
    L = 1 << ((nn - 1).bit_length() - 1)
    tot = 0
    for rt in partitions(nn - L, [l for l in (1, 2, 4, 8, 16) if l <= L]):
        ctype = [(L, 1)] + rt
        h, cycles = make_h(ctype)
        good = find_s(h, cycles)
        seen = set(); out = Counter(); reps = []
        for s in good:
            D = Dih(h, s)
            key = frozenset(D.elems)
            if key in seen: continue
            seen.add(key)
            # B_n-conjugacy of the groups D with this h: g D g^-1 = D' iff g h g^-1 = h^j (j odd)
            # and g s g^-1 = h^k s' for some k
            R = D.R
            if any(conjugators([h, s], [power(h, j), mul(power(h, k), s2)])
                   for s2 in reps for j in range(1, R, 2) for k in range(R)):
                continue
            reps.append(s)
            K = D.K
            At = (D.M + np.diag(D.lamA + D.lamB + D.lrot)) % 2
            E = (At + (nn % 2) * np.eye(K, dtype=object)) % 2
            rows = [sum(int(E[i][j]) << j for j in range(K)) for i in range(K)]
            sq0 = not (E.dot(E) % 2).any()
            r = analyse(h, s)
            rec = [("K", K), ("E^2=0", sq0), ("rank E", rank2(rows)), ("|W|", r['W']),
                   ("mA", r['mA']), ("mB", r['mB']), ("#E_A", r['nEA']), ("#E_B", r['nEB']),
                   ("stab on E_A", str(r['stabA'])), ("stab on E_B", str(r['stabB']))]
            if mode == "counts":
                H = [ham_from(D.M, u) for u in range(K)]
                minv = min(v2(int(H[u][v])) for u in range(K) for v in range(K) if u != v)
                T = sum(int(D.lamA[u]) * int(H[u][v]) * int(D.lamB[v]) for u in range(K) for v in range(K))
                assert T % r['W'] == 0
                rec += [("min v2 H(u,v)", minv), ("semi-paths A->B", T), ("O_D", T // r['W'])]
                tot += T // r['W']
            out[tuple(rec)] += 1
        if good: print("n", nn, "h type", ctype, "groups D", len(seen), "conjugacy classes", len(reps))
        for k, c in out.items():
            print("   x%d  " % c + "  ".join("%s %s" % kv for kv in k))
    if mode == "counts": print("sum of O_D over the conjugacy classes of groups D:", tot)
