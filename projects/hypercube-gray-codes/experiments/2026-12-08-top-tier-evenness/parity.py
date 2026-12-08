#!/usr/bin/env python3
"""Checks for the parity theorem on Hamiltonian paths (third attempt, 2026-12-08).

Theorem (see attempts/2026-12-08-top-tier-evenness.md, third attempt): if the Laplacian L of
a simple graph on K >= 5 vertices satisfies L^2 = 0 (mod 2), then any two distinct vertices
are joined by an even number of Hamiltonian paths.

Graphs are given by the rows of L over F_2 as bit masks (bit b of rows[a] is L[a][b]).

Modes:
  tree              the tree formula  Ham(u,v) = sum_Y tau(G[Y]) prod_{w not in Y} d_Y(w)  (mod 2)
                    on random graphs with 4..8 vertices, against a direct count
  steps K T SEED    T random L with L^2 = 0 on K vertices: the reduced formula (K <= 10, against
                    a direct count) and the degree bound floor(rank/2) of the polynomial P
  small K           all L with L^2 = 0 and rank K/2 on K vertices (K = 4, 6, 8): number of
                    matrices with an odd Hamiltonian path count
  al                thresholds of the low-rank lemma (Amitsur-Levitzki route)
"""
import random, sys
from collections import Counter

def pc(x): return bin(x).count('1')

def rank2(rows):
    rows = list(rows); r = 0
    while rows:
        p = rows.pop()
        if p == 0: continue
        r += 1; lb = p & -p
        rows = [x ^ p if x & lb else x for x in rows]
    return r

def rand_E(K, rho):
    # random totally isotropic U (K x rho): columns mutually orthogonal and self-orthogonal
    cols = []
    tries = 0
    while len(cols) < rho and tries < 2000:
        tries += 1
        v = random.getrandbits(K)
        if bin(v).count('1') % 2: continue
        if any(bin(v & c).count('1') % 2 for c in cols): continue
        cols.append(v)
    rho = len(cols)
    S = [[0]*rho for _ in range(rho)]
    for i in range(rho):
        for j in range(i, rho):
            S[i][j] = S[j][i] = random.getrandbits(1)
    rows = [0]*K
    for a in range(K):
        for b in range(K):
            val = 0
            for i in range(rho):
                if (cols[i] >> a) & 1:
                    for j in range(rho):
                        if S[i][j] and (cols[j] >> b) & 1: val ^= 1
            if val: rows[a] |= 1 << b
    return rows

def ham_mat(adj, K):
    H = []
    for u in range(K):
        f = [dict() for _ in range(1 << K)]
        f[1 << u][u] = 1
        for S in range(1 << K):
            if not f[S]: continue
            for v, c in f[S].items():
                nb = adj[v] & ~S
                while nb:
                    w = (nb & -nb).bit_length() - 1; nb &= nb - 1
                    T = S | (1 << w)
                    f[T][w] = f[T].get(w, 0) + c
        full = f[(1 << K) - 1]
        H.append(sum(1 << v for v in range(K) if full.get(v, 0) % 2))
    return H

def general_formula(adj, K):
    # returns matrix of parities via the tree formula, any graph
    full = (1 << K) - 1
    res = [[0]*K for _ in range(K)]
    for Y in range(1, 1 << K):
        Z = full & ~Y
        if any(pc(adj[w] & Y) % 2 == 0 for w in range(K) if (Z >> w) & 1): continue
        ys = [w for w in range(K) if (Y >> w) & 1]
        lap = [(adj[w] & Y) | ((pc(adj[w] & Y) % 2) << w) for w in ys]
        if rank2(lap) != len(ys) - 1: continue
        zs = [w for w in range(K) if (Z >> w) & 1]
        for u in zs:
            for v in zs:
                if u != v: res[u][v] ^= 1
    return res

def detsub(J, Y, K):
    ys = [w for w in range(K) if (Y >> w) & 1]
    return 1 if rank2([J[w] & Y for w in ys]) == len(ys) else 0
def kernel_basis(rows, K):
    piv = {}
    for r in rows:
        for p, pr in piv.items():
            if (r >> p) & 1: r ^= pr
        if r:
            p = (r & -r).bit_length() - 1
            for p2 in list(piv):
                if (piv[p2] >> p) & 1: piv[p2] ^= r
            piv[p] = r
    free = [j for j in range(K) if j not in piv]
    basis = []
    for fcol in free:
        x = 1 << fcol
        for p, pr in piv.items():
            if (pr >> fcol) & 1: x |= 1 << p
        basis.append(x)
    return basis
def solve(rows, K, target):
    # find z with rows.z = target (bitmask), or None; brute force over combos via elimination
    aug = [(rows[i], (target >> i) & 1) for i in range(K)]
    piv = {}
    for r, b in aug:
        for p, (pr, pb) in piv.items():
            if (r >> p) & 1: r ^= pr; b ^= pb
        if r:
            p = (r & -r).bit_length() - 1
            for p2 in list(piv):
                if (piv[p2][0] >> p) & 1: piv[p2] = (piv[p2][0] ^ r, piv[p2][1] ^ b)
            piv[p] = (r, b)
        elif b: return None
    z = 0
    for p, (pr, pb) in piv.items():
        if pb: z |= 1 << p
    return z

def selfdual_codes(K):
    # enumerate all self-dual codes of length K as sorted tuples of codewords (via DFS on bases)
    half = K // 2; seen = set(); out = []
    evens = [v for v in range(1, 1 << K) if pc(v) % 2 == 0]
    def span(b):
        S = [0]
        for v in b: S += [s ^ v for s in S]
        return S
    def rec(basis, sp):
        if len(basis) == half:
            key = frozenset(sp)
            if key not in seen: seen.add(key); out.append(list(basis))
            return
        key = (len(basis), frozenset(sp))
        if key in seen: return
        seen.add(key)
        for v in evens:
            if v in sp: continue
            if any(pc(v & b) % 2 for b in basis): continue
            rec(basis + [v], sp | {s ^ v for s in sp})
    rec([], {0})
    return out
def sym_invertible(r):
    idx = [(i, j) for i in range(r) for j in range(i, r)]
    for bits in range(1 << len(idx)):
        S = [0] * r
        for b, (i, j) in enumerate(idx):
            if (bits >> b) & 1:
                S[i] |= 1 << j; S[j] |= 1 << i
        if rank2(S) == r: yield S

def run_tree():
    random.seed(1); n = 0
    for K in (4, 5, 6, 7, 8):
        for t in range(40):
            adj = [0] * K
            for i in range(K):
                for j in range(i):
                    if random.random() < 0.5: adj[i] |= 1 << j; adj[j] |= 1 << i
            H = ham_mat(adj, K); R = general_formula(adj, K)
            for u in range(K):
                assert sum(R[u][v] << v for v in range(K)) == H[u] & ~(1 << u), (K, adj, u)
            n += 1
    print("tree formula agrees with the direct count on", n, "random graphs (K = 4..8)")

def run_steps(K, trials, seed):
    random.seed(seed); st = Counter()
    for t in range(trials):
        rho0 = K // 2 if random.random() < 0.6 else random.randint(1, K // 2)
        rows = rand_E(K, rho0); rho = rank2(rows)
        assert all(pc(rows[a] & rows[b]) % 2 == 0 for a in range(K) for b in range(K))   # L^2 = 0
        J = [rows[i] ^ (1 << i) for i in range(K)]
        full = (1 << K) - 1
        z0 = solve(rows, K, full)
        B = kernel_basis(rows, K); d = len(B)
        direct = K <= 10
        if direct:
            H = ham_mat([rows[i] & ~(1 << i) for i in range(K)], K)
        if z0 is None:
            st[(rho, "1 not in im L")] += 1
            if direct: assert not any(H[u] & ~(1 << u) for u in range(K))
            continue
        u = random.randrange(K)
        kk = [0] * (1 << d)
        for c in range(1, 1 << d):
            lb = c & -c; kk[c] = kk[c ^ lb] ^ B[lb.bit_length() - 1]
        vals = [detsub(J, z0 ^ (1 << u) ^ kk[c], K) for c in range(1 << d)]
        anf = vals[:]
        for i in range(d):
            for c in range(1 << d):
                if (c >> i) & 1: anf[c] ^= anf[c ^ (1 << i)]
        deg = max([pc(c) for c in range(1 << d) if anf[c]], default=-1)
        # bound of step (v): (rho-1)//2, and (rho-3)//2 when rho = K/2 is odd (remark after the proof)
        bound = (rho - 3) // 2 if (2 * rho == K and rho % 2 == 1) else (rho - 1) // 2
        assert deg <= bound, (rows, deg, rho)
        st[(rho, "degree of P", deg, "bound", bound)] += 1
        if direct:
            for v in range(K):
                if v == u: continue
                cnt = 0
                for c in range(1 << d):
                    Z = z0 ^ kk[c]
                    if (Z >> u) & 1 and (Z >> v) & 1 and vals[c]: cnt ^= 1
                assert cnt == (H[u] >> v) & 1
    print("K", K, "trials", trials, "seed", seed, "(formula compared with a direct count)" if K <= 10 else "(degree bound only)")
    for k, c in sorted(st.items(), key=str): print("  ", c, k)

def run_small(K):
    r = K // 2
    codes = selfdual_codes(K); Ss = list(sym_invertible(r))
    bad = tot = twins = 0
    for basis in codes:
        for S in Ss:
            rows = [0] * K
            for a in range(K):
                sa = 0
                for i in range(r):
                    if (basis[i] >> a) & 1: sa ^= S[i]
                row = 0
                for j in range(r):
                    if (sa >> j) & 1: row ^= basis[j]
                rows[a] = row
            assert all(((rows[a] >> b) & 1) == ((rows[b] >> a) & 1) for a in range(K) for b in range(K))
            assert rank2(rows) == r and all(pc(rows[a] & rows[b]) % 2 == 0 for a in range(K) for b in range(K))
            H = ham_mat([rows[i] & ~(1 << i) for i in range(K)], K)
            tot += 1
            if any(H[u] & ~(1 << u) for u in range(K)): bad += 1
            # twin pairs: two vertices with equal rows of L (same neighbours outside the pair)
            tw = [(a, b) for a in range(K) for b in range(a + 1, K) if rows[a] == rows[b]]
            if len(set(x for t in tw for x in t)) == K and len(tw) == K // 2: twins += 1
    print("K", K, "self-dual codes", len(codes), "invertible symmetric S", len(Ss),
          "matrices", tot, "with an odd Hamiltonian path count", bad,
          "; graphs whose vertices fall into", K // 2, "disjoint twin pairs:", twins)

def beta(S, x, y, rho):
    t = 0
    for i in range(rho):
        if (x >> i) & 1: t ^= pc(S[i] & y) & 1
    return t

def run_al():
    random.seed(11)
    for rho, K, trials in ((2, 4, 300), (2, 5, 300), (2, 6, 300), (3, 6, 300), (3, 7, 300), (3, 8, 200), (4, 9, 60), (4, 10, 40)):
        st = Counter()
        for _ in range(trials):
            us = [random.getrandbits(rho) for _ in range(K)]
            S = [0] * rho
            for i in range(rho):
                for j in range(i, rho):
                    if random.getrandbits(1): S[i] |= 1 << j; S[j] |= 1 << i
            rows = [sum(beta(S, us[a], us[b], rho) << b for b in range(K)) for a in range(K)]
            H = ham_mat([rows[i] & ~(1 << i) for i in range(K)], K)
            anyodd = any(H[u] & ~(1 << u) for u in range(K))
            wodd = False
            for u in range(K):
                for y in range(1 << rho):
                    t = 0
                    for v in range(K):
                        if v != u and (H[u] >> v) & 1: t ^= beta(S, us[v], y, rho)
                    if t: wodd = True
            st[(anyodd, wodd)] += 1
        print("rho", rho, "K", K, "K-2>=2rho:", K - 2 >= 2 * rho, "K-1>=2rho:", K - 1 >= 2 * rho,
              "(some Ham(u,v) odd, some weighted sum odd):", dict(st))

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "tree": run_tree()
    elif mode == "steps": run_steps(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    elif mode == "small": run_small(int(sys.argv[2]))
    elif mode == "al": run_al()
