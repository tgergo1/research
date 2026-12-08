#!/usr/bin/env python3
"""Test of the 2-group form of Conjecture F on 16-vertex graphs (follow-up, 2026-12-08).

Statement tested: L^2 = 0 (mod 2), P a 2-group of automorphisms fixing u != v  =>  2|P| divides Ham(u,v).

  cayley            all Cayley graphs Cay(Z_2^4, S), |S| >= 3, up to GL(4,2) (A^2 = |S| I mod 2 holds for
                    every such graph); u = 0, every v != 0, P = a Sylow 2-subgroup of the group of linear
                    maps fixing S and v (only its order is used)
  perturbed SEED T  T graphs obtained from a random Cay(Z_2^4, S0) and a random 2-group P of linear maps
                    fixing S0 and v by toggling the cliques on the P-orbits of random kernel vectors of L
                    (even weight, pairwise orthogonal); this keeps L^2 = 0 and the P-invariance and
                    destroys the translations in most cases

Counts modulo 2^64. "slack" = v_2(Ham) - v_2(2|P|), capped at 3; "zero" = no Hamiltonian path.
"""
import itertools, os, random, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from oddpart import ham_all as _ham, v2
def ham_all(M, starts):
    H = _ham(M, starts=starts)
    return [[int(x) for x in H[s]] for s in starts]
k = 4; N = 1 << k
def pc(x): return bin(x).count("1")
def span_ok(imgs):
    sp = {0}
    for x in imgs:
        if x in sp: return False
        sp |= {s ^ x for s in sp}
    return True
GL = []
for imgs in itertools.permutations(range(1, N), k):
    if span_ok(imgs):
        tab = [0] * N
        for x in range(N):
            y = 0
            for i in range(k):
                if (x >> i) & 1: y ^= imgs[i]
            tab[x] = y
        GL.append(tuple(tab))
def compose(g, h): return tuple(g[h[x]] for x in range(N))
def gen(gens, cap=200):
    G = {tuple(range(N))}; fr = list(G)
    while fr:
        nx = []
        for a in fr:
            for g in gens:
                b = compose(g, a)
                if b not in G:
                    G.add(b); nx.append(b)
                    if len(G) > cap: return None
        fr = nx
    return G
def kernel(rows):
    # kernel of symmetric matrix given by row bitmasks: solve rows . x = 0
    n = len(rows); basis = []
    # brute force is fine for N = 16
    piv = {}; R = []
    for r in rows:
        x = r
        for p, b in piv.items():
            if (x >> p) & 1: x ^= b
        if x:
            p = x.bit_length() - 1
            for q in list(piv):
                if (piv[q] >> p) & 1: piv[q] ^= x
            piv[p] = x
    free = [i for i in range(n) if i not in piv]
    for f in free:
        v = 1 << f
        for p, b in piv.items():
            if (b >> f) & 1: v |= 1 << p
        basis.append(v)
    return basis
def appv(g, c):
    y = 0
    for x in range(N):
        if (c >> x) & 1: y |= 1 << g[x]
    return y
def ispow2(x): return x & (x - 1) == 0
def two(x):
    p = 1
    while x % 2 == 0: x //= 2; p *= 2
    return p

def run_cayley():
    seen = set(); st = Counter(); bad = []; reps = []
    mark = bytearray(1 << 15)
    for mask in range(1, 1 << 15):
        if mark[mask]: continue
        S = [i + 1 for i in range(15) if (mask >> i) & 1]
        stabS = []
        for g in GL:
            m2 = 0
            for s_ in S: m2 |= 1 << (g[s_] - 1)
            mark[m2] = 1
            if m2 == mask: stabS.append(g)
        seen.add(mask)
        Sset = set(S)
        if len(S) < 3: continue
        M = [[1 if (a ^ b) in Sset else 0 for b in range(N)] for a in range(N)]
        H = ham_all(M, starts=[0])[0]
        for v in range(1, N):
            P = two(sum(1 for g in stabS if g[v] == v))
            val = v2(H[v]); need = v2(2 * P)
            if val == 99: st[(P, "zero")] += 1
            else: st[(P, val >= need)] += 1
            if val < need: bad.append((S, v, P, H[v]))
    print("distinct connection sets (up to GL):", len(seen))
    for key, c in sorted(st.items(), key=lambda kv: (kv[0][0], str(kv[0][1]))): print("  stabilizer 2-part %d: holds %s: %d pairs" % (key[0], key[1], c))
    print("failures:", len(bad))
    for b in bad[:15]: print("   S", b[0], "v", b[1], "P", b[2], "Ham", b[3], "v2", v2(b[3]))

def run_perturbed():
    random.seed(int(sys.argv[2])); trials = int(sys.argv[3])
    st = Counter(); bad = []; done = 0; noncay = 0
    while done < trials:
        size = random.randint(3, 12)
        S0 = set(random.sample(range(1, N), size))
        v = random.randrange(1, N)
        H = [g for g in GL if g[v] == v and all(g[s] in S0 for s in S0)]
        two_el = [g for g in H if g != tuple(range(N)) and compose(g, g) == tuple(range(N)) or compose(compose(g, g), compose(g, g)) == tuple(range(N)) and g != tuple(range(N))]
        if len(two_el) < 2: continue
        P = gen(random.sample(two_el, min(len(two_el), random.choice([1, 2, 2, 3]))), cap=64)
        if P is None or not ispow2(len(P)) or len(P) < 2: continue
        rows = [0] * N
        for a in range(N):
            for b in range(N):
                if (a ^ b) in S0: rows[a] |= 1 << b
            if size % 2: rows[a] |= 1 << a
        ok = True
        for rnd in range(random.randint(1, 4)):
            ker = kernel(rows)
            assert all(pc(r & c) % 2 == 0 for r in rows for c in ker)
            for attempt in range(200):
                c = 0
                for b in ker:
                    if random.getrandbits(1): c ^= b
                orb = set(appv(g, c) for g in P)
                if c and pc(c) % 2 == 0 and all(pc(x & y) % 2 == 0 for x in orb for y in orb): break
            else:
                continue
            for x in orb:
                for a in range(N):
                    if (x >> a) & 1: rows[a] ^= x
        assert all(pc(rows[a] & rows[b]) % 2 == 0 for a in range(N) for b in range(N)), "L^2"
        assert all(pc(r) % 2 == 0 for r in rows)
        assert all(((rows[a] >> b) & 1) == ((rows[g[a]] >> g[b]) & 1) for g in P for a in range(N) for b in range(N)), "inv"
        M = [[(rows[a] >> b) & 1 if a != b else 0 for b in range(N)] for a in range(N)]
        # is it still translation invariant?
        cay = all(M[a][b] == M[0][a ^ b] for a in range(N) for b in range(N))
        Hc = ham_all(M, starts=[0])[0]
        val = v2(Hc[v]); need = v2(2 * len(P))
        done += 1; noncay += (not cay)
        if val == 99: st[(len(P), cay, "zero")] += 1
        else:
            st[(len(P), cay, "slack %d" % min(val - need, 3) if val >= need else "FAIL")] += 1
            if val < need: bad.append((sorted(S0), v, len(P), Hc[v]))
    print("graphs", done, "not translation invariant", noncay)
    for key, c in sorted(st.items(), key=lambda kv: (kv[0][0], kv[0][1], kv[0][2])): print("  |P| %d, Cayley %s, %s: %d" % (key + (c,)))
    print("failures:", len(bad), bad[:10])

if __name__ == "__main__":
    if sys.argv[1] == "cayley": run_cayley()
    else: run_perturbed()
