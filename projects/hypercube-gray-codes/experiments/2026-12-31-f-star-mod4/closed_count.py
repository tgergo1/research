#!/usr/bin/env python3
"""Remark 15.6: the counts G_1, G_2 and |X_rho| modulo 4 for K = 2 rho, grouped by subcodes.

Random tau-invariant self-dual codes C of length K = 2 rho with a random tau-invariant form
sigma are generated as in even_tau_split.py (tau = (f, f+1)(f+2, f+3)..., a = f, b = f + 1).
For every pair u < v of fixed coordinates, with W0 = V - {u, v, a, b} and W = V - {u, v}:
  G2 = set of I in W0, |I| = rho - 2, with [I a b][I u v] sigma(c_{Ia}, c_{Ib}) = 1,
  G1 = set of J in W0, |J| = rho - 3, with [J a u v][J b u v] sigma(c_{Jab}, c_{Juv}) = 1,
  X  = set of J in W,  |J| = rho - 2, with [J u v] sigma(c_{Ju}, c_{Jv}) = 1.
For an independent set T, Z(T) is the set of coordinates whose column lies in the span of
the columns of T (the zero set of the subcode R(T) of words vanishing on T), and
t(T) = |Z(T)| - |T|.

Assertions (for each of the three families):
 (1) the sets of the family with the same Z form a group whose size is 1 if t = 0, the
     weight of the unique nonzero word of C supported in Z if t = 1, and is divisible by 4
     if t >= 2; hence  |family| = #{T in family : t(T) <= 1}  (mod 4);
 (2) for G2 and X (sets of size rho - 2): |Z(T)| is even, so t(T) = rho (mod 2);
 (3) for G2 and G1: no set of the family is tau-invariant (Proposition 15.1 (iii));
 (4) |family| = #{T in family : t(T) = 0} + 2 #{tau-invariant groups with t = 1 whose size
     is 2 modulo 4}  (mod 4)  (groups that are not tau-invariant come in pairs of equal size);
 (5) Corollary 15.5: with parts 1 to 4 the four parts of observation (13.4) (sums over closed
     index sets: second sum invariant, first sum invariant, second sum other, first sum
     other), part 1 and part 2 equal the sums over all tau-invariant index sets, part 3 and
     part 4 equal |G2|/2 and |G1|/2 modulo 2; parts 1 and 2 vanish for odd m >= 3; parts 1
     and 3 vanish and |G2| = 0 (mod 4) for odd rho.
Reported, per run: the four parts; the residues modulo 4 of |G2|, |G1|, |X|; for G2 and G1 the number of
pairs (u, v) for which the number of tau-orbits of sets with t = 0 is odd; and for each family
the number of pairs (u, v) for which the number of groups in (4) is odd.

Usage: closed_count.py K F CODES SEED [d4]
"""
import itertools
import random
import sys
from collections import Counter, defaultdict

from even_graph_theta import annihilator, inverse
from lift_k2r import gen_code, rand_S
from selfdual_theta import Code, reduce_rows, span


def main():
    K, f, ncodes, seed = map(int, sys.argv[1:5])
    d4 = "d4" in sys.argv
    random.seed(seed)
    rho, m = K // 2, (K - f) // 2
    stats = Counter(); codes = 0; pairs = 0
    for _ in range(ncodes):
        g = gen_code(K, f, d4)
        if g is None:
            continue
        codes += 1
        B, act, tau = g
        Sinv = inverse(rand_S(act), rho)
        basis = [sum(bit << x for x, bit in enumerate(row)) for row in B]
        C = Code(basis, K)
        col = C.col
        words = span(basis)
        srow = [sum(Sinv[i][j] << j for j in range(rho)) for i in range(rho)]

        def sigma(lam, mu):
            t = 0
            for i in range(rho):
                if lam >> i & 1:
                    t ^= bin(srow[i] & mu).count("1") & 1
            return t

        def zero_set(T):
            """mask of the coordinates whose column lies in the span of the columns of T"""
            bt = reduce_rows([col[x] for x in T])
            z = 0
            for x in range(K):
                y = col[x]
                for bb in bt:
                    y = min(y, y ^ bb)
                if not y:
                    z |= 1 << x
            return z

        def check(family, size, name, even_z):
            groups = defaultdict(list)
            for T in family:
                groups[zero_set(T)].append(T)
            low = 0; closed = 0; inv2 = 0
            for z, members in groups.items():
                t = bin(z).count("1") - size
                if even_z:
                    assert bin(z).count("1") % 2 == 0, "odd zero set"
                    assert (t - rho) % 2 == 0
                if t == 0:
                    assert len(members) == 1
                    low += 1; closed += 1
                elif t == 1:
                    inside = [w for w in words if w and not w & ~z]
                    assert len(inside) == 1 and len(members) == bin(inside[0]).count("1")
                    low += len(members)
                    tz = sum(1 << tau[x] for x in range(K) if z >> x & 1)
                    if tz == z and len(members) % 4 == 2:
                        inv2 += 1
                else:
                    assert len(members) % 4 == 0, "group not divisible by 4"
            assert (len(family) - low) % 4 == 0
            assert (len(family) - closed - 2 * inv2) % 4 == 0, "assertion (4)"
            stats[(name + ": number of tau-invariant groups with t = 1 and weight = 2 (mod 4) is odd", inv2 % 2 == 1)] += 1
            return groups

        a, b = f, f + 1
        for u in range(f):
            for v in range(u + 1, f):
                pairs += 1
                W0 = [x for x in range(K) if x not in (u, v, a, b)]
                W = [x for x in range(K) if x not in (u, v)]
                bit = lambda *xs: sum(1 << x for x in xs)
                G2 = []
                for I in itertools.combinations(W0, rho - 2):
                    mk = bit(*I)
                    if C.isb(mk | bit(a, b)) and C.isb(mk | bit(u, v)):
                        ci = [col[x] for x in I]
                        if sigma(annihilator(ci + [col[a]], rho), annihilator(ci + [col[b]], rho)):
                            G2.append(I)
                G1 = []
                for J in itertools.combinations(W0, rho - 3):
                    mk = bit(*J)
                    if C.isb(mk | bit(a, u, v)) and C.isb(mk | bit(b, u, v)):
                        cj = [col[x] for x in J]
                        if sigma(annihilator(cj + [col[a], col[b]], rho),
                                 annihilator(cj + [col[u], col[v]], rho)):
                            G1.append(J)
                X = []
                for J in itertools.combinations(W, rho - 2):
                    mk = bit(*J)
                    if C.isb(mk | bit(u, v)):
                        cj = [col[x] for x in J]
                        if sigma(annihilator(cj + [col[u]], rho), annihilator(cj + [col[v]], rho)):
                            X.append(J)
                # the four parts of observation (13.4) and Corollary 15.5 (a)
                parts = [0, 0, 0, 0]                 # parts 1 to 4, over closed sets
                inv_all = [0, 0]                     # all tau-invariant sets: second sum, first sum
                for I in itertools.combinations(W0, rho - 2):
                    mk = bit(*I)
                    if C.isb(mk | bit(a, v)) and C.isb(mk | bit(b, u)):
                        ci = [col[x] for x in I]
                        if sigma(annihilator(ci + [col[a]], rho), annihilator(ci + [col[b]], rho)):
                            inv = all(tau[x] in I for x in I)
                            inv_all[0] ^= inv
                            if bin(zero_set(I)).count("1") == rho - 2:
                                parts[0 if inv else 2] ^= 1
                for J in itertools.combinations(W0, rho - 3):
                    mk = bit(*J)
                    if C.isb(mk | bit(b, u, v)) and C.isb(mk | bit(a, u, v)):
                        cj = [col[x] for x in J]
                        if sigma(annihilator(cj + [col[b], col[u]], rho),
                                 annihilator(cj + [col[a], col[v]], rho)):
                            inv = all(tau[x] in J for x in J)
                            inv_all[1] ^= inv
                            if bin(zero_set(J)).count("1") == rho - 3:
                                parts[1 if inv else 3] ^= 1
                assert parts[0] == inv_all[0] and parts[1] == inv_all[1], "Corollary 15.5 (a), parts 1, 2"
                assert parts[2] == (len(G2) // 2) % 2 and parts[3] == (len(G1) // 2) % 2, \
                    "Corollary 15.5 (a), parts 3, 4"
                if m % 2 == 1 and m >= 3:
                    assert parts[0] == parts[1] == 0, "Corollary 15.5 (b)"
                if rho % 2 == 1:
                    assert parts[0] == parts[2] == 0 and len(G2) % 4 == 0, "Corollary 15.5 (c)"
                stats[("parts 1 to 4", tuple(parts))] += 1
                g2 = check(G2, rho - 2, "G2", True)
                g1 = check(G1, rho - 3, "G1", False)
                check(X, rho - 2, "X", True)
                for fam in (G2, G1):
                    for T in fam:
                        assert any(tau[x] not in T for x in T), "invariant set in the family"
                stats[("|G2| mod 4", len(G2) % 4)] += 1
                stats[("|G1| mod 4", len(G1) % 4)] += 1
                stats[("|X| mod 4", len(X) % 4)] += 1
                for name, grp, size in (("G2", g2, rho - 2), ("G1", g1, rho - 3)):
                    closed = sum(1 for z in grp if bin(z).count("1") == size)
                    assert closed % 2 == 0
                    stats[(name + ": number of tau-orbits of closed sets is odd", (closed // 2) % 2 == 1)] += 1
    print(f"K = {K}, {f} fixed, m = {m}, rho = {rho}, {'no words of weight 2' if d4 else 'any code'}: "
          f"{codes} codes, {pairs} pairs (u, v)")
    for key, c in sorted(stats.items(), key=str):
        print("  ", key, c)
    print("all assertions passed", flush=True)


if __name__ == "__main__":
    main()
