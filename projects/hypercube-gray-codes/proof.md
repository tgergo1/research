# Proofs

Human-readable proofs of the results in `results.md`. Each proof begins with an HTML anchor
`<a id="proof-of-<result-id>"></a>` and the statement being proved.

Conventions:

- State every lemma that is used, with a proof or a citation.
- Mark any step that is incomplete or relies on an unverified claim with
  **Gap:** and a description, and do not set the result's status beyond
  `EXPLORATORY` while a gap remains.
- If a step was suggested by an AI system, the proof must nevertheless be complete
  and checked by the researcher; record the contribution in `ai-contributions.md`.

The proofs below were written by an AI system (`ai-contributions.md#ai-1`) and have not yet
been checked by the researcher.

**Quoted fact.** B_n = Aut(Q_n) consists of the maps g(x) = P(x) ⊕ t, where P permutes the
coordinates and t ∈ {0,1}^n, and |B_n| = 2^n n! (see `background.md`).

<a id="proof-of-r1"></a>
## Proof of Theorem R1

*Part 1.* Let g ∈ Stab(C). Then g maps the edge set of C onto itself, so its restriction to
the vertex set is an automorphism of the cycle C (a cycle of length N ≥ 4). Since C passes
through every vertex of Q_n, g is determined by this restriction. So restriction is an
injective homomorphism from Stab(C) into Aut(C), which is the dihedral group of order 2N.
As 2N = 2^(n+1), |Stab(C)| is a power of 2.

*Part 2.* In the dihedral group, the rotations form a cyclic subgroup of index 2, so
R = Stab(C) ∩ (rotations) is cyclic and has index at most 2 in Stab(C). Let g generate R;
its order is |R|, a power of 2. Write g(x) = P(x) ⊕ t. Then g^k(x) = P^k(x) ⊕ t_k for some
t_k, so the order of P divides the order of g, and every cycle of the coordinate permutation
P has a length that is a power of 2 and at most n. Let 2^r be the largest of these lengths;
2^r ≤ 2^⌊log₂ n⌋. Then P^(2^r) is the identity, so g^(2^r) is a translation x ↦ x ⊕ t',
whose square is the identity. Hence the order of g is at most 2^(r+1) ≤ 2^(⌊log₂ n⌋ + 1), and
|Stab(C)| ≤ 2|R| ≤ 2^(⌊log₂ n⌋ + 2).

*Part 3.* By the orbit–stabilizer theorem, a(n) is the sum over the orbits O of B_n on the
Hamiltonian cycles of |B_n| / |Stab(C_O)| for any C_O ∈ O. Each |Stab(C_O)| is a power of 2
(part 1) and at most 2^(⌊log₂ n⌋ + 2) (part 2), so it divides 2^(⌊log₂ n⌋ + 2), and each
term is divisible by 2^n n! / 2^(⌊log₂ n⌋ + 2). For n = 7: 2^7 · 7! / 2^4 = 8 · 5040 = 40320
= 8!. ∎

<a id="proof-of-r3"></a>
## Proof of Corollary R3

Write |B_7| = 2^11 · 315 and, for each orbit O, |Stab(C_O)| = 2^s(O) with s(O) ≤ 4 (R1,
part 2). Orbit–stabilizer gives

    a(7) = Σ_O 2^(11 − s(O)) · 315,   so   a(7) / 8! = a(7) / (2^7 · 315) = Σ_O 2^(4 − s(O)).

Modulo 4 only the orbits with s(O) = 4 and s(O) = 3 contribute:

    a(7) / 8! ≡ #{O : s(O) = 4} + 2 · #{O : s(O) = 3}   (mod 4).

By R2 these numbers are 1326 and 4166525, so a(7)/8! ≡ 1326 + 8333050 = 8334376 ≡ 0
(mod 4), that is, 4 · 8! divides a(7). Finally a(7)/2520 = 16 · a(7)/8!, which is divisible
by 64. ∎

**Why R2 finds every cycle with |Stab| ≥ 8** (used by the computation, recorded here because
the completeness of the search rests on it). By R1, Stab(C) is a subgroup of the dihedral
group of order 2N, of order 8 or 16. A subgroup of order 16 has rotation subgroup of order 8
(it has order 8 or 16, and 16 is excluded by R1, part 2). A subgroup of order 8 is either
cyclic, and then consists of rotations, or dihedral with a rotation subgroup of order 4. So
every such C is invariant under a free cyclic group of order 8 acting on C by rotations (the
first search), or has stabilizer exactly a dihedral group ⟨h, σ⟩ of order 8 in which h
rotates C by N/4 positions and σ is a reflection (the second search). In a dihedral group of
order 8 whose rotation h has order 4, the four reflections are σ, σh, σh², σh³; since N/4 is
even, they are all of the same kind as σ (fixing two vertices of C, or fixing two edges).

<a id="proof-of-r5"></a>
## Proof of Corollary R5

As in the proof of R3, a(7)/8! = Σ_O 2^(4 − s(O)) with s(O) ≤ 4, and modulo 8 only the orbits
with s(O) ≥ 2 contribute:

    a(7) / 8! ≡ #{O : s(O) = 4} + 2 · #{O : s(O) = 3} + 4 · #{O : s(O) = 2}   (mod 8).

By R2 and R4 these numbers are 1326, 4166525 and 5524199587634, so
a(7)/8! ≡ 1326 + 8333050 + 22096798350536 ≡ 6 + 2 + 0 ≡ 0 (mod 8): 8 · 8! divides a(7).
Finally a(7)/2520 = 16 · a(7)/8!, which is divisible by 128. ∎

**The formula behind R4** (the completeness of the count rests on it). Let O_t^X be the number
of orbits whose stabilizer has order t and, inside the dihedral group of the cycle, type X.
By R1, a stabilizer of order 4 is either C = ⟨ρ^(N/4)⟩ (ρ the rotation by one position) or
a Klein group K = {1, ρ^(N/2), τ, τρ^(N/2)} with τ a reflection; a stabilizer of order 8 is
cyclic (C8) or dihedral (D4); one of order 16 is dihedral (D8). For a subgroup H of B_n
let F(H) be the number of cycles C with H ≤ Stab(C), with H acting on C in a prescribed way
(for a Klein group: with a prescribed element as the half-turn). For an orbit with stabilizer
L, the number of its cycles whose stabilizer contains a given conjugate of H is
|N(H)| k / |L|, where k is the number of subgroups of L of the same kind conjugate to H.
Summing F(H) · 4/|N(H)| over the conjugacy classes of H therefore counts every orbit with
stabilizer L with weight 4 k(L)/|L|, where k(L) is the number of subgroups of L of the given
kind. For the cyclic kind k = 1 for C4, C8, D4 and D8; for the Klein kind k = 1 for K, 0 for
C4 and C8, 2 for D4 and 4 for D8. Hence

    O_4 = Σ_[H cyclic] 4 F(H)/|N(H)| + Σ_[K] 4 F(K)/|N(K)| − O_8^(C8)/2 − O_8^(D4)/2
          − O_16/4 − O_8^(D4) − O_16,

the formula evaluated by `combine4.py` (`experiments/2026-12-05-order-four/README.md`).
The reflections in K reverse an edge of the cycle: a reflection that fixes a vertex x of C
is an involution of B_n fixing x, and such an involution fixes at least 2^⌈n/2⌉ > 2 vertices,
all of them on C, while a reflection of C fixes at most two vertices of C.
