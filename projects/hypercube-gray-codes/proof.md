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
