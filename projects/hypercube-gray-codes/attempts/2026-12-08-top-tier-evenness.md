# Attempt: evenness of the number of top-tier orbits for all n

- **Date(s):** 2026-12-08
- **Target:** the open question in `metadata.yaml`: for every n ≥ 5, the number O_max(n) of
  B_n-orbits of Hamiltonian cycles of Q_n whose stabilizer has the largest possible order
  2^(⌈log₂ n⌉ + 1) (Theorem R1(4)) is even. This would give 2^(n − ⌈log₂ n⌉) n! | a(n) for all
  n ≥ 5. Known values: 2, 20, 1326, 22122320, 36777920, 186477274069155456 (n = 5, …, 10;
  Computations R2, R8, R13).
- **Outcome:** inconclusive. No proof. A reformulation (proved below for n not a power of 2),
  an independent recount for n = 5, 6, 7, a negative result on symmetry pairings for n = 6, and
  a parity identity from a path-exchange argument that does not close.
- **AI involvement:** [`ai-contributions.md#ai-17`](../ai-contributions.md#ai-17)

## Setting

Let n ≥ 5 not be a power of 2, r = ⌈log₂ n⌉, N = 2^n. By Theorem R1 and Theorem R12(4), the
stabilizer of a top-tier cycle C is a dihedral group D = ⟨h, s⟩ of order 2^(r+1) acting freely
on the vertices, where h has order 2^r and rotates C by ±N/2^r positions (the minimal rotation),
and s is a reflection of C. The 2^r reflections of D form two D-conjugacy classes, {h^(2k) s}
(type A, the class of s) and {h^(2k+1) s} (type B); by Theorem R12(4) no element of N(⟨h⟩)
maps one class to the other. Write z = h^(2^(r−1)), the central involution of D, C(h, s) for
the centralizer of h and s in B_n, and G(h, s) for the set of Hamiltonian cycles with
stabilizer D on which h is the minimal rotation.

## Approach and results

**1. Reformulation (proved).** Let (h, s) be as above with s of type A.

(a) C(h, s) acts on G(h, s), and the stabilizer of every cycle is D ∩ C(h, s) = ⟨z⟩.

(b) Two cycles of G(h, s) in the same B_n-orbit are in the same C(h, s)-orbit: if gC = C′,
then gDg⁻¹ = D, ghg⁻¹ = h^(±1), and gsg⁻¹ = h^m s with m even (types are preserved), and an
element d ∈ D (a power of h, composed with s if ghg⁻¹ = h⁻¹) gives dg ∈ C(h, s) with dgC = C′.

(c) Every top-tier orbit meets G(h, s) for exactly one B_n-class of pairs (h, s) with s of type
A, since D acts transitively by conjugation on its pairs (minimal rotation, type-A reflection).

Hence the number of top-tier orbits belonging to the class of (h, s) is
O(h, s) = 2 |G(h, s)| / |C(h, s)|, and O_max(n) = Σ O(h, s) over the classes with s of type A.
So **O_max(n) is even if |C(h, s)| divides |G(h, s)| for every such class**, and this
divisibility is equivalent to the evenness of each O(h, s). The divisibility is not implied by
(a), which gives only |C(h, s)|/2 | |G(h, s)|. For n = 8, 9, 10 the per-class contributions
printed in `experiments/2026-12-06-general-quotients/high_order_results.txt` are integers and
sum to O_max(n) over all classes, as the values |G(h, s)| / |C(h, s)| do here; that they are the
same quantity was not re-derived (n = 8 is a power of 2, where (b) needs another argument).

**2. Independent recount for n = 5, 6, 7 (computation).** A new program
(`experiments/2026-12-08-top-tier-evenness/toptier.py`, no code shared with the earlier
counters) enumerates G(h, s) for every class and counts B_n-orbits by canonical transition
words. It gives O_max = 2, 20, 1326, in agreement with R2 and with
`2026-12-06-dihedral-check`, and in every class the number of orbits equals
2 |G(h, s)| / |C(h, s)| with |G(h, s)| / |C(h, s)| = 1 (n = 5); 7, 3 (n = 6);
60, 112, 219, 28, 104, 140 (n = 7). Odd ratios occur, so O(h, s) is often divisible by 2
and not by 4.

**3. No pairing by symmetries (computation, n = 6).** A cycle of G(h, s) is determined by a
path c_0, …, c_(K−1), K = N/2^(r+1), that meets each D-orbit once, with s(c_0) adjacent to c_0
and hs(c_(K−1)) adjacent to c_(K−1) (each cycle gives 2 such paths). For n = 6, the elements
g ∈ B_n with g(Paths) = Paths are exactly the elements of C(h, s), and no g ∈ B_n maps the
reversed paths onto Paths. So for n = 6 no element of B_n, with or without reversal of the
path, induces a fixed-point-free involution on the orbits; a proof must use an operation that
is not induced by an automorphism of Q_n. (For n = 5, K = 2 and such maps exist.) This extends
the earlier check, recorded in `metadata.yaml`, that no larger quotient automorphism pairs the
orbits of Q_6 of type (4−)(2−).

**4. A parity identity from Pósa rotations (proved, with one computational hypothesis).** Let
T be the set of paths c_0, …, c_(K−1) meeting each D-orbit once with s(c_0) adjacent to c_0
(no condition at the end), and N_s = {g ∈ B_n : gs = sg, g⟨h⟩g⁻¹ = ⟨h⟩}. For the end w of
P ∈ T, let λ_A(w), λ_B(w), λ_rot(w) be the numbers of type-A reflections, type-B reflections
and non-trivial rotations d ∈ D with d(w) adjacent to w. A Pósa rotation at the end (add the
edge from w to a neighbour u = d(c_j), j < K − 1, u ≠ c_(K−2), and continue with
d⁻¹(c_(K−2)), …, d⁻¹(c_(j+1)) reversed) is a symmetric relation on T, and P has exactly
n − 1 − λ_A(w) − λ_B(w) − λ_rot(w) rotations. N_s normalizes D, so it acts on T and commutes
with rotations. If N_s acts freely on T (checked by computation for n = 5, 6, 7; not proved),
the handshake lemma on the quotient graph gives, with sums over N_s-orbits of T,

  O_D = Σ λ_B ≡ (n − 1)·|T/N_s| + Σ λ_A + Σ λ_rot + F  (mod 2),

where O_D is the number of top-tier orbits with stabilizer conjugate to D (a sum of values
O(h′, s′) from point 1, and O_max(n) is the sum of the O_D), and F is the number of edge orbits
whose edge is reversed by an element of N_s. The equality O_D = Σ λ_B holds because closing P
with a type-B reflection r at w yields a top-tier cycle with stabilizer D, each cycle arises
from 4 pairs (P, r) (the endpoints of its two s-fixed edges), and [N(D) : N_s] = 2^(r−1)
(Theorem R12(4)). The identity was checked in every class for n = 5, 6, 7.

## Where it fails

The identity in point 4 transfers the question to other parities, none of which could be
controlled:

- Σ λ_A counts pairs (P, r′) with a type-A reflection r′ at the end; their closures are
  2-factors with a smaller dihedral symmetry. The involution (P, r′ = h^(2k) s) ↦
  (h^(−k) reversed P, h^(−2k) s) acts on these pairs and commutes with N_s, but it has fixed
  N_s-orbits in every class computed (between 1 and 58), so Σ λ_A is not even for a formal
  reason. Fixed orbits are "palindromic" paths, mapped to their reverse by an element of N(D).
- F is non-zero for n = 5 and n = 7.
- For even n, the parity of |T/N_s| enters, and no argument for it was found.
- The freeness of the action of N_s on T was not proved.

The demonstrated obstruction is point 3 (for n = 6): no symmetry of Q_n gives the pairing. The
failure of point 4 is a step that could not be completed, not a demonstrated obstruction.

## What was learned

- A sufficient condition, stronger than the question, is |C(h, s)| | |G(h, s)| in every class
  (equivalent to the evenness of every class contribution, not only of their sum). For n = 6,
  proving it needs an argument that does not come from an automorphism of Q_n.
- A possible continuation: the palindromic paths of point 4 are determined by their first half
  and an end condition, which suggests an induction on K that halves the path length. Not tried.
- For r = 3 (n = 5, 6, 7) the numbers λ_A, λ_B are constant over the vertices in every active
  class (computed), so every path of T can be closed; for r ≥ 4 the average of λ_B is below 1
  (the reflections of type B have at least 2^(r−2) transpositions), so this simplification does
  not extend.

## References

- Experiment: [`experiments/2026-12-08-top-tier-evenness/`](../experiments/2026-12-08-top-tier-evenness/).
- Theorem R1, Theorem R12(4), Computations R2, R8, R13 (`results.md`).
- A. G. Thomason, Hamiltonian cycles and uniquely edge colourable graphs, *Ann. Discrete Math.*
  3 (1978), 259–268 (the exchange-graph parity argument adapted in point 4; reference checked
  against the bibliography of arXiv:1812.05650, not against the original).
