# Results

Precise statements of the results of this project. Each result has an HTML anchor
(`<a id="r1"></a>`) that matches its `statement_ref` in `metadata.yaml` and follows the structure of
[`templates/theorem.md`](../../templates/theorem.md).

The status of each result is recorded in `metadata.yaml`; do not duplicate it here in a
way that could drift. Distinguish explicitly between:

- statements proved here (with proof in `proof.md`),
- statements quoted from the literature (with citation),
- statements that are formally verified (with Lean declaration, see `verification.md`).

Notation: G is a simple graph on K vertices with Laplacian L; τ is an automorphism of G with
τ² = 1; u and v are vertices fixed by τ; ρ is the rank of L over F_2; Ham(u, v) is the number of
Hamiltonian paths from u to v.

R1 to R5 are formally verified: they have complete Lean proofs, and the researcher reviewed
the formal statements on 2027-01-01 ([`verification.md`](verification.md)). R6 and R7 have complete
Lean proofs, but the researcher's review of their formal statements is not recorded. A line-by-line
check of the written proofs by a person is not recorded for any result.

<a id="r1"></a>
## Theorem R1: low rank

**Statement.** Suppose that τ moves at least four vertices. Let M be a K × K matrix over F_2 with
M_xy = 1 if and only if x and y are adjacent, for all x ≠ y (the diagonal of M is arbitrary). If
2 · rank M + 1 < K, then 4 | Ham(u, v).

**Assumptions.** None beyond the hypotheses. L² ≡ 0 is not assumed.

**Attribution.** Original to the project `hypercube-gray-codes` (Corollary 11 (b) of the attempt
record of 2026-12-31). Statement and proof by an AI system ([`ai-contributions.md`](ai-contributions.md)).

**Proof.** See [proof.md](proof.md#proof-of-r1).

**Formal verification.** Formally verified in Lean as
`Research.Projects.SymmetricHamiltonianPathsMod4.four_dvd_card_hamiltonian_of_rank`.

**Correspondence of the formal statement.** See the report in [`verification.md`](verification.md).

**Dependencies.** None.

**Remarks.** With M = L this covers every graph with K > 2ρ + 1.

<a id="r2"></a>
## Theorem R2: K ≡ 1 (mod 4)

**Statement.** Suppose that L² ≡ 0 (mod 2), K ≡ 1 (mod 4), and τ moves at least four vertices.
Then 4 | Ham(u, v).

**Assumptions.** None beyond the hypotheses.

**Attribution.** As for R1 (Theorem 12.3 of the attempt record, with Theorem H).

**Proof.** See [proof.md](proof.md#proof-of-r2).

**Formal verification.** Formally verified in Lean as
`Research.Projects.SymmetricHamiltonianPathsMod4.four_dvd_of_card_mod_four_eq_one`.

**Correspondence of the formal statement.** See the report in [`verification.md`](verification.md).

**Dependencies.** R1 for K > 2ρ + 1.

<a id="r3"></a>
## Theorem R3: K ≡ 2 (mod 4)

**Statement.** Suppose that L² ≡ 0 (mod 2), K ≡ 2 (mod 4), u ≠ v, and τ moves 6 or at least 10
vertices. Then 4 | Ham(u, v).

**Assumptions.** None beyond the hypotheses.

**Attribution.** As for R1 (Corollary 15.9 of the attempt record, with Corollary 7).

**Proof.** See [proof.md](proof.md#proof-of-r3).

**Formal verification.** Formally verified in Lean as
`Research.Projects.SymmetricHamiltonianPathsMod4.four_dvd_of_card_mod_four_eq_two`.

**Correspondence of the formal statement.** See the report in [`verification.md`](verification.md).

**Dependencies.** R1 for K > 2ρ; R5 for K = 2ρ.

**Remarks.**
- "Six" cannot be replaced by "four". The attempt record of 2026-12-08 (point 15) has a graph with
  K = 10, L² ≡ 0 and an involution that moves four vertices, for which 42 Hamiltonian paths join
  two fixed vertices. This is a computation, not a Lean result.
- Whether the conclusion holds for exactly eight moved vertices is open.
- The Lean file `Examples` has a graph with K = 10, ρ ≥ 5 and six moved vertices that satisfies
  the hypotheses and has a Hamiltonian path between the two fixed vertices. R1 does not cover it.

<a id="r4"></a>
## Theorem R4: K ≡ 7 (mod 8)

**Statement.** Suppose that L² ≡ 0 (mod 2), K ≡ 7 (mod 8), u ≠ v, and τ moves 6 or at least 10
vertices. Then 4 | Ham(u, v).

**Assumptions.** None beyond the hypotheses.

**Attribution.** As for R1 (part of Proposition 8 of the attempt record).

**Proof.** See [proof.md](proof.md#proof-of-r4).

**Formal verification.** Formally verified in Lean as
`Research.Projects.SymmetricHamiltonianPathsMod4.four_dvd_of_card_mod_eight_eq_seven`.
R2, R3 and R4 are stated together as `four_dvd_card_hamiltonian_paths`.

**Correspondence of the formal statement.** See the report in [`verification.md`](verification.md).

**Dependencies.** R1 for K > 2ρ + 1; R5 for K = 2ρ + 1.

**Remarks.** R4 is a special case of R7, because six moved and two fixed vertices need K ≥ 8.

<a id="r5"></a>
## Theorem R5: reduction to minors modulo 2

**Statement.** Suppose that L² ≡ 0 (mod 2), u ≠ v, and τ moves 6 or at least 10 vertices. Let X be
the set of the sets I of vertices, not containing u or v, for which over F_2 both the minor of L
with rows and columns I and the minor of L with rows V ∖ (I ∪ {v}) and columns V ∖ (I ∪ {u}) are
nonzero. Then Ham(u, v) ≡ ±|X| (mod 4), where the sign depends only on K.

**Assumptions.** None beyond the hypotheses. There is no condition on K.

**Attribution.** As for R1 (Theorem 6 of the attempt record).

**Proof.** See [proof.md](proof.md#proof-of-r5).

**Formal verification.** Formally verified in Lean as
`Research.Projects.SymmetricHamiltonianPathsMod4.card_hamiltonian_eq_card_minors`.

**Correspondence of the formal statement.** See the report in [`verification.md`](verification.md).

**Dependencies.** None.

**Remarks.** R5 reduces the case K ≡ 0 (mod 4), K = 2ρ, with 6 or at least 10 moved vertices, to
4 | |X|. For K ≥ 12 this is used in the proof of R6.

<a id="r6"></a>
## Theorem R6: K ≡ 0 (mod 4)

**Statement.** Suppose that L² ≡ 0 (mod 2), K ≡ 0 (mod 4), K ≥ 12, u ≠ v, and τ moves 6 or at least
10 vertices. Then 4 | Ham(u, v).

**Assumptions.** None beyond the hypotheses.

**Attribution.** Original to the project `hypercube-gray-codes`: Corollary 2 of the attempt record of
2027-01-01 ([pull request 29](https://github.com/tgergo1/research/pull/29), not merged when this
was written). Statement and first proof draft by an AI system. The proof given here is a different
one, also by an AI system ([`ai-contributions.md`](ai-contributions.md)).

**Proof.** See [proof.md](proof.md#proof-of-r6).

**Formal statement.** `Research.Projects.SymmetricHamiltonianPathsMod4.four_dvd_of_card_mod_four_eq_zero`
(complete Lean proof; statement review not recorded). R2, R3, R6 and R7 give the conclusion for every
K ≠ 8 when u ≠ v and τ moves 6 or at least 10 vertices; this is stated as
`four_dvd_card_hamiltonian_paths_of_ne_eight`.

**Correspondence of the formal statement.** See the draft in [`verification.md`](verification.md).

**Dependencies.** R1 for K > 2ρ; R5 for K = 2ρ.

**Remarks.**
- K = 8 is excluded. There τ moves exactly six vertices. The conclusion for K = 8 is known only from
  the exhaustive search recorded in [`background.md`](background.md). The proof does not extend to
  K = 8: by the attempt records the underlying statement on codes is false for ρ = 4.
- Whether the conclusion holds for exactly eight moved vertices is open for K = 2ρ.
- The Lean file `Examples` has a graph with K = 12, ρ ≥ 6 and six moved vertices that satisfies the
  hypotheses and has a Hamiltonian path between the two fixed vertices. R1 does not cover it.
- R6 does not by itself settle any class of the hypercube question.

<a id="r7"></a>
## Theorem R7: K ≡ 3 (mod 4)

**Statement.** Suppose that L² ≡ 0 (mod 2), K ≡ 3 (mod 4), K ≥ 11, and τ moves at least four
vertices. Then 4 | Ham(u, v).

**Assumptions.** None beyond the hypotheses.

**Attribution.** As for R6 (Corollary 3 of the attempt record of 2027-01-01, with Theorem H).

**Proof.** See [proof.md](proof.md#proof-of-r7).

**Formal statement.** `Research.Projects.SymmetricHamiltonianPathsMod4.four_dvd_of_card_mod_four_eq_three`
(complete Lean proof; statement review not recorded).

**Correspondence of the formal statement.** See the draft in [`verification.md`](verification.md).

**Dependencies.** R1 for K > 2ρ + 1.

**Remarks.** The Lean file `Examples` has a graph with K = 11, ρ ≥ 5 and four moved vertices that
satisfies the hypotheses and has a Hamiltonian path between the two fixed vertices. R1 does not
cover it.
