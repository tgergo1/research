# Research log

Dated, append-only record of the work on this project, including unsuccessful
approaches. Use the entry format in
[`templates/research-log.md`](../../templates/research-log.md). Corrections are made
by adding a new entry that references the earlier one, not by rewriting history.

## 2026-12-08 — Project created from the hypercube attempt record

- **Goal:** give "Theorem T" of the project `hypercube-gray-codes` a project of its own, as
  decided by the researcher on 2026-12-08 (one of two parallel lines of work; scope: check
  of the analytical proof, formalization, assessment of novelty).
- **Work done:** project created; statement recorded in `problem.md`; R1 (Theorem T) and R2
  (Lemma A of the attempt record) stated in `results.md` with self-contained proofs in
  `proof.md`; literature and searches collected in `background.md`. The history of the
  results on that day is in
  [`../hypercube-gray-codes/research-log.md`](../hypercube-gray-codes/research-log.md)
  (entries "Third attempt", "Proof of Theorem T revised", "Two lines of work") and in the
  attempt record [`../hypercube-gray-codes/attempts/2026-12-08-top-tier-evenness.md`](../hypercube-gray-codes/attempts/2026-12-08-top-tier-evenness.md).
- **Results:** R1 and R2 are proof drafts (written proofs, not checked in full by the
  researcher; status `EXPLORATORY`). Numerical checks of the steps of R1 exist
  ([`../hypercube-gray-codes/experiments/2026-12-08-top-tier-evenness/`](../hypercube-gray-codes/experiments/2026-12-08-top-tier-evenness/), `parity.py`).
- **Problems and failed approaches:** approaches that did not give R1 (deletion identities, a
  bordered form of the Amitsur–Levitzki identity, affineness of the principal-minor function
  on the kernel) are listed in the attempt record, section "Third attempt".
- **Statement changes:** none. The statement of R1 is that of the attempt record. The proof
  was revised on 2026-12-08 before this project was created: the cases (K, rank) = (6, 3) and
  (8, 4), first settled by enumeration, are now covered by two arguments of the researcher.
  R2 is stated here with an explicit construction of the factorization E = U S Uᵀ, which the
  attempt record left implicit; the statement is the same.
- **AI involvement:** [`ai-contributions.md#ai-1`](ai-contributions.md#ai-1),
  [`#ai-2`](ai-contributions.md#ai-2), [`#ai-3`](ai-contributions.md#ai-3).
- **Next steps:** the researcher's check of the two proofs (required before
  `PROOF_CANDIDATE`); a systematic literature search (zbMATH Open, MathSciNet) on parity
  theorems for Hamiltonian paths and spanning trees with prescribed degrees; a plan for the
  formalization (matrix-tree theorem over F_2, Hamiltonian path counts, the degree argument).

## 2026-12-31 — Literature search for R1 and R2

- **Goal:** find prior statements of R1 (Theorem T) and R2 (Lemma A), as decided by the researcher
  on 2026-12-31.
- **Work done:** web and arXiv searches and comparison with the closest sources, recorded in
  [`background.md`](background.md); a numerical check of the determinant identity used in the
  comparison ([`experiments/2026-12-31-determinant-identity/`](experiments/2026-12-31-determinant-identity/)).
- **Results:** R2 is known; its novelty is recorded as `KNOWN`. No statement of R1 for graphs with
  even-degree vertices other than the ends was found; since the odd-degree case is classical,
  R1 is recorded as `PARTIALLY_KNOWN`. The closest prior work is arXiv:1710.01783. Its theorem on
  orthogonal and involutory matrices does not give R1 directly, and its criterion for fixed ends
  (Theorem II.3.3.2) reduces over F_2 to the classical condition; a short proof of this reduction is in
  `background.md`. Volume and pages of Berman 1986 are confirmed from the bibliography of
  Cameron–Edmonds.
- **Problems and failed approaches:** MathSciNet was not consulted. zbMATH Open withholds the reviews of
  several relevant records. Theorem II.3.2.3 of arXiv:1710.01783 is misprinted for n = 2 (noted by an
  automated review of the pull request and recorded in `background.md`).
- **Statement changes:** none. The description of R2 as possibly original is withdrawn.
- **AI involvement:** [`ai-contributions.md#ai-4`](ai-contributions.md#ai-4).
- **Next steps:** a MathSciNet search if access is available; ask a specialist (for example in parity
  theorems for Hamiltonian cycles) whether R1 is known; decide whether the shorter proof of R2 should
  replace the present one.

## 2026-12-31 — Deep search: R1 follows from a published identity

- **Goal:** the researcher asked for a deeper search on whether R1 is known.
- **Work done:** four search strands and a synthesis, summarized in [`background.md`](background.md);
  an attempt to derive R1 from published theorems.
- **Results:** no statement of R1 was found. R1 follows from Theorem II.3.2.2 of arXiv:1710.01783 by a
  proof of about one page ([`proof.md`](proof.md#alternative-proof-of-r1); AI-written, not checked by a
  person). R1 was already implied by published results for hypercubes and for Cayley graphs of Z_2^k,
  k ≥ 3. The analogue over GF(4) is false (explicit counterexample, computed). The novelty of R1 stays
  `PARTIALLY_KNOWN`; the record no longer suggests that R1 is far from known tools.
- **Problems and failed approaches:** Bondy–Halberstam 1986 and Shank 1979 were not obtained; MathSciNet
  is not accessible without a subscription.
- **Statement changes:** none.
- **AI involvement:** [`ai-contributions.md#ai-6`](ai-contributions.md#ai-6).
- **Next steps:** the researcher's check of the alternative proof; reading of Bondy–Halberstam 1986.
