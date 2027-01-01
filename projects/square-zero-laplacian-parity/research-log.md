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

## 2026-12-31 — R1 proved in Lean

- **Goal:** formalize R1 (Theorem T), as decided by the researcher on 2026-12-31.
- **Work done:** Lean development `Research/Projects/SquareZeroLaplacianParity.lean` with the
  submodules `TreeCount`, `Walks`, `Reduction`, `Degree`, `Core`, `Main` and `Examples`; section "The formal proof of
  R1" in [`proof.md`](proof.md); draft of the statement correspondence in
  [`verification.md`](verification.md).
- **Results:** `even_card_hamiltonian_paths` proves the full statement of R1. No gap was found
  in the written proof. Steps (i) to (iii) of the written proof were replaced by a shorter
  variant, so the Lean proof does not check them as written. `card_hamiltonian_cycle_four` proves
  that the bound K ≥ 5 is sharp. The formalization is recorded as `IN_PROGRESS` and the
  status of R1 stays `EXPLORATORY` until the researcher's reviews are recorded.
- **Problems and failed approaches:** none of scientific interest. The pinned Mathlib has neither
  the matrix-tree theorem nor the Amitsur–Levitzki theorem (text search); R1 needs only a special
  case of the first, proved in `TreeCount`, and not the second. The kernel replay of
  `scripts/verify` first failed (exit status 139), because `leanchecker` was given a module that
  has submodules; it crashes in the same way on the root module of `hamiltonian-cycles-mod4`. The
  declarations were moved from the root module to `Main` and `Examples`; no proof and no script
  was changed for this.
- **Statement changes:** none.
- **AI involvement:** [`ai-contributions.md#ai-5`](ai-contributions.md#ai-5).
- **Next steps:** the researcher's review of the formal statement; the researcher's check of the
  written proof. R2 is not formalized.

## 2027-01-01 — Statement review of R1; R1 formally verified

- **Goal:** record the researcher's review of the formal statement of R1.
- **Work done:** the researcher, asked to review the Lean statement in pull request 25 and to merge
  it, answered on 2027-01-01: "Reviewed or 25, it's great, continue". The review is recorded for the
  five declarations of R1 in `metadata.yaml`, with fingerprints, and in the report in
  [`verification.md`](verification.md).
- **Results:** `formalization.state` of R1 is `VERIFIED` and its status is `FORMALLY_VERIFIED`
  (before: `IN_PROGRESS`, `EXPLORATORY`). The evidence is the Lean proof and the statement review,
  not a check of the written proof, which is not recorded.
- **Problems and failed approaches:** none.
- **Statement changes:** none.
- **AI involvement:** the correspondence reviewed was prepared by an AI system
  ([`ai-contributions.md#ai-5`](ai-contributions.md#ai-5)).
- **Next steps:** the researcher's check of the written proof, needed before a manuscript relies on
  it; R2 is not formalized.
