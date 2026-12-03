# Research log

Dated, append-only record of the work on this project, including unsuccessful
approaches.

## 2026-12-02 — Theorem F on paper and in Lean (recorded retrospectively)

- **Goal:** count Hamiltonian cycles with the grouping lemma of the ETH development.
- **Work done:** in tgergo1/hamiltonian-cycle-in-polynomial-time: round 10 notes
  (`papers/hamiltonian-cycle-count.md`), numerical checks (`experiments/cycle_network.py`,
  7,310 networks; `lean_arithmetic_check.py`, 69,120 cases), and the Lean development
  `lean/rounds` (Lean 4.33.1): `Rounds/CycleCount.lean`, `HamNetwork.lean`,
  `NetworkLevel.lean`, `Rounds/CountArith.lean`, `TheoremF.lean`.
- **Results:** R1 to R5 proved and formalised (external repository).
- **Problems and failed approaches:** dense graphs remain open by this route (every split
  among `g` nodes costs `log g` shared bits per vertex). Recorded in the external notes.
- **Statement changes:** see `problem.md`, refinements.
- **AI involvement:** `ai-contributions.md#ai-1`, `#ai-2`.
- **Next steps:** the oracle-free version (R6), done later the same day in the external
  repository.

## 2026-12-02 — Prior work found (recorded retrospectively)

- **Results:** the running-time statement of R5 is Corollary 1 of Wu and Wang,
  arXiv:2611.02548, from a different, unverified hypothesis. The novelty of R5 is therefore
  `KNOWN`; what remains is the derivation from the formalised development and its formal proof.

## 2026-12-03 — Project entered in this repository; manuscript corrected

- **Goal:** bring the formal proofs of the manuscript `papers/hamiltonian-cycle-count-lean`
  into this repository and correct the manuscript before anyone else reads it. The
  researcher's request: the Lean proofs were not in this repository; they build on an ETH
  claim that no person has reviewed; the introduction called that claim a settled refutation of
  ETH; the abstract said "no gaps" without the cost-model assumption; the claim that no such
  bound had been machine-checked before had no recorded search; Wu and Wang's first names were
  missing.
- **Work done:**
  - Project created with `scripts/new-project`.
  - R1 to R4 ported from Lean 4.33.1 to Lean 4.36.0 (`Research/Projects/HamiltonianCycleCount/`).
    Changes: namespaces; module system; `if_pos`/`if_neg` replaced by `ite_eq_left`/`ite_eq_right`
    (deprecated in this Mathlib); `#print axioms` lines removed. Definition 2 of the ETH
    development copied (module `Network`) because the development cannot be a dependency.
  - R5 and R6 not ported: they need the `eth/` development (about 1,050 modules, Lean 4.33.1,
    another Mathlib). The external build was rerun instead (`verification.md`).
  - Literature search for "first machine-checked" recorded in `background.md`; nothing found.
    The manuscript's claim was softened accordingly.
  - Wu and Wang's names and the corollary number checked on arXiv.
- **Results:** R1 to R4 pass `scripts/verify` (see `verification.md`).
- **Statement changes:** none to the mathematics. The ported statements differ from the
  originals only in namespaces, and R3 refers to the copy of Definition 2.
- **AI involvement:** `ai-contributions.md#ai-3`.
- **Next steps:** the researcher's check of the proofs and review of the statement
  correspondence; an independent review of the parts of the ETH development that R5 and R6
  use.

## 2026-12-03 — Statement review of R1 to R4

- **Goal:** record the researcher's review of the statement correspondence.
- **Work done:** the researcher replied "I agree" to the correspondence in `verification.md`
  (form and timing recorded there). `statement_review` entries added for the ten declarations of
  R1 to R4; R1 to R4 raised to `FORMALLY_VERIFIED`, `formalization.state: VERIFIED`. R5 and R6
  unchanged (no declaration in this repository).
- **Results:** R1 to R4 formally verified in the sense of `VERIFICATION.md`, with the caveat on
  the form of the review recorded in `verification.md`.
- **Statement changes:** none.
- **AI involvement:** `ai-contributions.md#ai-3` (the correspondence and this record).
- **Next steps:** the researcher's check of `proof.md`; a review of the parts of the ETH
  development that R5 and R6 use.

## 2026-12-03 — Statuses of R5 and R6; attribution notice of the copied code

- **Goal:** bring the statuses in line with `METHODOLOGY.md`, section 3.2, and meet section 4(d)
  of the Apache License 2.0 for the copy in `Network.lean`.
- **Work done:** R5 and R6 were recorded as `FORMALIZATION_IN_PROGRESS`, which presupposes a
  proof candidate (a written proof checked by the researcher); the researcher's check of
  `proof.md` is not recorded, and their Lean proofs are not in this repository. They are lowered
  to `EXPLORATORY`; `formalization.state` stays `IN_PROGRESS`. The folder `eth/` of
  anthropics/formal-math carries a `NOTICE` file (fetched from
  `raw.githubusercontent.com` at commit `487d559` on 2026-12-03; the repository root has none).
  Its attribution notices that pertain to the copied code are now reproduced in the header of
  `Network.lean`, and the copy is listed in `LICENSING.md`, section 4. Only a comment changed in
  `Network.lean`; no statement or fingerprint changed.
- **Results:** none new.
- **Statement changes:** none.
- **AI involvement:** [`ai-contributions.md#ai-4`](ai-contributions.md#ai-4).
- **Next steps:** the researcher's check of `proof.md`.

## 2026-12-03 — Statement review of R1 to R4 set aside

- **Goal:** make the record of formal verification match what the review of the same day
  established.
- **Work done:** the record of the review (`verification.md`) does not show that the definitions
  used by the statements were read, which `VERIFICATION.md`, section 3, requires; the reply was
  given fifteen seconds after the instructions. Asked how to proceed, the researcher chose to set
  the review aside and review again later. The `statement_review` entries were removed from
  `metadata.yaml` (they remain in commit `82a0756`); `formalization.state` of R1 to R4 returns to
  `IN_PROGRESS`, and their status to `EXPLORATORY` (no proof candidate, see the previous entry).
  The definitions to read are listed with their Lean source in `verification.md`. The README
  files, the manuscript's section on formal verification and `CHANGELOG.md` were updated.
- **Results:** R1 to R4 are no longer recorded as formally verified. Their Lean proofs and
  fingerprints are unchanged and still pass `scripts/verify`.
- **Statement changes:** none.
- **AI involvement:** [`ai-contributions.md#ai-4`](ai-contributions.md#ai-4).
- **Next steps:** the researcher's review, reading the definitions in `verification.md`; then
  `statement_review` entries in the researcher's own words and R1 to R4 back to `VERIFIED`.

## 2026-12-03 — Second statement review of R1 to R4

- **Goal:** record the researcher's new review of R1 to R4 and their check of `proof.md`.
- **Work done:** the researcher reported in the project chat that they had read the
  definitions, the statement correspondence and the written proofs for about an hour and had
  no notes; their messages are quoted verbatim in `verification.md`, "Second statement review
  of 2026-12-03". The `statement_review` entries of commit `82a0756` were restored with a new
  sentence stating this basis, the definitions fingerprints printed by `scripts/audit` were
  added, and verification reports were written. The previous entry expected entries "in the
  researcher's own words"; the researcher gave no notes per item, so the wording of the entries
  remains that of the AI-written correspondence, and the record says so.
- **Results:** R1 to R4 are `FORMALLY_VERIFIED` (`formalization.state: VERIFIED`). R5 and R6
  stay `EXPLORATORY`: proof.md has no human-readable proof of R6, and the written proof of R5
  uses two theorems of the unreviewed `eth/` development whose definitions nobody has reviewed.
- **Statement changes:** none. The statement fingerprints are unchanged.
- **AI involvement:** [`ai-contributions.md#ai-5`](ai-contributions.md#ai-5).
- **Next steps:** a review of the `eth/` definitions used by R5 and R6 (`QueryMachine`,
  `Within`, `netOracle`, `groupingData`, `groupingInput`, `PolyTimeSteps`), and a
  human-readable proof of R6, before either can be raised.
