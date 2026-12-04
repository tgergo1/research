# Research log

Dated, append-only record of the work on this project, including unsuccessful
approaches. Use the entry format in
[`templates/research-log.md`](../../templates/research-log.md). Corrections are made
by adding a new entry that references the earlier one, not by rewriting history.

The work of 2026-12-02 was done in the repository
[tgergo1/hamiltonian-cycle-in-polynomial-time](https://github.com/tgergo1/hamiltonian-cycle-in-polynomial-time)
before this project existed here. The two entries for that day were written on 2026-12-03
from that repository's research note (`papers/three-path-parity.md`, commit `27c0831`) and its
commit history; they are a reconstruction, not a record written on the day.

## 2026-12-02 — Three-edge paths: one parity per graph (reconstructed entry)

- **Goal:** Find a new statement about Hamiltonian cycles, starting from recent public
  repositories of formal and AI-assisted mathematics (the researcher's question is quoted in
  `problem.md`).
- **Work done:** The numbers h(Π) of Hamiltonian cycles through a three-edge path were
  computed for all connected cubic bipartite graphs with at most 24 vertices
  (`experiments/2026-12-02-exhaustive-checks/three_path_parity.py`). The prefix lemma and the
  theorem were proved, and both were formalized in Lean 4 (`PathParity.lean`; commit `860f48a`
  of the other repository). A literature search was made (`background.md`).
- **Results:** Proved: Lemma R4, Theorem R1, Corollaries R5 and R6, and Corollary R7 under its
  hypothesis; Proposition R9. Lean proofs: R4 and R1. Computational evidence: no exception on
  34,623 graphs and 4,910,556 three-edge paths (n ≤ 24); R4 on 9,821,112 (path, end edge)
  pairs; R6 for n ≤ 20; R9 part 1 for n ≤ 22 and part 2 for n ≤ 20. Observed and not proved at
  this point: the formula modulo 4 (later Theorem R2) and the pattern for planar graphs
  (Conjecture K1).
- **Problems and failed approaches:** An attempt to prove the planar pattern K1 through
  Kasteleyn signs did not lead to a proof. No written record of the attempt was kept, so it is
  not in `attempts/`.
- **Statement changes:** none (first formulation).
- **AI involvement:** [`ai-contributions.md#ai-1`](ai-contributions.md#ai-1),
  [`#ai-3`](ai-contributions.md#ai-3), [`#ai-4`](ai-contributions.md#ai-4).
- **Next steps:** Prove the formula modulo 4.

## 2026-12-02 — The formula modulo 4 and pairs of vertices (reconstructed entry)

- **Goal:** Prove HC(G) ≡ π(G)(m² + m + 2) (mod 4) and formalize it (the researcher's request
  is quoted in `problem.md`).
- **Work done:** The reduction at an edge was introduced; Lemmas R10 to R13 and Theorem R2
  were proved by induction on m; Lemma R15 and Theorem R3 came out of the same method. Every
  step of the two inductions was checked by computer
  (`experiments/2026-12-02-exhaustive-checks/mod4_induction.py`; commits `ee09545`, `562d57c`
  of the other repository). The results were then formalized in Lean 4.33.1 with Mathlib
  (twelve files; pull request 2 of the other repository, merged as `27c0831` on 2026-12-03).
- **Results:** Proved: R2, R3, R10 to R16. Lean proofs: R2, R3, R5, R6, R7 (with its
  hypothesis), R9, R10 (in the form described in `results.md`), R11, R14, R15, R16.
  Computational evidence: all statements on the 5,044 graphs with n ≤ 22 (R3 on 585,665 pairs;
  the steps of its proof for n ≤ 18).
- **Problems and failed approaches:** No refinement modulo 8 in terms of π(G) and n exists:
  both residues occur for n = 16 and n = 18 (computed). In Lean, R12 and R13 were not stated
  as separate theorems; their content is inside the induction.
- **Statement changes:** The round 11 form of the formula, HC ≡ 2π(1 + T(m)) with
  T(m) = m(m+1)/2, was rewritten as π(m² + m + 2); the two expressions are congruent modulo 4,
  so this is not a change of the statement.
- **AI involvement:** [`ai-contributions.md#ai-2`](ai-contributions.md#ai-2),
  [`#ai-3`](ai-contributions.md#ai-3), [`#ai-4`](ai-contributions.md#ai-4).
- **Next steps:** Write the results up; enter the project into the research repository.

## 2026-12-03 — Entry into this repository; port to Lean 4.36

- **Goal:** Record the project in this repository according to its methodology: Lean
  development in the verified library, project documentation, references checked at the
  source, programs with their outputs, manuscript in `papers/`.
- **Work done:** The twelve Lean files were ported from Lean 4.33.1 to Lean 4.36.0 with
  Mathlib v4.36.0 and to the module system, under the namespace
  `Research.Projects.HamiltonianCyclesMod4`. The changes were mechanical: module headers,
  renamed Mathlib lemmas that had become deprecated (`dif_pos`, `if_pos` and their relatives),
  three places where a set had to be given explicitly for elaboration, and one removed `try`.
  No statement was changed. The results were numbered R1 to R16 (the map from the numbering of
  the research note is in `verification.md`). Every reference was checked against a source
  page where one could be reached (`background.md`). The programs were copied to
  `experiments/2026-12-02-exhaustive-checks/` and run again. A manuscript draft was moved to
  `papers/hamiltonian-cycles-mod4/`.
- **Results:** `scripts/verify` passes on the Lean development (report in `verification.md`).
  The re-runs of the programs reproduce the recorded outputs (details in the experiment's
  README).
- **Problems and failed approaches:** The reference check showed that the title of Thomason's
  1978 paper differs between two reference lists, that no reference for Kotzig could be
  verified, and that two venue claims in the first manuscript draft (for the preprints of
  Björklund, Kaski and Nederlof, and of Deligkas, Mertzios, Spirakis and Zamaraev) could not
  be confirmed on the arXiv pages; they were removed.
- **Statement changes:** none. Corollary R14, part 5, and the remark to Lemma R11 are stated
  as in the research note (its Corollary 12).
- **AI involvement:** [`ai-contributions.md#ai-3`](ai-contributions.md#ai-3),
  [`#ai-4`](ai-contributions.md#ai-4), [`#ai-5`](ai-contributions.md#ai-5).
- **Next steps:** (1) The researcher's line-by-line check of the proofs in `proof.md`.
  (2) The researcher's review of the statement correspondence (draft in `verification.md`),
  after which the formalization states can be set to `VERIFIED`. (3) Lean statements for R12,
  R13 and the pairwise form of R8, and for R10 with a general edge set S. (4) An assessment of
  novelty by a specialist. (5) Conjecture K1.

## 2026-12-03 — Statement review; eight results recorded as formally verified

- **Goal:** Record the researcher's review of the correspondence between the Lean statements
  and the statements of `results.md`, and set the statuses that it supports.
- **Work done:** The researcher read the correspondence in `verification.md` (revision
  `b612b96`) and accepted it ("I agree"; then "Yes, I read it and agree" to the question
  whether to record the review and mark the results formally verified). `statement_review`
  entries were written for the declarations of R1 to R6, R11 and R15, and a verification
  report for each of these results was added to `verification.md`. In `metadata.yaml`,
  `edges_parity` (R1) and `prefix_lemma` (R4) became main declarations, and the two
  declarations of the prefix lemma are now listed for R1 as well, as auxiliary declarations.
- **Results:** R1, R2, R3, R4, R5, R6, R11 and R15 are `FORMALLY_VERIFIED` in the sense of
  `VERIFICATION.md` (Lean proof, `scripts/verify`, recorded statement review). R7, R9, R10,
  R14 and R16 are not raised: their Lean statements cover less than their written statements.
  R8, R12 and R13 are unchanged. Nothing else changed status: review `NOT_REVIEWED`,
  publication `UNPUBLISHED`, novelty as before.
- **Problems and failed approaches:** An automated review of the pull request that entered
  the project pointed out that a statement fingerprint does not change when the body of a
  definition named in the statement changes. This was confirmed by reading
  `scripts/lean/AxiomAudit.lean` and is recorded as a limitation in `verification.md`; the
  infrastructure was not changed.
- **Statement changes:** none, in `results.md` and in Lean.
- **AI involvement:** [`ai-contributions.md#ai-6`](ai-contributions.md#ai-6). The review is
  the researcher's; its written record was prepared by an AI system.
- **Next steps:** (1) Short Lean corollaries for the claims of R7, R14 and R16 that have no
  declaration, followed by a review of the new statements. (2) A formal statement of R8, or a
  definition of F_≠ and F_= in `results.md` by alternating permutations, for R9. (3) The
  researcher's line-by-line check of `proof.md`. (4) A separate proposal to let the
  fingerprints cover the definitions that a statement names. (5) An assessment of novelty by
  a specialist. (6) Conjecture K1.

## 2026-12-03 — Statuses of the results without a checked written proof

- **Goal:** bring the statuses in line with `METHODOLOGY.md`, section 3.2.
- **Work done:** R7, R9, R10, R12, R13, R14 and R16 were recorded as
  `FORMALIZATION_IN_PROGRESS`. That status presupposes a proof candidate, i.e. a written proof
  checked by the researcher, and the researcher's check of `proof.md` is not recorded; for these
  results the Lean development does not cover the whole statement, so the written proof is their
  only complete evidence. They are lowered to `EXPLORATORY`; `formalization.state` stays
  `IN_PROGRESS`. R8 keeps `FORMALIZATION_IN_PROGRESS` under the rule of section 3.2 for
  formalizations of known results. The formally verified results R1 to R6, R11 and R15 are
  not affected, since their Lean proofs do not depend on the written proofs.
- **Results:** none new; status correction only (regression under section 3.3, rule 3).
- **Statement changes:** none.
- **AI involvement:** the inconsistency was found and the change made by an AI system (Claude,
  Anthropic) at the researcher's request; see [`ai-contributions.md#ai-7`](ai-contributions.md#ai-7).
- **Next steps:** the researcher's check of `proof.md`; R7, R9, R10, R12, R13, R14 and R16 can
  then return to `FORMALIZATION_IN_PROGRESS` (or `PROOF_CANDIDATE` where no formalization is
  intended).

## 2026-12-03 — Check of the written proofs; definitions fingerprints

- **Goal:** record the researcher's check of `proof.md`, and pin the definitions of the
  formally verified results.
- **Work done:** the researcher reported in the project chat that they had checked the written
  proofs, with no notes; their messages are quoted verbatim in `verification.md`, "Check of the
  written proofs, 2026-12-03". With that check a proof candidate exists for R7, R9, R10, R12,
  R13, R14 and R16, which return to `FORMALIZATION_IN_PROGRESS` (as anticipated in the previous
  entry). The definitions fingerprints printed by `scripts/audit` were added to the 30
  reviewed declarations of R1 to R6, R11 and R15; the Lean files are unchanged since the
  statement review (`verification.md`, "Definitions fingerprints"). This removes the 30
  warnings of `scripts/verify` and the limitation "The statement fingerprints do not cover the
  definitions".
- **Results:** R7, R9, R10, R12, R13, R14 and R16 are `FORMALIZATION_IN_PROGRESS`. No other
  status changed.
- **Statement changes:** none.
- **AI involvement:** [`ai-contributions.md#ai-8`](ai-contributions.md#ai-8).
- **Next steps:** (1) Short Lean corollaries for the claims of R7, R14 and R16 that have no
  declaration, followed by a review of the new statements. (2) A formal statement of R8, or a
  definition of F_≠ and F_= in `results.md` by alternating permutations, for R9. (3) An
  assessment of novelty by a specialist. (4) Conjecture K1.

## 2026-12-04 — Preprint on Zenodo

- **Goal:** record the publication of the manuscript as a preprint.
- **Work done:** the section "Formal verification and reproducibility" and the declaration on
  the use of AI of the manuscript were brought up to date with the check of 2026-12-03, and the
  date line was given the DOI that Zenodo had reserved (pull request 12, merged as `8410c98`).
  The researcher then published the Zenodo record, preprint, version v1, 4 December 2026,
  doi:10.5281/zenodo.24824443, licence CC BY 4.0. It contains `hamiltonian-cycles-mod4.pdf`
  (md5 `d910b17fa1f59d1ea26abf98a1fd1edb`, identical to `papers/pdf/hamiltonian-cycles-mod4.pdf`
  at `8410c98`) and a source archive of this repository at commit
  `8410c98d114f640b6dd55d37209646d55e676ee9`, which the record also links as supplementing
  software. The record was checked at https://zenodo.org/records/24824443 on 2026-12-04 by an
  AI system (publicly visible, the fields above). After the researcher edited the record's
  metadata the same day, its DataCite metadata (updated 2026-12-04T10:43:31Z, state
  "findable") gave the creator as Gergely Várhelyi-Tóth, affiliation "Independent Researcher",
  ORCID 0009-0008-5899-6484, with no further contributors, and the concept DOI (all versions)
  10.5281/zenodo.24824442. The copyright statement of the record reads
  "© 2026 Gergely Varhelyi-Toth" (without accents).
- **Results:** `publication.state: PREPRINT` with the DOI and a citation for R1 to R16 and K1.
  No status changed; the preprint states which results are formally verified, as
  `METHODOLOGY.md`, section 3.3, rule 2 requires. This is not a peer-reviewed publication, and
  the Zenodo record is not an archival release of the repository in the sense of
  `PUBLISHING.md`, section 3.
- **Statement changes:** none.
- **AI involvement:** [`ai-contributions.md#ai-9`](ai-contributions.md#ai-9),
  [`ai-contributions.md#ai-10`](ai-contributions.md#ai-10).
- **Next steps:** as in the previous entry, and a check of the proofs as they appear in the
  manuscript (paper README, item 1).
