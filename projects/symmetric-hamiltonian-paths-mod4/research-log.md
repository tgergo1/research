# Research log

Dated, append-only record of the work on this project, including unsuccessful
approaches. Use the entry format in
[`templates/research-log.md`](../../templates/research-log.md). Corrections are made
by adding a new entry that references the earlier one, not by rewriting history.

## 2027-01-01 — Project created; the proved cases of Conjecture F\* in Lean

- **Goal:** formalize the cases of Conjecture F\* that have a proof in the attempt record
  [`2026-12-31-conjecture-f-star-mod4.md`](../hypercube-gray-codes/attempts/2026-12-31-conjecture-f-star-mod4.md),
  as asked by the researcher on 2027-01-01.
- **Work done:** project created; statements R1 to R5; Lean development
  `Research/Projects/SymmetricHamiltonianPathsMod4.lean` with its submodules; outline of the proofs in
  [`proof.md`](proof.md); draft of the statement correspondence in
  [`verification.md`](verification.md).
- **Results:** complete Lean proofs of R1 (low rank), R2 (K ≡ 1 (mod 4)), R3 (K ≡ 2 (mod 4)),
  R4 (K ≡ 7 (mod 8)) and R5 (reduction to minors modulo 2). No gap or error was found in the parts
  of the attempt record that were used: Theorem H, Corollaries 11 (b), 7 and 15.9, Theorems 6,
  12.3 and 15.8, and the consequence of Proposition 8 for K ≡ 7 (mod 8). Three steps are proved
  differently in Lean (see "Difference from the record" in `proof.md`), so Lean does not check them
  as written. Lean covers only these statements; the other sections of the record remain unchecked.
- **Problems and failed approaches:** none of scientific interest.
- **Statement changes:** R1 is stated for an arbitrary matrix M with the right off-diagonal
  entries; the record assumes M symmetric. No statement was weakened. The formal statements allow
  τ to be the identity, but the hypothesis on the number of moved vertices excludes it.
- **AI involvement:** [`ai-contributions.md#ai-1`](ai-contributions.md#ai-1),
  [`#ai-2`](ai-contributions.md#ai-2).
- **Next steps:** the researcher's review of the formal statements; a literature search. The open
  cases are listed in [`conjectures.md`](conjectures.md).

## 2027-01-01 — Wording after the researcher's review of the attempt record

- **Work done:** the researcher reviewed pull request 26, which contains the attempt record (see the
  entry of the same date in the
  [research log of `hypercube-gray-codes`](../hypercube-gray-codes/research-log.md)). `proof.md` and
  `metadata.yaml` said that the researcher had not checked the written proofs; they now say that a
  line-by-line check by a person is not recorded. That review does not cover the Lean proofs or the
  formal statements of this project.
- **Results:** no statement, proof or status changed.
- **AI involvement:** wording only, by the system recorded in
  [`ai-contributions.md#ai-2`](ai-contributions.md#ai-2).

## 2027-01-01 — Statement review of R1 to R5; formally verified

- **Goal:** record the researcher's review of the formal statements.
- **Work done:** the researcher, told that pull request 27 "still needs your review of its
  statements", answered on 2027-01-01: "Okay review done, still great work, finish it". The review is
  recorded for the ten declarations in `metadata.yaml`, with fingerprints, and in the report in
  [`verification.md`](verification.md).
- **Results:** `formalization.state` of R1 to R5 is `VERIFIED` and their status is
  `FORMALLY_VERIFIED` (before: `IN_PROGRESS`, `EXPLORATORY`). The evidence is the Lean proofs and the
  statement review, not a check of the written proofs, which is not recorded.
- **Problems and failed approaches:** none.
- **Statement changes:** none.
- **AI involvement:** the correspondence reviewed was prepared by an AI system
  ([`ai-contributions.md#ai-2`](ai-contributions.md#ai-2)), which also wrote this entry.
- **Next steps:** a literature search before any claim of novelty. The open cases are listed in
  [`conjectures.md`](conjectures.md).

## 2027-01-02 — The cases K ≡ 0 (mod 4) and K ≡ 3 (mod 4) in Lean

- **Goal:** formalize the draft proof of Conjecture F\* for K = 2ρ with K ≡ 0 (mod 4), K ≥ 12, and for
  K = 2ρ + 1 with K ≡ 3 (mod 4), K ≥ 11, in the attempt record of 2027-01-01 of `hypercube-gray-codes`
  ([pull request 29](https://github.com/tgergo1/research/pull/29), not merged at this time). The
  researcher was asked "Should I prove the new hypercube case of F* in Lean next?" and chose "Prove it
  in Lean now".
- **Work done:** statements R6 and R7; Lean modules `TripleSum`, `PathSum` and `EvenOrder`; theorems in
  `Main`; two examples in `Examples`; proofs in [`proof.md`](proof.md); draft of the statement
  correspondence in [`verification.md`](verification.md). Parts of the proofs in `OddOrder` and `Count`
  were moved into separate lemmas; the statements of R1 to R5 and their fingerprints are unchanged.
- **Results:** complete Lean proofs of R6 and R7. With R2 and R3 they give the conclusion for every
  K ≠ 8 if u ≠ v and τ moves 6 or at least 10 vertices. R4 is now a special case of R7. The proof is
  not the one of the attempt record: it replaces the words of minimal support and the sub-Pfaffians by
  a lemma on products of three brackets (Lemma B1). So Lean confirms Corollaries 2 and 3 of the record
  and part (i) of its Theorem 1, and does not check its written proofs or parts (ii) and (iii) of that
  theorem. No error was found in the record.
- **Problems and failed approaches:** none of scientific interest.
- **Statement changes:** none to R1 to R5. R6 and R7 have the hypotheses of Corollaries 2 and 3 of the
  record, without the condition on the rank of L, which R1 makes unnecessary.
- **AI involvement:** [`ai-contributions.md#ai-3`](ai-contributions.md#ai-3),
  [`#ai-4`](ai-contributions.md#ai-4).
- **Next steps:** the researcher's review of the formal statements of R6 and R7; a literature search.
  Open: exactly eight moved vertices with K = 2ρ ≥ 14.
