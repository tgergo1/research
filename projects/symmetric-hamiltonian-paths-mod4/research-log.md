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
