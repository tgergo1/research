# Problem statement

## Original problem statement

The statement arose on 2026-12-08 in the project `hypercube-gray-codes`, as "Theorem T" of
the attempt record [`../hypercube-gray-codes/attempts/2026-12-08-top-tier-evenness.md`](../hypercube-gray-codes/attempts/2026-12-08-top-tier-evenness.md),
where it was needed for the parity of Hamiltonian path counts in quotients of the hypercube.
As recorded there:

> Let G be a simple graph on K ≥ 5 vertices with Laplacian L = D − A, and suppose
> L² ≡ 0 (mod 2). Then for any two distinct vertices u, v the number of Hamiltonian paths of G
> from u to v is even.

The scope of this project, in the researcher's words (2026-12-08):

> Theorem T: analytical proof verification, formalization and novelty assessment.

Source: original question of the researcher's project `hypercube-gray-codes`; the statement
was first formulated and tested by an AI system in that project
([`ai-contributions.md`](ai-contributions.md), AI-1).

## Research question

Is the statement above correct as proved in [`proof.md`](proof.md), can the proof be
formalized in Lean, and is the statement new? In particular: how does it relate to the
classical parity theorems for Hamiltonian paths and spanning trees with prescribed degrees,
which assume conditions on the degrees instead of a condition on L?

## Classification

- Mathematical field: graph theory (algebraic and enumerative)
- MSC 2020 codes (primary; secondary): 05C45; 05C50, 05C30
- Keywords: Hamiltonian path, parity, graph Laplacian over F_2, self-orthogonal code,
  matrix-tree theorem

## Definitions and conventions

- Graphs are finite and simple (no loops, no multiple edges). K is the number of vertices.
- A is the adjacency matrix, D the diagonal matrix of degrees, L = D − A the Laplacian.
  Only L modulo 2 matters: L ≡ A + D over F_2.
- L² ≡ 0 (mod 2) means that every entry of the integer matrix L² is even. Entrywise: two
  non-adjacent distinct vertices have an even number of common neighbours; two adjacent
  vertices x, y have a number of common neighbours congruent to deg x + deg y modulo 2; and
  the diagonal condition deg x + deg x² ≡ 0 holds for every graph.
- A Hamiltonian path from u to v is a path with ends u and v that visits every vertex
  exactly once. Ham(u, v) is their number; paths are not oriented, and u ≠ v.

## Assumptions

None beyond the hypotheses stated. The proofs use the matrix-tree theorem and, for R2, the
Amitsur–Levitzki theorem; both are quoted in their standard forms.

## Refinements of the statement

Dated record of any changes to the statement under investigation, with the reason for
each change. A change that weakens the statement must be recorded here and in
`research-log.md`.

| Date | Change | Reason |
|---|---|---|
| 2026-12-08 | None to the statement. The proof was revised on the same day (two computational cases replaced by arguments of the researcher). | See `research-log.md`. |
