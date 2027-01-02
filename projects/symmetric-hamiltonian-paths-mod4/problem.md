# Problem statement

## Original problem statement

Record the problem exactly as originally posed, with its source. Do not edit this
section after it is first recorded; if the formulation is later refined, add the
refinement below and explain the difference.

> **Conjecture F\*** (as in the attempt record of 2026-12-08, point 15). Let G be a simple
> graph on K vertices whose Laplacian L satisfies L² ≡ 0 (mod 2), let τ be an automorphism of G
> of order 2 that moves at least 6 vertices, and let u ≠ v be vertices fixed by τ. Then
> 4 | Ham(u, v), the number of Hamiltonian u–v paths.

Source: project `hypercube-gray-codes`, attempt record
[`2026-12-31-conjecture-f-star-mod4.md`](../hypercube-gray-codes/attempts/2026-12-31-conjecture-f-star-mod4.md),
section 0. The conjecture was formulated by an AI system in that project on 2026-12-08.

The scope of this project, in the researcher's words (2027-01-01): "Go for the lean". This was
read as: formalize in Lean the cases of Conjecture F\* for which the attempt record contains a
proof.

## Research question

For which K, which ranks of L and which numbers of moved vertices does the conclusion of
Conjecture F\* hold, and can the proofs in the attempt record be confirmed in Lean?

## Classification

- Mathematical field: graph theory (algebraic and enumerative)
- MSC 2020 codes (primary; secondary): 05C45; 05C50, 05C30, 94B05
- Keywords: Hamiltonian path, graph automorphism, graph Laplacian over F_2, self-dual code,
  information set, complementary minors

## Definitions and conventions

- Graphs are finite and simple. K is the number of vertices, A the adjacency matrix, D the
  diagonal matrix of degrees, L = D − A the Laplacian, and ρ the rank of L over F_2.
- L² ≡ 0 (mod 2) means that every entry of the integer matrix L² is even. It implies 2ρ ≤ K.
- An involution is an automorphism τ with τ² = 1. A vertex x is moved by τ if τx ≠ x. The number
  of moved vertices is even; m is half of it.
- Ham(u, v) is the number of Hamiltonian paths with ends u ≠ v; paths are not oriented.

## Assumptions

None beyond the hypotheses stated with each result. No result of this project assumes
Conjecture F\*.

## Refinements of the statement

Dated record of any changes to the statement under investigation, with the reason for
each change. A change that weakens the statement must be recorded here and in
`research-log.md`.

| Date | Change | Reason |
|---|---|---|
| 2027-01-01 | None to the conjecture. R1 to R4 are special cases of it or extend it in one respect (fewer moved vertices, no condition on L²); none of them is the full conjecture. | The attempt record proves only these cases. |
| 2027-01-02 | None to the conjecture. R6 and R7 are further special cases, with the additional hypothesis K ≥ 12 or K ≥ 11 (R7 also allows four moved vertices). | The method needs codes of length at least 12. |
