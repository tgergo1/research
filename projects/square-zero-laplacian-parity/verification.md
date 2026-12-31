# Verification record

Formal verification record for this project, following
[`VERIFICATION.md`](../../VERIFICATION.md). For each result whose formalization is
`VERIFIED`, add a report using
[`templates/verification-report.md`](../../templates/verification-report.md).

## Lean modules

| Purpose | Module | File |
|---|---|---|
| Verified results | `Research.Projects.SquareZeroLaplacianParity` | `Research/Projects/SquareZeroLaplacianParity.lean` |
| Exploratory work (may contain `sorry`) | `Exploratory.SquareZeroLaplacianParity` | `Exploratory/SquareZeroLaplacianParity.lean` |

## Reports

### Draft for the review of R1 — 2026-12-31

This is not a verification report. The Lean proof is complete and the automated checks pass, but
the review of the statement correspondence (`VERIFICATION.md`, section 3) is the researcher's and
is not recorded. The text below was prepared by an AI system ([AI-5](ai-contributions.md#ai-5)) for
that review.

**Result.** R1: if G is a simple graph on K ≥ 5 vertices with L² ≡ 0 (mod 2), then for any two
distinct vertices u, v the number of Hamiltonian paths from u to v is even.

**Formal statement.**

```lean
theorem even_card_hamiltonian_paths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hK : 5 ≤ Fintype.card V)
    (hL : ∀ x y, (2 : ℤ) ∣ (G.lapMatrix ℤ * G.lapMatrix ℤ) x y)
    {u v : V} (huv : u ≠ v) :
    Even (Nat.card {q : G.Walk u v // q.IsHamiltonian})
```

**Declarations** (namespace `Research.Projects.SquareZeroLaplacianParity`; fingerprints printed by
`scripts/audit` at commit c32a919).

| Declaration | Role | Statement fingerprint |
|---|---|---|
| `even_card_hamiltonian_paths` | main | `sha256:4504e6652e27d397dde0ee71527f377618e2e356e68f460ffe2b9291a57550d5` |
| `finite_hamiltonian_paths` | auxiliary | `sha256:8478d13c7ef30754871e9272f76f47d02956f93a7e895b5362b842750016b208` |
| `lapMatrix_top_six` | auxiliary | `sha256:5a0639ed27a22f909c96fab694e054eb01748564849f430ef72ec3dabe224dd1` |
| `lapMatrix_cycle_four` | auxiliary | `sha256:2fd1e7a4d8485394627e4cfa13f636f2d601a8b46d1660ffbd28d19d6abcfeb2` |
| `card_hamiltonian_cycle_four` | auxiliary | `sha256:40df7a36af01e564ad1c74e8806efb6cb89bba092ecc76cbff216c10cf612031` |

**Automated checks.** `scripts/verify` at commit c32a919 (Lean 4.36.0, Mathlib v4.36.0 at
fc4f59e577feb1a4956671bc04ac18aaaf8cd842), with the changes to the project files of this
project not yet committed: "errors: 0, warnings: 0, skipped: none", "all checks passed". Axioms
of every declaration above: `propext`, `Classical.choice`, `Quot.sound`.

**Correspondence (draft).**

- *Definitions.* The statement uses only definitions of Mathlib. `SimpleGraph` is an undirected
  graph without loops and multiple edges. `G.lapMatrix ℤ` is the integer matrix D − A. A walk
  `q : G.Walk u v` is Hamiltonian if every vertex occurs exactly once in its list of vertices, so
  it is a path that visits all vertices.
- *Counting.* Walks are directed from u to v. Since u ≠ v, each undirected Hamiltonian path with
  ends u and v is one such walk, so the number is Ham(u, v). `Nat.card` of an infinite type is 0;
  `finite_hamiltonian_paths` excludes this case.
- *Hypotheses.* `hK` is K ≥ 5. `hL` says that every entry of the integer matrix L² is even, as in
  `problem.md`. `DecidableEq V` and `DecidableRel G.Adj` are needed to write down the matrix and
  hold for every finite graph by classical logic.
- *Non-vacuity and sharpness.* The complete graph on six vertices satisfies `hL`
  (`lapMatrix_top_six`). The 4-cycle satisfies `hL` (`lapMatrix_cycle_four`) and has exactly one
  Hamiltonian path between two adjacent vertices (`card_hamiltonian_cycle_four`), so the
  conclusion fails for K = 4 and is not true for a trivial reason.
- *Lean conventions.* No natural-number subtraction, division or partial function occurs in the
  statement. The divisibility is in ℤ.
- *Differences from the informal statement.* None found.
