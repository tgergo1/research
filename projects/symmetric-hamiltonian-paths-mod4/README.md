# Divisibility by 4 of the number of Hamiltonian paths fixed by an involution

| | |
|---|---|
| Project identifier | `symmetric-hamiltonian-paths-mod4` |
| Lean namespace | `Research.Projects.SymmetricHamiltonianPathsMod4` (verified: `Research/Projects/SymmetricHamiltonianPathsMod4.lean`; exploratory: `Exploratory/SymmetricHamiltonianPathsMod4.lean`) |
| Created | 2027-01-01 |
| Status | See [`metadata.yaml`](metadata.yaml), which is the authoritative record |

## Research question

Let G be a simple graph whose Laplacian L satisfies L² ≡ 0 (mod 2), and let τ be an
automorphism of G of order 2 that fixes two distinct vertices u, v and moves at least six
vertices. Is the number of Hamiltonian paths from u to v divisible by 4? (Conjecture F\* of the
project [`hypercube-gray-codes`](../hypercube-gray-codes/).) The project contains the cases with
a known proof. The full, original problem statement is kept verbatim in
[`problem.md`](problem.md).

## Contents

| File | Purpose |
|---|---|
| [`metadata.yaml`](metadata.yaml) | Machine-readable status of the project and of each result |
| [`problem.md`](problem.md) | Original problem statement, field, MSC codes, assumptions |
| [`background.md`](background.md) | Known results, literature, attribution |
| [`conjectures.md`](conjectures.md) | Proposed statements that are not proved |
| [`results.md`](results.md) | Precise statements of results, with status |
| [`proof.md`](proof.md) | Human-readable proofs |
| [`research-log.md`](research-log.md) | Dated log of work, including unsuccessful approaches |
| [`ai-contributions.md`](ai-contributions.md) | Record of material AI contributions |
| [`verification.md`](verification.md) | Formal verification record and statement correspondence |
| [`references.bib`](references.bib) | Bibliography (verified entries only) |
| [`attempts/`](attempts/) | Unsuccessful or superseded proof attempts worth keeping |
| [`experiments/`](experiments/) | Computational experiments for this project |

## Summary of current state

As of 2027-01-01, with K the number of vertices of G and ρ the rank of L over F_2:

- **Formally verified, without additional axioms:** the number of Hamiltonian paths is divisible by
  4 if K > 2ρ + 1 (R1; four moved vertices suffice, and L² ≡ 0 is not needed); if K ≡ 1 (mod 4)
  (R2; four moved vertices suffice); if K ≡ 2 (mod 4) and τ moves 6 or at least 10 vertices (R3);
  if K ≡ 7 (mod 8) and τ moves 6 or at least 10 vertices (R4). R5 expresses the number modulo 4
  by minors of L, for every K.
- **Basis:** the Lean proofs and the researcher's review of the formal statements on 2027-01-01
  ([`verification.md`](verification.md)). A line-by-line check of the written proofs by a person is
  not recorded.
- **Open:** Conjecture F\* for K = 2ρ with K ≡ 0 (mod 4); for K = 2ρ + 1 with K ≡ 3 (mod 8);
  and for exactly eight moved vertices when K = 2ρ with K ≡ 2 (mod 4) or K = 2ρ + 1 with
  K ≡ 7 (mod 8). Every open class of the hypercube question is in the first case, so **no class
  of the hypercube question is settled by this project.**
- **Novelty:** a literature search of 2027-01-01 found no statement of R1 to R5. R1 for the Laplacian
  follows from a published identity by a short argument ([`background.md`](background.md)). No claim
  of novelty is made.
- **Origin:** the proofs follow drafts by AI systems in the
  [attempt record of 2026-12-31](../hypercube-gray-codes/attempts/2026-12-31-conjecture-f-star-mod4.md) of `hypercube-gray-codes`.
