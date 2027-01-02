# Conjectures

Statements believed or suspected to be true but not proved. Each conjecture should use
the structure of [`templates/conjecture.md`](../../templates/conjecture.md) and have a
corresponding `kind: conjecture` entry in `metadata.yaml`.

A conjecture is never promoted to a theorem in place: when it is proved, record the
proved statement as a new result and link the two. When it is disproved, keep the
entry, set its status to `DISPROVED`, and reference the counterexample.

No conjecture is recorded as a result of this project. Conjecture F\* ([`problem.md`](problem.md))
is recorded in the project `hypercube-gray-codes`. With R1 to R7 the following cases remain without a
proof in this project (ρ is the rank of L over F_2; τ moves at least 6 vertices).

| K and ρ | No proof for |
|---|---|
| K = 2ρ = 8 | 6 moved vertices, the only case; it holds by exhaustive computation ([`background.md`](background.md)) |
| K = 2ρ ≥ 10 | exactly 8 moved vertices; for K = 10 and 12 it holds by exhaustive computation, for K ≥ 14 it is open |

For odd K and for K > 2ρ nothing remains open.
