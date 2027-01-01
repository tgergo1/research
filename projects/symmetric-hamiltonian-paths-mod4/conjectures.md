# Conjectures

Statements believed or suspected to be true but not proved. Each conjecture should use
the structure of [`templates/conjecture.md`](../../templates/conjecture.md) and have a
corresponding `kind: conjecture` entry in `metadata.yaml`.

A conjecture is never promoted to a theorem in place: when it is proved, record the
proved statement as a new result and link the two. When it is disproved, keep the
entry, set its status to `DISPROVED`, and reference the counterexample.

No conjecture is recorded as a result of this project. Conjecture F\* ([`problem.md`](problem.md))
is recorded in the project `hypercube-gray-codes`. With R1 to R4 the following cases remain open
(ρ is the rank of L over F_2; τ moves at least 6 vertices).

| K and ρ | Open for |
|---|---|
| K = 2ρ, K ≡ 0 (mod 4) | every number of moved vertices |
| K = 2ρ, K ≡ 2 (mod 4) | exactly 8 moved vertices |
| K = 2ρ + 1, K ≡ 3 (mod 8) | every number of moved vertices |
| K = 2ρ + 1, K ≡ 7 (mod 8) | exactly 8 moved vertices |
