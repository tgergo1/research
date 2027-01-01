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

(Added on 2027-01-01: the attempt record
[`2027-01-01-conjecture-f-star-triple-form.md`](../hypercube-gray-codes/attempts/2027-01-01-conjecture-f-star-triple-form.md)
of `hypercube-gray-codes` contains draft proofs, written by an AI system, not checked by a
person and not formalized, for three of these cases: K = 2ρ with K ≡ 0 (mod 4) and K ≥ 12 when
τ moves 6 or at least 10 vertices, and both cases with K = 2ρ + 1. If they are correct, what
remains open is exactly 8 moved vertices with K = 2ρ and K ≥ 14; for K ≤ 12 the conjecture is
known from the exhaustive search of `hypercube-gray-codes`. The table above is unchanged: it
lists the cases without a Lean proof.)
