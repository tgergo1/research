# Verification record

Formal verification record for this project, following
[`VERIFICATION.md`](../../VERIFICATION.md). For each result whose formalization is
`VERIFIED`, add a report using
[`templates/verification-report.md`](../../templates/verification-report.md).

## Lean modules

| Purpose | Module | File |
|---|---|---|
| Verified results | `Research.Projects.HypercubeGrayCodes` | `Research/Projects/HypercubeGrayCodes.lean` |
| Exploratory work (may contain `sorry`) | `Exploratory.HypercubeGrayCodes` | `Exploratory/HypercubeGrayCodes.lean` |

## Reports

No result of this project is `VERIFIED`. The formalization of Theorem R1 below is complete
as a Lean proof of parts 1 to 3, and the researcher reviewed its statement correspondence on
2026-12-06 (below); since part 4 of R1 is not formalized, the formalization state of R1 as a
whole remains `IN_PROGRESS`.

### Formalization of R1 — 2026-12-05 (statements reviewed 2026-12-06)

**Result.** Theorem R1 (`results.md#r1`): for n ≥ 2 the stabilizer of a Hamiltonian cycle
of Q_n in B_n is a 2-group of order at most 2^(⌊log₂ n⌋ + 2); hence 2^n n!/2^(⌊log₂ n⌋ + 2)
divides a(n), and 8! divides a(7).

**Formal declarations.**

| Declaration | Role | Statement fingerprint | Definitions fingerprint |
|---|---|---|---|
| `Research.Projects.HypercubeGrayCodes.card_stabilizer_dvd` | main | `sha256:aaa83d1bd303889e685c61f7c17e52ddbabf86be188ff0450169a6ede3327f29` | `sha256:75c36c312af721f6259451d370c12865140c2fcefc21a399a304d2aff99a7dfe` |
| `Research.Projects.HypercubeGrayCodes.two_pow_mul_factorial_dvd` | main | `sha256:703ed86ca44524daad980bed91bc626d8c9f913293b60b416811464a4aad33a4` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.factorial_eight_dvd_a_seven` | main | `sha256:7fd5dffedf03ac971f60a9d6f018ea560ca3102b726eef386d564f69d8fc22e4` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.a_seven_pos` | auxiliary | `sha256:de2a35aa85c38b76adb11126ac13fbe96113befe594c09b91fee0fec1732190d` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |

The fingerprints are those printed by `scripts/audit` on 2026-12-05 (the Lean file has not
changed since, commit d4a7866); they were recorded in `metadata.yaml` with the researcher's
review on 2026-12-06, and `scripts/verify` in CI compares them with the current ones.

**Environment.** Lean 4.36.0, Mathlib v4.36.0 (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`),
cloud container. Mathlib was built from source for the imported modules only, so the full
`scripts/verify` (which builds all of `Research`, including modules importing all of
Mathlib) was not run locally; it runs in CI on the pull request.

**Checks run locally.**

- `lake build Research.Projects.HypercubeGrayCodes`: success, no warnings (warnings are
  errors in this library).
- `scripts/audit --no-build --module Research.Projects.HypercubeGrayCodes`: "Findings: none";
  every listed declaration depends on `propext`, `Classical.choice`, `Quot.sound` only.
- `lake env leanchecker Research.Projects.HypercubeGrayCodes`: exit status 0.

**Statement correspondence (draft prepared by an AI system for the researcher's review).**

- *Vertices and graph.* `V n = Fin n → ZMod 2`; `cube n` joins x and y when
  `hammingDist x y = 1`. This is Q_n.
- *Hamiltonian cycles.* `IsHamSeq n c` for a bijection `c : ZMod (2^n) ≃ V n` says that
  `c i` and `c (i + 1)` are adjacent for every i, the index taken modulo 2^n, so `c` runs
  through all vertices once and returns to its start. `edgesOf c` is its set of 2^n edges
  (unordered pairs, `Sym2`), and `hamCycles n` the set of all such edge sets; `a n` is its
  cardinality. A Hamiltonian cycle (as a subgraph) is determined by its edge set, and each
  has the form `edgesOf c` (2^(n+1) choices of `c` for n ≥ 2: start and direction), so
  `a n` is the number of Hamiltonian cycles, OEIS A066037. For n = 1 the definition gives 1
  (one edge traversed twice); the theorems assume n ≥ 2.
- *The group.* `B n` is the subgroup of permutations of `V n` of the form
  x ↦ t + x ∘ π⁻¹ (translation by t after the coordinate permutation π). This is the
  description of Aut(Q_n) used in `results.md`; that these maps are *all* automorphisms of
  Q_n is classical and is not formalized. The theorems are about `B n`, and `card_B` proves
  |B n| = 2^n n!. B n acts on `HamCycle n` (the subtype of `hamCycles n`) by mapping edges.
- *`card_stabilizer_dvd`*: for n ≥ 2 and every Hamiltonian cycle C, `Nat.card` of the
  stabilizer of C in `B n` divides `2 ^ (Nat.log 2 n + 2)`; `Nat.log 2 n = ⌊log₂ n⌋`. This
  gives part 1's conclusion that |Stab(C)| is a power of 2 and the bound of part 2. The
  embedding into the dihedral group and the bound for the rotation subgroup alone are used
  in the proof (`Φ`, `R`, `card_stab_le`, `orderOf_affine_le`) but are not stated as separate
  theorems about Aut(Q_n).
- *`two_pow_mul_factorial_dvd`*: for n ≥ 2, 2^n · n! divides a(n) · 2^(⌊log₂ n⌋ + 2). Since
  2^(⌊log₂ n⌋ + 2) divides 2^n n! for n ≥ 2, this is equivalent to part 3 as worded; the
  formal statement avoids natural-number division.
- *`factorial_eight_dvd_a_seven`*: `Nat.factorial 8 ∣ a 7`, the case n = 7.
- *Non-vacuity.* The statements are about all Hamiltonian cycles, and the divisibility
  holds trivially if there are none. `a_seven_pos` proves `0 < a 7` by exhibiting the binary
  reflected Gray code (`gray7`, checked by `decide +kernel`, which uses the kernel and adds no
  axiom; the audit confirms the standard axioms only). Non-emptiness for other n is not
  formalized.
- *Lean conventions.* No natural-number subtraction or division occurs in the statements.
  `Nat.card` of a finite type is its cardinality.
- *Not covered.* Computation R2 and Corollary R3 (4 · 8! ∣ a(7)) are not formalized.

**Reviewer.** Gergely Várhelyi-Tóth, 2026-12-06 (see below).

**Limitations.** As listed under "Not covered"; and the description of B_n as Aut(Q_n).

### Statement review of 2026-12-06

On 2026-12-06 the researcher reported that they had completed their personal review of the
mathematical proofs and of the Lean statement correspondence; asked whether this covered all
of it, they confirmed a full review (as opposed to a partial one). The basis of the review is
the correspondence above, prepared by an AI system. No notes per item were given. The review
is recorded in `metadata.yaml` (`statement_review` of the four declarations, with their
statement and definitions fingerprints). It is a review by the author, not an independent
review.

