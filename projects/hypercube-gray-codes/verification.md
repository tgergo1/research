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

No result of this project is `VERIFIED`. The formalizations below are complete as Lean 4.36.0
proofs (compiling without warnings under `warningAsError = true`, passing `scripts/audit`,
`leanchecker`, and the full `scripts/verify`), but their statement correspondence awaits the
researcher's review, so their `formalization.state` is `IN_PROGRESS`.

### 1. Formalization of Theorem R1 (parts 1–4, complete; not yet reviewed) — 2026-12-05 / 2026-12-06

**Result.** Theorem R1 ([`results.md#r1`](results.md#r1)):
- Parts 1–3 (`n ≥ 2`): `|Stab(C)|` divides `2^(⌊log₂ n⌋ + 2)`, hence `2^n n! / 2^(⌊log₂ n⌋ + 2)`
  divides `a(n)`, and `8! ∣ a(7)`.
- Part 4 (`n ≥ 3`, sharper form): the rotation subgroup has order dividing `2^⌈log₂ n⌉`,
  `|Stab(C)|` divides `2^(⌈log₂ n⌉ + 1)`, and `2^n n! / 2^(⌈log₂ n⌉ + 1)` divides `a(n)` (for
  example `48 ∣ a(4)` and `16 · 8! ∣ a(8)`).
- Non-vacuity (`n ≥ 1`): `0 < a(n)` for every `n ≥ 1` (inductive reflected Gray-code doubling),
  plus `0 < a(7)` checked directly by kernel evaluation (`gray7`).

**Formal declarations.**

| Declaration | Role | Statement fingerprint | Definitions fingerprint |
|---|---|---|---|
| `Research.Projects.HypercubeGrayCodes.card_stabilizer_dvd` | main | `sha256:aaa83d1bd303889e685c61f7c17e52ddbabf86be188ff0450169a6ede3327f29` | `sha256:75c36c312af721f6259451d370c12865140c2fcefc21a399a304d2aff99a7dfe` |
| `Research.Projects.HypercubeGrayCodes.two_pow_mul_factorial_dvd` | main | `sha256:703ed86ca44524daad980bed91bc626d8c9f913293b60b416811464a4aad33a4` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.factorial_eight_dvd_a_seven` | main | `sha256:7fd5dffedf03ac971f60a9d6f018ea560ca3102b726eef386d564f69d8fc22e4` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.card_R_dvd_clog` | main | `sha256:2838b4c00c1a7679ba06c6efc379d1f4c7dcb5cff252adc06db310af1077a0a6` | `sha256:3637673bbe678eefd7910e2dd1ad9be9249ae3c32c3c89e51fa0bde74fe908c0` |
| `Research.Projects.HypercubeGrayCodes.card_stabilizer_dvd_sharp` | main | `sha256:7a3871603a25d421df91233874fecf30f0284e9940787a92005296bdb29e25b8` | `sha256:75c36c312af721f6259451d370c12865140c2fcefc21a399a304d2aff99a7dfe` |
| `Research.Projects.HypercubeGrayCodes.two_pow_mul_factorial_dvd_sharp` | main | `sha256:be8fd8537dd414a7d694a55156dbc8ce0276b6c0e021cb50325f80e1568ba8f1` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.forty_eight_dvd_a_four` | auxiliary | `sha256:bfaff638f2791ceeabc3d3ca8211011b038e15824f2da7ac5777144a7092b093` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.sixteen_mul_factorial_eight_dvd_a_eight` | auxiliary | `sha256:af27fd7201b69308fe4310b0a4c5c4be961a81044cf9b9fb307da2c8a917d082` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.a_seven_pos` | auxiliary | `sha256:de2a35aa85c38b76adb11126ac13fbe96113befe594c09b91fee0fec1732190d` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |
| `Research.Projects.HypercubeGrayCodes.a_pos` | auxiliary | `sha256:6fca3782db6e753309717dc604ce0932a5f7e9f06a664cf7406bc087606ebd80` | `sha256:210e95f5aa290ac5e4dc29fa0fd45faf63043dbab68ce1b3e2785dac89c72365` |

### 2. Conditional Formalizations of Corollaries R3 and R5 (not yet reviewed) — 2026-12-06

**Results.** Corollary R3 ([`results.md#r3`](results.md#r3), `4 · 8! ∣ a(7)` assuming R2 for
`n = 7`) and Corollary R5 ([`results.md#r5`](results.md#r5), `8 · 8! ∣ a(7)` assuming R2 and R4
for `n = 7`).

**Formal declarations.**

| Declaration | Role | Statement fingerprint | Definitions fingerprint |
|---|---|---|---|
| `Research.Projects.HypercubeGrayCodes.orbitsWithStabCard` | definition | `sha256:0107da455338a69060810018b8ec4331a3ab5f40305cdbeb76ed5f9ddb15c3e0` | `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `Research.Projects.HypercubeGrayCodes.a_seven_eq_orbit_sum` | auxiliary | `sha256:fda047f8ad61c2e8a6dcd8b808b7ce77e36d71d14490b282dc6d17cecb188ec7` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.four_mul_factorial_eight_dvd_a_seven` | main | `sha256:c026f94e382c4fbbf88f398266d89c3e7b2dac42b9e4124e7aa7f807729f822b` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.eight_mul_factorial_eight_dvd_a_seven` | main | `sha256:f92495a8e06a3c5fcf501e65037c712e7a88e31c31c530901677caacd1ef1767` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |

### 3. Partial Formalizations of Theorems R7 and R9 (not yet reviewed) — 2026-12-06

**Results.**
- Theorem R7 ([`results.md#r7`](results.md#r7)): part 1 (free vertex action of every non-identity
  element of `Stab_(B_n)(C)` for `n ≥ 3`, together with Lemma Q0 for involutions) and the
  even-translation zero-count law of part 2 (`parityV t = 0` for every rotation in `R c hc` when
  `n ≥ 3`). Parts 2–5's quotient-graph bijections, wreath-product centralizer formula, and Möbius
  recurrences are not yet formalized.
- Theorem R9 ([`results.md#r9`](results.md#r9)): part 1 (exact modulo-16 bifurcation of `a(7)/8!`
  and equivalence `|B_7| ∣ a(7) ↔ Even O_2(7)`, conditional on explicit premises from R2 and R4)
  and part 3's combinatorial core (Cut-and-Count component-cut parity cancellation modulo `2`).
  Part 2 (the 16-to-10 involution classification on `B_7`) and part 4's `2^(s−1)` matching-cut rank
  bound are not yet formalized.

**Formal declarations.**

| Declaration | Role | Statement fingerprint | Definitions fingerprint |
|---|---|---|---|
| `Research.Projects.HypercubeGrayCodes.no_fixed_vertex_of_involution_mem_stabilizer` | auxiliary | `sha256:35dc352343687ed9c09aba4d7ef810296643b42489804d5174a5da15fcfdefb7` | `sha256:75c36c312af721f6259451d370c12865140c2fcefc21a399a304d2aff99a7dfe` |
| `Research.Projects.HypercubeGrayCodes.stabilizer_acts_freely` | main | `sha256:d97cf97b1f1ce7de4d6fbcf2dbaa4c92077b496c81c22772f70a9918758b8375` | `sha256:75c36c312af721f6259451d370c12865140c2fcefc21a399a304d2aff99a7dfe` |
| `Research.Projects.HypercubeGrayCodes.parityV_eq_zero_of_mem_R` | main | `sha256:a1ed4070623aef5b5aace097285253c1cfa79be099dc2dd9e4c0998c8475ffb9` | `sha256:86eb3fa30067a59850a4cb37383d1e1204f9ebe05744fccbfaeb92b070f0c23b` |
| `Research.Projects.HypercubeGrayCodes.a_seven_div_factorial_eight_mod_sixteen` | main | `sha256:5ead34c01284c7cafd194194aa013a094a12735e2e8362c1dc2e9b2a80e036af` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.card_B_seven_dvd_a_seven_iff` | main | `sha256:291cd3d5294914e6f4d53b7c80d5e3b986f47fe13929c7949ea86e24001a3de6` | `sha256:f5104af45d631ac72d80d71efe0a7692e6bd0d513faa053afe41f8a873c82a9b` |
| `Research.Projects.HypercubeGrayCodes.consistent_cuts_card_mod_two` | main | `sha256:28729aa61b295be6e12bf3b0e984881174c5e8a50804698bee8f527c003234ee` | `sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |

The fingerprints above were printed by `scripts/audit --no-build --module Research.Projects.HypercubeGrayCodes`
on 2026-12-06; they are to be recorded in `metadata.yaml` together with the researcher's review,
not before.

**Environment.** Lean 4.36.0 (`611c117bfaf7`), Mathlib v4.36.0
(`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), macOS arm64 (Apple M5 Pro).

**Checks run locally (2026-12-06).**

- `lake build Research`: success across all `Research` modules (`warningAsError = true`).
- `scripts/audit --no-build --module Research.Projects.HypercubeGrayCodes`: `Findings: none`; every
  declaration depends only on `propext`, `Classical.choice`, `Quot.sound` (or a subset).
- `lake env leanchecker Research.Projects.HypercubeGrayCodes`: exit status 0.
- `scripts/verify`: full verification gate passed locally with 0 errors.

**Statement correspondence (draft prepared by AI systems for the researcher's review).**

- *Vertices and graph.* `V n = Fin n → ZMod 2`; `cube n` joins `x` and `y` when
  `hammingDist x y = 1`. This is `Q_n`.
- *Hamiltonian cycles.* `IsHamSeq n c` for `c : ZMod (2^n) ≃ V n` says `c i` and `c (i + 1)` are
  adjacent for every `i` modulo `2^n`. `edgesOf c` is its set of unordered edges (`Sym2`),
  `hamCycles n` is the `Finset` of all such edge sets, and `a n = (hamCycles n).card` (OEIS
  A066037 for `n ≥ 2`).
- *The group.* `B n` is the subgroup of `Equiv.Perm (V n)` consisting of maps
  `affine t π : x ↦ t + x ∘ π⁻¹`, with `card_B : Nat.card (B n) = 2^n * n!`. That `B n` is the
  entire abstract automorphism group `Aut(Q_n)` is classical and not formalized; the divisibility
  theorems require only this action of order `2^n n!`, whereas reading the stabilizer theorems as
  bounds on `Stab_(Aut(Q_n))(C)` uses `Aut(Q_n) = B_n`.
- *Theorem R1, parts 1–3:* `card_stabilizer_dvd`, `two_pow_mul_factorial_dvd`, and
  `factorial_eight_dvd_a_seven` use `Nat.log 2 n = ⌊log₂ n⌋` and state the divisibility without
  truncated `ℕ`-subtraction or division.
- *Theorem R1, part 4:* `Nat.clog 2 n` in Mathlib satisfies `Nat.clog 2 n ≤ m ↔ n ≤ 2^m`, so for
  `n ≥ 1` it equals `⌈log₂ n⌉`. `card_R_dvd_clog` proves `|R(c, hc)| ∣ 2^(Nat.clog 2 n)` for
  `3 ≤ n`; `card_stabilizer_dvd_sharp` proves `|Stab(C)| ∣ 2^(Nat.clog 2 n + 1)`; and
  `two_pow_mul_factorial_dvd_sharp` proves `2^n * n! ∣ a n * 2^(Nat.clog 2 n + 1)` (again avoiding
  `ℕ`-subtraction in the exponent; since `Nat.clog 2 n + 1 ≤ n` for `n ≥ 3` by
  `clog_two_add_one_le`, `2^(Nat.clog 2 n + 1)` divides `2^n`, so this is equivalent to
  `2^(n − ⌈log₂ n⌉ − 1) n! ∣ a(n)`). `forty_eight_dvd_a_four` and
  `sixteen_mul_factorial_eight_dvd_a_eight` instantiate `n = 4` and `n = 8`.
- *Non-vacuity:* `a_pos` proves `0 < a n` for every `1 ≤ n` by inductive reflected Gray-code
  doubling (`doubleHamSeq`), removing the previous `n = 7`-only restriction; `a_seven_pos` is
  retained unchanged.
- *Corollaries R3, R5 and Theorem R9(1):* `orbitsWithStabCard n s` counts elements `ω` of
  `MulAction.orbitRel.Quotient (B n) (HamCycle n)` with `Nat.card (stabilizer (B n) ω.out) = s`
  (note: stabilizers along one orbit are conjugate and have identical cardinality, so this does not
  depend on the choice of `ω.out`). `a_seven_eq_orbit_sum` proves unconditionally from `R1` and the
  orbit-stabilizer theorem that
  `a 7 = 8! * (O_16 + 2 O_8 + 4 O_4 + 8 O_2 + 16 O_1)`. The computational counts of `R2`
  (`O_16 = 1326`, `O_8 = 4166525`) and `R4` (`O_4 = 5524199587634`) appear as explicit hypotheses
  (not axioms!) in `four_mul_factorial_eight_dvd_a_seven` (`R3`),
  `eight_mul_factorial_eight_dvd_a_seven` (`R5`), `a_seven_div_factorial_eight_mod_sixteen` (note:
  `a 7 / 8!` uses exact division because `8! ∣ a 7` by `a_seven_eq_orbit_sum`), and
  `card_B_seven_dvd_a_seven_iff` (`R9` part 1).
- *Theorem R7(1)–(2) and R9(3):* `stabilizer_acts_freely` proves `g.1.1 x ≠ x` for all `3 ≤ n`,
  `C : HamCycle n`, `g ∈ stabilizer (B n) C` with `g ≠ 1`, and `x : V n` (implying free vertex
  action of every subgroup `H ≤ Stab(C)`). `parityV_eq_zero_of_mem_R` proves
  `parityV t = ∑ i, t i = 0` in `ZMod 2` whenever `r ∈ R c hc` has `r.1.1 = affine t π` and
  `3 ≤ n`. `consistent_cuts_card_mod_two` proves that for any finite component set `K` and root
  component `r₀ ∈ K`, `#(K.powerset.filter (r₀ ∉ ·))` cast to `ZMod 2` is `if #K = 1 then 1 else 0`.

**Reviewer.** Not yet reviewed.

**Limitations.** Computations R2, R4, R6, R8, R10 are not formally verified in Lean; R3, R5, and
R9(1) formalize the deduction *from* explicit computational premises. R7 parts 2–5 (quotient-graph
bijections, wreath centralizer orders, Möbius recurrences) and R9 parts 2 and 4 are only partially
formalized as noted above.
