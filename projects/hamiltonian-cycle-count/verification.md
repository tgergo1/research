# Verification record

Formal verification record for this project, following
[`VERIFICATION.md`](../../VERIFICATION.md).

**State on 2026-12-03, after the statement review of that day.** R1 to R4 are recorded as
`FORMALLY_VERIFIED`: their Lean proofs are in this repository and pass `scripts/verify`, and the
researcher's review of the statement correspondence (`VERIFICATION.md`, section 3) is recorded
for each of their declarations in `metadata.yaml`. The review was given on the correspondence at
the end of this file, which the AI system that ported the code wrote; see "Statement review of
2026-12-03" for its exact form. R5 and R6 are not raised: their Lean proofs exist only in an
external repository, on another Lean version, on top of an unreviewed development (section
"R5 and R6" below), and have no declaration here that could be audited.

## Lean modules

| Purpose | Module | File |
|---|---|---|
| Root of the project | `Research.Projects.HamiltonianCycleCount` | `Research/Projects/HamiltonianCycleCount.lean` |
| R1, R2: sign and inversions, the cancellation, the split | `….CycleCount` | `Research/Projects/HamiltonianCycleCount/CycleCount.lean` |
| Copy of Definition 2 of the ETH development (networks), Apache 2.0, Anthropic | `….Network` | `…/Network.lean` |
| R3: the Hamiltonian network | `….HamNetwork` | `…/HamNetwork.lean` |
| R4: the arithmetic | `….CountArith` | `…/CountArith.lean` |
| Exploratory work (may contain `sorry`) | `Exploratory.HamiltonianCycleCount` | `Exploratory/HamiltonianCycleCount.lean` (empty) |

**Origin.** The four proof modules are ported from
[tgergo1/hamiltonian-cycle-in-polynomial-time](https://github.com/tgergo1/hamiltonian-cycle-in-polynomial-time)
at commit `27c0831`, folder `lean/rounds`: `Rounds/CycleCount.lean`, `HamNetwork.lean`,
`Rounds/CountArith.lean` (Lean 4.33.1, Mathlib `0df444a3`). Changes in the port: namespaces
`Rounds.X` → `Research.Projects.HamiltonianCycleCount.X`; the module system (`module`,
`public import`, `@[expose] public noncomputable section`); in `HamNetwork`, `if_pos`/`if_neg`
replaced by `ite_eq_left`/`ite_eq_right` (deprecated in Mathlib v4.36.0, and deprecation
warnings are errors in this library), the trailing `#print axioms` commands removed, and the
import of `Eight.SecNetworks_Defs` (ETH development) replaced by the copy `Network`. No
statement or proof step was otherwise changed.

**Why `Network` is a copy.** `HamNetwork` is stated with `Eight.SecNetworks.Net` and
`Net.Is` of the ETH development. That development cannot be imported here (next section), so
the definitions it needs (`Net`, `Net.value`, `Net.U`, `Net.Is`, `pairs`, `words`, `toWord`,
`ofWord` and three lemmas) were copied verbatim apart from the namespace and visibility
attributes. R3 is therefore a theorem about the copy; that it applies to the original rests on
the two definitions being textually identical, which is checked by reading, not by Lean.

## Why R5 and R6 are not in this repository

R5 (`Rounds.TheoremF.count_ham_cycles`) and R6 (`Rounds.CountMachine.count_machine`) compose
R1 to R4 with `ExplicitCost.groupingExplicit` and `CountedInstance.theRecursionMeetsTheHypothesis`
of the `eth/` development of [anthropics/formal-math](https://github.com/anthropics/formal-math)
(commit `487d55985d80f85f6b749248c513ec43eae38336`), and R6 also with its Turing-machine
simulation. Importing those theorems means building about 1,050 modules of that development.
A port was judged not feasible:

1. The development is pinned to Lean 4.33.1 and Mathlib `0df444a3`; this repository is on
   Lean 4.36.0 and Mathlib v4.36.0. Porting it would mean porting a large third-party
   development across three Lean releases.
2. Adding formal-math as a Lake dependency would change `lakefile.toml` and
   `lake-manifest.json`, which `AGENTS.md` (section 3.4) treats as verification
   infrastructure, and it would not build anyway with the pinned Mathlib.
3. Even if built here, R5 and R6 would be theorems about the definitions of that development
   (`QueryMachine`, `Within`, `netOracle`, `groupingData`, `groupingInput`, `PolyTimeSteps`,
   and its Turing-machine encodings), which have not been reviewed by a person. Placing them in
   `Research/` would not make that dependency go away.

## Declarations and statement fingerprints

Names are relative to `Research.Projects.HamiltonianCycleCount`. Fingerprints computed by
`scripts/audit --decl` on 2026-12-03; every declaration listed depends only on `propext`,
`Classical.choice` and `Quot.sound` (same run).

| Result | Declaration | Role | Statement fingerprint |
|---|---|---|---|
| R1 | `CycleCount.signed_sum` | main | `sha256:318afd0c149872d55b3196096162e3389b88e1b985d03099543732b8c4efd3a5` |
| R1 | `CycleCount.signed_sum_weighted` | auxiliary | `sha256:daf87ae1effd059d50bc70c4160ff003e17c7a425659d7ec7166c1c1754de7c9` |
| R1 | `CycleCount.sign_eq_inv` | auxiliary | `sha256:d797b147a63117750ec7a14688978ee032a1f10d988c62c5d62a0717d4f9c58a` |
| R2 | `CycleCount.inv_split` | main | `sha256:46471d5ea995b7c3d0dc33bcec2677e030a950f54b3764bf5e4ccde66e195216` |
| R2 | `CycleCount.signed_sum_clusters` | auxiliary | `sha256:9b42c6fab7a8385ddf4472f1fbf1cc7b6cc9cc961733d8c01c43a0e20edfab24` |
| R3 | `HamNetwork.hamNet_value` | main | `sha256:992da871a519a84dec55dcf63ecfd7a0efa4873f219739ba18f14d31c3b0c6ec` |
| R3 | `HamNetwork.hamNet_is` | auxiliary | `sha256:806a7e2a1ba81a5d38dafaa24a8fdde1a9628c45825a8fba0132aea503f5c10f` |
| R3 | `HamNetwork.hamNet_U` | auxiliary | `sha256:a2d4a5b985d253979aaaca62addc9ba8ee186ff43250862ddd34e034e7a2bc3a` |
| R3 | `HamNetwork.hamNet_is_deg` | auxiliary | `sha256:0b334db767d3a739352dd0ecd65bd0b93953deaf9a46ef9f909087012322e0a0` |
| R4 | `CountArith.arith` | main | `sha256:efa49bc2a1e2bc2bac17d0ab51f4980e06facdae3de353ac4e4a4600db7461f1` |

## Gate run

`scripts/verify` on 2026-12-03, on top of `main` = `b612b96` with this project's changes
(Lean 4.36.0, Mathlib v4.36.0 at `fc4f59e5`, Mathlib from the cache):

```
== 2. build: lake build Research
Build completed successfully (18292 jobs).
== 3. source scan of Research/
  0 error(s), 0 warning(s)
== 4. axiom audit of the Research library
  audited 1189 declarations (651 non-internal) in 21 modules; 0 error(s)
== 5. kernel replay (leanchecker)
  ok (17 module(s) with declarations replayed)
```

That first run reported one metadata error (a `KNOWN` assessment without `literature_search`).
After the fix, the full rerun on 2026-12-03 passed: build, source scan, axiom audit (1189
declarations), replay (17 modules), metadata (2 projects): "errors: 0, warnings: 0 ... all
checks passed".

## R5 and R6: the external proofs

Both theorems are in [tgergo1/hamiltonian-cycle-in-polynomial-time](https://github.com/tgergo1/hamiltonian-cycle-in-polynomial-time),
folder `lean/rounds`, merged into its `main` (merge commit `27c0831`, PR #2):

| Result | Declaration | File | Lake library |
|---|---|---|---|
| R5 | `Rounds.TheoremF.count_ham_cycles` | `lean/rounds/TheoremF.lean` | `NetworkLevel` |
| R6 | `Rounds.CountMachine.count_machine` | `lean/rounds/CountMachine/Main.lean` | `CountMachine` |

**Rebuild of 2026-12-03** (AI-3), in a fresh cloud container, from commit `27c0831`, with the
Lean 4.33.1 release from GitHub and the Mathlib cache for `0df444a3` (`lake exe cache get`):

```
cd lean/rounds
lake build Rounds NetworkLevel CountMachine     # exit status 0; builds the needed part of eth/
lake env lean Axioms.lean                       # exit status 0
```

Output lines of the build for the two theorems (from the `#print axioms` commands at the end of
their files):

```
info: TheoremF.lean:398:0: 'Rounds.TheoremF.count_ham_cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
info: CountMachine/Main.lean:254:0: 'Rounds.CountMachine.count_machine' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`grep -rnw "sorry\|admit\|native_decide"` over the `.lean` files of `lean/rounds` (outside
`.lake`) finds only two comments, and the build log contains no `sorry` warning. Only Lean's
own kernel was run on these theorems; no independent kernel and no `leanchecker` replay.

What this establishes, and what it does not: the two Lean statements follow from the
definitions of the `eth/` development and of `lean/rounds` with the standard axioms. It does
not establish that those definitions (machines, oracles, costs, Turing-machine encodings) mean
what the manuscript says; that is a matter for a review of the `eth/` development, which has not
taken place to the researcher's knowledge. The statement of R5 is printed in the manuscript,
Appendix A; the statement of R6 is in `results.md`.

## Statement review of 2026-12-03

**Reviewer.** Gergely Várhelyi-Tóth (the researcher), 2026-12-03.

**What was reviewed.** The section "Statement correspondence" below, as it stood in pull
request #6 at commit `09eda1c`, for R1 to R4. It was written by the AI system that ported the
Lean code; the researcher did not write their own comparison.

**Form of the review.** In the project chat, at 12:38:30 UTC, an AI system (the project's
coordinator) told the researcher how to review: open this file, check for each result that the
paper's statement and the Lean statement say the same thing (not the proofs, which the kernel
checks), and reply "I agree" if every pair matches. At 12:38:45 UTC, fifteen seconds later, the
researcher replied "I agree". The entries `statement_review` in `metadata.yaml` record that reply.
The record does not show how much of this file, or of the Lean definitions it names
(`invSets`, `wt`, `invU`, `invA`, `N`, `loc`, `hamNet`, and the copy `Network`), the researcher
read; fifteen seconds after the instructions suggests that the file had been read before or
was read only in part. A reader who relies on R1 to R4 should treat this review as an
acceptance of the AI-written correspondence, not as an independent comparison.

**Points the review accepted without a separate check.** R3 is stated with a copy of
Definition 2 of the ETH development, not with the original, and its application to the
original rests on reading the two definitions as identical. The definition of `hamNet` in
`HamNetwork.lean` was to be compared with Section 5 of the manuscript; that this was done is not
recorded separately.

**Not covered.** R5 and R6 (no declaration in this repository), and the proofs in `proof.md`
(the researcher's line-by-line check of them is not recorded).

## Statement correspondence (reviewed 2026-12-03, see above)

Conventions common to all: vertices are a finite type with a linear order (`Fin n` in R3);
counts are cardinalities of `Finset`s cast to `ℤ`; `(-1 : ℤ) ^ k` with `k : ℕ`.

- **R1, `signed_sum`.** For `V` finite, linearly ordered, with decidable equality, any relation
  `Adj` and root `r`: the sum over permutations `σ` with `Adj v (σ v)` for all `v`, and over
  `U ∈ invSets σ r` (the sets with `r ∉ U` and `σ v ∈ U` for `v ∈ U`), of
  `wt σ U = (-1)^(|U| + |invU σ U|)` equals the number of such `σ` with `σ.SameCycle r v` for all
  `v`. `invU σ U` is the set of pairs `i < j` in `U` with `σ j < σ i`, the inversions of `σ|U`.
  This is the informal statement. Non-vacuity: no hypotheses beyond the types. Note that a loop
  `Adj r r` with `|V| = 1` counts as one single-cycle cover, as in the informal convention.
- **R1, `sign_eq_inv`.** `sign σ = (-1)^|invs σ|` on a finite linear order: the classical fact.
- **R2, `inv_split`.** For a monotone `cl : V → Fin g` and a finite arc set `A`:
  `|invA A| = Σ_a loc cl A a + Σ_{a<b} Σ_{c>d} N cl A a c · N cl A b d`, with `invA`, `N`, `loc`
  defined as in `results.md` (pairs `(ab, cd)` range over `Fin g × Fin g`, filtered by `a < b`
  and `d < c`). Monotone `cl` is exactly "clusters are intervals". Matches the informal
  statement.
- **R2, `signed_sum_clusters`.** R1 with the exponent rewritten by R2 for
  `D = arcs σ U = {(v, σ v) : v ∈ U}`.
- **R3, `hamNet_value`.** For `cl : Fin n → Fin g` monotone, `A : Finset (Fin n × Fin n)`,
  `r : Fin n`: `(hamNet cl A r).value` equals the number of `σ : Perm (Fin n)` with
  `(v, σ v) ∈ A` for all `v` and `σ.SameCycle r v` for all `v`, i.e. the directed Hamiltonian
  cycles of `A` (for `n ≥ 2`, where loops play no role; when `n = 1` a loop counts as one cycle).
  `value` is the copy of the ETH paper's `Z`. The agreement of the definition of `hamNet` in
  `HamNetwork.lean` with Section 5 of the manuscript was accepted in the review of 2026-12-03
  without a separately recorded comparison.
- **R3, `hamNet_is`, `hamNet_U`, `hamNet_is_deg`.** `Net.Is P 1` (Definition 2 without its
  procedures (iii)), `U ≤ 4|A| + g³`, and `Net.Is ((6Δ+1)s + g² + 1) 1` under in- and
  out-degrees `≤ Δ` and clusters of size `≤ s`. `hamNet_is` uses the parameter `hamP cl A`
  (the maximum over nodes of length plus shared bits, plus 1).
- **R4, `arith`.** A real inequality with natural-number parameters, exactly the bound used in
  the proof of R5; its hypotheses (`2 ≤ K`, `K^25 ≤ n ≤ K^(25 C₀)`, `g = 3K⁸`, `gP ≤ 29Δn`,
  `U ≤ 18Δn`, the bounds on `L`, `B'`, `e`) are those established in `TheoremF.lean` of the
  external repository. Lean conventions: `Real.logb 2`, `√`, `⌈·⌉₊`; natural subtraction
  does not occur.
