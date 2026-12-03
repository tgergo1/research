# Verification record

Formal verification record for this project, following
[`VERIFICATION.md`](../../VERIFICATION.md).

**State on 2026-12-03, after the second statement review of that day.** R1 to R4 are formally
verified: their Lean proofs in this repository pass `scripts/verify`, and the researcher's
review of their statement correspondence, which this time covers the definitions they use, is
recorded with statement and definitions fingerprints (see "Second statement review of
2026-12-03" and "Verification reports"). A first review of the same day was set aside because
its record did not show that the definitions were read ("Statement review of 2026-12-03").
Both reviews were given on a correspondence written by an AI system, and the second consists of
the researcher's report that they read the material and found no issues; no notes per item
exist. R5 and R6 are not raised: their Lean proofs exist only in an external repository, on
another Lean version, on top of an unreviewed development (section "R5 and R6" below), and have
no declaration here that could be audited; R6 also has no human-readable proof.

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

**Set aside (2026-12-03).** On the same day the researcher chose to set this review aside and
to review again after reading the definitions: the `statement_review` entries were removed
from `metadata.yaml` (they remain in the history of the repository, commit `82a0756`), and R1
to R4 returned to `formalization.state: IN_PROGRESS`. The recorded fingerprints are unchanged.

## Second statement review of 2026-12-03

**Reviewer.** Gergely Várhelyi-Tóth (the researcher), 2026-12-03.

**What was to be reviewed.** At 14:07:00 UTC an AI system (this thread of the project) sent
the researcher a guide for the review. For R1 to R4 it asked them to read each of the 17
definitions in "Definitions to read for the review of R1 to R4" against its intended reading,
to compare each Lean statement in "Statement correspondence" with `results.md` (hypotheses,
quantifiers, edge cases such as n = 1), and to write short notes. It also asked for a check of
`proof.md` in both projects. A shorter version of the same guide was posted by the project's
coordinator (an AI system) in the project chat at 14:07:06 UTC.

**What the researcher reported.** The researcher's messages in the project chat, verbatim:

- 14:07:21 UTC: "Okay I did review, no notes"
- 14:08:05 UTC, after the coordinator had replied that it would not record a bare "no notes"
  sent seconds after the guide, and had asked for a line per item: "I did read for like an
  hour now, I just didn't know you were waiting for it"
- 14:09:22 UTC, in answer to the coordinator's question whether the hour covered both reviews
  (the 17 definitions and statements for counting R1 to R4, and `proof.md` in both projects):
  "Yes, all of them, I also inspected the entire project as well, not that I didnt want to
  review, but its just a really good job"

**Form of the review.** The record consists of these messages. By their wording, the researcher
read the definitions, the statement correspondence and the written proofs during about an hour
before the guide was sent, and found nothing to note. There are no notes per definition or per
result. The record does not show which version of the files was read: the list of definitions
was merged into `main` at 13:34 UTC (pull request #8), within that hour. Between `main` at
13:03 UTC (`7c08ee3`) and at 13:49 UTC (`b071823`, the base of this record) the Lean statements,
definitions and proofs of R1 to R4 and the files `proof.md` did not change; the only change to
their Lean files was the attribution comment at the head of `Network.lean`. The
`statement_review` entries in `metadata.yaml` reuse the correspondence prepared by the AI
system, with a sentence that states this basis; they were written out by an AI system from the
researcher's messages as relayed by the coordinator
([`ai-contributions.md`](ai-contributions.md#ai-5)). A reader who relies on R1 to R4 should
treat this review as the researcher's acceptance, after reading, of the AI-written
correspondence and list of definitions, not as an independent written comparison.

**Fingerprints.** The statement fingerprints are those recorded on 2026-12-03 (unchanged). The
definitions fingerprints were added with this review (VERIFICATION.md, section 3), as printed
by `scripts/audit --decl` in the CI runs 47128179814 and 47128164264 of pull request #10; they cover
the definitions of this repository that each statement uses: those listed below, and also the
internals of `hamNet` and `hamP`, which the list does not ask to read (see its remarks).

**Points accepted without a separate record.** As in the first review: R3 is stated with a copy
of Definition 2 of the ETH development (`Network.lean`), and its application to the original
rests on reading the two definitions as identical; the agreement of `hamNet` with Section 5 of
the manuscript is not recorded separately (the claim of `hamNet_value` does not depend on it;
the meaning of the parameter `hamP` in `hamNet_is` does).

**Outcome.** R1 to R4 raised to `VERIFIED` and `FORMALLY_VERIFIED`. R5 and R6 not raised (see
"Statement review of 2026-12-03" for why they have no declaration here, and `metadata.yaml`
for why the check of `proof.md` does not raise them).

## Definitions to read for the review of R1 to R4

Added on 2026-12-03 as an aid to the researcher's review (see "Statement review of
2026-12-03" above). It lists every project definition that the statements of R1 to R4 use,
with its Lean source copied from the files at the time of writing; the source files remain
authoritative. The statement fingerprints do not cover these definitions, so they have to be
read on their own. For each one, check that it means what the reading next to it says.

| Definition | Used in | Intended reading |
|---|---|---|
| `invs σ` | R1 (`sign_eq_inv`) | inversions of σ: pairs i < j with σ(j) < σ(i) |
| `Inv σ U` | R1 | U is σ-invariant |
| `invU σ U` | R1, R2 | inversions of σ restricted to U |
| `wt σ U` | R1, R2 | (-1) to the power (size of U + number of inversions of σ restricted to U) |
| `invSets σ r` | R1, R2 | the σ-invariant sets that do not contain the root r |
| `invA A` | R2 | inversions of an arc set: tails i < j, heads in the opposite order |
| `N cl A a c` | R2 | number of arcs from cluster a to cluster c |
| `loc cl A a` | R2 | the local term of cluster a (both formulas of `results.md`) |
| `arcs σ U` | R2 | the arcs (v, σ v) with v ∈ U |
| `pairs`, `toWord`, `words` | R3 | the pairs a < b; the ℓ-bit word of y; all ℓ-bit words |
| `Net`, `Net.value` | R3 | Definition 2 of the ETH paper, and its value Z |
| `Net.U`, `Net.Is` | R3 | the total number of shared bits; Definition 2 without (iii) |
| `cst` | R4 | the constant of Theorem F |

Two remarks that limit what needs reading:

- The claim of `hamNet_value` is that the value of `hamNet cl A r` equals the number of
  Hamiltonian cycles. That claim is correct whatever the construction `hamNet` is, so for R3's
  value statement only `Net.value` and the right-hand side need to be read. The internals of
  `hamNet` (`arcL`, `Tl`, `Vl`, `enc`, `W`, `Ψ`, `fct`, ... in `HamNetwork.lean`) matter only
  for whether the network is the one described in Section 5 of the manuscript, and for the
  meaning of the size parameter `hamP` in `hamNet_is`.
- `Net`, `Net.value`, `Net.U` and `Net.Is` are a copy of the ETH development's definitions
  (`Network.lean`); R3 is a statement about this copy.

### `invs` (CycleCount.lean:54)

```lean
/-- The inversions of `σ`: pairs `i < j` with `σ j < σ i`. -/
def invs (σ : Perm α) : Finset (α × α) := univ.filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1
```

### `Inv` (CycleCount.lean:95)

```lean
/-- `U` is invariant under `σ`. -/
def Inv (σ : Perm V) (U : Finset V) : Prop := ∀ v ∈ U, σ v ∈ U
```

### `invU` (CycleCount.lean:205)

```lean
/-- The inversions of `σ` inside `U`: pairs `i < j` of `U` with `σ j < σ i`. -/
def invU (σ : Perm V) (U : Finset V) : Finset (V × V) :=
  (U ×ˢ U).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1
```

### `wt` (CycleCount.lean:229)

```lean
/-- The term of `(σ, U)` in Lemma 4: `(-1)^(|U| + inv(σ|U))`. -/
def wt (σ : Perm V) (U : Finset V) : ℤ := (-1) ^ (U.card + (invU σ U).card)
```

### `invSets` (CycleCount.lean:266)

```lean
/-- The `σ`-invariant sets that avoid the root. -/
noncomputable def invSets (σ : Perm V) (r : V) : Finset (Finset V) :=
  univ.filter fun U => r ∉ U ∧ Inv σ U
```

### `invA` (CycleCount.lean:363)

```lean
/-- The inversions of a set of arcs `(tail, head)`: pairs with tails `i < j` and heads in the
opposite order. -/
def invA : Finset ((V × V) × (V × V)) := (A ×ˢ A).filter fun pq => pq.1.1 < pq.2.1 ∧ pq.2.2 < pq.1.2
```

### `N` (CycleCount.lean:366)

```lean
/-- `N(a, c)`: the arcs with tail in cluster `a` and head in cluster `c`. -/
def N (a c : Fin g) : ℕ := (A.filter fun p => cl p.1 = a ∧ cl p.2 = c).card
```

### `loc` (CycleCount.lean:370)

```lean
/-- The local term of cluster `a`: inversions with both heads in `a`, and pairs with tails `i < j`
both in `a` whose heads lie in clusters in the opposite order. -/
def loc (a : Fin g) : ℕ :=
  ((invA A).filter fun pq => cl pq.1.2 = a ∧ cl pq.2.2 = a).card +
    ((A ×ˢ A).filter fun pq => pq.1.1 < pq.2.1 ∧ cl pq.1.1 = a ∧ cl pq.2.1 = a ∧
      cl pq.2.2 < cl pq.1.2).card
```

### `arcs` (CycleCount.lean:454)

```lean
/-- The arcs `(v, σ v)` of `σ` with tail in `U`. -/
def arcs (σ : Perm V) (U : Finset V) : Finset (V × V) := U.image fun v => (v, σ v)
```

### `pairs` (Network.lean:49)

```lean
/-- The pairs a < b. -/
def pairs (J : Type*) [Fintype J] [LinearOrder J] : Finset (J × J) :=
  univ.filter fun p => p.1 < p.2
```

### `toWord` (Network.lean:53)

```lean
/-- The ℓ-bit word of y, lowest bit first. -/
def toWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | ℓ + 1, y => decide (y % 2 = 1) :: toWord ℓ (y / 2)
```

### `words` (Network.lean:86)

```lean
/-- All words of length ℓ. -/
def words (ℓ : ℕ) : Finset (List Bool) := (range (2 ^ ℓ)).image (toWord ℓ)
```

### `Net` (Network.lean:98)

```lean
/-- The data of a network on the node set [g] (Definition 2): for each node a the length P_a of its
settings, the set S_a of its settings and the function W_a; for each pair of nodes the function
Ψ_{a,b}, the number c_{a,b} of shared bits, and the functions f_{a,b}, f_{b,a} of a factorization.
Settings and indices θ are bit strings, written as lists. -/
structure Net (g : ℕ) where
  len : Fin g → ℕ
  S : Fin g → Finset (List Bool)
  W : Fin g → List Bool → ℤ
  Ψ : Fin g → Fin g → List Bool → List Bool → ℤ
  c : Fin g → Fin g → ℕ
  f : Fin g → Fin g → List Bool → List Bool → ℤ
```

### `value` (Network.lean:112)

```lean
/-- The value Z = Σ_z ∏_a W_a(z_a) ∏_{{a,b}} Ψ_{a,b}(z_a, z_b); z runs through all choices of one
setting z_a ∈ S_a for each node, the second product through the pairs a < b. -/
def value : ℤ := ∑ z ∈ Fintype.piFinset N.S, (∏ a, N.W a (z a)) * ∏ p ∈ pairs (Fin g), N.Ψ p.1 p.2 (z p.1) (z p.2)
```

### `U` (Network.lean:115)

```lean
/-- The total U = Σ_{(a,b) : a ≠ b} c_{a,b}, a sum over ordered pairs. -/
def U : ℕ := ∑ a, ∑ b ∈ univ.erase a, N.c a b
```

### `Is` (Network.lean:118)

```lean
/-- **Definition 2**, all but (iii): N is a network on [g] with parameters P, B. -/
structure Is (P B : ℕ) : Prop where
  P_pos : 1 ≤ P
  B_pos : 1 ≤ B
  /-- the settings of a are bit strings of one fixed length P_a ≤ P -/
  len_S : ∀ a, ∀ z ∈ N.S a, z.length = N.len a
  len_le : ∀ a, N.len a ≤ P
  /-- Ψ_{b,a}(z_b, z_a) = Ψ_{a,b}(z_a, z_b) -/
  Ψ_symm : ∀ a b, a ≠ b → ∀ z ∈ N.S a, ∀ z' ∈ N.S b, N.Ψ b a z' z = N.Ψ a b z z'
  c_symm : ∀ a b, N.c a b = N.c b a
  /-- (f_{a,b}, f_{b,a}) is a factorization of Ψ_{a,b} through c_{a,b} bits -/
  fact : ∀ a b, a ≠ b → ∀ z ∈ N.S a, ∀ z' ∈ N.S b, N.Ψ a b z z' = ∑ θ ∈ words (N.c a b), N.f a b z θ * N.f b a z' θ
  /-- (i) -/
  i : ∀ a, ∑ b ∈ univ.erase a, N.c a b ≤ P
  /-- (ii) -/
  ii_W : ∀ a, ∀ z ∈ N.S a, |N.W a z| < 2 ^ B
  ii_Ψ : ∀ a b, a ≠ b → ∀ z ∈ N.S a, ∀ z' ∈ N.S b, |N.Ψ a b z z'| < 2 ^ B
  ii_f : ∀ a b, a ≠ b → ∀ z ∈ N.S a, ∀ θ ∈ words (N.c a b), |N.f a b z θ| < 2 ^ B
```

### `cst` (CountArith.lean:25)

```lean
/-- The constant of Theorem F. -/
def cst (C₀ C₁ E : ℕ) : ℕ :=
  75 * C₀ + 240 * E * C₀ + 25 * C₀ ^ 2 * (9 + 50 * C₀) + 1450 * C₀ + 25 * C₀ * C₁ * (6 + 25 * C₀) + 2
```

## Statement correspondence (reviewed twice on 2026-12-03, see above)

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

## Verification reports

Written on 2026-12-03 with the second statement review. The following holds for all four
reports.

**Environment.** Lean 4.36.0 (`lean-toolchain`), Mathlib v4.36.0 at commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lake-manifest.json`). Command: `scripts/verify`.

**Automated checks.** `scripts/verify` in CI run 47130974482 of pull request #10, at commit
`c412277` (merged with `main` = `b071823` as `16f4381`), with the recorded reviews and both
fingerprints of every reviewed declaration of the two projects:

```
== 2. build: lake build Research
  ok
== 3. source scan of Research/
  0 error(s), 0 warning(s)
== 4. axiom audit of the Research library
  audited 1189 declarations (651 non-internal) in 21 modules; 0 error(s)
== 5. kernel replay (leanchecker)
  ok (17 module(s) with declarations replayed)
== 6. project metadata
  2 project(s) checked
== summary
  revision: 16f4381 (with uncommitted changes)
  errors: 0, warnings: 0, skipped: none, time: 192s
  all checks passed
```

"With uncommitted changes" is caused by the untracked file `verification-report.json`, which
`scripts/verify --report` writes before printing its summary (`scripts/verify`, lines 154 to
164); the repository's content is that of the merge commit. `scripts/selftest` passed in the same run ("36 passed, 0
failed").

**Axioms.** For every declaration listed in the reports, `scripts/audit` reports the axioms
`propext`, `Classical.choice` and `Quot.sound` and no other. No additional axiom is declared.

**Statement correspondence.** Recorded for each declaration in `metadata.yaml`
(`statement_review.correspondence`) and in "Statement correspondence" above.

**Reviewer.** Gergely Várhelyi-Tóth, 2026-12-03, in the form described in "Second statement
review of 2026-12-03".

**Limitations common to all reports.**

- The review consists of the researcher's report that they read the material and found no
  issues; there are no notes per item, and the correspondence was written by the AI system
  that ported the Lean code.
- R3 is stated with a copy of Definition 2 of the ETH development, not with the original.
- R4 is an arithmetic lemma whose hypotheses are those established in the external proof of
  R5; it says nothing about R5 on its own.
- R5 and R6, for which R1 to R4 were proved, are not verified here.

### Verification report: R1 — 2026-12-03

**Result.** R1, cancellation over cycle covers (`results.md`, R1).

**Formal declarations.**

| Declaration | Role | Statement fingerprint | Definitions fingerprint |
|---|---|---|---|
| `Research.Projects.HamiltonianCycleCount.CycleCount.signed_sum` | main | `sha256:318afd0c149872d55b3196096162e3389b88e1b985d03099543732b8c4efd3a5` | `sha256:e542cdc740d452c1177030cf1ac78184664b3ac448883b960155b5d3adde7084` |
| `Research.Projects.HamiltonianCycleCount.CycleCount.signed_sum_weighted` | auxiliary | `sha256:daf87ae1effd059d50bc70c4160ff003e17c7a425659d7ec7166c1c1754de7c9` | `sha256:e542cdc740d452c1177030cf1ac78184664b3ac448883b960155b5d3adde7084` |
| `Research.Projects.HamiltonianCycleCount.CycleCount.sign_eq_inv` | auxiliary | `sha256:d797b147a63117750ec7a14688978ee032a1f10d988c62c5d62a0717d4f9c58a` | `sha256:bc1a65fa36f28aafd21a2176a8149c9f4273b84cf36afd76f975c8d315f1006e` |

**Limitations.** Those common to all reports.

### Verification report: R2 — 2026-12-03

**Result.** R2, the inversions split between interval clusters (`results.md`, R2).

**Formal declarations.**

| Declaration | Role | Statement fingerprint | Definitions fingerprint |
|---|---|---|---|
| `Research.Projects.HamiltonianCycleCount.CycleCount.inv_split` | main | `sha256:46471d5ea995b7c3d0dc33bcec2677e030a950f54b3764bf5e4ccde66e195216` | `sha256:4b32249f8cff16b8dc77c0080ed35acea042815cf8e55d2468bfd6978c48787e` |
| `Research.Projects.HamiltonianCycleCount.CycleCount.signed_sum_clusters` | auxiliary | `sha256:9b42c6fab7a8385ddf4472f1fbf1cc7b6cc9cc961733d8c01c43a0e20edfab24` | `sha256:015d68b5a31220857ffd8d29d0e8f54b652aab4e3287833368612540f18bc0b5` |

**Limitations.** Those common to all reports.

### Verification report: R3 — 2026-12-03

**Result.** R3, the Hamiltonian network (`results.md`, R3).

**Formal declarations.**

| Declaration | Role | Statement fingerprint | Definitions fingerprint |
|---|---|---|---|
| `Research.Projects.HamiltonianCycleCount.HamNetwork.hamNet_value` | main | `sha256:992da871a519a84dec55dcf63ecfd7a0efa4873f219739ba18f14d31c3b0c6ec` | `sha256:98c8a24dd43d5486e6e6e54af6e560a0c2aaaef59e4f28032462bc38c8f2f7ce` |
| `Research.Projects.HamiltonianCycleCount.HamNetwork.hamNet_is` | auxiliary | `sha256:806a7e2a1ba81a5d38dafaa24a8fdde1a9628c45825a8fba0132aea503f5c10f` | `sha256:3187204c0f6711ec55a93f3b4c6a01cf7630ca091d97425953e0a00c666d9056` |
| `Research.Projects.HamiltonianCycleCount.HamNetwork.hamNet_U` | auxiliary | `sha256:a2d4a5b985d253979aaaca62addc9ba8ee186ff43250862ddd34e034e7a2bc3a` | `sha256:2209d3db6f0c8fae4c920388b50697b7973ea0d17cd0677bb4172f4caf9665a8` |
| `Research.Projects.HamiltonianCycleCount.HamNetwork.hamNet_is_deg` | auxiliary | `sha256:0b334db767d3a739352dd0ecd65bd0b93953deaf9a46ef9f909087012322e0a0` | `sha256:e63b87ab25dd6ed1c7c8dd0719133385aa74d9957557767b65d51121d23ca9c7` |

**Limitations.** Those common to all reports; in particular the copy of Definition 2, and the
agreement of `hamNet` with Section 5 of the manuscript, which is not recorded separately.

### Verification report: R4 — 2026-12-03

**Result.** R4, the arithmetic of the running-time bound (`results.md`, R4; exact statement
`CountArith.arith`).

**Formal declarations.**

| Declaration | Role | Statement fingerprint | Definitions fingerprint |
|---|---|---|---|
| `Research.Projects.HamiltonianCycleCount.CountArith.arith` | main | `sha256:efa49bc2a1e2bc2bac17d0ab51f4980e06facdae3de353ac4e4a4600db7461f1` | `sha256:bbd09068ebcc6cf31735e62aa166257de1857f6ab0ede80d5a108a142d8c4a77` |

**Limitations.** Those common to all reports.
