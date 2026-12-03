/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Copied, with the changes listed below, from the `eth/` development of
https://github.com/anthropics/formal-math at commit 487d55985d80f85f6b749248c513ec43eae38336,
files `eth/proof/networks/Groundwork/Net/Defs.lean` (`pairs`),
`eth/proof/machines/StepMachines/Prog/Chunks.lean` (`toWord`, `ofWord`, `words` and the
lemmas about them) and `eth/proof/networks/Eight/SecNetworks_Defs.lean` (`Net`, `Net.value`,
`Net.U`, `Net.Is`). Changes by Gergely Várhelyi-Tóth (2026): namespace changed to
`Research.Projects.HamiltonianCycleCount.Network`; the imports replaced by `Mathlib`; the
`@[expose] public` attributes of the single declarations replaced by one
`@[expose] public section`. The definitions and proofs are otherwise unchanged.

Attribution notices from the file `eth/NOTICE` of anthropics/formal-math at the commit above,
reproduced as section 4(d) of the Apache License 2.0 requires:

  eth: a Lean 4 formalization of "A 2^o(n) Time Algorithm for 3-SAT"
  Copyright 2026 Anthropic, PBC

  This product is licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Networks (Definition 2 of the ETH paper), copied

This module contains a copy of the definition of a network with parameters `P, B`
(Definition 2 of "A 2^o(n) Time Algorithm for 3-SAT", Claude (Anthropic), 2026, as formalised
in `anthropics/formal-math`, folder `eth/`), without the procedures and the cost model. It is
copied rather than imported because the `eth/` development is built with Lean 4.33.1 and a
different Mathlib, and cannot be a dependency of this repository's Lake package.

The copy is textually the same as the original apart from the namespace. Theorems proved here
about `Net` are therefore theorems about this copy; they transfer to the original only by the
(unformalised) observation that the two definitions are identical.
-/

@[expose] public section

namespace Research.Projects.HamiltonianCycleCount.Network

open Finset

/-- The pairs a < b. -/
def pairs (J : Type*) [Fintype J] [LinearOrder J] : Finset (J × J) :=
  univ.filter fun p => p.1 < p.2

/-- The ℓ-bit word of y, lowest bit first. -/
def toWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | ℓ + 1, y => decide (y % 2 = 1) :: toWord ℓ (y / 2)

/-- The number written by a word, lowest bit first. -/
def ofWord : List Bool → ℕ
  | [] => 0
  | b :: w => b.toNat + 2 * ofWord w

@[simp] theorem length_toWord (ℓ y : ℕ) : (toWord ℓ y).length = ℓ := by
  induction ℓ generalizing y with
  | zero => rfl
  | succ ℓ ih => simp [toWord, ih]

theorem ofWord_lt (w : List Bool) : ofWord w < 2 ^ w.length := by
  induction w with
  | nil => simp [ofWord]
  | cons b w ih =>
    have : b.toNat ≤ 1 := Bool.toNat_le b
    simp only [ofWord, List.length_cons, pow_succ]
    omega

theorem toWord_ofWord (w : List Bool) : toWord w.length (ofWord w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h1 : (b.toNat + 2 * ofWord w) / 2 = ofWord w := by
      have : b.toNat ≤ 1 := Bool.toNat_le b
      omega
    simp only [List.length_cons, toWord, ofWord, h1, ih]
    cases b <;> simp

/-- All words of length ℓ. -/
def words (ℓ : ℕ) : Finset (List Bool) := (range (2 ^ ℓ)).image (toWord ℓ)

@[simp] theorem mem_words {ℓ : ℕ} {w : List Bool} : w ∈ words ℓ ↔ w.length = ℓ := by
  simp only [words, mem_image, mem_range]
  constructor
  · rintro ⟨y, _, rfl⟩; simp
  · rintro rfl; exact ⟨ofWord w, ofWord_lt w, toWord_ofWord w⟩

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

namespace Net

variable {g : ℕ} (N : Net g)

/-- The value Z = Σ_z ∏_a W_a(z_a) ∏_{{a,b}} Ψ_{a,b}(z_a, z_b); z runs through all choices of one
setting z_a ∈ S_a for each node, the second product through the pairs a < b. -/
def value : ℤ := ∑ z ∈ Fintype.piFinset N.S, (∏ a, N.W a (z a)) * ∏ p ∈ pairs (Fin g), N.Ψ p.1 p.2 (z p.1) (z p.2)

/-- The total U = Σ_{(a,b) : a ≠ b} c_{a,b}, a sum over ordered pairs. -/
def U : ℕ := ∑ a, ∑ b ∈ univ.erase a, N.c a b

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

end Net

end Research.Projects.HamiltonianCycleCount.Network

end
