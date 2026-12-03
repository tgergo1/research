/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Init

/-! Fixture: declarations that must pass the audit. -/

public section

namespace VerificationTests.Clean

/-- Uses no axioms. -/
theorem no_axioms (n : Nat) : n + 0 = n := rfl

/-- Uses `propext`, `Classical.choice` and `Quot.sound` via `Classical.em`. -/
theorem standard_axioms (p : Prop) : p ∨ ¬p := Classical.em p

end VerificationTests.Clean

end
