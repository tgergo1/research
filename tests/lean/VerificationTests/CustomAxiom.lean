/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import Init

/-! Fixture: a custom axiom and a theorem that depends on it. -/

public section

namespace VerificationTests.CustomAxiom

/-- An unjustified custom axiom (fixture). It is inconsistent. -/
axiom bogus : (0 : Nat) = 1

/-- Depends on the custom axiom (fixture). -/
theorem uses_bogus : (1 : Nat) = 0 := bogus.symm

end VerificationTests.CustomAxiom

end
