/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import VerificationTests.DirectSorry

/-!
Fixture: the source text of this module contains no prohibited keyword, yet both
theorems depend on `sorryAx`. A textual search cannot detect this; the axiom audit must.
-/

public section

namespace VerificationTests.TransitiveSorry

/-- Depends on an unproved lemma from another module (fixture). -/
theorem uses_unproved_lemma (n : Nat) : n * 0 + 0 = 0 := by
  rw [Nat.add_zero]
  exact VerificationTests.DirectSorry.unproved_lemma n

/-- Proved by a macro that expands to an unresolved proof (fixture). -/
theorem proved_by_macro : 2 ^ 10 = 1024 := by
  fixture_trust_me

end VerificationTests.TransitiveSorry

end
