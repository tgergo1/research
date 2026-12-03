/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
module

public import VerificationTests.Clean
public import VerificationTests.DirectSorry
public import VerificationTests.TransitiveSorry
public import VerificationTests.CustomAxiom
public import VerificationTests.NativeDecide

/-!
# Verification test fixtures

**These modules are deliberately defective test fixtures. They are not research results.**

They are used by `scripts/selftest` to confirm that the audit in `scripts/audit` and
`scripts/verify` rejects unresolved proofs (including ones hidden behind a lemma or a
macro in another module), custom axioms and `native_decide`, and accepts proofs that use
only the standard axioms. This library is never part of the verified target.
-/
