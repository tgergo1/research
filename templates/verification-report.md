<!-- Template for a verification report. Append to the project's verification.md when a
     result's formalization becomes VERIFIED, and again after any re-verification.
     See VERIFICATION.md. -->

### Verification report: <result ID> — <YYYY-MM-DD>

**Result.** <ID and informal statement, as in results.md>

**Formal declarations.**

| Declaration | Role | Statement fingerprint |
|---|---|---|
| `Research.Projects.<Name>.<theorem>` | main | `sha256:...` |

**Environment.**

- Repository revision: <commit hash or release tag>
- Lean: <version from `lean-toolchain`>
- Mathlib: <tag and commit from `lake-manifest.json`>
- Command: `scripts/verify` (output summary below)

**Automated checks.** <Paste the summary of `scripts/verify`: build, source scan, axiom
audit, kernel replay, metadata. All must pass.>

**Axioms.** <Output of `scripts/audit --decl ...` for each declaration. Only `propext`,
`Classical.choice`, `Quot.sound` unless additional axioms are declared; list and justify
any additional axiom.>

**Statement correspondence.** <For each declaration: how the formal statement matches the
informal one. Address definitions, hypotheses, non-vacuity (with witness theorem if
needed), the conclusion, Lean conventions (ℕ subtraction, division by zero, coercions),
circularity, and differences from the original problem.>

**Reviewer.** <name, date>

**Limitations.** <Anything not covered by this verification.>
