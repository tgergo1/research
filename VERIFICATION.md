# Verification policy

This document defines when a result in this repository may be described as **formally
verified**, how verification is carried out, what it does and does not establish, and
what must be trusted. It is binding for the `FORMALLY_VERIFIED` status defined in
[`METHODOLOGY.md`](METHODOLOGY.md).

## 1. Definition

A result is formally verified when **all** of the following hold.

1. **Formal statement.** One or more Lean declarations (normally theorems) in the
   verified library `Research` (namespace `Research.Projects.<Name>`) are listed for
   the result in `projects/<id>/metadata.yaml`.
2. **Compilation.** `lake build Research` succeeds with the pinned toolchain and
   dependencies. In this library warnings are errors, so a `sorry` anywhere in it fails
   the build.
3. **Axiom audit.** Every listed declaration, and every declaration in the verified
   library, depends on no axioms other than `propext`, `Classical.choice` and
   `Quot.sound`, except additional axioms that are explicitly declared and justified for
   that result (section 5). Dependence on `sorryAx` is never permitted.
4. **Kernel replay.** The compiled declarations of the verified library are re-checked
   by Lean's kernel with `leanchecker`.
5. **Isolation.** The verified library does not import exploratory modules or test
   fixtures.
6. **Statement correspondence.** A human review has confirmed that the formal statement
   expresses the intended mathematical claim (section 3), and the review is recorded in
   the metadata together with the statement fingerprint of each declaration.
7. **Unchanged statement.** The current statement fingerprint of each declaration equals
   the fingerprint recorded at review, and so does its definitions fingerprint where one
   is recorded (section 3).
8. **Reproducibility.** The verification can be repeated from a clean checkout with the
   commands in section 8, and the report states the repository revision and versions.

Items 1 to 5, 7 and the metadata checks are automated by `scripts/verify`. Item 6 is a
human judgment; the tooling only records it and detects when it becomes stale.

**Compilation alone does not make a result formally verified.** Nor does a passing
`scripts/verify` on its own, because the correspondence between the formal and the
informal statement cannot be checked mechanically.

## 2. Automated checks

`scripts/verify` runs the following checks and fails if any of them reports an error.

| Check | Mechanism | Detects |
|---|---|---|
| Toolchain | compares `lean-toolchain` with Mathlib's | mismatched Lean and Mathlib versions |
| Build | `lake build Research` (`warningAsError = true` for `Research`) | compilation errors, `sorry` (which Lean reports as a warning), all other warnings |
| Source scan | textual scan of `Research/` with comments and strings removed | `sorry`, `admit`, `native_decide`, `debug.skipKernelTC`, `unsafe`, imports of `Exploratory`/`VerificationTests`; `axiom`, `implemented_by` and `@[extern]` as warnings |
| Axiom audit | `scripts/lean/AxiomAudit.lean`: `Lean.collectAxioms` (the facility behind `#print axioms`) for **every** declaration of every module under `Research/` | `sorryAx`, custom axioms, the auxiliary axioms introduced by `native_decide`, any other non-permitted axiom, including through transitive dependencies in other modules and in Mathlib; unsafe declarations; forbidden modules in the import closure |
| Kernel replay | `leanchecker` on every module that declares constants | compiled `.olean` files whose declarations the kernel does not accept ("environment hacking") |
| Metadata | JSON Schema and cross-field rules | status claims without evidence, `VERIFIED` without declarations or statement review, missing or non-theorem declarations, declarations outside the project namespace, undeclared axioms, changed statements |
| Citation | `.zenodo.json` structure, `CITATION.cff` (with `cffconvert` when available) | malformed archival metadata, a DOI entered before one exists |

The source scan is supplementary. A textual search cannot detect a `sorry` introduced
by a lemma in another module or by a macro; the axiom audit detects both. The test
fixtures in `tests/lean/VerificationTests/` contain exactly these cases, and
`scripts/selftest` confirms that the audit rejects them while the textual scan alone
would not.

The modules of the verified library are discovered from the file system (the library is
declared with a glob in `lakefile.toml`), so a module cannot escape the build or the
audit by not being imported.

## 3. Review of statement correspondence

For each declaration listed for a result, a reviewer (normally the researcher) checks
the formal statement against the informal statement in `results.md` and records the
outcome. The review must consider at least:

- **Definitions.** Every definition used in the statement, including those from
  Mathlib, means what the informal statement intends. Project-specific definitions are
  checked against the literature; deviations are stated.
- **Hypotheses.** All hypotheses are necessary for the intended claim or explicitly
  acknowledged as additional assumptions. No hypothesis is accidentally unsatisfiable;
  where this is not obvious, a separate theorem exhibiting an instance that satisfies
  the hypotheses ("non-vacuity witness") is provided and listed with role `auxiliary`.
- **Conclusion.** The conclusion is not weaker than intended (for example, an
  existential instead of a universal statement, a bound in the wrong direction, a
  statement about a special case).
- **Lean conventions.** Truncated subtraction on `ℕ`, division by zero (`x / 0 = 0`),
  default values of partial functions, coercions between number systems, implicit
  universe levels and type-class assumptions are checked for unintended effects.
- **Circularity.** No hypothesis, local axiom or imported assumption is equivalent to,
  or trivially implies, the conclusion. Lean excludes cyclic imports and circular
  definitions, but not an argument that assumes its own conclusion as a hypothesis.
- **Faithfulness to the problem.** If the formal statement differs from the original
  problem (for example, it proves a special case), the difference is stated in the
  correspondence note and in `results.md`.

To record the review:

```sh
scripts/audit --decl Research.Projects.<Name>.<theorem>
```

prints the declaration's statement, axioms, **statement fingerprint** (SHA-256 of the
fully elaborated statement printed with `pp.all`) and **definitions fingerprint** (SHA-256
of the fully elaborated types and values of the definitions of this repository that the
statement uses, directly or through other such definitions; definitions of Lean and Mathlib
are fixed by `lean-toolchain` and `lake-manifest.json` and are not included). Record in
`metadata.yaml`:

```yaml
declarations:
  - name: Research.Projects.<Name>.<theorem>
    role: main
    statement_fingerprint: sha256:<64 hex digits>
    definitions_fingerprint: sha256:<64 hex digits>
    statement_review:
      reviewer: "<name>"
      date: YYYY-MM-DD
      correspondence: "<how the formal statement matches the informal one; deliberate differences>"
```

If the statement later changes, the statement fingerprint changes; if a definition of
this repository that it uses changes, the definitions fingerprint changes. In both cases
`scripts/verify` fails until the statement is reviewed again. The statement fingerprint
alone does not detect a changed definition, because a statement names its definitions
without containing them; a reviewed declaration without a recorded definitions
fingerprint is therefore reported with a warning. An update of Lean or Mathlib may also change fingerprints without
changing the meaning; the statements must then be re-checked and the fingerprints
re-recorded, which is intended.

Finally, write a verification report in the project's `verification.md` using
[`templates/verification-report.md`](templates/verification-report.md).

## 4. Exploratory work

Incomplete formal work belongs in the `Exploratory` library (`Exploratory/`). It may
contain `sorry`, is not a default build target, is built separately in CI without
blocking verification, and is reported by `scripts/audit --library Exploratory` for
information. The verified library must never import it. A declaration in `Exploratory`
is never described as verified. To complete a result, move the finished declarations
into `Research/Projects/<Name>` (which changes their names) and run `scripts/verify`.

## 5. Axioms

The permitted foundational axioms are:

| Axiom | Content |
|---|---|
| `propext` | propositional extensionality |
| `Classical.choice` | global choice; implies the law of excluded middle |
| `Quot.sound` | soundness of quotient types; implies function extensionality |

These are the axioms of Lean's standard foundations as used throughout Mathlib.

Any other axiom (a new `axiom` declaration, a conjecture assumed as an axiom, or an
axiom that trusts the compiler, such as `Lean.ofReduceBool` or the auxiliary axioms that
`native_decide` introduces) may appear only if

1. it is listed under `formalization.additional_axioms` of the result, with a
   justification;
2. the result's statement in `results.md` and in any manuscript names the axiom as a
   hypothesis (for example, "assuming the Riemann hypothesis, ...").

`scripts/verify` rejects any non-permitted axiom that is not listed in the metadata of
the project whose modules use it; condition 2 is checked during review. A result that depends
on an additional axiom is formally verified *relative to that axiom*, and must be
described as such. Stating a hypothesis as an explicit premise of the theorem is
preferable to an axiom and should be the default.

## 6. Prohibited mechanisms in the verified library

The following must not occur in `Research/`. Each is detected by at least one automated
check, and the axiom audit is authoritative where applicable.

| Mechanism | Reason | Detected by |
|---|---|---|
| `sorry`, `admit`, `sorryAx` | unresolved proof | build, source scan, axiom audit |
| undeclared `axiom` | unjustified assumption | axiom audit (the source scan warns on every `axiom`) |
| `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler` | trusts the compiler and runtime instead of the kernel | source scan, axiom audit |
| `set_option debug.skipKernelTC` | skips kernel type checking | source scan, kernel replay |
| `unsafe` declarations, `implemented_by`, `@[extern]` | bypass or replace kernel-checked definitions in compiled code | source scan, axiom audit (`unsafe`), warning for the others |
| imports of `Exploratory` or `VerificationTests` | would import unverified material | source scan, axiom audit (import closure) |
| custom elaborators, macros or tactics that manipulate the environment | could add declarations without kernel checking | kernel replay; such code also requires explicit review |

Changing the verification infrastructure (`scripts/`, `lakefile.toml` options,
`schemas/`, CI workflows) so that a failing result passes is prohibited. Changes to the
infrastructure are made in separate commits with a stated reason, and must keep
`scripts/selftest` passing.

## 7. Trusted computing base and limitations

A formal verification here establishes that, **if** the components below are correct,
the formal statement follows from Lean's type theory together with the reported
axioms. The trusted computing base consists of:

- the Lean 4 kernel (type checker) of the pinned toolchain, and the hardware and
  operating system that run it;
- the definitions in Mathlib and in this repository that the statement depends on (the
  kernel checks proofs, not whether definitions mean what is intended);
- the axioms listed in section 5;
- the statement-correspondence review of section 3 (a human judgment);
- for the audit and replay: Lean's `collectAxioms`, `leanchecker`, the `.olean` loader,
  and the scripts in this repository.

Limitations:

1. Formal verification establishes the truth of the formal statement relative to the
   trusted base, not the correctness of an informal proof, the faithfulness of the
   formalization (except through the review), novelty, or significance.
2. `leanchecker` re-checks declarations with the same kernel implementation that
   compiled them. It guards against environment manipulation, not against a bug in the
   kernel itself. Independent kernels (for example `lean4lean` or `nanoda`, distributed
   with recent toolchains) can strengthen this; they are not yet part of the gate.
3. `leanchecker` in Lean 4.36.0 crashes on modules that declare no constants; such
   modules are therefore not replayed (they contain nothing to replay). Because
   `leanchecker` selects modules by name prefix, a crash on an empty submodule causes a
   reported failure rather than a silent pass.
4. The axiom audit trusts the axiom data recorded in compiled Mathlib `.olean` files
   for imported declarations (the same data `#print axioms` uses). The precompiled
   Mathlib cache is produced by Mathlib's CI; building Mathlib from source removes this
   dependence on the cache at the cost of build time.
5. Computational results that are not formally verified are outside this policy and are
   reported as computational evidence.

## 8. Reproducing a verification

```sh
git checkout <revision or release tag>
lake exe cache get                         # or build Mathlib from source: lake build
python3 -m pip install -r scripts/requirements.txt
scripts/verify --report verification-report.json
```

The toolchain is pinned in `lean-toolchain`, Mathlib and its dependencies are pinned to
exact commits in `lake-manifest.json`, and `lakefile.toml` names the Mathlib release
tag. A verification report must state the repository revision, the Lean version, and
the Mathlib revision; `scripts/verify` prints all three.

## 9. Changing the Lean or Mathlib version

1. Choose a Mathlib release tag (`vX.Y.Z`) and read Mathlib's `lean-toolchain` at that
   tag; Lean and Mathlib must be changed together.
2. Update `rev` in `lakefile.toml` and `lean-toolchain`, then run
   `lake update mathlib` and `lake exe cache get`.
3. Run `scripts/verify` and `scripts/selftest`. Fix breakage in `Research/` without
   weakening statements; re-review and re-record any changed statement fingerprints.
4. Record the change in `CHANGELOG.md`.
