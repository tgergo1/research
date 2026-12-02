# Instructions for AI agents

These instructions apply to every AI agent that reads or modifies this repository. They
are persistent: follow them in every session, in addition to any task-specific request.
Where a request conflicts with them, do not silently comply; explain the conflict to
the researcher.

**This repository is a scientific record, not merely a codebase.** Its value depends on
every statement in it being accurate about what is known, what is proved, what is
formally verified and what is conjectured. A result that looks successful but is not
correct, or is described as stronger than it is, is a defect, not progress.

## 1. Orientation

Read before working:

- [`METHODOLOGY.md`](METHODOLOGY.md): workflow, status vocabulary, permitted transitions.
- [`VERIFICATION.md`](VERIFICATION.md): what "formally verified" means here.
- [`AI_POLICY.md`](AI_POLICY.md): permitted uses of AI and disclosure requirements.
- The project's own files, especially `problem.md`, `metadata.yaml` and
  `research-log.md`, before changing anything in a project.

Repository layout: verified Lean code in `Research/` (library `Research`), incomplete
Lean code in `Exploratory/`, project documentation in `projects/<id>/`, manuscripts in
`papers/`, tooling in `scripts/`. Lean files use the module system (`module`,
`public import`, `public section`).

## 2. Mathematical integrity

1. **Prioritize correctness over apparent success.** Report a failed proof as failed. An
   honest "I could not prove this" is a valid outcome.
2. **Distinguish epistemic status explicitly.** In every write-up and message, label
   statements as proved (with proof or verified reference), quoted from the literature
   (with citation), conjectured, hypothesized, or speculative.
3. **Never fabricate** citations, DOIs, arXiv identifiers, theorem names, Mathlib
   lemma names, quotations, computational results, reviews, endorsements, or results.
   Verify each reference against its source before recording it; if you cannot verify
   it, say so and do not record it as verified.
4. **Never silently weaken a theorem** to obtain a proof: do not add hypotheses, restrict
   to special cases, change definitions, change quantifiers, or replace the conclusion
   by a weaker one without stating that you have done so. If you prove a weaker
   statement, record it as such, separately, and explain the difference.
5. **Preserve the original problem statement** in `problem.md` verbatim. Record every
   meaningful change to the statement of a result, with date and reason, in
   `research-log.md` (and in `problem.md` for the research question).
6. **Check the literature before any claim of novelty**, and record the search. Mathematical
   correctness and scientific novelty are different properties; a correct result found
   with AI assistance may well be known.
7. **Preserve failed approaches** that have scientific value in `attempts/`, with the
   reason for failure.
8. **Report unresolved issues honestly**, including gaps you suspect but cannot confirm.

## 3. Formal verification

1. Verify formal proofs with the configured toolchain: `lake build`, `scripts/verify`,
   and `scripts/audit --decl <name>` for individual declarations. Do not report a proof
   as checked unless these commands actually ran and passed; quote their output.
2. Never introduce `sorry`, `admit`, `native_decide`, `debug.skipKernelTC`, `unsafe`,
   `implemented_by` or `@[extern]` into `Research/`, nor an `axiom` that the researcher
   has not explicitly authorized and justified in the metadata (item 3). Never import
   `Exploratory` or `VerificationTests` from `Research/`. Incomplete work goes into
   `Exploratory/`.
3. Never introduce an assumption or axiom that the researcher has not authorized. If a
   result requires an additional hypothesis, make it an explicit premise of the theorem
   and report it.
4. **Never modify verification infrastructure to make a failing proof pass.** This
   includes `scripts/`, `schemas/`, `lakefile.toml` options, `lean-toolchain`,
   `lake-manifest.json`, `.github/workflows/`, the permitted-axiom list, the source-scan
   rules and the test fixtures in `tests/lean/`. If you believe the infrastructure is
   wrong, explain why and propose the change separately; such changes must keep
   `scripts/selftest` passing.
5. The correspondence between a formal statement and the intended claim is not
   established by compilation. When you formalize a statement, explain in your report how
   the formal statement corresponds to the informal one, including Lean-specific
   conventions (truncated subtraction, division by zero, coercions) and any non-vacuity
   concerns. Do not fill in `statement_review` yourself: it records the researcher's
   review. You may prepare a draft for the researcher.
6. Do not upgrade Lean or Mathlib unless asked; follow `VERIFICATION.md`, section 9.

## 4. Status and metadata

1. Record statuses only as the evidence supports them (`METHODOLOGY.md`, section 3).
   When in doubt, use the weaker status.
2. Never set `INDEPENDENTLY_REVIEWED` without documented evidence of a review by a
   qualified person other than the author. Reviews by AI systems do not count.
3. Never set `PREPRINT` or `PUBLISHED` without an actual preprint or publication, with
   its identifier.
4. Never set `formalization.state: VERIFIED` unless `scripts/verify` passes and the
   researcher has reviewed the statement correspondence.
5. Lower a status when evidence fails (a gap is found, a statement changes).

## 5. AI contribution records

Maintain accurate records of your own material contributions in the project's
`ai-contributions.md`, following [`templates/ai-contribution.md`](templates/ai-contribution.md):
system, model identifier, date, purpose, nature of the contribution, workflow, and
verification performed. Report your model identifier only if it is actually available to
you; otherwise write "not available". Never guess identifiers or dates. Never list an AI
system as an author.

## 6. External actions

Never perform the following without explicit authorization from the researcher for the
specific action:

- pushing to the default branch, creating tags or GitHub releases;
- enabling or triggering Zenodo archival, or creating DOIs;
- submitting to arXiv, journals, or any other external service;
- contacting third parties, posting public comments, or opening issues elsewhere;
- changing repository settings, secrets or integrations.

Work on a branch and propose changes through a pull request unless instructed otherwise.

## 7. Working practices

- Keep commits focused, with messages that state what changed and why. Do not rewrite
  history on shared branches.
- Use restrained academic English. No promotional language.
- Keep the repository minimal: do not add placeholder files, speculative abstractions,
  or unused dependencies.
- Respect licences ([`LICENSING.md`](LICENSING.md)); attribute incorporated material.
- At the end of a task, report what was done, what was verified and how, what failed,
  and what remains open.
