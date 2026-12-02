# Contributing

This is the repository of an independent researcher. Contributions that improve the
correctness and completeness of the record are welcome, in particular:

- errors in proofs, statements or formalizations, and counterexamples;
- references to prior work that bears on a result's novelty or attribution;
- independent reviews of proofs or of the correspondence between formal and informal
  statements;
- improvements to the verification infrastructure.

## How to contribute

1. **Report a mathematical issue** with the "Mathematical error or counterexample"
   issue form. Please state precisely which result (project and result identifier) is
   affected and why.
2. **Report prior work** with the "Prior work or attribution" form, giving a complete,
   checkable reference.
3. **Propose a change** by pull request. The pull request template lists the required
   checks. Small, focused changes are easiest to review.

## Requirements for changes

- `scripts/verify` and `scripts/selftest` must pass (see `README.md` for setup).
- Formal results follow [`VERIFICATION.md`](VERIFICATION.md); incomplete work goes into
  `Exploratory/`.
- Status changes follow [`METHODOLOGY.md`](METHODOLOGY.md) and include their evidence.
- Statements are never weakened silently; changes to statements are recorded.
- References must be checked against the original source.
- Material AI contributions are recorded under [`AI_POLICY.md`](AI_POLICY.md).
- Changes to the verification infrastructure are made in separate commits with a stated
  reason and must not be motivated by making a failing result pass.

## Attribution

Contributors are acknowledged in the relevant project documentation and, where
appropriate, in resulting manuscripts. Authorship of manuscripts follows the usual
conventions of mathematics and is agreed explicitly; contributing to the repository does
not by itself confer or require authorship.

## Licensing of contributions

By contributing, you agree that your contributions are licensed under the terms in
[`LICENSING.md`](LICENSING.md): code under the Apache License 2.0 and documentation under
CC BY 4.0. Do not contribute material you are not entitled to license on these terms.

## Conduct

Discussion is expected to be courteous and focused on the mathematics. Critical
findings are welcome and are recorded with credit.
