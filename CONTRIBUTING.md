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

## Continuous integration

The workflows in `.github/workflows/` run on the researcher's **self-hosted runner**, a
Linux machine named Ithaka, which they select by the runner labels `self-hosted`,
`Linux` and `home`. Pull requests from forks are never run on it: the jobs are skipped
for them, so outside code cannot execute on the researcher's machine. The maintainer
verifies such contributions locally with `scripts/verify` before merging.

Setting up the runner (once, on Ithaka):

1. Register a runner for `tgergo1/research` with the additional label `home`. On
   GitHub open **Settings → Actions → Runners → New self-hosted runner**, choose
   **Linux** and the machine's architecture, and run the download commands shown there,
   then
   `./config.sh --url https://github.com/tgergo1/research --token … --labels home`
   (the token is shown on that page and expires after an hour). Without the `home`
   label the jobs are not assigned to the runner. A runner registered for another
   repository does not serve this one; each repository needs its own registration.
2. Install it as a service so that it starts automatically: `sudo ./svc.sh install`
   and `sudo ./svc.sh start` in the runner directory.
3. Prerequisites on the machine: `git`, `curl`, `make` and Python 3.9 or later with the
   `venv` module (on Debian/Ubuntu: `sudo apt install git curl make python3-venv`).
   The papers workflow installs TeX Live if it is missing, which needs passwordless
   `sudo` for the runner user; otherwise install `texlive-latex-extra`,
   `texlive-fonts-recommended`, `lmodern` and `latexmk` beforehand. elan, the Lean
   toolchain, Mathlib and the Python packages are installed by the workflows
   themselves.
4. Under **Settings → Actions → General → Fork pull request workflows**, require
   approval for all external contributors (a second safeguard).

Lean build outputs are kept in the runner's working copy (`.lake/`) and the Mathlib
cache in `~/.cache/mathlib`, so repeated runs are fast. To run CI on GitHub-hosted
runners instead, set the repository variable `CI_RUNS_ON` (Settings → Secrets and
variables → Actions → Variables) to `"ubuntu-latest"`, including the quotes. While no
runner is online, jobs wait in the queue (and GitHub cancels them after 24 hours).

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
