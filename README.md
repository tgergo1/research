# Independent Mathematical Research

An open repository for independent mathematical research, AI-assisted mathematical
discovery, and formal proof verification using Lean 4.

**Researcher:** Gergely Várhelyi-Tóth, Independent Researcher, Budapest, Hungary  
**ORCID:** [0009-0008-5899-6484](https://orcid.org/0009-0008-5899-6484)  
**Repository:** <https://github.com/tgergo1/research>

## Scope

The subject of this repository is mathematics. It is used for

- original research questions, and investigation of established open problems;
- formulation of conjectures, lemmas and theorems, with human-readable proofs;
- formal verification of results in [Lean 4](https://lean-lang.org/) with
  [Mathlib](https://github.com/leanprover-community/mathlib4);
- computational experiments and searches for counterexamples;
- documentation of unsuccessful approaches;
- preparation of manuscripts for arXiv and peer-reviewed journals, and archival of
  significant versions through Zenodo.

Artificial intelligence systems are used as research instruments, under the
conditions in [`AI_POLICY.md`](AI_POLICY.md). They are not authors, and their output
is not accepted without verification.

## Papers

Manuscripts written in this repository, as PDFs built from the committed LaTeX source
(continuous integration checks that each PDF matches its source). None has been submitted to
a journal, peer reviewed, or independently reviewed.

1. **The number of Hamiltonian cycles of a cubic bipartite graph modulo 4**:
   [PDF](papers/pdf/hamiltonian-cycles-mod4.pdf) (version of 4 December 2026;
   [source and notes](papers/hamiltonian-cycles-mod4/)).
   Preprint on Zenodo: [doi:10.5281/zenodo.24824443](https://doi.org/10.5281/zenodo.24824443)
   (version v1, 4 December 2026; all versions:
   [doi:10.5281/zenodo.24824442](https://doi.org/10.5281/zenodo.24824442)).
   Its three main theorems and five further results are formally verified in this
   repository; the remaining results are not. The draft makes no claim of novelty, and
   whether its theorems are known has not been assessed by a specialist.
2. **A machine-checked subexponential algorithm for counting Hamiltonian cycles**:
   [PDF](papers/pdf/hamiltonian-cycle-count-lean.pdf) (draft of December 2026;
   [source and notes](papers/hamiltonian-cycle-count-lean/)). Public only through this
   repository.
   Four supporting results are formally verified in this repository. The main theorem
   (stated in a cost model in which computing the network's tables is free) is proved in
   Lean only in an external repository, on top of a formal development accompanying an
   unreviewed paper that claims to refute the Exponential Time Hypothesis. That claim is
   not established and the manuscript does not rely on it, but its main theorem is stated
   in that development's definitions, which no person has reviewed. The running-time
   statement is not new: Wu and Wang (arXiv:2611.02548, Corollary 1) derive it from a
   different, unverified hypothesis.
3. **Symmetric Hamiltonian cycles of the hypercube and divisibility of cyclic Gray-code
   counts**: [PDF](papers/pdf/hypercube-gray-codes.pdf) (revision 10 of 7 December 2026;
   [source and notes](papers/hypercube-gray-codes/)).
   Preprint on Zenodo: [doi:10.5281/zenodo.24967687](https://doi.org/10.5281/zenodo.24967687)
   (version v1, 8 December 2026).
   Its stabilizer theorem (R1) is formally verified in this repository; the other theorems
   are checked by the author but not formally verified (the divisibilities for n = 7 to 10
   are checked in Lean only conditionally on computed orbit counts, which have not been
   reproduced independently). Whether the results are known has not been assessed by a
   specialist.

The status of each result is recorded in the corresponding project's `metadata.yaml`;
the paper directories list what remains before submission.

## Projects

Research is organized in projects under [`projects/`](projects/), each created from a
common template. The index and the status of each project are in
[`projects/README.md`](projects/README.md).

There are currently two research projects:
[`hamiltonian-cycles-mod4`](projects/hamiltonian-cycles-mod4/) (the number of Hamiltonian
cycles of a cubic bipartite graph modulo 4), whose Lean development passes the automated
verification and eight of whose sixteen results, among them its three main theorems, are
recorded as formally verified after the researcher's review of statement correspondence on
2026-12-03; and [`hamiltonian-cycle-count`](projects/hamiltonian-cycle-count/) (counting
Hamiltonian cycles through the grouping lemma of a formalised ETH development), whose four
Lean results in this repository are recorded as formally verified after the researcher's
second review of statement correspondence on 2026-12-03, while its two main theorems are
formalised only outside this repository. The other results are not formally verified, for
the reasons given in each project. The repository also
contains an
infrastructure smoke test
([`Research/Common/InfrastructureCheck.lean`](Research/Common/InfrastructureCheck.lean)),
which is not a mathematical contribution.

## Methodology and status of results

Every result carries independent records of its mathematical status, formal
verification, novelty assessment, independent review and publication; these are
deliberately not collapsed into one label. The status vocabulary
(`PROPOSED` ... `PUBLISHED`, `DISPROVED`, `ABANDONED`), its criteria and the permitted
transitions are defined in [`METHODOLOGY.md`](METHODOLOGY.md).

A result is described as **formally verified** only if it meets all requirements of
[`VERIFICATION.md`](VERIFICATION.md). In brief: the Lean development compiles without
`sorry` or warnings in the verified library; an axiom audit shows dependence on no
axioms beyond `propext`, `Classical.choice` and `Quot.sound` (unless an additional
axiom is declared and justified); the kernel re-checks the compiled declarations; and
a recorded human review confirms that the formal statement says what the informal
statement says. Compilation alone is not verification. Formal verification says
nothing about novelty or significance.

## Repository layout

| Path | Contents |
|---|---|
| `Research/` | Verified Lean library (`lake build`): shared material in `Research/Common/`, project results in `Research/Projects/` |
| `Exploratory/` | Incomplete formal work; may contain `sorry`; never imported by `Research/` |
| `projects/` | One directory per research project: problem, background, results, proofs, logs, AI record, verification record |
| `experiments/` | Conventions for computational experiments |
| `papers/` | Manuscripts, with their committed PDFs in [`papers/pdf/`](papers/pdf/); [`papers/template/`](papers/template/) is a LaTeX template suitable for arXiv |
| `templates/` | Templates for projects, conjectures, theorems, proof attempts, log entries, AI contribution records and verification reports |
| `scripts/` | `verify`, `audit`, `new-project`, `selftest` (see below) |
| `schemas/` | JSON Schema for project metadata |
| `tests/lean/` | Deliberately defective Lean fixtures used to test the audit |

## Reproducing the verification

Requirements: Git, Python 3.9 or later, and [elan](https://github.com/leanprover/elan)
(the Lean toolchain manager). elan reads [`lean-toolchain`](lean-toolchain) and installs
the pinned Lean version automatically. Mathlib and its dependencies are pinned in
[`lake-manifest.json`](lake-manifest.json).

**macOS** (with Homebrew) or **Linux**:

```sh
# 1. Install elan (macOS alternative: `brew install elan-init`)
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
source "$HOME/.elan/env"

# 2. Obtain the repository and its pinned dependencies
git clone https://github.com/tgergo1/research.git
cd research
lake exe cache get        # download precompiled Mathlib (otherwise Mathlib is built from source)

# 3. Python dependencies of the verification scripts
python3 -m pip install -r scripts/requirements.txt

# 4. Build and verify
lake build                # builds the verified library `Research`
scripts/verify            # full verification gate (see VERIFICATION.md)
scripts/selftest          # tests that the verification tooling rejects defective input
```

Other commands:

| Command | Purpose |
|---|---|
| `lake build Exploratory` | Build exploratory work (may report `sorry` warnings) |
| `scripts/audit` | Axiom dependencies and statements of all verified declarations |
| `scripts/audit --decl <Name>` | Statement, axioms and statement fingerprint of one declaration |
| `scripts/audit --library Exploratory` | Report on exploratory work (informational) |
| `scripts/new-project <id> --title "<title>"` | Create a new research project |

Continuous integration ([`.github/workflows/`](.github/workflows/)) runs the same
commands on every push and pull request.

## AI disclosure

Material contributions of AI systems are recorded per result in each project's
`ai-contributions.md`, with the model and provider, identifier where available, date,
purpose, nature of the contribution, human modifications and the verification
performed. The policy is [`AI_POLICY.md`](AI_POLICY.md). Instructions for AI agents
working in this repository are in [`AGENTS.md`](AGENTS.md).

## Contributing

Corrections, counterexamples, references to prior work and independent reviews are
welcome. See [`CONTRIBUTING.md`](CONTRIBUTING.md).

## Citation

Cite a specific archived version where one exists. Citation metadata is in
[`CITATION.cff`](CITATION.cff) (GitHub shows it under "Cite this repository"). No
archival release has been made yet, so no DOI exists for this repository at present.
The procedures for archival releases, DOIs, preprints and journal submissions are in
[`PUBLISHING.md`](PUBLISHING.md).

## Licensing

Original software and Lean source code are licensed under the
[Apache License 2.0](LICENSE). Original research documentation and manuscripts are
licensed under [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0).
The exact scope, and the distinction between licensing written artifacts and the
ownership of mathematical facts and ideas, are set out in
[`LICENSING.md`](LICENSING.md). Third-party material keeps its own licence.
