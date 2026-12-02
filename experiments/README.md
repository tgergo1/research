# Computational experiments

Computations that support research (searches for counterexamples, numerical evidence,
enumerations, symbolic computations) belong with their project, in
`projects/<id>/experiments/`. This directory holds only experiments and shared code
that serve several projects.

## Requirements

Each experiment lives in its own directory, `YYYY-MM-DD-short-name/`, containing:

- `README.md` with
  - **purpose**: the mathematical question addressed, and the result or conjecture it
    bears on;
  - **method**: algorithm, search range, and any heuristics or pruning, with an argument
    for correctness where the outcome is used as evidence;
  - **environment**: language and version, libraries and versions (or a lock file),
    hardware where performance matters;
  - **command**: the exact command that reproduces the outputs;
  - **randomness**: seeds for every random choice;
  - **results**: what was found, with the range actually covered, and the run date;
  - **AI involvement**, if any, referenced to the project's `ai-contributions.md`;
- the code;
- small outputs needed to interpret the result (large or regenerable outputs go in an
  `output/` subdirectory, which is not committed).

## Interpretation

- Computational evidence is reported as evidence with its range ("no counterexample
  with n ≤ 10^9"), not as proof.
- A computation used inside a proof must either be formally verified (for example by
  `decide` in the verified Lean library) or be documented and reproducible well enough
  for independent checking, and the proof must state which. `native_decide` is not
  accepted in the verified library (see `VERIFICATION.md`).
- Negative and inconclusive outcomes are recorded when they inform the research.
