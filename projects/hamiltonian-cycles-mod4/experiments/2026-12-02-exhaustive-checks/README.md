# Exhaustive checks on all small connected cubic bipartite graphs (2026-12-02)

## Purpose

To test every statement of the project on all connected cubic bipartite graphs with a small
number n of vertices, by programs that use none of the arguments of the proofs. The results
are evidence for R1 to R6 and R9 to R16, they gave the statements of R1 and R2 before these
were proved, and they are the only evidence for Conjecture K1. They are not part of any proof.

## Method

- **Graphs.** All connected cubic bipartite graphs on n vertices are generated with
  `geng -cb -d3 -D3 n` of nauty (complete up to isomorphism, by the correctness of nauty).
- **Counting.** Hamiltonian cycles, Hamiltonian paths, perfect matchings and edge colourings
  are enumerated by plain backtracking search in `pathparity.py`; no parity argument, no
  lollipop and no reduction is used to obtain a count. There are no heuristics and no pruning
  beyond the search itself.
- **Independence.** `test_pathparity.py` rebuilds the exchange graph of the proof of R4 on
  small graphs and checks its degrees one by one, and checks the reduction statements with a
  second implementation (`edge_reductions`, `multigraph_cycle_count`).

The comments in the programs use the numbering of the research note in which the work was
first written (see `verification.md` of the project for the full map):

| Program | Check (letter in the output) | Statement of this project |
|---|---|---|
| `three_path_parity.py NMIN NMAX [LEMMA_MAX [CUT_MAX]]` | T | R1 |
| | L | R4, for both directions of each three-edge path |
| | C | R6 |
| | M | R2 (the program text calls it an "observed pattern, not proved"; it was proved afterwards) |
| | P | K1 (planarity test by networkx) |
| | B | values for the cubic 3-connected planar bipartite graphs, used in the remarks to R5 and R7 |
| `mod4_induction.py NMAX [NMAX_PAIRS [NMAX_STEP]]` | R | R10 with S = ∅ |
| | D | R11 |
| | Z | R12, part 1 |
| | P | R13 |
| | Q | the steps of the proof of R13: existence of the path; R10 for every three-edge path S of W; R12, part 2 |
| | E | R15 |
| | M | R2 |
| | A | R3 on all pairs of vertices of different colours |
| | S | the steps of the proof of R3 |
| `mod4_reduction.py NMAX_COLOURINGS NMAX_MATCHINGS` | I | R9, part 1 |
| | II | R9, part 2 |

## Environment

- Original runs (2026-12-02): Python 3 and nauty in a cloud container; the versions were not
  recorded.
- Re-runs (2026-12-03): Python 3.13.18, nauty 2.8.8 (Debian package `2.8.8+ds-5`), networkx
  3.7 (needed only for the checks P and B), Linux x86_64, 4 cores. The programs use
  `multiprocessing` and no other library.

## Commands

From this directory:

```sh
python3 three_path_parity.py 6 24 24 20   # output: three_path_parity_results.txt
python3 mod4_induction.py 22 22 18        # output: mod4_induction_results.txt
python3 mod4_reduction.py 22 20           # output: mod4_reduction_results.txt
python3 test_pathparity.py                # twelve tests, prints "all tests passed"
```

The first line of two of the result files shows the command with the path it had in the
original repository (`experiments/...`). The file `mod4_reduction_results.txt` does not record
its command; `22 20` reproduces it exactly.

## Randomness

The three programs use no random choices. `test_pathparity.py` uses the fixed seeds 11 and 5
(`random.Random(11)`, `random.Random(5)`) for random cubic bipartite graphs and for the
general form of R4.

## Results

Run date of the recorded outputs: 2026-12-02. No check of a proved statement fails.

- **R1, R2, R4** (n ≤ 24): 34,623 graphs with 4,910,556 three-edge paths; no graph has
  three-edge paths of both parities; 10,375 graphs have π = 1. R4 on 9,821,112 pairs of a
  path and a direction. R2 on all 34,623 graphs.
- **R6** (n ≤ 20): none of the 260 graphs with π = 1 has a cut of the two kinds.
- **R10 to R13, R15, R2** (n ≤ 22): 5,044 graphs, 162,795 edges; 99,788 reductions with a
  double edge and 120 simple disconnected ones; R10 for three-edge paths on 15,332,048 pairs
  of an edge and a path; R15 on 651,180 three-edge paths.
- **R3** (n ≤ 22): 585,665 pairs of vertices of different colours. The steps of its proof
  (n ≤ 18): 99,254 combinations of an edge and a pair.
- **R9**: part 1 on the 5,044 graphs with n ≤ 22; part 2 on the 22,104 edges of the 747 graphs
  with n = 8, 12, 16, 20.
- **K1**: the planar graphs with n = 10, 14, 18, 22 number 0, 1, 3, 14; all 18 have π = 0. For
  n = 8, 12, 16, 20, 24 there are 1, 1, 3, 11, 53 planar graphs, of which 1, 1, 2, 5, 16 have
  π = 1.
- **Named graphs**: K_{3,3}, the cube and the Möbius–Kantor graph have π = 1 and six
  Hamiltonian cycles, each three-edge path on exactly one. The prism over C_k (k even, k ≤ 14
  computed) has k + 2 Hamiltonian cycles and π = 1. The Heawood graph (24 Hamiltonian cycles,
  every three-edge path on 4), the Pappus graph (36; 6) and the Desargues graph (24; 4) have
  π = 0.

## Re-runs after the copy (2026-12-03)

The programs were run again in this directory, in the environment given above, and their
outputs compared with the recorded files by `diff`, leaving aside the comment line that
shows the command:

| Command | Wall time, 4 cores | Outcome |
|---|---|---|
| `python3 test_pathparity.py` | 6 s | all twelve tests pass |
| `python3 three_path_parity.py 6 24 24 20` | 19 min 46 s | identical to `three_path_parity_results.txt` |
| `python3 mod4_induction.py 22 22 18` | 13 min 14 s | identical to `mod4_induction_results.txt` |
| `python3 mod4_reduction.py 22 20` | 1 min 32 s | identical to `mod4_reduction_results.txt` |

All three recorded outputs are thus reproduced in full. The re-runs were made by the same
programs on the same kind of machine; they are a check of reproducibility, not an independent
implementation.

## Files

| File | Content |
|---|---|
| `pathparity.py` | The counting functions, the exchange graph of R4, the two reductions, the named graphs |
| `three_path_parity.py`, `mod4_induction.py`, `mod4_reduction.py` | The three programs |
| `test_pathparity.py` | Tests of `pathparity.py` |
| `*_results.txt` | The outputs recorded on 2026-12-02, unchanged |

The code was copied on 2026-12-03 from the repository
`tgergo1/hamiltonian-cycle-in-polynomial-time` (commit `27c0831`; files
`hamcycle/pathparity.py`, `tests/test_pathparity.py`, `experiments/*.py`). Only a header and
the import lines were changed.

## AI involvement

The programs were written and run by an AI system at the researcher's request; see
[`ai-contributions.md`](../../ai-contributions.md#ai-1) (AI-1, AI-2).
