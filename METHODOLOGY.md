# Research methodology

This document defines how research is conducted and recorded in this repository: the
research workflow, the status vocabulary and its criteria, the permitted status
transitions, and the conventions for evidence. The requirements for formal verification
are in [`VERIFICATION.md`](VERIFICATION.md); the use of AI systems is governed by
[`AI_POLICY.md`](AI_POLICY.md).

## 1. Principles

1. **Correctness before progress.** A claim is recorded at the weakest status that the
   evidence supports. An unproved claim is never presented as proved.
2. **Explicit epistemic status.** Every mathematical statement is identifiable as one
   of: a proved result (with proof), a result quoted from the literature (with
   citation), a conjecture, a hypothesis assumed for the sake of argument, or
   speculation.
3. **Explicit assumptions.** All hypotheses, conventions and dependencies on unproved
   statements are stated.
4. **Preservation of the record.** The original problem statement is kept verbatim.
   Changes to statements, failed approaches and corrections are recorded, not erased.
   Git history is part of the scientific record and is not rewritten on shared
   branches.
5. **Separation of concerns.** Mathematical truth, formal verification, novelty,
   independent review and publication are distinct properties and are recorded
   separately.
6. **Attribution.** Ideas, results and computations from other people, publications,
   software and AI systems are attributed.

## 2. Research workflow

1. **Create a project** with `scripts/new-project <id> --title "<title>"`.
2. **Record the problem** verbatim in `problem.md`, with its source, field, MSC 2020
   codes, definitions and assumptions.
3. **Survey the literature** in `background.md`, recording sources, queries and dates.
   This must precede any claim that a result is new.
4. **Investigate.** Keep a dated research log (`research-log.md`). Record conjectures in
   `conjectures.md`, and keep unsuccessful approaches of scientific value in `attempts/`.
5. **State results precisely** in `results.md` and write complete human-readable proofs
   in `proof.md`.
6. **Formalize** in Lean: drafts in `Exploratory/<Name>.lean`, completed developments
   in `Research/Projects/<Name>.lean` and its submodules.
7. **Verify** with `scripts/verify`, review the correspondence between formal and
   informal statements, and record the outcome in `verification.md` and
   `metadata.yaml` (see [`VERIFICATION.md`](VERIFICATION.md)).
8. **Assess novelty** against the literature and record the assessment.
9. **Seek independent review** from qualified mathematicians.
10. **Disseminate**: archival release (Zenodo), preprint (arXiv), and journal
    submission, as described in [`PUBLISHING.md`](PUBLISHING.md). External steps are
    taken only by the researcher.

## 3. Status model

### 3.1 Independent dimensions

Each result in `projects/<id>/metadata.yaml` records five independent properties:

| Field | Values | Meaning |
|---|---|---|
| `status` | see 3.2 | Summary status of the result |
| `formalization.state` | `NOT_STARTED`, `IN_PROGRESS`, `VERIFIED`, `NOT_APPLICABLE` | Formal verification in Lean |
| `novelty.assessment` | `UNASSESSED`, `KNOWN`, `PARTIALLY_KNOWN`, `NO_PRIOR_RESULT_FOUND` | Relation to existing literature |
| `review.state` | `NOT_REVIEWED`, `INDEPENDENTLY_REVIEWED` | Examination by qualified researchers other than the author |
| `publication.state` | `UNPUBLISHED`, `ARCHIVED`, `PREPRINT`, `PUBLISHED` | Dissemination |

These properties do not imply one another. A formally verified result may be known; a
published result may not be formalized; an independently reviewed proof may later be
found to contain an error. `NO_PRIOR_RESULT_FOUND` records the outcome of a documented
search; it is not a proof of novelty.

### 3.2 Result status

The `status` field summarizes the most advanced stage reached that is supported by the
independent fields. It must never claim more than those fields support;
`scripts/verify` enforces the implications listed in the "Requires" column.

| Status | Criterion | Requires |
|---|---|---|
| `PROPOSED` | A research question or conjecture has been formulated precisely. | — |
| `EXPLORATORY` | The question is under active investigation; partial results, heuristics or computations may exist. | — |
| `PROOF_CANDIDATE` | A complete human-readable proof has been written and checked by the researcher, with no acknowledged gaps. | `proof_ref` |
| `FORMALIZATION_IN_PROGRESS` | A proof candidate exists and its formalization has begun but is incomplete. | `formalization.state: IN_PROGRESS` |
| `FORMALLY_VERIFIED` | The formal proof meets every requirement of `VERIFICATION.md`, including the recorded review of statement correspondence. | `formalization.state: VERIFIED`, audited declarations, statement review with matching fingerprint |
| `INDEPENDENTLY_REVIEWED` | At least one qualified researcher other than the author has examined the proof and the review is documented. | `review.state: INDEPENDENTLY_REVIEWED` with documented reviews |
| `PREPRINT` | The result appears in a public scholarly preprint. | `publication.state: PREPRINT` or `PUBLISHED`, with arXiv identifier or citation |
| `PUBLISHED` | The result has been published through an academic venue after its editorial process. | `publication.state: PUBLISHED`, venue, DOI or citation |
| `DISPROVED` | A valid counterexample or contradiction has been established. | `disproof_ref` |
| `ABANDONED` | Work has been discontinued without resolution. | — (record the reason in the research log) |

A result of kind `conjecture` cannot have the statuses `FORMALLY_VERIFIED`,
`INDEPENDENTLY_REVIEWED`, `PREPRINT` or `PUBLISHED`: when a conjecture is proved, the
proved statement is recorded as a new theorem-like result and the conjecture refers to
it.

Results that are formalized without an informal proof (for example, a formalization of
a known theorem) may move from `EXPLORATORY` to `FORMALIZATION_IN_PROGRESS` once the
proof strategy is written down in `proof.md`.

### 3.3 Permitted transitions

```
PROPOSED ──> EXPLORATORY ──> PROOF_CANDIDATE ──> FORMALIZATION_IN_PROGRESS ──> FORMALLY_VERIFIED
                                   │                                                │
                                   └───────────────> INDEPENDENTLY_REVIEWED <───────┘
                                                              │
                              PREPRINT <──────────────────────┘ (or from PROOF_CANDIDATE /
                                 │                               FORMALLY_VERIFIED)
                                 └──> PUBLISHED

any non-terminal status ──> DISPROVED   (counterexample or contradiction)
any non-terminal status ──> ABANDONED   (reason recorded)
```

Rules:

1. A status may advance only when the criterion of the new status is met and its
   evidence is recorded in the same change.
2. `PREPRINT` may follow `PROOF_CANDIDATE`, `FORMALLY_VERIFIED` or
   `INDEPENDENTLY_REVIEWED`; independent review and formal verification are not
   prerequisites for a preprint, but the preprint must state accurately which of them
   has taken place.
3. **Regression is mandatory when evidence fails.** If a gap is found in a proof, the
   status returns to `EXPLORATORY`; if a statement changes after its formal review, the
   formalization returns to `IN_PROGRESS` until it is reviewed again; if an error is
   found in a published result, the status is not lowered but an erratum is recorded,
   the error is documented in the research log, and the other fields are corrected.
4. `DISPROVED` and `ABANDONED` are terminal for the given statement. Work on a modified
   statement is recorded as a new result that refers to the old one.
5. `ABANDONED` work may be reopened by creating a new result or by an explicit,
   logged decision that returns it to `EXPLORATORY`.

The project-level `status` (`PROPOSED`, `ACTIVE`, `PAUSED`, `CONCLUDED`, `ABANDONED`)
describes the activity of the project as a whole and makes no claim about any result.

## 4. Statements and their changes

- The original problem statement in `problem.md` is never edited after it is recorded.
- Any change to the statement of a result (strengthening, weakening, added hypotheses,
  changed definitions) is recorded with its date and reason in `problem.md` (for the
  research question) or `research-log.md` (for results), and in the commit message.
- A weaker statement that has been proved is recorded as what it is. It is not presented
  as a solution of the original problem.
- For formal results, `scripts/verify` detects changes of a reviewed formal statement
  through its statement fingerprint, and changes of the definitions it uses through its
  definitions fingerprint; see [`VERIFICATION.md`](VERIFICATION.md).

## 5. Novelty

A mathematically correct result is not thereby new. Before a result is described as new
in any manuscript or public statement:

1. a literature search is performed and recorded (sources such as MathSciNet, zbMATH
   Open, arXiv, Google Scholar, OEIS and Mathlib, with queries and dates);
2. the outcome is recorded in `novelty`, with `prior_work` for known or partially known
   results;
3. claims are phrased according to the evidence, e.g. "we were unable to find this
   result in the literature" rather than "this result is new", unless an expert
   assessment supports a stronger claim.

The provenance of a result (for example, discovery with the help of an AI system) is
irrelevant to its novelty.

## 6. Unsuccessful approaches

Unsuccessful approaches are part of the record when they are scientifically
informative: an identified obstruction, a counterexample to a lemma, a computation that
rules out a strategy, or an explanation of why a natural method fails. They are kept
in `projects/<id>/attempts/` using [`templates/proof-attempt.md`](templates/proof-attempt.md)
and summarized in the research log. Trivial dead ends need not be recorded.

## 7. Computational evidence

Computations follow [`experiments/README.md`](experiments/README.md). Computational
evidence for a conjecture is reported as evidence, with its range and method; it is not
described as a proof. A computation that is part of a proof must be either formally
verified or reproducible and documented well enough to be checked independently, and
the proof must say which.

## 8. Independent review

`INDEPENDENTLY_REVIEWED` requires a documented examination by a qualified researcher
other than the author: reviewer, date, scope of the review (e.g. full proof, main
lemma, formal statement), outcome, and evidence (e.g. a referee report, written
correspondence, a public review). A review by an AI system is not an independent
review. A review is recorded only with the reviewer's consent to be named, or else
described without the name if the reviewer prefers, with the evidence retained
privately by the researcher.
