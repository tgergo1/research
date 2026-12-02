# Policy on the use of artificial intelligence

Artificial intelligence (AI) systems are used in this repository as research
instruments. This policy states what they may be used for, how their contributions are
verified and disclosed, and where responsibility lies. It applies to all AI systems,
including large language models, AI coding agents, automated provers and search tools
based on machine learning. Instructions addressed to AI agents themselves are in
[`AGENTS.md`](AGENTS.md).

## 1. Permitted uses

AI systems may assist with:

- generation of conjectures and questions;
- literature exploration (subject to section 3.3);
- mathematical reasoning, proof discovery and proof construction;
- formalization in Lean 4;
- discovery of counterexamples and design of computational experiments;
- mathematical exposition and editing of text.

## 2. Responsibility

1. The human researcher is responsible for every mathematical claim, its
   interpretation, its attribution, and its publication.
2. AI systems are not authors. They are not listed as authors in `CITATION.cff`,
   `.zenodo.json`, manuscripts, or the metadata of results.
3. Decisions to submit, publish, archive or release are made by the researcher.

## 3. Verification of AI output

AI output is never authoritative. Before it is relied on:

1. **Proofs** produced or suggested by an AI system are checked in full by the
   researcher, or formally verified under [`VERIFICATION.md`](VERIFICATION.md). A
   formally verified proof still requires the human review of statement
   correspondence; an AI system's assertion that a formal statement is faithful is not
   such a review.
2. **Lean code** produced by an AI system is subject to the same verification as any
   other code. Changes by AI agents to the verification infrastructure receive
   particular scrutiny (see `AGENTS.md`).
3. **References and factual claims** produced by an AI system are checked against the
   original source (publisher, DOI resolver, arXiv, MathSciNet, zbMATH) before they are
   recorded. Unverifiable references are not recorded.
4. **Computations** designed by an AI system are reviewed and reproduced under
   [`experiments/README.md`](experiments/README.md).
5. **Novelty**: that an AI system produced a result, or reports that it is unaware of
   prior work, is not evidence of novelty. The procedure of
   [`METHODOLOGY.md`](METHODOLOGY.md), section 5, applies.

## 4. Disclosure

### 4.1 What is recorded

Material AI contributions are recorded at the level of research results, in each
project's `ai-contributions.md`, using
[`templates/ai-contribution.md`](templates/ai-contribution.md), and are referenced from
the result's `ai_contribution_refs` in `metadata.yaml`. A contribution is material if it
affected the content of a result: a conjecture, a proof idea or proof, a counterexample,
a formalization, an experiment design, or substantive text. Routine assistance (spelling,
formatting, routine code completion, search queries whose results were independently
read) need not be recorded individually; the project's overall level of AI involvement
is recorded in `ai_involvement` (`none`, `minor`, `material`).

Each record contains, where reasonably available:

| Field | Content |
|---|---|
| System | model name and provider |
| Identifier | exact model version or identifier, as reported by the provider or tool |
| Interface | e.g. chat interface, API, coding agent, IDE assistant |
| Date(s) of use | |
| Purpose | what the system was asked to do |
| Nature of contribution | what it produced that was used |
| Prompts or workflow | the relevant prompts, or a description of the workflow sufficient to understand and, where possible, reproduce it |
| Human modifications | what the researcher changed, corrected or rejected |
| Verification | how the contribution was verified (proof checked, formal verification, reference checked, computation reproduced) |
| Known limitations | errors observed, uncertainty, aspects not verified |

Information that is not available is recorded as "not available"; model identifiers and
dates are never guessed or reconstructed.

### 4.2 What is not required

Complete conversation transcripts are not required to be published. Transcripts that
contain irrelevant, personal or otherwise sensitive material may be withheld or excerpted;
the record must nevertheless describe the contribution accurately enough to support the
disclosure requirements of journals and preprint servers. Where a transcript is retained
privately, the record says so.

### 4.3 Disclosure in manuscripts

Manuscripts derived from this repository contain an AI usage declaration (a section is
provided in [`papers/template/main.tex`](papers/template/main.tex)) that summarizes the
records for the results in the manuscript, in the form required by the venue. Before
submission, the researcher checks the current policy of the target venue (for example,
arXiv's policy on generative AI and the journal's instructions for authors) and adapts
the declaration accordingly.

## 5. Confidentiality

Unpublished results of others (for example, manuscripts under review, private
communications) are not submitted to AI systems without the owner's permission. Data
supplied to external AI services is subject to those services' terms; this is considered
before sensitive material is shared.
