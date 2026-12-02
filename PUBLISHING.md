# Publishing, archiving and citation

This document describes how material from this repository is made public, archived,
cited, and submitted for publication. None of the external steps below is performed
automatically; each requires a deliberate action by the researcher.

## 1. Forms of publication

These are different things and are described accurately wherever they are mentioned.

| Form | What it is | Permanence | Peer review |
|---|---|---|---|
| **GitHub publication** | Content visible in the public repository at a given commit | Mutable; history can in principle change | None |
| **Archival publication** | A snapshot of a GitHub release deposited in Zenodo, with a version-specific DOI | Permanent, citable, immutable | None |
| **Preprint** | A manuscript posted to a preprint server such as arXiv | Permanent, versioned, citable | Moderation only, no peer review |
| **Peer-reviewed publication** | An article accepted by a journal or refereed proceedings after peer review | Permanent | Yes |

Results in `metadata.yaml` record these as `publication.state` values `UNPUBLISHED`
(including material visible only on GitHub), `ARCHIVED`, `PREPRINT` and `PUBLISHED`.

## 2. Connecting GitHub and Zenodo (one-time setup)

Status: **not configured.** No archival release has been made and no DOI exists.

1. Sign in to [Zenodo](https://zenodo.org/) with the GitHub account (or link GitHub
   under the Zenodo account settings) and link the ORCID iD
   0009-0008-5899-6484 to the Zenodo account.
2. In Zenodo, open the GitHub settings page, sync the repository list, and switch on
   `tgergo1/research`. This installs a webhook; from then on, **every published GitHub
   release** is archived automatically.
3. Before the first release, review [`.zenodo.json`](.zenodo.json). When this file is
   present, Zenodo uses only it for the deposit metadata and ignores `CITATION.cff`, so
   keep the two consistent (title, creators, ORCID, keywords, licence). Do not add a DOI
   to either file before Zenodo has assigned one.

## 3. Creating an archival release

Create a release only for a significant milestone, for example a newly verified result
or a version cited in a manuscript.

1. Ensure the default branch is in the intended state and CI passes.
2. Run the full verification locally and save the report:
   `scripts/verify --report verification-report.json`.
3. Update [`CHANGELOG.md`](CHANGELOG.md): move entries from "Unreleased" to a new
   version section with the date and the list of results and their statuses.
4. Optionally add `version` and `date-released` to `CITATION.cff` (they must match the
   release).
5. Create an annotated tag `vMAJOR.MINOR.PATCH` and a GitHub release from it. Attach the
   verification report as a release asset if desired. Publishing the release triggers
   the Zenodo archive (if step 2 of section 2 was done).
6. Zenodo then assigns two DOIs: a **version DOI** for this release and a **concept
   DOI** that always resolves to the latest version. Record the concept DOI in
   `README.md` and `CITATION.cff` (as `doi` or under `identifiers`) only after it
   exists, and record the version DOI in the `archive_doi` field of results that this
   release archives, setting `publication.state: ARCHIVED` where no more advanced state
   applies.

Version numbers: increment MAJOR for changes to the status of published results or
incompatible restructuring, MINOR for new results or projects, PATCH for corrections
that change no result.

## 4. Citing an exact version of a proof

A formal proof is identified unambiguously by

- the **version DOI** of the Zenodo archive (or, before archival, the Git commit hash);
- the **Lean declaration name**, e.g. `Research.Projects.<Name>.<theorem>`;
- the **toolchain**: the Lean version in `lean-toolchain` and the Mathlib commit in
  `lake-manifest.json` of that version.

Recommended form in a manuscript:

> The results of Section 3 are formally verified in Lean 4 (version 4.X.Y) with Mathlib
> (commit `<hash>`); see the declaration `Research.Projects.<Name>.<theorem>` in
> G. Várhelyi-Tóth, *Independent Mathematical Research*, version vX.Y.Z,
> Zenodo, `https://doi.org/<version DOI>`.

Cite the version DOI, not the concept DOI, when the precise content matters. A link to
a branch on GitHub is not a stable citation.

## 5. Preparing an arXiv submission

1. Create the manuscript in `papers/<short-name>/` by copying
   [`papers/template/`](papers/template/) (see [`papers/README.md`](papers/README.md)).
2. Fill in the formal-verification and AI-usage statements accurately from the project
   records. If the formal results are archived, cite the version DOI.
3. Choose the primary arXiv category and MSC 2020 classes; confirm that the ORCID iD is
   linked in the arXiv account.
4. Build the source package: `make arxiv` in the paper directory. This compiles the paper
   and produces `arxiv-submission.tar.gz` containing the LaTeX source, the generated
   `.bbl` file (arXiv does not run BibTeX) and figures. Check that it compiles from a
   clean directory, and remove comments that should not be public (arXiv makes the
   source available).
5. Check the current arXiv policies (licence choice, AI-generated content, endorsement
   for the chosen category) at the time of submission.
6. Submit through arXiv's web interface; this is done by the researcher only. After
   announcement, record the arXiv identifier in `publication.arxiv_id` and set the
   result's status to `PREPRINT`.

For the arXiv licence, CC BY 4.0 matches this repository's documentation licence; any
licence chosen must be compatible with the journal intended for publication.

## 6. Submitting to a journal

1. Choose a journal whose scope fits the result; check its instructions for authors
   (format, AI disclosure, data and code availability, preprint policy).
2. Adapt the manuscript to the required class file, keeping the verification and AI
   statements. Include a data/code availability statement pointing to the archived
   version DOI.
3. Submission, correspondence with editors, and copyright or licence agreements are
   handled by the researcher.
4. Record the review outcome. After publication, record the venue, DOI and citation in
   `publication` and set the result's status to `PUBLISHED`. If the published version
   differs from the preprint, record the differences.

## 7. Linking a paper to its formal artifacts

- In the paper: cite the archived version (section 4) and name the Lean declarations
  next to the corresponding theorems, e.g. in a footnote or a table at the end of the
  paper.
- In the repository: list the paper in the project's `README.md` and in
  `related_identifiers` of `metadata.yaml` (relation e.g. `IsSupplementTo`), and record
  `arxiv_id`, `venue` and `doi` for each result.
- In Zenodo: after the paper has a DOI or arXiv identifier, add it to
  `related_identifiers` in `.zenodo.json` for the next release, for example
  `{"identifier": "arXiv:XXXX.XXXXX", "relation": "isSupplementTo", "resource_type": "publication-preprint"}`.
