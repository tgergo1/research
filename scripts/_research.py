# Copyright (c) 2026 Gergely Várhelyi-Tóth.
# Released under Apache 2.0 license as described in the file LICENSE.
"""Shared implementation of the repository's verification tooling.

This module is used by ``scripts/verify``, ``scripts/audit``, ``scripts/new-project``
and ``scripts/selftest``. It is deliberately dependency-light: Python 3.9 or later,
PyYAML and jsonschema (see ``scripts/requirements.txt``).

Division of labour:

* ``scripts/lean/AxiomAudit.lean`` computes facts from compiled Lean modules
  (declaration kinds, transitive axiom dependencies via ``Lean.collectAxioms``,
  import closure, pretty-printed statements).
* This module applies the repository policy to those facts (permitted axioms,
  forbidden imports, registered results, statement fingerprints) and validates
  project metadata. The policy is documented in VERIFICATION.md.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

REPO = Path(__file__).resolve().parent.parent

STANDARD_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
FORBIDDEN_AXIOMS = ("sorryAx",)

# Lean libraries declared in lakefile.toml, mapped to (source directory, root module).
LIBRARIES = {
    "Research": (Path("."), "Research"),
    "Exploratory": (Path("."), "Exploratory"),
    "VerificationTests": (Path("tests/lean"), "VerificationTests"),
}

# Modules of these libraries must never be imported by the verified library.
NON_VERIFIED_LIBRARIES = ("Exploratory", "VerificationTests")

RESULT_STATUSES = (
    "PROPOSED", "EXPLORATORY", "PROOF_CANDIDATE", "FORMALIZATION_IN_PROGRESS",
    "FORMALLY_VERIFIED", "INDEPENDENTLY_REVIEWED", "PREPRINT", "PUBLISHED",
    "DISPROVED", "ABANDONED",
)

AUDIT_DIR = Path(".lake") / "research-audit"


# --------------------------------------------------------------------------------------
# Reporting helpers
# --------------------------------------------------------------------------------------

@dataclass
class Finding:
    severity: str  # "error" or "warning" or "info"
    check: str
    message: str

    def __str__(self) -> str:
        return f"[{self.severity.upper():7}] {self.check}: {self.message}"


@dataclass
class Findings:
    items: List[Finding] = field(default_factory=list)

    def error(self, check: str, message: str) -> None:
        self.items.append(Finding("error", check, message))

    def warning(self, check: str, message: str) -> None:
        self.items.append(Finding("warning", check, message))

    def info(self, check: str, message: str) -> None:
        self.items.append(Finding("info", check, message))

    def extend(self, other: "Findings") -> None:
        self.items.extend(other.items)

    @property
    def errors(self) -> List[Finding]:
        return [f for f in self.items if f.severity == "error"]

    @property
    def warnings(self) -> List[Finding]:
        return [f for f in self.items if f.severity == "warning"]

    def print(self, show_info: bool = False) -> None:
        for f in self.items:
            if f.severity == "info" and not show_info:
                continue
            print(f"  {f}")


def heading(text: str) -> None:
    print(f"\n== {text}")


def fail(message: str, code: int = 2) -> "NoReturn":  # type: ignore[name-defined]
    print(f"error: {message}", file=sys.stderr)
    sys.exit(code)


# --------------------------------------------------------------------------------------
# Environment and Lake
# --------------------------------------------------------------------------------------

def lake_executable() -> str:
    lake = shutil.which("lake")
    if lake is None:
        elan_lake = Path.home() / ".elan" / "bin" / "lake"
        if elan_lake.exists():
            return str(elan_lake)
        fail("`lake` was not found. Install elan (see README.md, 'Reproducing the "
             "verification') and make sure ~/.elan/bin is on PATH.")
    return lake


def run(cmd: Sequence[str], cwd: Optional[Path] = None, capture: bool = False,
        check: bool = False) -> subprocess.CompletedProcess:
    kwargs = {"cwd": str(cwd or REPO), "text": True}
    if capture:
        kwargs["stdout"] = subprocess.PIPE
        kwargs["stderr"] = subprocess.STDOUT
    proc = subprocess.run(list(cmd), **kwargs)  # noqa: S603 - fixed argument vectors
    if check and proc.returncode != 0:
        if capture and proc.stdout:
            print(proc.stdout)
        fail(f"command failed ({proc.returncode}): {' '.join(cmd)}")
    return proc


def lake_build(targets: Sequence[str], root: Path = REPO) -> bool:
    proc = run([lake_executable(), "build", *targets], cwd=root)
    return proc.returncode == 0


def module_name(path: Path, src_dir: Path) -> str:
    rel = path.relative_to(src_dir).with_suffix("")
    return ".".join(rel.parts)


def library_modules(library: str, root: Path = REPO) -> List[Tuple[str, Path]]:
    """All modules of a library, discovered from the file system (not from imports)."""
    src_rel, root_module = LIBRARIES[library]
    src = root / src_rel
    mods: List[Tuple[str, Path]] = []
    root_file = src / f"{root_module}.lean"
    if root_file.exists():
        mods.append((root_module, root_file))
    sub = src / root_module
    if sub.is_dir():
        for p in sorted(sub.rglob("*.lean")):
            mods.append((module_name(p, src), p))
    return mods


# --------------------------------------------------------------------------------------
# Axiom audit (facts from Lean)
# --------------------------------------------------------------------------------------

def run_axiom_audit(modules: Sequence[str], out_name: str, root: Path = REPO) -> dict:
    """Run scripts/lean/AxiomAudit.lean on compiled modules and return its JSON."""
    out_dir = root / AUDIT_DIR
    out_dir.mkdir(parents=True, exist_ok=True)
    out = out_dir / f"{out_name}.json"
    if out.exists():
        out.unlink()
    cmd = [lake_executable(), "env", "lean", "--run", "scripts/lean/AxiomAudit.lean", "--",
           "--output", str(out), *modules]
    proc = run(cmd, cwd=root, capture=True)
    if proc.returncode != 0 or not out.exists():
        print(proc.stdout)
        fail("the axiom audit program failed; build the modules first "
             "(`lake build <Library>`).")
    return json.loads(out.read_text(encoding="utf-8"))


def fingerprint(decl: dict) -> Optional[str]:
    stmt = decl.get("statement_pp_all")
    if stmt is None:
        return None
    return "sha256:" + hashlib.sha256(stmt.encode("utf-8")).hexdigest()


def definitions_fingerprint(decl: dict, definitions: Dict[str, str]) -> Optional[str]:
    """Fingerprint of the repository definitions that the statement of `decl` uses.

    It hashes, in a fixed order, the fully elaborated type and (for definitions) value of
    every constant in the declaration's definition closure (see scripts/lean/AxiomAudit.lean).
    The statement fingerprint covers only the statement, in which definitions appear by name;
    this one changes when any of those definitions changes. Mathlib and Lean are not covered:
    they are fixed by lean-toolchain and lake-manifest.json."""
    names = decl.get("definition_closure")
    if names is None:
        return None
    parts = []
    for name in sorted(names):
        text = definitions.get(name)
        if text is None:
            return None
        parts.append(f"{name}\n{text}")
    return "sha256:" + hashlib.sha256("\n\n".join(parts).encode("utf-8")).hexdigest()


def declaration_index(audit: dict) -> Dict[str, dict]:
    """Declarations by name. Each entry also gets its definitions fingerprint under
    `definitions_fingerprint` (None if the audit does not report definitions)."""
    definitions = audit.get("definitions") or {}
    index = {}
    for d in audit["declarations"]:
        d.setdefault("definitions_fingerprint", definitions_fingerprint(d, definitions))
        index[d["name"]] = d
    return index


def project_for_module(module: str) -> Optional[str]:
    """`Research.Projects.Foo.Bar` -> `Research.Projects.Foo`."""
    parts = module.split(".")
    if len(parts) >= 3 and parts[0] == "Research" and parts[1] == "Projects":
        return ".".join(parts[:3])
    return None


def apply_axiom_policy(audit: dict, library: str,
                       extra_allowed: Dict[str, Set[str]]) -> Findings:
    """Policy for a library that is claimed to be verified.

    `extra_allowed` maps a project namespace (e.g. ``Research.Projects.Foo``) to the
    additional axioms that its metadata explicitly declares and justifies.
    """
    f = Findings()
    for mod in audit["import_closure"]:
        top = mod.split(".")[0]
        if top in NON_VERIFIED_LIBRARIES and library not in NON_VERIFIED_LIBRARIES:
            f.error("imports", f"the {library} library transitively imports non-verified module {mod}")
    for d in audit["declarations"]:
        name, mod = d["name"], d["module"]
        axioms = set(d["axioms"])
        allowed = set(STANDARD_AXIOMS)
        proj = project_for_module(mod)
        if proj is not None:
            allowed |= extra_allowed.get(proj, set())
        if "sorryAx" in axioms:
            f.error("sorry", f"{name} ({mod}) depends on sorryAx (an unresolved `sorry`, "
                             "possibly in a transitive dependency)")
        other = sorted(a for a in axioms - allowed if a not in FORBIDDEN_AXIOMS)
        if other:
            f.error("axioms", f"{name} ({mod}) depends on non-permitted axioms: {', '.join(other)}")
        if d["kind"] == "axiom" and not d["internal"]:
            if name not in allowed:
                f.error("axioms", f"{mod} declares the axiom {name}, which is not declared "
                                  "and justified in project metadata")
        if d["unsafe"]:
            f.error("unsafe", f"{name} ({mod}) is an unsafe declaration")
        if d.get("implemented_by") or d.get("extern"):
            f.warning("compiled-code", f"{name} ({mod}) has implemented_by/extern; this affects "
                                       "compiled code only, not kernel-checked proofs")
        if d["partial"]:
            f.info("partial", f"{name} ({mod}) is a partial definition (opaque to the kernel)")
    return f


def format_audit_table(audit: dict, include_internal: bool = False,
                       names: Optional[Set[str]] = None) -> str:
    lines = []
    for d in audit["declarations"]:
        if d["internal"] and not include_internal:
            continue
        if names and d["name"] not in names:
            continue
        axioms = ", ".join(d["axioms"]) if d["axioms"] else "(none)"
        lines.append(f"{d['kind']:11} {d['name']}")
        lines.append(f"{'':11}   module:      {d['module']}")
        lines.append(f"{'':11}   axioms:      {axioms}")
        fp = fingerprint(d)
        if fp:
            lines.append(f"{'':11}   fingerprint: {fp}")
        dfp = definitions_fingerprint(d, audit.get("definitions") or {})
        if dfp:
            n = len(d.get("definition_closure") or [])
            lines.append(f"{'':11}   definitions: {dfp} ({n} constant(s) of this repository)")
        if d.get("statement"):
            stmt = d["statement"].replace("\n", "\n" + " " * 28)
            lines.append(f"{'':11}   statement:   {stmt}")
    return "\n".join(lines)


# --------------------------------------------------------------------------------------
# Source scan (supplementary; not a substitute for the axiom audit)
# --------------------------------------------------------------------------------------

_SOURCE_RULES = (
    ("sorry", r"\bsorry\b", "error"),
    ("admit", r"\badmit\b", "error"),
    # Warning only: an axiom declared and justified in project metadata is permitted;
    # the axiom audit is authoritative and rejects every undeclared axiom.
    ("axiom", r"(^|\s)axiom\s", "warning"),
    ("native_decide", r"\bnative_decide\b", "error"),
    ("skipKernelTC", r"\bdebug\.skipKernelTC\b", "error"),
    ("unsafe", r"(^|\s)unsafe\s", "error"),
    ("implemented_by", r"\bimplemented_by\b", "warning"),
    ("extern", r"@\[\s*extern\b", "warning"),
    ("Exploratory import", r"^\s*(public\s+|private\s+|meta\s+)*import\s+(all\s+)?(Exploratory|VerificationTests)\b", "error"),
)


def strip_comments_and_strings(text: str) -> str:
    """Replace comments (including doc comments) and string literals by spaces,
    keeping line structure so that reported line numbers stay correct."""
    out = []
    i, n, depth = 0, len(text), 0
    in_string = False
    while i < n:
        c = text[i]
        two = text[i:i + 2]
        if depth > 0:
            if two == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif two == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif in_string:
            if c == "\\" and i + 1 < n:
                out.append("  " if text[i + 1] != "\n" else " \n")
                i += 2
            else:
                if c == '"':
                    in_string = False
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif two == "/-":
            depth = 1
            out.append("  ")
            i += 2
        elif two == "--":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif c == '"':
            in_string = True
            out.append(" ")
            i += 1
        elif c == "'" and i + 2 < n and text[i + 2] == "'" and text[i + 1] != "\\":
            # character literal such as '"' (but not identifiers like `a'`)
            prev = text[i - 1] if i > 0 else " "
            if prev.isalnum() or prev in "_'.":
                out.append(c)
                i += 1
            else:
                out.append("   ")
                i += 3
        else:
            out.append(c)
            i += 1
    return "".join(out)


def scan_sources(files: Iterable[Path], root: Path = REPO) -> Findings:
    f = Findings()
    compiled = [(name, re.compile(rx, re.MULTILINE), sev) for name, rx, sev in _SOURCE_RULES]
    for path in files:
        code = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        for name, rx, sev in compiled:
            for m in rx.finditer(code):
                line = code.count("\n", 0, m.start()) + 1
                rel = path.relative_to(root)
                msg = f"{rel}:{line}: `{name}` in verified source"
                (f.error if sev == "error" else f.warning)("source-scan", msg)
    return f


# --------------------------------------------------------------------------------------
# Project metadata
# --------------------------------------------------------------------------------------

def load_yaml(path: Path):
    """Load YAML without implicit timestamp conversion, so that dates stay strings
    (YYYY-MM-DD) whether or not they are quoted."""
    try:
        import yaml  # type: ignore
    except ImportError:
        fail("PyYAML is required: python3 -m pip install -r scripts/requirements.txt")

    class _Loader(yaml.SafeLoader):
        pass

    _Loader.yaml_implicit_resolvers = {
        k: [(tag, rx) for tag, rx in v if tag != "tag:yaml.org,2002:timestamp"]
        for k, v in yaml.SafeLoader.yaml_implicit_resolvers.items()
    }
    with path.open(encoding="utf-8") as fh:
        return yaml.load(fh, Loader=_Loader)  # noqa: S506 - SafeLoader subclass


def project_dirs(root: Path = REPO) -> List[Path]:
    base = root / "projects"
    if not base.is_dir():
        return []
    return sorted(p for p in base.iterdir() if p.is_dir() and (p / "metadata.yaml").exists())


def load_projects(root: Path = REPO) -> List[Tuple[Path, dict]]:
    return [(p, load_yaml(p / "metadata.yaml")) for p in project_dirs(root)]


def schema_findings(meta: dict, where: str, root: Path = REPO) -> Findings:
    f = Findings()
    try:
        import jsonschema  # type: ignore
    except ImportError:
        fail("jsonschema is required: python3 -m pip install -r scripts/requirements.txt")
    schema = json.loads((root / "schemas" / "project-metadata.schema.json").read_text(encoding="utf-8"))
    validator = jsonschema.Draft202012Validator(schema)
    for err in sorted(validator.iter_errors(meta), key=lambda e: list(e.path)):
        loc = "/".join(str(x) for x in err.path) or "(root)"
        f.error("metadata-schema", f"{where}: {loc}: {err.message}")
    return f


def extra_allowed_axioms(projects: Sequence[Tuple[Path, dict]]) -> Dict[str, Set[str]]:
    allowed: Dict[str, Set[str]] = {}
    for _, meta in projects:
        ns = meta.get("lean_namespace")
        if not ns:
            continue
        for res in meta.get("results") or []:
            for ax in (res.get("formalization") or {}).get("additional_axioms") or []:
                if ax.get("name") and ax["name"] not in FORBIDDEN_AXIOMS:
                    allowed.setdefault(ns, set()).add(ax["name"])
    return allowed


def consistency_findings(path: Path, meta: dict, decls: Optional[Dict[str, dict]],
                         root: Path = REPO) -> Findings:
    """Cross-field rules. `decls` is the audit index of the Research library, or None
    if the audit was not run (then formal checks are reported as skipped)."""
    f = Findings()
    where = str(path.relative_to(root))
    if meta.get("id") != path.name:
        f.error("metadata", f"{where}: id '{meta.get('id')}' does not match directory name '{path.name}'")
    ns = meta.get("lean_namespace", "")
    for res in meta.get("results") or []:
        rid = f"{where}: result {res.get('id')}"
        status = res.get("status")
        form = res.get("formalization") or {}
        review = res.get("review") or {}
        pub = res.get("publication") or {}
        nov = res.get("novelty") or {}
        fstate = form.get("state")

        # Status claims must be supported by the independent fields.
        if status == "PROOF_CANDIDATE" and not res.get("proof_ref"):
            f.error("status", f"{rid}: PROOF_CANDIDATE requires proof_ref")
        if status == "FORMALIZATION_IN_PROGRESS" and fstate != "IN_PROGRESS":
            f.error("status", f"{rid}: FORMALIZATION_IN_PROGRESS requires formalization.state IN_PROGRESS")
        if status == "FORMALLY_VERIFIED" and fstate != "VERIFIED":
            f.error("status", f"{rid}: FORMALLY_VERIFIED requires formalization.state VERIFIED")
        if status == "INDEPENDENTLY_REVIEWED" and review.get("state") != "INDEPENDENTLY_REVIEWED":
            f.error("status", f"{rid}: INDEPENDENTLY_REVIEWED requires review.state INDEPENDENTLY_REVIEWED")
        if status == "PREPRINT" and pub.get("state") not in ("PREPRINT", "PUBLISHED"):
            f.error("status", f"{rid}: PREPRINT requires publication.state PREPRINT or PUBLISHED")
        if status == "PUBLISHED" and pub.get("state") != "PUBLISHED":
            f.error("status", f"{rid}: PUBLISHED requires publication.state PUBLISHED")
        if status == "DISPROVED" and not res.get("disproof_ref"):
            f.error("status", f"{rid}: DISPROVED requires disproof_ref")
        if res.get("kind") == "conjecture" and status in (
                "FORMALLY_VERIFIED", "INDEPENDENTLY_REVIEWED", "PREPRINT", "PUBLISHED"):
            f.error("status", f"{rid}: a conjecture cannot have status {status}; record the "
                              "proved statement as a theorem-like result instead")

        # Independent fields must carry their evidence.
        if review.get("state") == "INDEPENDENTLY_REVIEWED" and not review.get("reviews"):
            f.error("review", f"{rid}: INDEPENDENTLY_REVIEWED requires at least one documented review")
        if pub.get("state") == "ARCHIVED" and not pub.get("archive_doi"):
            f.error("publication", f"{rid}: ARCHIVED requires archive_doi")
        if pub.get("state") == "PREPRINT" and not (pub.get("arxiv_id") or pub.get("citation")):
            f.error("publication", f"{rid}: PREPRINT requires arxiv_id or citation")
        if pub.get("state") == "PUBLISHED" and not (pub.get("venue") and (pub.get("doi") or pub.get("citation"))):
            f.error("publication", f"{rid}: PUBLISHED requires venue and doi or citation")
        if nov.get("assessment") in ("KNOWN", "PARTIALLY_KNOWN", "NO_PRIOR_RESULT_FOUND") \
                and not nov.get("literature_search"):
            f.error("novelty", f"{rid}: novelty assessment {nov.get('assessment')} requires literature_search")
        if nov.get("assessment") in ("KNOWN", "PARTIALLY_KNOWN") and not nov.get("prior_work"):
            f.error("novelty", f"{rid}: novelty assessment {nov.get('assessment')} requires prior_work")

        # Formal verification claims are checked against the compiled library.
        decl_entries = form.get("declarations") or []
        if fstate == "VERIFIED":
            if not decl_entries:
                f.error("formal", f"{rid}: formalization VERIFIED requires at least one declaration")
            if decls is None:
                f.warning("formal", f"{rid}: formal claims not checked (axiom audit was skipped)")
                continue
            allowed = set(STANDARD_AXIOMS) | {a["name"] for a in form.get("additional_axioms") or []}
            for entry in decl_entries:
                name = entry.get("name", "")
                d = decls.get(name)
                if d is None:
                    f.error("formal", f"{rid}: declaration {name} not found in the Research library")
                    continue
                if ns and not name.startswith(ns + "."):
                    f.error("formal", f"{rid}: declaration {name} is outside the project namespace {ns}")
                if entry.get("role") != "definition" and d["kind"] != "theorem":
                    f.error("formal", f"{rid}: {name} is a {d['kind']}, expected a theorem")
                if "sorryAx" in d["axioms"]:
                    f.error("formal", f"{rid}: {name} depends on sorryAx")
                bad = sorted(set(d["axioms"]) - allowed)
                if bad:
                    f.error("formal", f"{rid}: {name} depends on undeclared axioms: {', '.join(bad)}")
                review_rec = entry.get("statement_review")
                recorded = entry.get("statement_fingerprint")
                if not review_rec or not recorded:
                    f.error("formal", f"{rid}: {name} lacks statement_review/statement_fingerprint; "
                                      "the correspondence between the formal and informal statement "
                                      "must be reviewed before VERIFIED")
                elif recorded != fingerprint(d):
                    f.error("formal", f"{rid}: the statement of {name} changed after its review "
                                      f"(recorded {recorded[:19]}..., current {str(fingerprint(d))[:19]}...); "
                                      "re-review the statement correspondence")
                if review_rec and recorded:
                    rec_defs = entry.get("definitions_fingerprint")
                    cur_defs = d.get("definitions_fingerprint")
                    if not rec_defs:
                        f.warning("formal", f"{rid}: {name} has no definitions_fingerprint; a change to a "
                                            "definition its statement uses would not be detected "
                                            "(record the value printed by scripts/audit at the next review)")
                    elif rec_defs != cur_defs:
                        f.error("formal", f"{rid}: a definition used by the statement of {name} changed "
                                          f"after its review (recorded {rec_defs[:19]}..., current "
                                          f"{str(cur_defs)[:19]}...); re-review the statement correspondence")
        elif fstate == "IN_PROGRESS" and decls is not None:
            for entry in decl_entries:
                if entry.get("name") in decls:
                    f.info("formal", f"{rid}: {entry['name']} is in the Research library "
                                     "but the result is not marked VERIFIED")
    return f


def citation_and_zenodo_findings(root: Path = REPO) -> Findings:
    f = Findings()
    zen = root / ".zenodo.json"
    try:
        z = json.loads(zen.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        f.error("zenodo", f".zenodo.json is not valid JSON: {exc}")
        z = None
    if isinstance(z, dict):
        for key in ("title", "upload_type", "description", "creators", "license", "keywords"):
            if key not in z:
                f.error("zenodo", f".zenodo.json lacks '{key}'")
        for c in z.get("creators", []):
            if "orcid" in c and not re.fullmatch(r"[0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9X]", c["orcid"]):
                f.error("zenodo", f".zenodo.json: invalid ORCID {c['orcid']}")
        if "doi" in z:
            f.error("zenodo", ".zenodo.json must not contain a DOI; Zenodo assigns DOIs at archival")
    cff = root / "CITATION.cff"
    data = load_yaml(cff) if cff.exists() else None
    if not isinstance(data, dict):
        f.error("citation", "CITATION.cff is missing or not a YAML mapping")
    else:
        for key in ("cff-version", "message", "title", "authors"):
            if key not in data:
                f.error("citation", f"CITATION.cff lacks '{key}'")
        if shutil.which("cffconvert"):
            proc = run(["cffconvert", "--validate", "-i", str(cff)], cwd=root, capture=True)
            if proc.returncode != 0:
                f.error("citation", "cffconvert --validate failed:\n" + proc.stdout)
        else:
            f.info("citation", "cffconvert not installed; CITATION.cff checked for required keys only")
    return f


def verified_source_files(root: Path = REPO) -> List[Path]:
    return [p for _, p in library_modules("Research", root)]


def git_short_rev(root: Path = REPO) -> str:
    proc = run(["git", "rev-parse", "--short", "HEAD"], cwd=root, capture=True)
    rev = proc.stdout.strip() if proc.returncode == 0 else "unknown"
    dirty = run(["git", "status", "--porcelain"], cwd=root, capture=True)
    if dirty.returncode == 0 and dirty.stdout.strip():
        rev += " (with uncommitted changes)"
    return rev


def toolchain_findings(root: Path = REPO) -> Findings:
    f = Findings()
    toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = next((p for p in manifest["packages"] if p["name"] == "mathlib"), None)
    if mathlib is None:
        f.error("toolchain", "mathlib is missing from lake-manifest.json")
        return f
    pkg_toolchain = root / ".lake" / "packages" / "mathlib" / "lean-toolchain"
    if pkg_toolchain.exists():
        mtc = pkg_toolchain.read_text(encoding="utf-8").strip()
        if mtc != toolchain:
            f.error("toolchain", f"lean-toolchain ({toolchain}) differs from Mathlib's ({mtc})")
        else:
            f.info("toolchain", f"lean-toolchain matches Mathlib: {toolchain}")
    else:
        f.warning("toolchain", "Mathlib is not checked out yet; run `lake exe cache get` or `lake build`")
    f.info("toolchain", f"Mathlib {mathlib.get('inputRev')} at {mathlib['rev']}")
    return f
