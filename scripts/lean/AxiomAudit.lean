/-
Copyright (c) 2026 Gergely Várhelyi-Tóth.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gergely Várhelyi-Tóth
-/
import Lean

/-!
# Axiom audit

This program loads compiled modules of the repository and reports, for every
declaration defined in those modules, its kind and the axioms on which it transitively
depends, as computed by `Lean.collectAxioms` (the same facility used by
`#print axioms`). It also reports the full list of modules in the import closure and the
pretty-printed statement of each non-internal declaration.

For every non-internal declaration it also reports its *definition closure*: the
constants of this repository (modules under `Research`, `Exploratory` or
`VerificationTests`) that its statement uses, directly or through the types and values of
other such constants. Definitions are followed through their values; theorems only through
their statements, because proofs do not affect meaning. The fully elaborated type and value
of every constant that occurs in some closure are reported once, under `definitions`, so
that `scripts/verify` can fingerprint the definitions a reviewed statement depends on.
Constants of Lean, Mathlib and their dependencies are not followed: they are fixed by
`lean-toolchain` and `lake-manifest.json`.

It only reports facts. The policy (which axioms are permitted, which modules may be
imported, which declarations are registered results) is applied by `scripts/audit` and
`scripts/verify`.

Usage (from the repository root, after `lake build`):

    lake env lean --run scripts/lean/AxiomAudit.lean -- \
        --output <file.json> <Module.Name> [<Module.Name> ...]
-/

open Lean Meta

namespace AxiomAudit

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def isUnsafe : ConstantInfo → Bool
  | .defnInfo v => v.safety == .unsafe
  | .opaqueInfo v => v.isUnsafe
  | .axiomInfo v => v.isUnsafe
  | .inductInfo v => v.isUnsafe
  | .ctorInfo v => v.isUnsafe
  | .recInfo v => v.isUnsafe
  | _ => false

def isPartial : ConstantInfo → Bool
  | .defnInfo v => v.safety == .partial
  | _ => false

def ppWith (opts : Options) (e : Expr) : MetaM String := do
  withOptions (fun _ => opts) do
    return toString (← ppExpr e)

/-- The module prefixes of this repository's own libraries. -/
def localRoots : List Name := [`Research, `Exploratory, `VerificationTests]

/-- Whether `name` is declared in a module of this repository. -/
def isLocal (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some m => localRoots.any (·.isPrefixOf m)
    | none => false
  | none => false

/-- The constants through which the meaning of `ci` depends on other constants: the type,
and for definitions and opaque constants also the value; for inductive types also the
constructors. Proofs of theorems are not followed. -/
def refsOf : ConstantInfo → Array Name
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray
  | ci => ci.type.getUsedConstants

/-- The local constants reachable from `todo` through `refsOf`, appended to `acc`; `seen`
holds the constants already appended. -/
partial def closure (env : Environment) (todo : List Name) (seen : NameSet) (acc : Array Name) :
    Array Name :=
  match todo with
  | [] => acc
  | n :: rest =>
    if seen.contains n || !isLocal env n then
      closure env rest seen acc
    else
      let next := match env.find? n with
        | some ci => (refsOf ci).toList
        | none => []
      closure env (next ++ rest) (seen.insert n) (acc.push n)

/-- The text that represents constant `ci` in a definitions fingerprint: its kind, its fully
elaborated type and, for definitions and opaque constants, its fully elaborated value. -/
def defText (opts : Options) (ci : ConstantInfo) : MetaM String := do
  let ty ← ppWith opts ci.type
  let value? : Option Expr := match ci with
    | .defnInfo v => some v.value
    | .opaqueInfo v => some v.value
    | _ => none
  match value? with
  | some v => return s!"{kindOf ci} : {ty} := {← ppWith opts v}"
  | none => return s!"{kindOf ci} : {ty}"

def declReport (env : Environment) (modName : Name) (name : Name) (ci : ConstantInfo) :
    MetaM (Json × Array Name) := do
  let axioms ← collectAxioms name
  let internal := name.isInternalDetail
  let base : List (String × Json) := [
    ("name", toJson name.toString),
    ("module", toJson modName.toString),
    ("kind", toJson (kindOf ci)),
    ("internal", toJson internal),
    ("unsafe", toJson (isUnsafe ci)),
    ("partial", toJson (isPartial ci)),
    ("implemented_by", toJson (Compiler.implementedByAttr.getParam? env name |>.map (·.toString))),
    ("extern", toJson (isExtern env name)),
    ("axioms", toJson (axioms.toList.map (·.toString)))]
  if internal then
    return (Json.mkObj base, #[])
  let opts : Options := (({} : Options).set `format.width (100 : Nat))
  let stmt ← ppWith opts ci.type
  let optsAll := ((opts.setBool `pp.all true).set `format.width (100000 : Nat))
  let stmtAll ← ppWith optsAll ci.type
  let clos := closure env ci.type.getUsedConstants.toList {} #[]
  return (Json.mkObj (base ++ [("statement", toJson stmt), ("statement_pp_all", toJson stmtAll),
    ("definition_closure", toJson (clos.toList.map (·.toString)))]), clos)

def run (outPath : System.FilePath) (mods : Array Name) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map fun m => { module := m }) {} (loadExts := true)
  let modSet : NameSet := mods.foldl (·.insert ·) {}
  let ctx : Core.Context := { fileName := "<axiom-audit>", fileMap := default,
                              maxHeartbeats := 0 }
  let sCore : Core.State := { env }
  let action : MetaM (Array Json × Array Name) := do
    let mut out := #[]
    let mut seen : NameSet := {}
    let mut used : Array Name := #[]
    for (name, ci) in env.constants.map₁.toList do
      let some idx := env.getModuleIdxFor? name | continue
      let some modName := env.header.moduleNames[idx.toNat]? | continue
      unless modSet.contains modName do continue
      let (j, clos) ← declReport env modName name ci
      out := out.push j
      for n in clos do
        unless seen.contains n do
          seen := seen.insert n
          used := used.push n
    return (out, used)
  let ((decls, used), _, _) ← action.toIO ctx sCore
  -- The texts of all constants that occur in some definition closure, each printed once.
  let optsAll : Options :=
    (((({} : Options).set `format.width (100 : Nat)).setBool `pp.all true).set
      `format.width (100000 : Nat))
  let defsAction : MetaM (Array (String × Json)) := do
    let mut out := #[]
    for n in used do
      if let some ci := env.find? n then
        out := out.push (n.toString, toJson (← defText optsAll ci))
    return out
  let (defs, _, _) ← defsAction.toIO ctx sCore
  let decls := decls.qsort fun a b =>
    (a.getObjValAs? String "name" |>.toOption.getD "") <
      (b.getObjValAs? String "name" |>.toOption.getD "")
  let result := Json.mkObj [
    ("lean_version", toJson Lean.versionString),
    ("lean_githash", toJson Lean.githash),
    ("audited_modules", toJson (mods.toList.map (·.toString))),
    ("import_closure", toJson (env.header.moduleNames.toList.map (·.toString))),
    ("declarations", Json.arr decls),
    ("definitions", Json.mkObj defs.toList)]
  IO.FS.writeFile outPath (result.compress ++ "\n")
  return 0

end AxiomAudit

unsafe def main (args : List String) : IO UInt32 := do
  let args := args.filter (· != "--")
  match args with
  | "--output" :: out :: mods@(_ :: _) =>
    enableInitializersExecution
    AxiomAudit.run out (mods.toArray.map String.toName)
  | _ =>
    IO.eprintln "usage: lean --run AxiomAudit.lean -- --output <file.json> <Module> [<Module> ...]"
    return 2
