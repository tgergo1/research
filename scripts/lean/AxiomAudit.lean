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

def declReport (env : Environment) (modName : Name) (name : Name) (ci : ConstantInfo) :
    MetaM Json := do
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
    return Json.mkObj base
  let opts : Options := (({} : Options).set `format.width (100 : Nat))
  let stmt ← ppWith opts ci.type
  let optsAll := ((opts.setBool `pp.all true).set `format.width (100000 : Nat))
  let stmtAll ← ppWith optsAll ci.type
  return Json.mkObj (base ++ [("statement", toJson stmt), ("statement_pp_all", toJson stmtAll)])

def run (outPath : System.FilePath) (mods : Array Name) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map fun m => { module := m }) {} (loadExts := true)
  let modSet : NameSet := mods.foldl (·.insert ·) {}
  let ctx : Core.Context := { fileName := "<axiom-audit>", fileMap := default,
                              maxHeartbeats := 0 }
  let sCore : Core.State := { env }
  let action : MetaM (Array Json) := do
    let mut out := #[]
    for (name, ci) in env.constants.map₁.toList do
      let some idx := env.getModuleIdxFor? name | continue
      let some modName := env.header.moduleNames[idx.toNat]? | continue
      unless modSet.contains modName do continue
      out := out.push (← declReport env modName name ci)
    return out
  let (decls, _, _) ← action.toIO ctx sCore
  let decls := decls.qsort fun a b =>
    (a.getObjValAs? String "name" |>.toOption.getD "") <
      (b.getObjValAs? String "name" |>.toOption.getD "")
  let result := Json.mkObj [
    ("lean_version", toJson Lean.versionString),
    ("lean_githash", toJson Lean.githash),
    ("audited_modules", toJson (mods.toList.map (·.toString))),
    ("import_closure", toJson (env.header.moduleNames.toList.map (·.toString))),
    ("declarations", Json.arr decls)]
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
