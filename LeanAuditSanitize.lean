/-
leanaudit's olean sanitizer, used by `leanaudit.py --sandbox`.

    lean --run LeanAuditSanitize.lean SRC_DIR DST_DIR Module.A Module.B …
    lean --run LeanAuditSanitize.lean --list SRC_DIR Module.A Module.B …

`--list` only reads: it prints each module's declaration names (all parts of a `module`
file) that `leanexport` can read back, which the kernel replay passes to it.

For each module it reads the compiled `.olean` (and the `.olean.server` / `.olean.private`
parts of a `module` file) from SRC_DIR and writes a copy to DST_DIR that keeps every
declaration but only the extension entries listed in `keep`: plain data the checks read.
Everything else is emptied, in particular every extension through which a module's own code
runs inside the importing process: initializers, compiled code, syntax, macros, elaborators,
delaborators and unexpanders, simprocs and tactic extensions such as `positivity`. The `.ir`
files are not copied, so the sanitized modules carry no executable code at all.

An auditor that imports the sanitized copies sees the project's declarations (the kernel
replay checks them) without running any of the project's code. This program imports only
`Lean` and never the modules it reads. It prints one JSON line per module with the entries
it dropped.
-/
import Lean
open Lean

/-- Extensions whose entries are data: kept. Anything not listed is dropped. -/
def keep : List String := [
  -- declarations, axioms, modules
  "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",
  "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
  "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt",
  "Lean.deprecatedModuleExt", "Lean.indirectModUseExt",
  "_private.Lean.ExtraModUses.0.Lean.extraModUses",
  "_private.Lean.ExtraModUses.0.Lean.isExtraRevModUseExt",
  "_private.Lean.Namespace.0.Lean.namespacesExt", "Lean.protectedExt", "Lean.aliasExtension",
  "Lean.noncomputableExt", "Lean.declRangeExt", "Lean.docStringExt",
  "_private.Lean.DocString.Extension.0.Lean.moduleDocExt", "Lean.Linter.deprecatedAttr",
  "_private.Lean.DocString.Extension.0.Lean.inheritDocStringExt",
  -- structure, inductive and recursion information
  "_private.Lean.Structure.0.Lean.structureExt", "Lean.projectionFnInfoExt", "Lean.classExtension",
  "Lean.auxRecExt", "Lean.noConfusionExt", "recExt",
  "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
  "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
  "Lean.Meta.structuralRecArgPosExt",
  "Lean.Meta.Match.Extension.extension", "Lean.Meta.matcherExt",
  "Lean.Elab.WF.eqnInfoExt", "Lean.Elab.Structural.eqnInfoExt", "Lean.Meta.eqnsExt",
  "Lean.Elab.Eqns.eqnAffectingOptions", "Lean.Meta.recursorAttribute",
  "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr",
  -- reducibility and definitional equality
  "reducibilityCore", "reducibilityExtraExt", "Lean.defeqAttr", "Lean.backwardDefeqAttr",
  "Lean.Meta.congrKindsExt", "Lean.Meta.instanceExtension",
  "Lean.Meta.instanceExtension.moduleSummary", "Lean.Meta.defaultInstanceExtension",
  -- lemma sets used by automation (theorems only, no code)
  "Lean.Meta.simpExtension", "Lean.Meta.simpExtension.moduleSummary", "Lean.Meta.Grind.grindExt",
  "Lean.Meta.Symm.symmExt", "Lean.Meta.Rfl.reflExt", "Lean.Elab.Tactic.Ext.extExtension",
  "Mathlib.Meta.FunProp.functionTheoremsExt", "Mathlib.Meta.FunProp.transitionTheoremsExt",
  "Mathlib.Tactic.ToAdditive.translations", "Batteries.Tactic.Alias.aliasExt",
  "Lean.Elab.Term.elabAsElim", "Lean.Meta.completionBlackListExt", "Batteries.Linter.nolintAttr",
  -- read by the checks to flag code (`implemented_by`, `extern`); no code is kept
  "Lean.Compiler.implementedByAttr", "Lean.externAttr"]

def sanitize (d : ModuleData) : ModuleData × Array (String × Nat) :=
  let dropped := d.entries.filterMap fun (n, es) =>
    if es.size > 0 && !keep.contains n.toString then some (n.toString, es.size) else none
  ({ d with entries := d.entries.map fun (n, es) => if keep.contains n.toString then (n, es) else (n, #[]) },
   dropped)

def jsonOf (mod : String) (dropped : Array (String × Nat)) : String :=
  Json.compress <| Json.mkObj [("module", mod),
    ("dropped", Json.mkObj (dropped.toList.map fun (n, k) => (n, toJson k)))]

/-- The names of every declaration a compiled module adds (from all its parts). -/
def constNamesOf (file : System.FilePath) : IO (Array Name) := do
  let (head, _) ← readModuleData file
  if !head.isModule then return head.constNames
  let parts ← readModuleDataParts (#["olean", "olean.server", "olean.private"].map file.withExtension)
  let mut seen : NameSet := {}
  let mut out := #[]
  for (d, _) in parts do
    for n in d.constNames do
      unless seen.contains n do
        seen := seen.insert n
        out := out.push n
  return out

def main (args : List String) : IO UInt32 := do
  if let "--list" :: src :: mods := args then
    for m in mods do
      let file := (src : System.FilePath) / (m.replace "." "/" ++ ".olean")
      let names ← constNamesOf file
      let (head, _) ← readModuleData file
      -- leanexport reads each name back as a name literal; one that does not round-trip
      -- (macro scopes, inaccessible names) would abort it, so it is left out and counted.
      -- It is still checked whenever an exported declaration uses it.
      let ok := names.filter fun n => Syntax.decodeNameLit ("`" ++ n.toString) == some n
      IO.println <| Json.compress <| Json.mkObj
        [("module", m), ("consts", toJson (ok.map (·.toString))),
         ("skipped", toJson (names.size - ok.size)),
         ("imports", toJson (head.imports.map (·.module.toString)))]
    return 0
  let src :: dst :: mods := args
    | IO.eprintln "usage: lean --run LeanAuditSanitize.lean SRC DST Module…"; return 2
  for m in mods do
    let rel : System.FilePath := ⟨m.replace "." "/"⟩
    let mainIn := (src : System.FilePath) / (rel.toString ++ ".olean")
    let mainOut := (dst : System.FilePath) / (rel.toString ++ ".olean")
    if let some dir := mainOut.parent then IO.FS.createDirAll dir
    let (head, _) ← readModuleData mainIn
    let mut dropped : Array (String × Nat) := #[]
    if head.isModule then
      let names := #["olean", "olean.server", "olean.private"]
      let parts ← readModuleDataParts (names.map fun e => mainIn.withExtension e)
      let mut out : Array (System.FilePath × ModuleData) := #[]
      for h : i in [:parts.size] do
        let (d, k) := sanitize parts[i].1
        dropped := dropped ++ k
        out := out.push (mainOut.withExtension names[i]!, d)
      saveModuleDataParts m.toName out
    else
      let (d, k) := sanitize head
      dropped := k
      saveModuleData mainOut m.toName d
    IO.println (jsonOf m dropped)
  return 0
