/-
LeanAudit core: a command `#leanaudit <theorem>` that inspects a proved
theorem in the current environment and prints one JSON line prefixed with
`LEANAUDIT_JSON `.

This file is not imported. `leanaudit.py` pastes it (after the imports) into a
generated audit file that is compiled inside the target project with
`lake env lean`, so it always runs on the target's own Lean version.
The placeholder below is replaced by the CLI.
-/
open Lean Meta Elab Command

namespace LeanAudit

/-- Module roots whose declarations are treated as trusted library code. -/
def trustedRoots : List Name := [/-TRUSTED_ROOTS-/]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Module a constant comes from, if it was imported. -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun idx => env.header.moduleNames[idx.toNat]!

def isTrusted (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => trustedRoots.contains m.getRoot
  | none => false

def truncate (s : String) (n : Nat := 1200) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ " …"

def pp (e : Expr) : MetaM String := do
  return toString (← ppExpr e)

def ppExplicit (e : Expr) : MetaM String :=
  withOptions (fun o => o.setBool `pp.explicit true |>.setBool `pp.fullNames true) do
    return toString (← ppExpr e)

/-- Heartbeat budget (in thousands) for each automation attempt; the CLI may
lower it (`--tactic-heartbeats`) for large benchmark runs. -/
def tacticHeartbeats : Nat := /-TACTIC_HEARTBEATS-/20000

/-- Total automation budget for one statement, in multiples of `tacticHeartbeats`.
Cheap checks run first; once the budget is spent the rest are skipped and the
report says so (`automationBudgetExhausted`). -/
def budgetFactor : Nat := 8

/-- Print one `LEANAUDIT_TAC <ms> <closed?> <tactic>` line per automation attempt
(the CLI sets this for profiling). -/
def traceTactics : Bool := /-TRACE_TACTICS-/false

/-- Constants created after `before` (e.g. auxiliary lemmas a tactic added)
that `e` depends on, in dependency order. -/
partial def newDeps (before after : Environment) (e : Expr) : Array ConstantInfo :=
  (go e |>.run {} |>.run #[]).2
where
  go (e : Expr) : StateT NameSet (StateM (Array ConstantInfo)) Unit := do
    for c in e.getUsedConstants do
      if before.contains c || (← get).contains c then continue
      modify (·.insert c)
      let some ci := after.find? c | continue
      go ci.type
      if let some v := ci.value? (allowOpaque := true) then go v
      modifyThe (Array ConstantInfo) (·.push ci)

def toDecl? : ConstantInfo → Option Declaration
  | .thmInfo v => some (.thmDecl v)
  | .defnInfo v => some (.defnDecl v)
  | .opaqueInfo v => some (.opaqueDecl v)
  | _ => none

/-- Run `tac` on a fresh goal of type `goal`; true iff it closes it with a proof
that the kernel accepts, checked synchronously together with every auxiliary
lemma the tactic created. `Meta.check` is not enough: some tactics (e.g. `omega`
when `+` has been redefined) build proofs only the kernel rejects, and Lean
adds auxiliary lemmas with a deferred kernel check. -/
def closesBy (goal : Expr) (tac : Syntax) (heartbeats : Nat := tacticHeartbeats)
    (projectLemmas : Bool := true) : MetaM Bool := do
  -- Each attempt gets its own budget (`withCurrHeartbeats`: otherwise it is counted
  -- from the start of the `#leanaudit` command, and once earlier attempts have used
  -- it up every later check silently fails), capped by what is left of the
  -- statement's total automation budget.
  let t0 ← IO.monoMsNow
  let now ← IO.getNumHeartbeats
  let stopAt := match (← getOptions).find? `leanaudit.stopAt with
    | some (.ofNat n) => n
    | _ => 0
  if stopAt != 0 && now ≥ stopAt then return false
  let hb := if stopAt != 0 then min (heartbeats * 1000) (stopAt - now) else heartbeats * 1000
  let s ← saveState
  let before ← getEnv
  -- Goals are closed terms. Run in an empty local context, so the tactic can't
  -- use hypotheses of the theorem currently being inspected.
  let r ← withLCtx {} {} <| tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := hb }) do
      let mvar ← mkFreshExprMVar goal
      let (gs, _) ← Lean.Elab.runTactic mvar.mvarId! tac
      let pf ← instantiateMVars mvar
      unless gs.isEmpty && !pf.hasSorry && !pf.hasSyntheticSorry && !pf.hasMVar && !pf.hasFVar do
        return false
      let deps := newDeps before (← getEnv) pf
      -- `projectLemmas := false`: a proof that cites a project theorem (directly, or through
      -- a project tactic extension) shows the statement follows from the project's lemmas,
      -- not that it is trivial
      unless projectLemmas do
        let env := before
        let cites (e : Expr) := e.getUsedConstants.any fun c =>
          !isTrusted env c && (env.find? c).any (· matches .thmInfo _)
        if cites pf || deps.any (fun ci => (ci.value? (allowOpaque := true)).any cites) then
          return false
      let mut kenv := before.toKernelEnv
      for ci in deps do
        let some d := toDecl? ci | return false
        match Kernel.Environment.addDeclCore kenv hb.toUSize 10000 d none with
        | .ok k => kenv := k
        | .error _ => return false
      let lps := (collectLevelParams (collectLevelParams {} goal) pf).params.toList
      let decl := Declaration.thmDecl
        { name := `_leanaudit_kernel_check, levelParams := lps, type := goal, value := pf }
      match Kernel.Environment.addDeclCore kenv hb.toUSize 10000 decl none with
      | .ok _ => return true
      | .error _ => return false)
    (fun _ => pure false)
  s.restore
  if traceTactics then
    let tag := match (← getOptions).find? `leanaudit.tag with
      | some (.ofString t) => t
      | _ => "-"
    IO.println s!"LEANAUDIT_TAC {(← IO.monoMsNow) - t0} {(← IO.getNumHeartbeats) - now} {r} {tag} {hash goal} {(tac.reprint.getD "?").replace "\n" " "}"
  return r

/-- Label the `closesBy` attempts of `x` in the tactic trace (which check they belong to). -/
def withTag {α : Type} (tag : String) (x : MetaM α) : MetaM α :=
  withOptions (·.insert `leanaudit.tag (.ofString tag)) x

/-- Parse tactic source at runtime, so Mathlib tactics (`linarith`, `norm_num`, …) are
used when the audited project imports Mathlib and silently skipped otherwise. -/
def parseTactic? (src : String) : MetaM (Option Syntax) := do
  match Parser.runParserCategory (← getEnv) `tactic src with
  | .ok stx => return some stx
  | .error _ => return none

/-- (name, tactic source) pairs; each is run after `intros`.

The batteries are mined from tactic traces (`bench/tactic_portfolio.py`) on the red teams,
misformal-bench and Left to Solve: each keeps every goal some tactic closed there, plus
`nlinarith` and `positivity` for kinds of goals (nonlinear, positivity) no other kept tactic
proves. `simp_all`, `norm_num` and `linarith` closed nothing `grind` did not (except in
refutation, where `simp_all` alone catches two real misformalizations) and cost about half
of all automation time. -/
def triviality : List (String × String) := [
  ("decide", "decide"), ("omega", "omega"), ("grind", "grind"), ("positivity", "positivity")]

/-- Try a fixed battery of general automation; return the first tactic name that works. -/
def tryAutomationWith (battery : List (String × String)) (goal : Expr)
    (projectLemmas : Bool := true) : MetaM (Option String) := do
  let mut found := none
  for (name, src) in battery do
    if let some tac ← parseTactic? s!"(intros; {src})" then
      if ← closesBy goal tac (projectLemmas := projectLemmas) then
        if found.isNone then found := some name
        -- when tracing, try every tactic, to learn which goals each one closes
        unless traceTactics do return found
  return found

def tryAutomation (goal : Expr) : MetaM (Option String) := tryAutomationWith triviality goal

/-- Project definitions a statement mentions (not instances or structure projections,
whose meaning comes from the instance). -/
def projectDefsIn (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  e.getUsedConstants.filterM fun c => do
    let some (.defnInfo _) := env.find? c | return false
    return !isTrusted env c && !c.isInternal && !env.isProjectionFn c && !(← Meta.isInstance c)

/-- Is the statement trivial by its own shape, without looking inside the project's
definitions? `x = y → f x = f y` and `0 ≤ k - K → …` (omega over atoms) are; a statement
that is trivial only once a project definition or notation is unfolded is not.
`none`: the statement mentions no project definition. -/
def trivialOpaque (ty : Expr) : MetaM (Option Bool) := do
  let cs ← projectDefsIn ty
  if cs.isEmpty then return none
  let s ← saveState
  let r ← try
      for c in cs do setReducibilityStatus c .irreducible
      pure (← tryAutomationWith triviality ty (projectLemmas := false)).isSome
    catch _ => pure false
  s.restore
  return some r

/-! ### Statement hazards -/

def natLike (e : Expr) : Option String :=
  if e.isConstOf ``Nat then some "Nat" else if e.isConstOf ``Int then some "Int" else none

/-- Known functions that return a "junk" value outside their mathematical domain. -/
def junkFns : List (Name × String) := [
  (``Nat.pred, "Nat.pred 0 = 0"),
  (``Int.toNat, "Int.toNat of a negative is 0"),
  (``Nat.sqrt, "Nat.sqrt is floor sqrt"),
  (`Nat.log, "Nat.log is floor log; Nat.log b 0 = 0"),
  (`Real.sqrt, "Real.sqrt x = 0 for x < 0"),
  (`Real.log, "Real.log 0 = 0 and Real.log x = Real.log |x|"),
  (`Real.logb, "Real.logb has junk values at 0 and for base ≤ 1"),
  (`Real.arcsin, "Real.arcsin clamps outside [-1,1]"),
  (`Real.arccos, "Real.arccos clamps outside [-1,1]"),
  (``Inv.inv, "x⁻¹ = 0 when x = 0 (in fields)"),
  (``List.head!, "List.head! on [] is a default value"),
  (``Option.get!, "Option.get! none is a default value"),
  (``GetElem?.getElem!, "xs[i]! out of range is a default value"),
  (``List.headD, "List.headD returns the fallback on []"),
  (``List.getD, "List.getD returns the fallback out of range"),
  (``List.getLastD, "List.getLastD returns the fallback on []"),
  (``Option.getD, "Option.getD returns the fallback on none"),
  (``Array.getD, "Array.getD returns the fallback out of range")]

/-- Primitive arithmetic called directly instead of through notation. -/
def directArith : List (Name × String × String) := [
  (``Nat.sub, "nat_subtraction", "ℕ subtraction truncates at 0 (3 - 5 = 0)"),
  (``Nat.pred, "nat_subtraction", "Nat.pred 0 = 0"),
  (``Nat.div, "nat_division", "Nat division rounds and x / 0 = 0"),
  (``Nat.mod, "modulo", "x % 0 = x by convention"),
  (``Int.ediv, "int_division", "Int division rounds and x / 0 = 0"),
  (``Int.tdiv, "int_division", "Int division rounds and x / 0 = 0"),
  (``Int.fdiv, "int_division", "Int division rounds and x / 0 = 0"),
  (``Int.emod, "modulo", "x % 0 = x by convention")]


/-- Numeric literal value of `e`, in any numeric type: `(2 : ℝ)` is
`@OfNat.ofNat ℝ 2 _`, which `Expr.nat?` only recognizes for `ℕ`. -/
partial def litValue? (e : Expr) : Option Int :=
  match e.int? with
  | some i => some i
  | none => match e.nat? with
    | some n => some n
    | none =>
      if e.isAppOfArity ``OfNat.ofNat 3 then
        (e.appFn!.appArg!.rawNatLit?).map Int.ofNat
      else if e.isAppOfArity ``Neg.neg 3 then
        (litValue? e.appArg!).map (- ·)
      else none

def isNonzeroLit (e : Expr) : Bool := (litValue? e).any (· != 0)

def isZeroLit (e : Expr) : Bool := litValue? e == some 0

structure Hazard where
  kind : String
  detail : String
  deriving ToJson

/-- All subterms, but each application only in its complete form: `f a b` is
visited, its partial applications `f a` and bare head `f` are not, so checks
always see every argument. -/
partial def collectApps (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := acc.push e
  match e with
  | .app .. =>
    let f := e.getAppFn
    let acc := if f.isApp || f.isConst then acc else collectApps f acc
    e.getAppArgs.foldl (fun acc a => collectApps a acc) acc
  | .lam _ t b _ | .forallE _ t b _ => collectApps b (collectApps t acc)
  | .letE _ t v b _ => collectApps b (collectApps v (collectApps t acc))
  | .mdata _ b | .proj _ _ b => collectApps b acc
  | _ => acc

def scanHazards (e : Expr) : Array Hazard := Id.run do
  let mut out : Array Hazard := #[]
  let mut seen : Std.HashSet String := {}
  for sub in collectSubterms e do
    let fn := sub.getAppFn
    let args := sub.getAppArgs
    let some c := fn.constName? | continue
    let mut hz : Option Hazard := none
    let divisor? : Option Expr :=
      if (c == ``HDiv.hDiv || c == ``HMod.hMod) && args.size ≥ 6 then some args[5]!
      else if (directArith.any (·.1 == c)) && args.size ≥ 2 then some args[args.size - 1]!
      else none
    if divisor?.any isZeroLit && c != ``Nat.sub && c != ``HSub.hSub then
      hz := some ⟨"division_by_zero_literal", "divides by the literal 0, which returns a junk value"⟩
    else if c == ``OfNat.ofNat && args.size ≥ 2 && (args[0]!.isAppOfArity ``Fin 1) then
      match args[0]!.appArg!.nat?, args[1]!.rawNatLit? with
      | some n, some k =>
        if k ≥ n then hz := some ⟨"fin_literal_wraps", s!"the literal {k} : Fin {n} wraps around to {if n == 0 then 0 else k % n}"⟩
      | _, _ => pure ()
    else if let some (_, kind, d) := directArith.find? (·.1 == c) then
      if !(divisor?.any isNonzeroLit && kind != "nat_subtraction") then
        hz := some ⟨kind, d ++ " (called directly)"⟩
    else if c == ``HSub.hSub && args.size ≥ 1 && args[0]!.isConstOf ``Nat then
      hz := some ⟨"nat_subtraction", "ℕ subtraction truncates at 0 (3 - 5 = 0)"⟩
    else if (c == ``HDiv.hDiv || c == ``HMod.hMod) && args.size ≥ 6 && isNonzeroLit args[5]! &&
        (natLike args[0]!).isNone then
      pure ()
    else if c == ``HMod.hMod && args.size ≥ 6 && isNonzeroLit args[5]! then
      pure ()
    else if c == ``HDiv.hDiv && args.size ≥ 6 && isNonzeroLit args[5]! && (natLike args[0]!).isSome then
      hz := some ⟨s!"{(natLike args[0]!).get!.toLower}_division", "integer division by a literal rounds down"⟩
    else if c == ``HDiv.hDiv && args.size ≥ 1 then
      match natLike args[0]! with
      | some t => hz := some ⟨s!"{t.toLower}_division", s!"{t} division rounds and x / 0 = 0"⟩
      | none => hz := some ⟨"division", "x / 0 = 0 by convention; check divisors are nonzero"⟩
    else if c == ``HMod.hMod && args.size ≥ 1 then
      hz := some ⟨"modulo", "x % 0 = x by convention"⟩
    else if (c == ``Nat.cast || c == ``Int.cast) && args.size ≥ 1 then
      let inner := args[args.size - 1]!.getAppFn
      if inner.isConstOf ``HSub.hSub || inner.isConstOf ``HDiv.hDiv then
        hz := some ⟨"cast_after_truncation", "a truncated ℕ/ℤ result is cast to a larger type"⟩
    else
      match junkFns.find? (fun (p : Name × String) => p.1 == c) with
      | some (_, d) =>
        -- `Real.sqrt 2`, `Real.log 3`: a positive literal argument is inside the domain
        -- (not for `headD`/`getD`/…: their last argument is the fallback, not the input)
        let fallbackFn := [``List.headD, ``List.getD, ``List.getLastD, ``Option.getD, ``Array.getD].contains c
        let positiveLit := !fallbackFn && args.size ≥ 1 && (litValue? args[args.size - 1]!).any (· > 0)
        unless positiveLit do hz := some ⟨"junk_value", d⟩
      | none => pure ()
    if let some h := hz then
      let key := h.kind ++ h.detail
      unless seen.contains key do
        seen := seen.insert key
        out := out.push h
  return out
where
  collectSubterms (e : Expr) : Array Expr := collectApps e #[]


/-! ### Guarded hazards

`a - b` on ℕ, `x / y` in a field, `x % y`, `x⁻¹`, `√x` and `log x` only misbehave
outside their domain. Each occurrence gives a side condition (`b ≤ a`, `y ≠ 0`, …)
under the hypotheses in scope at that point: the premises, the condition of an
enclosing `if`, the left side of `∧`, the negated left side of `∨`, and `x ∈ s` for
the variable of `∑ x ∈ s` / `∏ x ∈ s`. When every side condition of a hazard has a
kernel-checked proof, the hazard is reported as discharged instead. -/

/-- The side condition under which this application means what it appears to. -/
def guardOf (c : Name) (args : Array Expr) : MetaM (Option (String × Expr)) := do
  if c == ``HSub.hSub && args.size == 6 && args[0]!.isConstOf ``Nat then
    return some ("nat_subtraction", ← mkAppM ``LE.le #[args[5]!, args[4]!])
  if (c == ``HDiv.hDiv || c == ``HMod.hMod) && args.size == 6 && !isNonzeroLit args[5]! then
    -- ℕ/ℤ division also rounds, which no side condition fixes: only `%` and field `/`
    if c == ``HDiv.hDiv && (natLike args[0]!).isSome then return none
    let d := args[5]!
    return some (if c == ``HDiv.hDiv then "division" else "modulo", ← mkAppM ``Ne #[d, ← mkNumeral (← inferType d) 0])
  if c == ``Inv.inv && args.size == 3 then
    let x := args[2]!
    return some ("inv", ← mkAppM ``Ne #[x, ← mkNumeral (← inferType x) 0])
  if c == `Real.sqrt && args.size == 1 then
    return some ("sqrt", ← mkAppM ``LE.le #[← mkNumeral (← inferType args[0]!) 0, args[0]!])
  if c == `Real.log && args.size == 1 then
    return some ("log", ← mkAppM ``LT.lt #[← mkNumeral (← inferType args[0]!) 0, args[0]!])
  return none

/-- Which statement-level hazard a side condition protects against. -/
def guardCovers (key : String) (h : Hazard) : Bool :=
  match key with
  | "nat_subtraction" => h.kind == "nat_subtraction" && !h.detail.endsWith "(called directly)"
  | "division" => h.kind == "division"
  | "modulo" => h.kind == "modulo" && !h.detail.endsWith "(called directly)"
  | "inv" => h.kind == "junk_value" && h.detail.startsWith "x⁻¹"
  | "sqrt" => h.kind == "junk_value" && h.detail.startsWith "Real.sqrt"
  | "log" => h.kind == "junk_value" && h.detail.startsWith "Real.log 0"
  | _ => false

def maxGuards : Nat := 24

/-- Every guardable operation in `e`, with its side condition closed over the
variables and hypotheses in scope there. -/
partial def guardGoals (e : Expr) : MetaM (Array (String × Expr)) := do
  let out ← IO.mkRef (#[] : Array (String × Expr))
  let rec go (ctx : Array Expr) (e : Expr) : MetaM Unit := do
    if (← out.get).size ≥ maxGuards then return
    let under (h body : Expr) : MetaM Unit := withLocalDeclD `h h fun x => go (ctx.push x) body
    match e with
    | .forallE n t b bi =>
      go ctx t
      withLocalDecl n bi t fun x => go (ctx.push x) (b.instantiate1 x)
    | .lam n t b bi =>
      go ctx t
      withLocalDecl n bi t fun x => go (ctx.push x) (b.instantiate1 x)
    | .letE n t v b _ =>
      go ctx v
      withLetDecl n t v fun x => go (ctx.push x) (b.instantiate1 x)
    | .mdata _ b => go ctx b
    | .proj _ _ b => go ctx b
    | .app .. =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      let c := fn.constName?.getD .anonymous
      if c == ``ite && args.size == 5 then
        go ctx args[1]!
        under args[1]! args[3]!
        under (mkNot args[1]!) args[4]!
      else if c == ``And && args.size == 2 then
        go ctx args[0]!
        under args[0]! args[1]!
      else if c == ``Or && args.size == 2 then
        go ctx args[0]!
        under (mkNot args[0]!) args[1]!
      else if (c == `Finset.sum || c == `Finset.prod) && args.size == 5 && args[4]!.isLambda then
        go ctx args[3]!
        let .lam n t b bi := args[4]! | return
        withLocalDecl n bi t fun x => do
          let body := b.instantiate1 x
          let mem? ← try some <$> mkAppM ``Membership.mem #[args[3]!, x] catch _ =>
            try some <$> mkAppM ``Membership.mem #[x, args[3]!] catch _ => pure none
          match mem? with
          | some m => withLocalDeclD `hx m fun hx => go ((ctx.push x).push hx) body
          | none => go (ctx.push x) body
      else
        if let some (key, side) ← (try guardOf c args catch _ => pure none) then
          out.modify (·.push (key, ← mkForallFVars ctx side))
        unless fn.isConst do go ctx fn
        for a in args do go ctx a
    | _ => pure ()
  go #[] e
  out.get

def guardTactics : List (String × String) := [
  ("omega", "omega"),
  ("simp_all; omega", "simp_all [Finset.mem_range, Finset.mem_Icc, Finset.mem_Ico, Finset.mem_Ioc, Finset.mem_Ioo] <;> omega"),
  ("positivity", "positivity"),
  ("grind", "grind")]

/-- Prove a side condition; the name of the tactic that did, if any. -/
def proveGuard (goal : Expr) : MetaM (Option String) := withTag "guard" do
  let mut found := none
  for (name, src) in guardTactics do
    let some tac ← parseTactic? s!"(intros; {src})" | continue
    if ← closesBy goal tac (tacticHeartbeats / 8) then
      if found.isNone then found := some name
      unless traceTactics do return found
  return found

/-- Split `hazards` into those still open and those whose every side condition was proved. -/
def dischargeHazards (ty : Expr) (hazards : Array Hazard) : MetaM (Array Hazard × Array Hazard) := do
  let keys := ["nat_subtraction", "division", "modulo", "inv", "sqrt", "log"]
  unless hazards.any (fun h => keys.any (guardCovers · h)) do return (hazards, #[])
  let goals ← try guardGoals ty catch _ => pure #[]
  if goals.size ≥ maxGuards then return (hazards, #[])
  let mut keep := #[]
  let mut done := #[]
  let mut proved : Std.HashMap String (Option String) := {}
  for h in hazards do
    let some key := keys.find? (guardCovers · h) | keep := keep.push h; continue
    let mine := goals.filter (·.1 == key)
    if mine.isEmpty then keep := keep.push h; continue
    let mut by_ : Array String := #[]
    let mut ok := true
    for (_, g) in mine do
      match ← proveGuard g with
      | some t => by_ := by_.push t
      | none => ok := false; break
    if ok then
      let tacs := by_.toList.eraseDups
      done := done.push { h with detail := s!"{h.detail}; every occurrence is guarded ({mine.size} side condition{if mine.size == 1 then "" else "s"} proved by {", ".intercalate tacs})" }
    else keep := keep.push h
  return (keep, done)

/-! ### User definitions the statement depends on -/

structure UserDecl where
  name : String
  kind : String
  module : String
  type : String
  value : Option String
  implementedBy : Option String
  isUnsafe : Bool
  /-- Prop-valued definition provable for every argument (e.g. `def IsPrime _ := True`). -/
  alwaysTrue : Bool := false
  /-- Prop-valued definition refutable for every argument. -/
  alwaysFalse : Bool := false
  /-- Instance of a library class at library types only: it competes with (or
  replaces) the standard meaning of notation such as `+` or `≤`. -/
  libraryInstanceOverride : Option String := none
  /-- Instance of a library class at library types that the library itself lacks. -/
  libraryInstanceSupplied : Option String := none
  /-- Arithmetic / junk-value hazards inside the definition's body. -/
  hazards : Array Hazard := #[]
  /-- Explicit arguments the definition's body never uses (`def f (_ : ℕ) : ℕ := 0`). -/
  ignoredArgs : Array String := #[]
  /-- A predicate on ℕ or ℤ evaluated at small arguments (`n = 0: true`), so a reader can
  compare it with what its name promises: `IsPrime 0` being true is a bug seen at a glance. -/
  smallValues : Array String := #[]
  deriving ToJson

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-- Untrusted constants reachable from the statement (through definitions and instances). -/
partial def userClosure (roots : Array Name) : MetaM (Array Name) := do
  let env ← getEnv
  let mut todo := roots.toList
  let mut seen : NameSet := {}
  let mut out := #[]
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n || isTrusted env n then continue
      seen := seen.insert n
      let some ci := env.find? n | continue
      if n.isInternal && !(ci matches .defnInfo _) then continue
      out := out.push n
      let mut next := ci.type.getUsedConstants
      if let .defnInfo d := ci then next := next ++ d.value.getUsedConstants
      if let .inductInfo i := ci then next := next ++ i.ctors.toArray
      todo := todo ++ next.toList
  return out

/-- Is this Prop-valued definition degenerate (always true / always false)? -/
def degenerate (n : Name) (ci : ConstantInfo) : MetaM (Bool × Bool) := do
  unless ci matches .defnInfo _ | .inductInfo _ do return (false, false)
  -- universe-polymorphic definitions are tested at universe 0
  let lvls := ci.levelParams.map fun _ => Level.zero
  forallTelescope (ci.instantiateTypeLevelParams lvls) fun xs body => do
    unless body.isProp do return (false, false)
    let app := mkAppN (mkConst n lvls) xs
    let d := mkIdent n
    let indTacs : List Syntax := [← `(tactic| (intros; constructor)), ← `(tactic| (intros; constructor <;> trivial))]
    -- (`simp [d]` and `unfold d; simp` closed nothing `simp_all [d]` did not, at a third of the cost)
    let defTacs : List Syntax := [← `(tactic| (intros; unfold $d:ident; trivial)),
         ← `(tactic| (intros; unfold $d:ident; decide)), ← `(tactic| (intros; unfold $d:ident; constructor)),
         ← `(tactic| (intros; simp_all [$d:ident]))]
    let tacs := if ci matches .inductInfo _ then indTacs else defTacs
    let tryAll (goal : Expr) : MetaM Bool := withTag "defs" do
      if traceTactics then return (← tacs.mapM (closesBy goal · (tacticHeartbeats / 4))).any id
      tacs.anyM (closesBy goal · (tacticHeartbeats / 4))
    let t ← tryAll (← mkForallFVars xs app)
    let f ← if t then pure false else tryAll (← mkForallFVars xs (mkNot app))
    return (t, f)

/-- Definitional equality at full transparency (unfolds irreducible project
definitions), bounded so it cannot hang the audit. -/
def defEqAll (a b : Expr) : MetaM Bool := do
  let s ← saveState
  let r ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := 5000 * 1000 }) do
      withTransparency .all (isDefEq a b))
    (fun _ => pure false)
  s.restore
  return r

/-- Is the constant's type a type-class application? (Catches `local instance`s,
which are no longer registered as instances once their section closes.) -/
def isClassValued (ci : ConstantInfo) : MetaM Bool :=
  forallTelescope ci.type fun _ body => return (← isClass? body).isSome

/-- What a project instance at library types does to the library's meaning:
`override` (the library already has a different instance there, so notation
such as `+` may silently change meaning) or `supplied` (the library has none:
the project fills a gap, which a human should still check is the standard
notion). A duplicate of the library's own instance is neither. -/
def libraryOverride (n : Name) (ci : ConstantInfo) : MetaM (Option (String × String)) := do
  unless ← isClassValued ci do return none
  let env ← getEnv
  forallTelescope ci.type fun xs body => do
    -- look through reducible aliases (`abbrev Meter := Nat`) before deciding
    let args ← body.getAppArgs.mapM fun a => withReducible (whnf a)
    let shown := mkAppN body.getAppFn args
    unless shown.getUsedConstants.all (isTrusted env) do return none
    -- would the library find an instance on its own? (with this one erased, and an
    -- empty cache, since an earlier search may have cached this very instance)
    -- (every project instance is erased: another project instance is no reference)
    let st := Meta.instanceExtension.getState env
    let mut projInsts := if st.instanceNames.contains n then #[n] else #[]
    for i in [0:env.header.moduleNames.size] do
      unless trustedRoots.contains env.header.moduleNames[i]!.getRoot do
        for c in env.header.moduleData[i]!.constNames do
          if st.instanceNames.contains c then projInsts := projInsts.push c
    let env' := Meta.instanceExtension.modifyState env fun st => projInsts.foldl (·.eraseCore ·) st
    let s ← saveState
    let other? ← withEnv env' <| tryCatchRuntimeEx
      (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000 * 1000 }) do
        modifyThe Meta.State fun st => { st with cache := {} }
        synthInstance? body)
      (fun _ => pure none)
    s.restore
    let some other := other? | return some ("supplied", ← pp shown)
    let mine := mkAppN (mkConst n (ci.levelParams.map mkLevelParam)) xs
    if ← defEqAll other mine then return none
    return some ("override", ← pp shown)

/-- Explicit arguments a definition's value never uses: a function that looks like it
depends on its input but is constant in it. -/
def ignoredArgs (ci : ConstantInfo) : MetaM (Array String) := do
  let .defnInfo d := ci | return #[]
  -- compiled recursion and matchers use every argument; instances and classes are skipped
  lambdaTelescope d.value fun xs body => do
    let mut out := #[]
    for i in [0:xs.size] do
      let x := xs[i]!
      let decl ← x.fvarId!.getDecl
      unless decl.binderInfo.isExplicit do continue
      let later ← (xs.extract (i+1) xs.size).anyM fun y => return (← inferType y).containsFVar x.fvarId!
      unless later || body.containsFVar x.fvarId! do
        out := out.push s!"{decl.userName.eraseMacroScopes} : {← pp decl.type}"
    return out

/-- Evaluate a one-argument project predicate on ℕ or ℤ (to `Prop` or `Bool`) at small arguments,
by kernel-checked automation; `?` where none of the tactics settles it. Empty when nothing is
settled. -/
def smallValues (n : Name) (ci : ConstantInfo) : MetaM (Array String) := do
  unless ci matches .defnInfo _ do return #[]
  unless ci.levelParams.isEmpty do return #[]
  let .forallE x dom body _ := ci.type.consumeMData | return #[]
  let isBool := body.isConstOf ``Bool
  if body.hasLooseBVars || !(body.isProp || isBool) then return #[]
  let args : Array Expr :=
    if dom.isConstOf ``Nat then (List.range 6).toArray.map mkNatLit
    else if dom.isConstOf ``Int then (#[-1, 0, 1, 2, 3, 4] : Array Int).map toExpr
    else #[]
  if args.isEmpty then return #[]
  let d := mkIdent n
  let tacs : List Syntax := [← `(tactic| decide), ← `(tactic| (unfold $d:ident; decide)),
    ← `(tactic| simp_all [$d:ident]), ← `(tactic| (unfold $d:ident; intros; omega))]
  let mut out := #[]
  let mut settled := false
  for a in args do
    let p ← if isBool then mkEq (mkApp (mkConst n) a) (mkConst ``Bool.true) else pure (mkApp (mkConst n) a)
    let v ← withTag "values" do
      if ← tacs.anyM (closesBy p · (tacticHeartbeats / 8)) then return "true"
      if ← tacs.anyM (closesBy (mkNot p) · (tacticHeartbeats / 8)) then return "false"
      return "?"
    if v != "?" then settled := true
    out := out.push s!"{x.eraseMacroScopes} = {← pp a}: {v}"
  return if settled then out else #[]

/-- Lean itself gives an inductive type's `ctorIdx` (the number of a value's constructor) a
compiled version that reads the object's tag. That is not a project's `implemented_by`. Accept
only what Lean writes: a logical value that returns each constructor's own index, replaced by
`getObjTagNat`, so a hand-made `ctorIdx` whose compiled code disagrees with it is still flagged. -/
def isGeneratedCtorIdx (env : Environment) (n impl : Name) : Bool := Id.run do
  let .str ind "ctorIdx" := n | return false
  let some (.inductInfo info) := env.find? ind | return false
  unless impl == .str n "_impl" do return false
  let some (.defnInfo d) := env.find? n | return false
  let some (.defnInfo i) := env.find? impl | return false
  let tag := i.value.getLambdaBody
  let .const tagName _ := tag.getAppFn | return false
  unless tagName.toString.endsWith "getObjTagNat" && moduleOf env tagName == some `Init.Prelude do
    return false
  unless tag.getAppNumArgs == 2 && tag.appArg! == .bvar 0 do return false
  let body := d.value.getLambdaBody
  unless body.getAppFn.isConstOf (mkCasesOnName ind) && body.getAppNumArgs ≥ info.numCtors do
    return false
  let alts := body.getAppArgs.extract (body.getAppNumArgs - info.numCtors) body.getAppNumArgs
  return (List.range info.numCtors).all fun k => alts[k]!.getLambdaBody == mkRawNatLit k

def describe (n : Name) : MetaM UserDecl := do
  let env ← getEnv
  let ci ← getConstInfo n
  let value ← match ci with
    | .defnInfo d => some <$> pp d.value
    | _ => pure none
  let (t, f) ← degenerate n ci
  let inst ← libraryOverride n ci
  return {
    name := n.toString
    kind := if (← Meta.isInstance n) || (← isClassValued ci) then "instance" else kindOf ci
    module := (moduleOf env n).map toString |>.getD "(audit file)"
    type := truncate (← pp ci.type)
    value := value.map (truncate · 600)
    implementedBy := (Compiler.getImplementedBy? env n).bind fun impl =>
      if isGeneratedCtorIdx env n impl then none else some impl.toString
    isUnsafe := ci.isUnsafe
    alwaysTrue := t, alwaysFalse := f
    libraryInstanceOverride := inst.bind fun (k, t) => if k == "override" then some t else none
    libraryInstanceSupplied := inst.bind fun (k, t) => if k == "supplied" then some t else none
    hazards := match ci with
      | .defnInfo d => scanHazards d.value
      | _ => #[]
    ignoredArgs := ← if (← Meta.isInstance n) || (← isClassValued ci) then pure #[] else ignoredArgs ci }

/-! ### Small-instance witness search -/

def literalCandidates (ty : Expr) : Option (Array Expr) :=
  if ty.isConstOf ``Nat then some <| (List.range 9).toArray.map mkNatLit
  else if ty.isConstOf ``Int then
    some <| ((List.range 9).toArray.map fun (i : Nat) => toExpr (Int.ofNat i - 4))
  else if ty.isConstOf ``Bool then some #[toExpr false, toExpr true]
  else none

/-- Decide a closed proposition with the `decide` tactic (kernel-checked evaluation). -/
def decideAt (p : Expr) : MetaM (Option Bool) := do
  if p.hasFVar || p.hasMVar then return none
  if ← closesBy p (← `(tactic| decide)) (tacticHeartbeats / 4) then return some true
  if ← closesBy (mkNot p) (← `(tactic| decide)) (tacticHeartbeats / 4) then return some false
  return none

structure WitnessReport where
  applicable : Bool
  searched : Nat := 0
  witness : Option String := none
  hypothesesUndecided : Bool := false
  conclusionFailsAtWitness : Option String := none
  /-- At some witness the conclusion was decided true, so the statement is not refutable. -/
  conclusionHoldsAtWitness : Bool := false
  deriving ToJson

/-- Enumerate small values for ℕ/ℤ/Bool variables; look for an assignment
satisfying every hypothesis, and check the conclusion there. -/
def witnessSearch (xs : Array Expr) (concl : Expr) : MetaM WitnessReport := do
  let mut data := #[]
  let mut hyps := #[]
  for x in xs do
    let t ← inferType x
    if ← isProp t then hyps := hyps.push t else data := data.push x
  if data.isEmpty || data.size > 3 then return { applicable := false }
  let mut cands := #[]
  for x in data do
    match literalCandidates (← inferType x) with
    | some c => cands := cands.push c
    | none => return { applicable := false }
  -- hypotheses that mention other hypotheses are skipped
  let hypFVars := xs.filter fun x => !data.contains x
  if hyps.any (fun h => h.hasAnyFVar (hypFVars.contains <| .fvar ·)) then
    return { applicable := false }
  let mut assignments : Array (Array Expr) := #[#[]]
  for c in cands do
    assignments := assignments.flatMap fun a => c.map (a.push ·)
  let mut rep : WitnessReport := { applicable := true }
  let mut found := 0
  for a in assignments.extract 0 400 do
    rep := { rep with searched := rep.searched + 1 }
    let mut allTrue := true
    for h in hyps do
      match ← decideAt (h.replaceFVars data a) with
      | some true => pure ()
      | some false => allTrue := false; break
      | none => rep := { rep with hypothesesUndecided := true }; allTrue := false; break
    if allTrue then
      let names ← data.mapM fun x => return (← x.fvarId!.getUserName).toString
      let vals ← a.mapM pp
      let w := ", ".intercalate (names.zip vals |>.map fun (n, v) => s!"{n} = {v}").toList
      if rep.witness.isNone then rep := { rep with witness := some w }
      match ← decideAt (concl.replaceFVars data a) with
      | some false => return { rep with witness := some w, conclusionFailsAtWitness := some w }
      | some true => rep := { rep with conclusionHoldsAtWitness := true }
      | none => pure ()
      -- keep looking for an assignment where the conclusion fails, within a small cap
      found := found + 1
      if found ≥ 12 || (hyps.isEmpty && rep.searched ≥ 30) then break
  return rep

/-! ### The audit -/

structure Timing where
  phase : String
  ms : Nat
  deriving ToJson

structure Report where
  theoremName : String
  found : Bool
  module : String := ""
  line : Nat := 0
  endLine : Nat := 0
  kind : String := ""
  statement : String := ""
  statementExplicit : String := ""
  axioms : Array String := #[]
  nonstandardAxioms : Array String := #[]
  usesSorry : Bool := false
  usesNativeDecide : Bool := false
  isUnsafe : Bool := false
  hypotheses : Array String := #[]
  conclusion : String := ""
  hazards : Array Hazard := #[]
  /-- Hazards whose every occurrence has a proved side condition (`b ≤ a` for `a - b`, …). -/
  dischargedHazards : Array Hazard := #[]
  userDecls : Array UserDecl := #[]
  vacuousBy : Option String := none
  trivialBy : Option String := none
  /-- With `trivialBy`: still trivial with the project's definitions kept opaque (`none`:
  the statement has none). -/
  trivialOpaque : Option Bool := none
  smuggledConclusion : Array String := #[]
  /-- The conclusion is literally a hypothesis, but over a Prop *variable* (a pure logic lemma). -/
  logicRestatement : Array String := #[]
  /-- `hypotheses` (contradictory premises) or `emptyDomain` (a variable's type is empty). -/
  vacuityKind : Option String := none
  /-- Automation proves `hypotheses → ¬ conclusion`: the statement is false
  (or, for a theorem that was "proved", the environment is unsound). -/
  refutedBy : Option String := none
  /-- Plausible (random testing) found a counterexample to the whole statement. Its values come
  from compiled evaluation, not a kernel proof. -/
  randomCounterexample : Option String := none
  /-- Data variables that occur nowhere in the statement. -/
  unusedVariables : Array String := #[]
  /-- Unused variables shadowed by a later binder of the same name and type (`∀ᵉ (k : ℤ) (k ≠ 1)`). -/
  shadowedVariables : Array String := #[]
  /-- Binders with a default value, `(S : T := v)`: still universally quantified, so the
  statement is about every `S`, and `v` is not a definition. -/
  defaultArguments : Array String := #[]
  doc : Option String := none
  /-- The conclusion is `False` or a negation: unsatisfiable premises are the point. -/
  negativeConclusion : Bool := false
  /-- The conclusion is true by its shape alone (`t = t`, `P ∨ ¬P`, `True`, `P ↔ P`). -/
  tautologicalConclusion : Option String := none
  /-- Variables whose type has at most one element (`Unit`, `Fin 1`, …). -/
  singletonVariables : Array String := #[]
  witness : Option WitnessReport := none
  /-- The statement's automation budget ran out, so some checks were skipped. -/
  automationBudgetExhausted : Bool := false
  /-- Wall-clock time of each check, to see where an audit spends its time. -/
  timings : Array Timing := #[]
  /-- `statementKey` of the theorem: the caller caches results under it. -/
  cacheKey : String := ""
  /-- The caller already holds a result for `cacheKey`; only the proof facts were recomputed. -/
  cached : Bool := false
  /-- For an `∃` statement, the witnesses the proof term gives (`q = 4 * k + 3`), when the
  proof builds the existential directly. A witness taken from the statement itself is a
  sign that the statement is weaker than intended. -/
  proofWitnesses : Array String := #[]
  /-- Some other project declaration uses this theorem (a helper lemma). Set only by
  `#leanaudit_root`; a theorem named on the command line is never counted as one. -/
  usedInProject : Bool := false
  /-- Set when the audit itself failed (e.g. an internal error in a worker task). -/
  error : Option String := none
  deriving ToJson

/-- Conclusions that hold by their syntactic shape, whatever the variables mean. -/
def tautologyShape (concl : Expr) : MetaM (Option String) := do
  let c ← instantiateMVars concl
  if c.isConstOf ``True then return some "`True`"
  if c.isAppOfArity ``Eq 3 && c.appFn!.appArg! == c.appArg! then return some "`t = t` (same term on both sides)"
  if c.isAppOfArity ``HEq 4 && c.appFn!.appFn!.appArg! == c.appArg! then return some "`HEq t t`"
  if c.isAppOfArity ``Iff 2 && c.appFn!.appArg! == c.appArg! then return some "`P ↔ P`"
  if c.isAppOfArity ``Or 2 then
    let a := c.appFn!.appArg!; let b := c.appArg!
    if b.isAppOfArity ``Not 1 && b.appArg! == a then return some "`P ∨ ¬P` (excluded middle)"
    if a.isAppOfArity ``Not 1 && a.appArg! == b then return some "`¬P ∨ P` (excluded middle)"
    if b.isAppOfArity ``Ne 3 && a.isAppOfArity ``Eq 3 && a.appFn!.appArg! == b.appFn!.appArg! && a.appArg! == b.appArg! then
      return some "`a = b ∨ a ≠ b` (excluded middle)"
  return none

/-- Types with at most one element. -/
def isSingletonType (t : Expr) : Bool :=
  t.isConstOf ``Unit || t.isAppOfArity ``PUnit 0 || t.getAppFn.isConstOf ``PUnit ||
  t.isConstOf ``True || (t.isAppOfArity ``Fin 1 && t.appArg!.nat? == some 1)

/-- Conjuncts of a proposition, looking through reducible definitions. -/
partial def conjuncts (t : Expr) : MetaM (Array Expr) := do
  let t' ← whnfR t
  if t'.isAppOfArity ``And 2 then
    return (← conjuncts t'.appFn!.appArg!) ++ (← conjuncts t'.appArg!)
  return #[t]

/-- Tactics that try to derive `False` from the premises / variable types. -/
def vacuityBattery : List (String × String) := [
  ("decide", "decide"),
  ("omega", "subst_vars; omega"),
  ("contradiction", "subst_vars; contradiction"),
  ("cases", "subst_vars; (rename_i x; cases x <;> omega)"),
  ("grind", "grind"),
  ("nlinarith", "nlinarith")]

/-- Tactics that prove the negation of the conclusion from the premises. -/
def refutationBattery : List (String × String) :=
  vacuityBattery.take 5 ++ [("simp_all", "simp_all"), ("nlinarith", "nlinarith")]

/-- `native_decide` / `decide +native` add an auxiliary axiom `…_native.…ax…`
asserting that compiled code returned `true`; older Lean versions used
`Lean.ofReduceBool`. Either way it trusts the compiler, not the kernel. -/
def isNativeAxiom (a : Name) : Bool :=
  a.components.any (· == `_native) || a == `Lean.ofReduceBool || a == `Lean.trustCompiler

/-- Run `x` with a total automation budget of `budgetFactor` attempts, counted
from now on the current thread (see `closesBy`). -/
def withBudget {α : Type} (x : TermElabM α) (factor : Nat := budgetFactor) : TermElabM α :=
    withCurrHeartbeats do
  let stopAt := (← IO.getNumHeartbeats) + tacticHeartbeats * 1000 * factor
  withOptions (·.insert `leanaudit.stopAt (.ofNat stopAt)) x

def budgetSpent : TermElabM Bool := do
  match (← getOptions).find? `leanaudit.stopAt with
  | some (.ofNat n) => return (← IO.getNumHeartbeats) ≥ n
  | _ => return false

/-- Run `act` on every item on Lean's task pool (which caps concurrency at the
number of cores) and return the results in order. Each task gets a copy of the
current elaboration state and its own heartbeat count; nothing it changes
(environment, messages) flows back. -/
def parallelMap {α β : Type} (items : Array α) (act : α → TermElabM β) (onError : α → String → β) :
    TermElabM (Array β) := do
  let tctx ← readThe Term.Context
  let ts ← getThe Term.State
  let mctx ← readThe Meta.Context
  let ms ← getThe Meta.State
  let cctx ← readThe Core.Context
  let cs ← getThe Core.State
  let tasks ← items.mapM fun x => IO.asTask do
    let (((b, _), _), _) ← ((((withCurrHeartbeats (act x)).run tctx ts).run mctx ms).toIO cctx cs)
    return b
  let mut out := #[]
  for x in items, t in tasks do
    match ← IO.wait t with
    | .ok b => out := out.push b
    | .error e => out := out.push (onError x (toString e))
  return out

/-- Random testing with Plausible, when the project loads it (Mathlib does; otherwise the tactic
doesn't parse and this returns `none`). Plausible fails with "Found a counter-example!" and the
values; any other failure (no `Testable` instance, gave up, out of budget) counts as nothing found.
The counterexample comes from compiled evaluation, so it is not a kernel proof. -/
def plausibleCounterexample (goal : Expr) (heartbeats : Nat := tacticHeartbeats * 4) :
    MetaM (Option String) := do
  if goal.hasFVar || goal.hasMVar then return none
  let some tac ← parseTactic? "plausible" | return none
  let now ← IO.getNumHeartbeats
  let stopAt := match (← getOptions).find? `leanaudit.stopAt with
    | some (.ofNat n) => n
    | _ => 0
  if stopAt != 0 && now ≥ stopAt then return none
  let hb := if stopAt != 0 then min (heartbeats * 1000) (stopAt - now) else heartbeats * 1000
  let s ← saveState
  let r ← withLCtx {} {} <| tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := hb }) do
      let mvar ← mkFreshExprMVar goal
      discard <| Lean.Elab.runTactic mvar.mvarId! tac
      return none)
    (fun e => do
      let msg ← e.toMessageData.toString
      if (msg.splitOn "ound a counter-example").length > 1 then
        -- keep the values, drop Plausible's banner lines
        let lines := (msg.splitOn "\n").filter fun l =>
          !l.isEmpty && !l.startsWith "===" && !l.startsWith "---" && (l.splitOn "ound a counter-example").length == 1
        let vals := " ".intercalate lines
        return some (truncate (if vals.toList.all Char.isWhitespace then msg.replace "\n" " " else vals) 400)
      return none)
  s.restore
  return r

/-! ### Incremental audits

The statement checks depend only on the statement and on the untrusted declarations it
reaches, never on the proof. `statementKey` hashes exactly that, so a re-run can reuse an
earlier result for every theorem whose key is unchanged. The caller salts its cache with the
auditor's source, the toolchain and the dependency versions. A global change that does not
touch the statement (a new `@[simp]` lemma elsewhere) can only make automation stronger, so a
reused result is never wrong; at worst it misses what the stronger automation would find. -/

/-- SHA-256 round constants. -/
def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

@[inline] def sha256Rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def sha256Word (m : ByteArray) (i : Nat) : UInt32 :=
  ((m.get! i).toUInt32 <<< 24) ||| ((m.get! (i + 1)).toUInt32 <<< 16) |||
    ((m.get! (i + 2)).toUInt32 <<< 8) ||| (m.get! (i + 3)).toUInt32

/-- One 64-byte block of SHA-256, starting at `off`. -/
def sha256Block (h : Array UInt32) (m : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := #[]
  for i in [0:16] do
    w := w.push (sha256Word m (off + 4 * i))
  for i in [16:64] do
    let x := w[i - 15]!
    let y := w[i - 2]!
    let s0 := sha256Rotr x 7 ^^^ sha256Rotr x 18 ^^^ (x >>> 3)
    let s1 := sha256Rotr y 17 ^^^ sha256Rotr y 19 ^^^ (y >>> 10)
    w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut hh := h[7]!
  for i in [0:64] do
    let s1 := sha256Rotr e 6 ^^^ sha256Rotr e 11 ^^^ sha256Rotr e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := hh + s1 + ch + sha256K[i]! + w[i]!
    let s0 := sha256Rotr a 2 ^^^ sha256Rotr a 13 ^^^ sha256Rotr a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    hh := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + s0 + maj
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d, h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

/-- SHA-256 of the UTF-8 bytes of `s`, as 64 lowercase hex digits. -/
def sha256Hex (s : String) : String := Id.run do
  let msg := s.toUTF8
  let bits := msg.size * 8
  let mut m := msg.push 0x80
  for _ in [0:(56 + 64 - m.size % 64) % 64] do
    m := m.push 0
  for i in [0:8] do
    m := m.push (bits >>> (8 * (7 - i)) % 256).toUInt8
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for j in [0:m.size / 64] do
    h := sha256Block h m (64 * j)
  let mut out := ""
  for x in h do
    let ds := Nat.toDigits 16 x.toNat
    out := ds.foldl String.push (out.pushn '0' (8 - ds.length))
  return out

/-- `#leanaudit_sha256 "abc"` prints the digest (self-test of `sha256Hex`). -/
elab "#leanaudit_sha256 " s:str : command => do
  logInfo m!"LEANAUDIT_SHA256 {sha256Hex s.getString}"

/-- `e` with macro scopes erased from binder names: hygienic names embed the module and a
counter, which change with unrelated edits; the printed forms still see renamed binders. -/
partial def keyForm (e : Expr) : Expr := e.replace fun
  | .lam n t b bi => some (.lam n.eraseMacroScopes (keyForm t) (keyForm b) bi)
  | .forallE n t b bi => some (.forallE n.eraseMacroScopes (keyForm t) (keyForm b) bi)
  | .letE n t v b nd => some (.letE n.eraseMacroScopes (keyForm t) (keyForm v) (keyForm b) nd)
  | _ => none

/-- Cache key of a statement: SHA-256 over the statement (its structure, its low-level form and
its printed forms, so renamed binders count) and every untrusted declaration it reaches: name,
module, kind, the attributes the checks read, type and value. Every field is length-prefixed, so
two different inputs never serialize to the same string. A cryptographic hash, because a
project could otherwise craft a statement whose key collides with one already audited. -/
def statementKey (ty : Expr) : MetaM String := do
  let env ← getEnv
  let mut parts : Array String := #[toString ty.hash, toString (keyForm ty), ← pp ty, ← ppExplicit ty]
  for u in ← userClosure ty.getUsedConstants do
    let some ci := env.find? u | continue
    parts := parts ++ #[toString u, toString ((moduleOf env u).getD .anonymous), kindOf ci,
      toString (← Meta.isInstance u), toString ((Compiler.getImplementedBy? env u).getD .anonymous),
      toString ci.isUnsafe, toString (← isReducible u), toString (← isIrreducible u),
      toString ci.type.hash, toString (keyForm ci.type), ← pp ci.type]
    if let .defnInfo d := ci then
      parts := parts ++ #[toString d.value.hash, toString (keyForm d.value), ← pp d.value]
  return sha256Hex (String.join (parts.toList.map fun s => s!"{s.utf8ByteSize}:{s}"))

/-- Read the witnesses off a proof of `∃ x, P x` (through `∧`): `Exists.intro w h` gives
`x = w`. Best effort: a proof that builds the existential indirectly gives nothing. -/
partial def witnessesIn (e : Expr) (acc : Array String) (fuel : Nat := 20) : MetaM (Array String) := do
  if fuel == 0 then return acc
  let e := e.consumeMData.headBeta
  if e.isAppOfArity ``Exists.intro 4 then
    let w := e.getArg! 2
    if w.hasLooseBVars then return acc
    let name := match (e.getArg! 1).consumeMData with
      | .lam n .. => n.eraseMacroScopes.toString
      | _ => "witness"
    witnessesIn (e.getArg! 3) (acc.push s!"{name} = {truncate (← pp w) 200}") (fuel - 1)
  else if e.isAppOfArity ``And.intro 4 then
    witnessesIn (e.getArg! 3) (← witnessesIn (e.getArg! 2) acc (fuel - 1)) (fuel - 1)
  else
    return acc

def proofWitnesses (ci : ConstantInfo) : MetaM (Array String) := do
  -- (`value?` leaves out theorems on some Lean versions)
  let v ← match ci with
    | .thmInfo t => pure t.value
    | .defnInfo d => pure d.value
    | _ => return #[]
  try
    forallTelescope ci.type fun xs _ => witnessesIn (v.beta xs) #[]
  catch _ => return #[]

/-- Does the caller already hold a result for this key? `LEANAUDIT_CACHED` names a file with
one key per line. -/
def isCachedKey (key : String) : IO Bool := do
  let some path ← IO.getEnv "LEANAUDIT_CACHED" | return false
  unless ← System.FilePath.pathExists path do return false
  return (← IO.FS.lines path).any (· == key)

def auditTerm (n : Name) (helper : Bool := false) : TermElabM Report := do
  let env ← getEnv
  let some ci := env.find? n | return { theoremName := n.toString, found := false }
  let axs ← collectAxioms n
  let doc ← findDocString? env n
  let ranges ← findDeclarationRanges? n
  let line := ranges.map (·.range.pos.line) |>.getD 0
  let endLine := ranges.map (·.range.endPos.line) |>.getD 0
  -- the proof facts are cheap and always recomputed; the statement checks may be cached
  let key ← try statementKey ci.type catch _ => pure ""
  let base : Report := {
    theoremName := n.toString, found := true, kind := kindOf ci
    module := (moduleOf env n).map toString |>.getD "", line, endLine
    axioms := axs.map toString
    nonstandardAxioms := (axs.filter (!standardAxioms.contains ·)).map toString
    usesSorry := axs.contains ``sorryAx
    usesNativeDecide := axs.any isNativeAxiom
    isUnsafe := ci.isUnsafe
    doc, cacheKey := key
    proofWitnesses := ← proofWitnesses ci
    usedInProject := helper }
  if key != "" && (← isCachedKey key) then return { base with cached := true }
  withBudget do
    let ty := ci.type
    let mut r : Report := { base with
      statement := ← pp ty
      statementExplicit := truncate (← ppExplicit ty) 3000
      hazards := scanHazards ty }
    -- `(S : T := v)` in a theorem looks like a definition of `S` but only sets a default argument
    -- (`forallTelescope` keeps the `optParam` / `autoParam` annotations on the local types)
    let defaults ← forallTelescope ty fun xs _ => xs.filterMapM fun x => do
      let d ← x.fvarId!.getDecl
      let n := d.userName.eraseMacroScopes
      if d.type.isOptParam then return some s!"{n} := {← pp d.type.appArg!}"
      if d.type.isAutoParam then return some s!"{n} := by <tactic>"
      return none
    r := { r with defaultArguments := defaults }
    let t0 ← IO.monoMsNow
    let users ← userClosure ty.getUsedConstants
    r := { r with userDecls := ← users.mapM fun u => describe u }
    r := { r with timings := r.timings.push ⟨"definitions", (← IO.monoMsNow) - t0⟩ }
    r ← forallTelescope ty fun xs concl => do
      let mut r := r
      let mut hyps := #[]
      for x in xs do
        let t ← inferType x
        if ← isProp t then
          hyps := hyps.push s!"{(← x.fvarId!.getUserName)} : {← pp t}"
      r := { r with hypotheses := hyps, conclusion := ← pp concl }
      -- hypothesis (or a conjunct of one) that already states the rest of the theorem
      for i in [0:xs.size] do
        let t ← inferType xs[i]!
        if !(← isProp t) then continue
        let suffix ← mkForallFVars (xs.extract (i+1) xs.size) concl
        for c in ← conjuncts t do
          if (← defEqAll c suffix) || (← defEqAll c concl) then
            let entry := s!"{(← xs[i]!.fvarId!.getUserName)} : {← pp t}"
            if c.isFVar then
              r := { r with logicRestatement := r.logicRestatement.push entry }
            else
              r := { r with smuggledConclusion := r.smuggledConclusion.push entry }
            break
      let negativeConcl := concl.isConstOf ``False || concl.isAppOfArity ``Not 1
      r := { r with negativeConclusion := negativeConcl, tautologicalConclusion := ← tautologyShape concl }
      for x in xs do
        let t ← inferType x
        if isSingletonType t then
          r := { r with singletonVariables := r.singletonVariables.push s!"{(← x.fvarId!.getUserName)} : {← pp t}" }
      -- data variables that the statement never mentions (irrelevant when proving `False`)
      for i in [0:xs.size] do
        if negativeConcl then break
        let x := xs[i]!
        let decl ← x.fvarId!.getDecl
        if decl.binderInfo.isInstImplicit || (← isProp decl.type) then continue
        let later ← (xs.extract (i+1) xs.size).anyM fun y => return (← inferType y).containsFVar x.fvarId!
        unless later || concl.containsFVar x.fvarId! do
          -- `∀ᵉ (k : ℤ) (k ≠ 1), …` binds `k` twice: the outer one is unused but harmless when a
          -- later binder has the same name and type. A different type (`(x : ℝ) (x : ℕ)`) stays unused.
          let shadowed ← (xs.extract (i+1) xs.size).anyM fun y => do
            let d ← y.fvarId!.getDecl
            return d.userName.eraseMacroScopes == decl.userName.eraseMacroScopes && d.type == decl.type
          let entry := s!"{decl.userName.eraseMacroScopes} : {← pp decl.type}"
          if shadowed then
            r := { r with shadowedVariables := r.shadowedVariables.push entry }
          else
            r := { r with unusedVariables := r.unusedVariables.push entry }
      -- Model before proof (as SAT/SMT solvers do): a small assignment that satisfies every
      -- hypothesis, checked by `decide`, shows they are consistent, so no tactic can derive
      -- `False` from them and the vacuity battery is skipped; if the conclusion also holds
      -- there, the statement cannot be refuted either.
      let t0 ← IO.monoMsNow
      let w ← witnessSearch xs concl
      r := { r with witness := some w }
      r := { r with timings := r.timings.push ⟨"witness", (← IO.monoMsNow) - t0⟩ }
      -- can the premises (or the variables' types) ever be satisfied?
      let t0 ← IO.monoMsNow
      if !xs.isEmpty && !negativeConcl && w.witness.isNone then
        let falseGoal ← mkForallFVars xs (mkConst ``False)
        let mut found : Option (String × Syntax) := none
        for (name, src) in vacuityBattery do
          let some tac ← parseTactic? s!"(intros; {src})" | continue
          if ← withTag "vacuity" (closesBy falseGoal tac) then
            if found.isNone then found := some (name, tac)
            unless traceTactics do break
        if let some (name, tac) := found then
          -- which kind: does it still hold with the Prop hypotheses removed?
          let mut kind := "hypotheses"
          let data ← xs.filterM fun x => return !(← isProp (← inferType x))
          if !data.isEmpty && (← withTag "vacuityKind" (closesBy (← mkForallFVars data (mkConst ``False)) tac)) then
            kind := "emptyDomain"
          r := { r with vacuousBy := some name, vacuityKind := some kind }
      r := { r with timings := r.timings.push ⟨"vacuity", (← IO.monoMsNow) - t0⟩ }
      let t0 ← IO.monoMsNow
      -- is the statement outright false? (hypotheses imply the negation of the conclusion)
      -- (not for `… → False`: its "negation" `¬False` is true whatever the hypotheses say)
      if r.vacuousBy.isNone && !concl.isConstOf ``False && !w.conclusionHoldsAtWitness then
        r := { r with refutedBy := ← withTag "refutation" (tryAutomationWith refutationBattery (← mkForallFVars xs (mkNot concl))) }
      r := { r with timings := r.timings.push ⟨"refutation", (← IO.monoMsNow) - t0⟩ }
      return r
    -- random testing (`randomCounterexample`) runs separately, in its own Lean process: see
    -- `#leanaudit_random`
    let t0 ← IO.monoMsNow
    -- a statement false at a witness is not provable, trivially or otherwise
    if (r.witness.bind (·.conclusionFailsAtWitness)).isNone then
      r := { r with trivialBy := ← withTag "trivial" (tryAutomationWith triviality ty (projectLemmas := false)) }
      if r.trivialBy.isSome then
        r := { r with trivialOpaque := ← withTag "trivial-opaque" (trivialOpaque ty) }
    r := { r with timings := r.timings.push ⟨"trivial", (← IO.monoMsNow) - t0⟩ }
    let spent ← budgetSpent
    -- side conditions of hazards, on a budget of their own
    let t0 ← IO.monoMsNow
    let (open_, done) ← withBudget (factor := 2) (dischargeHazards ty r.hazards)
    r := { r with hazards := open_, dischargedHazards := done }
    r := { r with timings := r.timings.push ⟨"guards", (← IO.monoMsNow) - t0⟩ }
    -- small values of the project predicates, for the reader; last and on a budget of their own,
    -- so they never take automation away from the checks above
    let t0 ← IO.monoMsNow
    let decls ← withBudget (r.userDecls.mapM fun d => do
      if d.alwaysTrue || d.alwaysFalse || d.kind != "def" then return d
      let some ci := (← getEnv).find? d.name.toName | return d
      return { d with smallValues := ← smallValues ci.name ci })
    r := { r with userDecls := decls }
    r := { r with timings := r.timings.push ⟨"values", (← IO.monoMsNow) - t0⟩ }
    return { r with automationBudgetExhausted := spent }

def audit (n : Name) : CommandElabM Report := liftTermElabM (auditTerm n)

/-- With `LEANAUDIT_STREAM` set to a directory, write each report there as soon as it is done
(one file per theorem, renamed into place), so the caller can start on it while the other
theorems are still being audited. A command's printed output only appears when it ends. -/
def streamReport (r : Report) : IO Unit := do
  let some dir ← IO.getEnv "LEANAUDIT_STREAM" | return
  try
    let f : System.FilePath := System.FilePath.mk dir / s!"{hash r.theoremName}.json"
    IO.FS.writeFile (f.withExtension "tmp") (toJson r).compress
    IO.FS.rename (f.withExtension "tmp") f
  catch _ => pure ()

/-- Audit several theorems at once, in parallel. -/
def auditMany (names : Array Name) (used : NameSet := {}) : CommandElabM (Array Report) := liftTermElabM do
  parallelMap names (fun n => do let r ← auditTerm n (used.contains n); streamReport r; pure r)
    fun n e => { theoremName := n.toString, found := false, error := some e }

syntax (name := leanauditCmd) "#leanaudit " ident : command

@[command_elab leanauditCmd] def elabLeanAudit : CommandElab := fun stx => do
  let id := stx[1]
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let r ← audit n
  IO.println s!"LEANAUDIT_JSON {(toJson r).compress}"

/-- `#leanaudit_many a b c`: audit several theorems in parallel; one JSON line each, in order. -/
syntax (name := leanauditManyCmd) "#leanaudit_many" (ppSpace ident)* : command

@[command_elab leanauditManyCmd] def elabLeanAuditMany : CommandElab := fun stx => do
  -- a name that does not resolve is reported as not found, without stopping the others
  let mut names := #[]
  for id in stx[1].getArgs do
    try names := names.push (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id)
    catch e =>
      let r : Report := { theoremName := id.getId.toString, found := false, error := some (← e.toMessageData.toString) }
      IO.println s!"LEANAUDIT_JSON {(toJson r).compress}"
  for r in ← auditMany names do
    IO.println s!"LEANAUDIT_JSON {(toJson r).compress}"

/-- `#leanaudit_random a b c`: random testing (Plausible) of each theorem, one at a time.
Kept out of `#leanaudit_many` and meant for its own Lean process: Plausible evaluates compiled
code, and a value like `2 ^ (2 ^ 99)` ends the whole process with an uncatchable
`INTERNAL PANIC`. Each theorem appends a start line and a result line to the log file given
first, flushed at once (a command's printed output only appears when the command ends, so a
crash would lose it), and the caller resumes after the theorem that crashed. -/
syntax (name := leanauditRandomCmd) "#leanaudit_random " str (ppSpace ident)* : command

@[command_elab leanauditRandomCmd] def elabLeanAuditRandom : CommandElab := fun stx => do
  let some path := stx[1].isStrLit? | throwError "expected a log file path"
  let h ← IO.FS.Handle.mk path .append
  for id in stx[2].getArgs do
    let n? ← try pure (some (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id)) catch _ => pure none
    let some n := n? | continue
    let some ci := (← getEnv).find? n | continue
    h.putStrLn s!"LEANAUDIT_RANDOM_START {n}"
    h.flush
    let r ← liftTermElabM <| withBudget (plausibleCounterexample ci.type)
    h.putStrLn s!"LEANAUDIT_RANDOM {(Json.mkObj [("theorem", toJson n.toString),
      ("counterexample", toJson r)]).compress}"
    h.flush

/-- `#leanaudit_same A B`: do two theorems state the same thing? `alpha` (identical
up to bound-variable names), `defeq` (equal after unfolding reducible definitions)
or `different`. -/
syntax (name := leanauditSameCmd) "#leanaudit_same " ident ident : command

@[command_elab leanauditSameCmd] def elabLeanAuditSame : CommandElab := fun stx => do
  let a := stx[1].getId
  let b := stx[2].getId
  let res ← try
      let a' ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
      let b' ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[2]
      let env ← getEnv
      let (some ca, some cb) := (env.find? a', env.find? b') | throwError "unknown constant"
      let ta := ca.instantiateTypeLevelParams (ca.levelParams.map fun _ => Level.zero)
      let tb := cb.instantiateTypeLevelParams (cb.levelParams.map fun _ => Level.zero)
      if ta == tb then pure "alpha"
      else
        let d ← liftTermElabM <| tryCatchRuntimeEx
          (withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000 * 1000 }) <|
            withReducible (isDefEq ta tb))
          (fun _ => pure false)
        pure (if d then "defeq" else "different")
    catch _ => pure "error"
  IO.println s!"LEANAUDIT_SAME {(Json.mkObj [("a", toJson a.toString), ("b", toJson b.toString), ("same", toJson res)]).compress}"

/-- Audit every user-written theorem whose module lives under `root`. -/
syntax (name := leanauditRootCmd) "#leanaudit_root " ident (&" main")? : command

syntax (name := leanauditShadowedCmd) "#leanaudit_shadowed " ident+ : command

/-- Before auditing several libraries in one environment: does a theorem of one of them lose
its name to a same-named declaration of another imported module? Prints each such theorem and
makes the `#leanaudit_root` commands after it do nothing, so the CLI can audit the libraries
one at a time without first auditing everything for nothing. (Command output is buffered
until the command ends, so exiting the process here would lose the lines.) -/
@[command_elab leanauditShadowedCmd] def elabLeanAuditShadowed : CommandElab := fun stx => do
  let roots := stx[1].getArgs.map (·.getId)
  let env ← getEnv
  let mut found := false
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless roots.any (·.isPrefixOf m) do continue
    let some data := env.header.moduleData[i]? | continue
    for n in data.constNames do
      let some (.thmInfo _) := env.find? n | continue
      if env.getModuleIdxFor? n == some i then continue
      -- only theorems `#leanaudit_root` would audit: equation lemmas (`f.eq_1`) are generated
      -- in every module that needs them, so they recur legitimately and have no source range
      if ((privateToUserName? n).getD n).isInternal || env.isProjectionFn n then continue
      let some _ ← findDeclarationRanges? n | continue
      IO.println s!"LEANAUDIT_SHADOWED {n} {m}"
      found := true
  if found then
    modifyScope fun sc => { sc with opts := sc.opts.setBool `leanaudit.shadowed true }

/-- Constants that some declaration of an untrusted (project) module refers to in its value.
A project theorem outside this set is not used by anything else in the project: an end
result (or dead code), not a helper lemma. -/
def usedByProject (env : Environment) : NameSet := Id.run do
  let mut used : NameSet := {}
  for i in [0:env.header.moduleNames.size] do
    if trustedRoots.contains env.header.moduleNames[i]!.getRoot then continue
    let some data := env.header.moduleData[i]? | continue
    for c in data.constNames do
      let some ci := env.find? c | continue
      let some v := ci.value? (allowOpaque := true) | continue
      for u in v.getUsedConstants do
        if u != c then used := used.insert u
  return used

@[command_elab leanauditRootCmd] def elabLeanAuditRoot : CommandElab := fun stx => do
  if (← getOptions).getBool `leanaudit.shadowed then return
  let root := stx[1].getId
  -- `#leanaudit_root R main`: only theorems no other project declaration uses
  let mainOnly := !stx[2].isNone
  let env ← getEnv
  let used := usedByProject env
  let mut found : Array (String × Nat × Name) := #[]
  -- Walk only the project's own modules (header.moduleNames / moduleData exist in
  -- every recent Lean; the internal constant-map API does not stay stable).
  let header := env.header
  for i in [0:header.moduleNames.size] do
    let m := header.moduleNames[i]!
    -- `root` is a library root: the module itself or any module below it
    unless root.isPrefixOf m do continue
    let some data := header.moduleData[i]? | continue
    for n in data.constNames do
      let some ci := env.find? n | continue
      unless ci matches .thmInfo _ do continue
      -- generated declarations (`foo._abel_1_1`, also inside private names) and structure
      -- fields (`S.h : ∀ self : S, …`) are not statements anyone wrote as theorems
      if ((privateToUserName? n).getD n).isInternal then continue
      if env.isProjectionFn n then continue
      let some ranges ← findDeclarationRanges? n | continue
      -- another imported module declares the same name and its version is the one in the
      -- environment (PFR's `Challenge` and `Solution` on Lean 4.37: no "already contains"
      -- error). Auditing `ci` would audit the other module's theorem; the CLI re-runs each
      -- library in its own process instead.
      if env.getModuleIdxFor? n != some i then
        IO.println s!"LEANAUDIT_SHADOWED {n} {m}"
        continue
      if mainOnly && used.contains n then continue
      found := found.push (m.toString, ranges.range.pos.line, n)
  let sorted := found.qsort fun (m₁, l₁, _) (m₂, l₂, _) => m₁ < m₂ || (m₁ == m₂ && l₁ < l₂)
  for r in ← auditMany (sorted.map (·.2.2)) used do
    IO.println s!"LEANAUDIT_JSON {(toJson r).compress}"

/-! ### Concrete-case probes

A probe assigns values to a theorem's variables. leanaudit instantiates the
statement there and tries to decide each hypothesis and the conclusion. The
values come from a model reading the *English* claim; Lean, not the model,
decides what the formal statement says at that point. -/

structure ProbePart where
  prop : String
  lean : String   -- "true" | "false" | "unknown"
  deriving ToJson

structure ProbeResult where
  index : Nat
  error : Option String := none
  hypotheses : Array ProbePart := #[]
  conclusion : Option ProbePart := none
  deriving ToJson

def evalTactics : List String :=
  ["decide", "norm_num", "simp", "omega", "rfl", "simp +decide", "decide +kernel",
   "norm_num [Finset.sum_range_succ, Finset.prod_range_succ]",
   "simp [Finset.sum_range_succ, Finset.prod_range_succ, Finset.card, Finset.filter]; decide",
   "norm_num [Nat.Prime] at *"]

/-- Settle a closed proposition by automation: "true", "false" or "unknown". -/
def evalProp (p : Expr) : MetaM String := do
  if p.hasFVar || p.hasMVar then return "unknown"
  for goal in [p, mkNot p], verdict in ["true", "false"] do
    for src in evalTactics do
      if let some tac ← parseTactic? src then
        if ← closesBy goal tac (tacticHeartbeats / 4) then return verdict
  return "unknown"

def elabValue (src : String) (type : Expr) : TermElabM Expr := do
  let stx ← match Parser.runParserCategory (← getEnv) `term src with
    | .ok s => pure s
    | .error e => throwError "cannot parse `{src}`: {e}"
  let v ← Term.elabTermEnsuringType stx type
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  if v.hasMVar then throwError "value `{src}` is not fully determined"
  return v

/-- Walk the statement's binders: substitute the given values for data
variables, synthesize instances, collect the hypotheses, then settle each
hypothesis and the conclusion (inside the binders' scope). -/
partial def probeWalk (ty : Expr) (vals : List (String × String)) (hyps : Array Expr)
    (pos : Nat := 0) : TermElabM (Array ProbePart × ProbePart) := do
  match ty.consumeMData with
  | .forallE n d b bi =>
    if ← isProp d then
      withLocalDecl n bi d fun h => probeWalk (b.instantiate1 h) vals (hyps.push d) pos
    else if bi.isInstImplicit then
      probeWalk (b.instantiate1 (← synthInstance d)) vals hyps pos
    else
      -- by name; else by position among data variables (the two versions of a
      -- statement sometimes name the same variable differently)
      let key := n.eraseMacroScopes.toString
      let byPos := if vals.any (·.1 == key) then none else vals[pos]?.map (·.2)
      match vals.lookup key <|> byPos with
      | some src => probeWalk (b.instantiate1 (← elabValue src d)) vals hyps (pos + 1)
      | none => throwError "no value given for variable `{key}`"
  | t =>
    let hs ← hyps.mapM fun h => do return ({ prop := ← pp h, lean := ← evalProp h } : ProbePart)
    return (hs, { prop := ← pp t, lean := ← evalProp t })

/-- Evaluate every probe point of theorem `n`; each point gets its own budget. -/
def probeTerm (n : Name) (probes : Array Json) : TermElabM (Array ProbeResult) := do
  let some ci := (← getEnv).find? n | throwError "unknown constant {n}"
  let mut out : Array ProbeResult := #[]
  for i in [0:probes.size] do
    -- values: [["n", "3"], ["x", "(1 : ℝ) / 2"]]
    let vals : List (String × String) := match probes[i]!.getObjVal? "values" with
      | .ok (.arr pairs) => pairs.toList.filterMap fun
          | .arr #[.str k, .str v] => some (k, v)
          | _ => none
      | _ => []
    let r ← withBudget do
      let s ← saveState
      let res ← tryCatch (do
          let lvls ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
          let (hs, c) ← probeWalk (ci.instantiateTypeLevelParams lvls) vals #[]
          return ({ index := i, hypotheses := hs, conclusion := some c } : ProbeResult))
        (fun e => do return { index := i, error := some (← e.toMessageData.toString) })
      s.restore
      return res
    out := out.push r
  return out

def probeLine (n : Name) (out : Array ProbeResult) : String :=
  s!"LEANAUDIT_PROBE {(Json.mkObj [("theorem", toJson n.toString), ("probes", toJson out)]).compress}"

def parseProbes (src : String) : CommandElabM (Array Json) := do
  match Json.parse src with
  | .ok (.arr a) => pure a
  | _ => throwError "probes must be a JSON array"

syntax (name := leanauditProbeCmd) "#leanaudit_probe " ident str : command

@[command_elab leanauditProbeCmd] def elabLeanAuditProbe : CommandElab := fun stx => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let some src := stx[2].isStrLit? | throwError "expected a string literal"
  let probes ← parseProbes src
  IO.println (probeLine n (← liftTermElabM (probeTerm n probes)))

/-- `#leanaudit_probes "[[\"A.thm\", [probe, …]], …]"`: the probes of several
theorems, evaluated in parallel (one task per theorem). -/
syntax (name := leanauditProbesCmd) "#leanaudit_probes " str : command

@[command_elab leanauditProbesCmd] def elabLeanAuditProbes : CommandElab := fun stx => do
  let some src := stx[1].isStrLit? | throwError "expected a string literal"
  let items ← parseProbes src
  let mut jobs : Array (Name × Array Json) := #[]
  for it in items do
    let .arr #[.str name, .arr ps] := it | throwError "expected [theorem, probes] pairs"
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo (mkIdent name.toName)
    jobs := jobs.push (n, ps)
  let outs ← liftTermElabM <| parallelMap jobs (fun (n, ps) => probeTerm n ps)
    fun (_, ps) e => (List.range ps.size).toArray.map fun i => { index := i, error := some e }
  for (n, _) in jobs, out in outs do
    IO.println (probeLine n out)

/-! ### Equivalence with an independent formalization

`#leanaudit_equiv A B` tries to prove `A → B` and `B → A` for the statements of
two theorems, e.g. the audited one and a formalization written independently
from the English. A proved direction is kernel-checked evidence; a failure
proves nothing. -/

def equivTactics : List (String × String) := [
  ("exact", "exact h"), ("simpa", "simpa using h"),
  ("grind", "intros; grind"), ("aesop", "intros; aesop"), ("simp_all", "intros; simp_all"),
  ("omega", "intros; omega")]

def implies? (a b : Expr) : MetaM (Option String) := do
  let goal ← withLocalDeclD `h a fun h => mkForallFVars #[h] b
  for (name, src) in equivTactics do
    if let some tac ← parseTactic? s!"(intro h; {src})" then
      if ← closesBy goal tac then return some name
  return none

syntax (name := leanauditEquivCmd) "#leanaudit_equiv " ident ident : command

@[command_elab leanauditEquivCmd] def elabLeanAuditEquiv : CommandElab := fun stx => do
  let a ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let b ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[2]
  let env ← getEnv
  let (some ca, some cb) := (env.find? a, env.find? b) | throwError "unknown theorem"
  let stopAt := (← IO.getNumHeartbeats) + tacticHeartbeats * 1000 * budgetFactor
  let (fwd, bwd) ← withScope (fun sc => { sc with opts := sc.opts.insert `leanaudit.stopAt (.ofNat stopAt) }) <|
    liftTermElabM do
      let ta := ca.instantiateTypeLevelParams (ca.levelParams.map fun _ => Level.zero)
      let tb := cb.instantiateTypeLevelParams (cb.levelParams.map fun _ => Level.zero)
      return (← implies? ta tb, ← implies? tb ta)
  IO.println s!"LEANAUDIT_EQUIV {(Json.mkObj [("a", toJson a.toString), ("b", toJson b.toString),
    ("forward", toJson fwd), ("backward", toJson bwd)]).compress}"

/-! ### Mutation testing

`#leanaudit_mutants A B …` plants one small change at a time in each statement:
`≤`↔`<`, `≥`↔`>`, `∧`↔`∨`, `=`→`≠`, a numeral `n` → `n+1`, `∃`→`∀`, or a dropped
hypothesis. It keeps the mutants that still type-check and that cheap automation
can't show equivalent to the original, adds each as a `sorry` theorem
`A._mutK`, and audits the original and every mutant. The share of mutants that
get flagged estimates how many unknown bugs of these kinds would be caught. -/

/-- (old head, new head, class of the new head's instance, label) -/
def relSwaps : List (Name × Name × Name × String) :=
  [(``LE.le, ``LT.lt, ``LT, "le→lt"), (``LT.lt, ``LE.le, ``LE, "lt→le"),
   (``GE.ge, ``GT.gt, ``LT, "ge→gt"), (``GT.gt, ``GE.ge, ``LE, "gt→ge")]

/-- Mutations of the node `e` itself (not of its subterms). -/
def localMutations (e : Expr) : MetaM (Array (String × Expr)) := do
  let mut out := #[]
  let args := e.getAppArgs
  let .const c us := e.getAppFn | return out
  for (old, new, cls, label) in relSwaps do
    if c == old && args.size == 4 && !args[0]!.hasLooseBVars then
      try
        let inst ← synthInstance (mkApp (mkConst cls us) args[0]!)
        out := out.push (label, mkAppN (mkConst new us) #[args[0]!, inst, args[2]!, args[3]!])
      catch _ => pure ()
  if c == ``And && args.size == 2 then out := out.push ("and→or", mkAppN (mkConst ``Or) args)
  if c == ``Or && args.size == 2 then out := out.push ("or→and", mkAppN (mkConst ``And) args)
  if c == ``Eq && args.size == 3 && !args[0]!.isSort then out := out.push ("eq→ne", mkNot e)
  if c == ``OfNat.ofNat && args.size == 3 && !args[0]!.hasLooseBVars then
    if let .lit (.natVal k) := args[1]! then
      try
        let n' := mkRawNatLit (k + 1)
        let inst ← synthInstance (mkApp2 (mkConst ``OfNat us) args[0]! n')
        out := out.push ("num+1", mkApp3 (mkConst ``OfNat.ofNat us) args[0]! n' inst)
      catch _ => pure ()
  if c == ``Exists && args.size == 2 then
    if let .lam n t b bi := args[1]! then out := out.push ("exists→forall", .forallE n t b bi)
  return out

/-- Every single-site mutation of `e`. -/
partial def allMutations (e : Expr) : MetaM (Array (String × Expr)) := do
  let mut out ← localMutations e
  match e with
  | .app f a =>
    for (l, f') in ← allMutations f do out := out.push (l, .app f' a)
    for (l, a') in ← allMutations a do out := out.push (l, .app f a')
  | .lam n t b bi =>
    for (l, b') in ← allMutations b do out := out.push (l, .lam n t b' bi)
  | .forallE n t b bi =>
    for (l, t') in ← allMutations t do out := out.push (l, .forallE n t' b bi)
    for (l, b') in ← allMutations b do out := out.push (l, .forallE n t b' bi)
  | .mdata m b =>
    for (l, b') in ← allMutations b do out := out.push (l, .mdata m b')
  | _ => pure ()
  return out

/-- Drop one top-level hypothesis that nothing else depends on. -/
def dropHypMutations (ty : Expr) : MetaM (Array (String × Expr)) :=
  forallTelescope ty fun xs concl => do
    let mut out := #[]
    for i in [0:xs.size] do
      let x := xs[i]!
      unless ← isProp (← inferType x) do continue
      let used ← (xs.extract (i+1) xs.size).anyM fun y => return (← inferType y).containsFVar x.fvarId!
      if used || concl.containsFVar x.fvarId! then continue
      out := out.push ("drop-hyp", ← mkForallFVars (xs.toList.eraseIdx i).toArray concl)
    return out

/-- Cheap check that `a → b` (exact, simpa, omega). -/
def cheapImplies (a b : Expr) : MetaM Bool := do
  let goal ← withLocalDeclD `h a fun h => mkForallFVars #[h] b
  for src in ["exact h", "simpa using h", "intros; omega"] do
    if let some tac ← parseTactic? s!"(intro h; {src})" then
      if ← closesBy goal tac (tacticHeartbeats / 4) then return true
  return false

def maxMutants : Nat := 12

syntax (name := leanauditMutantsCmd) "#leanaudit_mutants" (ppSpace ident)* : command

@[command_elab leanauditMutantsCmd] def elabLeanAuditMutants : CommandElab := fun stx => do
  let mut toAudit : Array Name := #[]
  for id in stx[1].getArgs do
    let n? ← try pure (some (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id)) catch _ => pure none
    let some n := n? | continue
    let some ci := (← getEnv).find? n | continue
    toAudit := toAudit.push n
    let ty := ci.type
    let kept ← liftTermElabM <| withBudget (factor := 40) do
      let ms := (← allMutations ty) ++ (← dropHypMutations ty)
      let mut ok := #[]
      for (op, m) in ms do
        if m == ty then continue
        unless (← isTypeCorrect m) && (← isProp m) do continue
        ok := ok.push (op, m)
      -- spread the sample over the statement, then drop mutants equivalent to the original
      let pick := if ok.size ≤ maxMutants then ok
        else (List.range maxMutants).toArray.map fun i => ok[i * ok.size / maxMutants]!
      pick.filterM fun (_, m) => return !((← cheapImplies ty m) && (← cheapImplies m ty))
    let mut k := 0
    for (op, m) in kept do
      let mname := n.str s!"_mut{k}"
      k := k + 1
      try
        let value ← liftTermElabM <| mkSorry m false
        liftCoreM <| addDecl (.thmDecl { name := mname, levelParams := ci.levelParams, type := m, value })
        toAudit := toAudit.push mname
        IO.println s!"LEANAUDIT_MUTANT {(Json.mkObj [("theorem", toJson n.toString),
          ("mutant", toJson mname.toString), ("op", toJson op)]).compress}"
      catch _ => pure ()
  for r in ← auditMany toAudit do
    IO.println s!"LEANAUDIT_JSON {(toJson r).compress}"

/-! ### Structure-aware equivalence

`#leanaudit_sae A B` checks the criterion of Yu et al., *Structure-Aware
Equivalence for Evaluating Autoformalized Statements* (arXiv 2610.25018).
Pair the data variables of the two statements one-to-one (definitionally equal
types, respecting dependencies). Then prove, for all values, that the premise
conjunctions are equivalent and, separately, that the conclusions are
equivalent without assuming the premises. Statements without premises are
compared relation by relation, each operand proved equal, so two unrelated true
statements don't count as equivalent. Every proof is kernel-checked
(`closesBy`). Answer constants (`…_solution`, `…_answer`) are unfolded first.
Failing to find a proof gives `inconclusive`, never a claim of inequivalence. -/

def saeIffTactics : List String :=
  ["exact Iff.rfl", "simp", "simp_all", "constructor <;> intro h <;> omega",
   "constructor <;> intro h <;> simp_all <;> omega", "norm_num", "tauto",
   "constructor <;> intro h <;> linarith", "grind", "aesop"]

def saeEqTactics : List String :=
  ["rfl", "simp", "ring", "omega", "norm_num", "push_cast; ring", "simp; ring", "grind"]

/-- Prove a closed goal with the first tactic that works. -/
def proveClosed (goal : Expr) (tacs : List String) : MetaM (Option String) := do
  if goal.hasFVar || goal.hasMVar then return none
  for src in tacs do
    if let some tac ← parseTactic? s!"(intros; {src})" then
      if ← closesBy goal tac then return some src
  return none

def iffOf (a b : Expr) : Expr := mkApp2 (mkConst ``Iff) a b

def conjOf : List Expr → Expr
  | [] => mkConst ``True
  | [p] => p
  | p :: ps => mkApp2 (mkConst ``And) p (conjOf ps)

def isAnswerConst : Name → Bool
  | .str _ s => s.endsWith "_solution" || s.endsWith "_answer"
  | _ => false

/-- A relation between two operands: (relation, its other arguments, lhs, rhs). -/
def relationOf (e : Expr) : Option (Name × Array Expr × Expr × Expr) :=
  let args := e.getAppArgs
  match e.getAppFn with
  | .const c _ =>
    if args.size ≥ 2 && [``Eq, ``Ne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Dvd.dvd,
        ``Membership.mem, ``HasSubset.Subset, `Nat.ModEq, `Int.ModEq].contains c then
      some (c, args.pop.pop, args[args.size - 2]!, args[args.size - 1]!)
    else none
  | _ => none

def dualRel (c : Name) : Option Name :=
  if c == ``LT.lt then some ``GT.gt else if c == ``GT.gt then some ``LT.lt
  else if c == ``LE.le then some ``GE.ge else if c == ``GE.ge then some ``LE.le
  else if c == ``Eq || c == ``Ne then some c else none

partial def flattenConn (conn : Name) (e : Expr) : Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity conn 2 then flattenConn conn e.appFn!.appArg! ++ flattenConn conn e.appArg!
  else #[e]

def provesEq (ctx : Array Expr) (u v : Expr) : MetaM Bool := do
  unless ← isDefEq (← inferType u) (← inferType v) do return false
  return (← proveClosed (← mkForallFVars ctx (← mkEq u v)) saeEqTactics).isSome

def allDefEq (xs ys : Array Expr) : MetaM Bool := do
  if xs.size != ys.size then return false
  for x in xs, y in ys do
    unless ← isDefEq x y do return false
  return true

/-- Is there a one-to-one matching in a boolean matrix (rows to columns)? -/
partial def perfectMatching (m : Array (Array Bool)) (row : Nat := 0) (used : Array Bool := #[]) : Bool :=
  let used := if used.isEmpty then Array.replicate m.size false else used
  if row ≥ m.size then true
  -- parenthesized: with Mathlib, `m[row]![j]!` parses as `m[row]` followed by factorial notation `!`
  else (List.range m.size).any fun j =>
    ((m[row]!)[j]! && !(used[j]!)) && perfectMatching m (row + 1) (used.set! j true)

/-- Premise-free comparison: same connectives (∧/∨ runs up to permutation, ↔),
relations matched directly or in dual orientation with every operand proved equal,
other propositions proved equivalent. -/
partial def saeMatch (ctx : Array Expr) (a b : Expr) : MetaM Bool := do
  let a := a.consumeMData
  let b := b.consumeMData
  for conn in [``And, ``Or] do
    if a.isAppOfArity conn 2 || b.isAppOfArity conn 2 then
      let as := flattenConn conn a
      let bs := flattenConn conn b
      if as.size != bs.size || as.size > 5 then return false
      let mut m := #[]
      for x in as do
        m := m.push (← bs.mapM fun y => saeMatch ctx x y)
      return perfectMatching m
  if a.isAppOfArity ``Iff 2 && b.isAppOfArity ``Iff 2 then
    if (← saeMatch ctx a.appFn!.appArg! b.appFn!.appArg!) then
      if (← saeMatch ctx a.appArg! b.appArg!) then return true
    if (← saeMatch ctx a.appFn!.appArg! b.appArg!) then
      if (← saeMatch ctx a.appArg! b.appFn!.appArg!) then return true
    return false
  match relationOf a, relationOf b with
  | some (ra, oa, la, rhsa), some (rb, ob, lb, rhsb) =>
    if ra == rb && (← allDefEq oa ob) then
      if (← provesEq ctx la lb) then
        if (← provesEq ctx rhsa rhsb) then return true
    if dualRel ra == some rb && (← allDefEq oa ob) then
      if (← provesEq ctx la rhsb) then
        if (← provesEq ctx rhsa lb) then return true
    return false
  | none, none => return (← proveClosed (← mkForallFVars ctx (iffOf a b)) saeIffTactics).isSome
  | _, _ => return false

/-- Instantiate `B`'s leading binders in order. Each data binder takes an unused
data variable of `A` whose type is definitionally equal; premises are collected.
Returns up to `limit` complete assignments: (premises of B, conclusion of B,
pairs (B variable, A variable)). -/
partial def saeAlign (tyB : Expr) (pool : Array Expr) (used : Array Bool) (prems : Array Expr)
    (pairs : Array (String × String)) (limit : Nat) :
    MetaM (Array (Array Expr × Expr × Array (String × String))) := do
  match tyB.consumeMData with
  | .forallE n d b _ =>
    if ← isProp d then
      if b.hasLooseBVar 0 then return #[]   -- a later part uses this proof: unsupported
      saeAlign (b.instantiate1 (mkConst ``True.intro)) pool used (prems.push d) pairs limit
    else
      let mut out := #[]
      for i in [0:pool.size] do
        if used[i]! || out.size ≥ limit then continue
        unless ← isDefEq (← inferType pool[i]!) d do continue
        let aName := toString (← pool[i]!.fvarId!.getUserName).eraseMacroScopes
        out := out ++ (← saeAlign (b.instantiate1 pool[i]!) pool (used.set! i true) prems
          (pairs.push (toString n.eraseMacroScopes, aName)) (limit - out.size))
      return out
  | body => return if used.all id then #[(prems, body, pairs)] else #[]

structure SaeResult where
  result : String          -- equivalent | inconclusive | no_alignment | structure_mismatch | unsupported
  alignment : Array (String × String) := #[]
  alignments : Nat := 0
  deriving ToJson

def saeCheck (ta tb : Expr) : TermElabM SaeResult := withBudget (factor := 60) do
  let ta ← instantiateMVars (← deltaExpand ta isAnswerConst)
  let tb ← instantiateMVars (← deltaExpand tb isAnswerConst)
  forallTelescope ta fun xs conclA => do
    let mut data := #[]
    let mut premsA := #[]
    for x in xs do
      let t ← inferType x
      if ← isProp t then premsA := premsA.push t else data := data.push x
    let props := xs.filter fun x => !data.contains x
    if props.any (fun p => conclA.containsFVar p.fvarId! || premsA.any (·.containsFVar p.fvarId!)) then
      return { result := "unsupported" }
    let aligns ← saeAlign tb data (Array.replicate data.size false) #[] #[] 50
    if aligns.isEmpty then return { result := "no_alignment" }
    let mut mismatch := true
    for (premsB, conclB, pairs) in aligns do
      if (premsA.isEmpty != premsB.isEmpty) then continue
      mismatch := false
      let mut ok := false
      if premsA.isEmpty then
        ok ← saeMatch data conclA conclB
      else
        let g1 ← mkForallFVars data (iffOf (conjOf premsA.toList) (conjOf premsB.toList))
        if (← proveClosed g1 saeIffTactics).isSome then
          let g2 ← mkForallFVars data (iffOf conclA conclB)
          ok := (← proveClosed g2 saeIffTactics).isSome
      if ok then return { result := "equivalent", alignment := pairs, alignments := aligns.size }
    return { result := if mismatch then "structure_mismatch" else "inconclusive", alignments := aligns.size }

syntax (name := leanauditSaeCmd) "#leanaudit_sae " ident ident : command

@[command_elab leanauditSaeCmd] def elabLeanAuditSae : CommandElab := fun stx => do
  let a ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let b ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[2]
  let env ← getEnv
  let (some ca, some cb) := (env.find? a, env.find? b) | throwError "unknown theorem"
  let r ← liftTermElabM <| saeCheck
    (ca.instantiateTypeLevelParams (ca.levelParams.map fun _ => Level.zero))
    (cb.instantiateTypeLevelParams (cb.levelParams.map fun _ => Level.zero))
  IO.println s!"LEANAUDIT_SAE {(Json.mkObj [("a", toJson a.toString), ("b", toJson b.toString),
    ("sae", toJson r)]).compress}"

end LeanAudit
