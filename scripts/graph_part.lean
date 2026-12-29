/-
scripts/graph_part.lean — the rows of dag/graph.jsonl and dag/routes.jsonl for a list of modules, read off the kernel environment.
Not run by hand: scripts/graph_update.py puts the imports (`--IMPORTS--`) in front, compiles it once per batch of modules and
merges what it writes. The rules are those of scripts/graph.lean and scripts/routes.lean (same statements, same edges, same
doors); what is different is that only the listed modules are read, so a day's modules take seconds.

Read from the environment variables
  GRAPH_TARGETS  file, one module per line: the modules whose theorems get a row
  GRAPH_KNOWN    file, one name per line: the statements that already have a row (a vendored copy `X_vendored` of one stands for it)
  GRAPH_OUT      file to write: one JSON line per theorem (name, namespace, module, deps, twins, defs, open, door, equiv, hyps, concl)
What is reached from where (used_by_doors, live, reaches_open) is not computed here: it is the closure of `deps`, which
graph_update.py takes over the whole graph.
-/
import Lean
--IMPORTS--
open Lean Meta

/-- A lemma Lean writes by itself for a definition or a structure; not a statement of the source file. -/
def GraphPart.selfWritten (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p s =>
    s == "eq_def" || s == "eq_unfold" || s == "congr_simp" || s == "injEq" || s == "sizeOf_spec"
      || (s == "inj" && env.contains (.str p "injEq"))
      || (s.startsWith "eq_" && s.length > 3 && (s.toList.drop 3).all Char.isDigit)
  | _ => false

/-- Constants used by a declaration: its type and its value (theorem, definition or opaque). -/
def GraphPart.used (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci with
    | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants | _ => #[])

def GraphPart.isRHConcl (e : Expr) : Bool :=
  e.isConstOf `RiemannHypothesis || e.isConstOf `RH.Thesis.RiemannHypothesis || e.isConstOf `RH.Hub.Leaf ||
  (e.isAppOfArity `Ne 3 && (e.getArg! 1).getAppFn.isConstOf `riemannZeta)

def GraphPart.js (s : String) : String := (Json.str s).compress

/-- A binder type or conclusion as printed, cut at 4000 characters (certificates have statements of any length). -/
def GraphPart.pp (e : Expr) : MetaM String := do
  let s := toString (← ppExpr e)
  return if s.length > 4000 then (s.take 4000).toString ++ " …" else s

open GraphPart in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
-- short names make the printer scan every alias of the environment once per constant; no namespace is open here, so little changes
set_option pp.fullNames true in
run_meta do
  let env ← getEnv
  let some tf ← IO.getEnv "GRAPH_TARGETS" | throwError "GRAPH_TARGETS"
  let some kf ← IO.getEnv "GRAPH_KNOWN" | throwError "GRAPH_KNOWN"
  let some outF ← IO.getEnv "GRAPH_OUT" | throwError "GRAPH_OUT"
  let targets : Array Name := ((← IO.FS.lines tf).filter (·.trimAscii.toString != "")).map (·.trimAscii.toString.toName)
  let known : Std.HashSet String := (← IO.FS.lines kf).foldl (·.insert ·) {}
  let mods := env.header.moduleNames
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).bind (fun i => mods[i.toNat]?)
  let ours : List Name := [`Theorems, `Solutions, `Vendor, `Definitions, `Certificates, `P2M, `ForMathlib, `Refutations]
  let isOurs (n : Name) : Bool := match modOf n with
    | some m => ours.contains m.getRoot | none => false
  -- a frozen statement: a theorem written in a file of `Theorems` or `Vendor.Whole`
  let isFrozen (n : Name) : Bool := !n.isInternal && (match env.find? n with
    | some (.thmInfo _) => (match modOf n with
      | some m => (`Theorems).isPrefixOf m || ((`Vendor.Whole).isPrefixOf m && !selfWritten env n)
      | none => false)
    | _ => false)
  let twinOf (n : Name) : Option Name := match n with
    | .str p s =>
      if s.endsWith "_vendored" then
        let x := Name.str p (s.dropEnd "_vendored".length).toString
        if isFrozen x || known.contains x.toString then some x else none
      else none
    | _ => none
  -- the libraries of `Ports/` (lakefile.lean); `WeilPortMathlib` and the `Backport` folders are newer Mathlib, not entered
  let ports : List Name := [`Lib, `New, `Statements, `OAI, `AlpogeZeros, `AlpogeP05, `OpenaiYm, `YmGapWick, `Development,
    `Formalism, `GroundTheory, `Lemmata, `ReciprocityTheory, `Weil, `StacksFrontier, `StacksCore]
  let isPort (n : Name) : Bool := match modOf n with
    | some m => ports.contains m.getRoot && !(m.components.contains `Backport) | none => false
  let portThm (n : Name) : Bool := isPort n && !n.isInternal && !selfWritten env n && (match env.find? n with
    | some (.thmInfo _) => true | _ => false)
  -- the live path's open statement: the hypothesis of the door the root goes through, when that door is in the environment
  let hole : Option Expr := (env.find? `RH.Stitch.riemannHypothesis_of_widen_core).map (·.type.bindingDomain!)
  let isHole (e : Expr) : MetaM Bool := match hole with
    | some h => withReducible <| isDefEq e h
    | none => pure false
  let h ← IO.FS.Handle.mk outF .write
  let mut nS := 0
  let mut nE := 0
  let mut portSeen : NameSet := {}
  let mut cache : Std.HashMap Name (Array Name) := {}   -- what a constant of ours that is not a statement uses, read once
  for m in targets do
    let some i := env.getModuleIdx? m | throwError "module {m} not imported"
    for s in (env.header.moduleData[i.toNat]!).constNames do
      unless isFrozen s do continue
      let some ci := env.find? s | continue
      let own := used ci
      let mut seen : NameSet := ({} : NameSet).insert s
      let mut todo : Array Name := own
      let mut deps : NameSet := {}
      let mut twins : NameSet := {}
      while h : todo.size > 0 do
        let x := todo.back; todo := todo.pop
        if seen.contains x then continue
        seen := seen.insert x
        if isFrozen x then deps := deps.insert x; continue
        if let some t := twinOf x then
          if t != s then deps := deps.insert t; twins := twins.insert t; continue
        if portThm x then deps := deps.insert x; continue
        unless isOurs x do continue
        if let some ks := cache[x]? then todo := todo ++ ks
        else if let some cx := env.find? x then
          -- Mathlib's constants are never entered, so they are dropped here
          let ks := (used cx).filter fun c => isOurs c || isPort c
          cache := cache.insert x ks
          todo := todo ++ ks
      let defs := (ci.type.getUsedConstants.filter fun c =>
        match modOf c with | some mc => (`Definitions).isPrefixOf mc | none => false).toList.eraseDups
      let (isDoor, isEquiv, hyps, concl) ← forallTelescope ci.type fun xs c => do
        let mut hs : Array String := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          if d.binderInfo.isExplicit then
            let nm := if d.userName.hasMacroScopes then "_" else d.userName.toString
            hs := hs.push s!"({nm} : {← pp d.type})"
        let eq ← if c.isAppOfArity ``Iff 2 then
            pure (isRHConcl (c.getArg! 0) || isRHConcl (c.getArg! 1)) <||> isHole (c.getArg! 0) <||> isHole (c.getArg! 1)
          else pure false
        return (isRHConcl c, eq, hs, ← pp c)
      for d in deps.toList do   -- the port theorems met, with their modules: graph_update.py reads their edges afterwards
        if !portSeen.contains d && isPort d then
          portSeen := portSeen.insert d
          h.putStrLn s!"\{\"port\":{js d.toString},\"module\":{js ((modOf d).getD .anonymous).toString}}"
      let arr (xs : List String) := "[" ++ ",".intercalate (xs.map js) ++ "]"
      let srt (ns : NameSet) := ((ns.toList.map toString).toArray.qsort (· < ·)).toList
      nS := nS + 1
      nE := nE + deps.size
      h.putStrLn ("{" ++ s!"\"name\":{js s.toString},\"namespace\":{js s.getPrefix.toString},\"module\":{js m.toString}," ++
        s!"\"deps\":{arr (srt deps)},\"twins\":{arr (srt twins)},\"defs\":{arr (defs.map toString)}," ++
        s!"\"open\":{own.contains ``sorryAx},\"door\":{isDoor},\"equiv\":{isEquiv},\"hyps\":{arr hyps.toList},\"concl\":{js concl}" ++ "}")
  h.flush
  logInfo s!"graph_part: {targets.size} modules, {nS} statements, {nE} direct edges"
