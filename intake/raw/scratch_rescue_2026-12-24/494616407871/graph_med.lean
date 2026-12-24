import Vendor.Whole.Dec18.TurokCmHartnollMp.UnitaryBridge
import Vendor.Whole.Dec18.TurokCmHartnollMp.PseudoDelta
import Vendor.Whole.Dec18.TurokCmHartnollMp.DeltaEuler
import Vendor.Whole.Dec16.DedekindLine.DedekindLine
import Vendor.Whole.Dec16.ShtukaRH.ShtukaRH
import Vendor.Whole.Dec14.AbcRow.AbcRow
import Vendor.Whole.Dec14.ERHBridge.ERHBridge
import Vendor.Whole.Dec14.ProofStitch.ProofStitch
import Vendor.Whole.Dec14.AbcFormalConjectures.AbcFormalConjectures
import Vendor.Whole.Dec14.BealBridge.BealBridge
import Vendor.Whole.Dec14.TensorPhysics.TensorPhysics
import Vendor.Whole.Dec13.PhaseIndependence.ShtukaWire
import Vendor.Whole.Dec14.AbcEffective.AbcEffective
import Vendor.Whole.Dec12.OpenaiErh.ERHNodes
import Vendor.Whole.Dec12.OpenaiErh.ManySitePrice
import Vendor.Whole.Dec12.OpenaiErh.CountJoin
import Vendor.Whole.Dec12.OpenaiErh.OneSitePrice
import Vendor.Whole.Dec12.OpenaiErh.ERHUnder
import Vendor.Whole.Dec12.OpenaiErh.ExcessJoin
import Vendor.Whole.Dec12.OpenaiErh.CodeTensor
import Vendor.Whole.Dec15.FamilyNodes.QuadDescent
import Vendor.Whole.Dec12.OpenaiErh.ERHDefs
import Vendor.Dec12.FrobBridge
import Vendor.Dec12.Intertwiner
import Solutions.S_RH_generalized_riemann_hypothesis
import Definitions.Def_U67_FrobBridge
import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_Golden_goldenRH
open Lean Meta

/-- A lemma Lean writes by itself for a definition or a structure (`f.eq_1`, `f.eq_def`, `f.congr_simp`, `C.injEq`, `C.inj`,
`C.sizeOf_spec`): it is in a whole-file module's environment and is not a statement of the source file. -/
def selfWritten (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p s =>
    s == "eq_def" || s == "eq_unfold" || s == "congr_simp" || s == "injEq" || s == "sizeOf_spec"
      || (s == "inj" && env.contains (.str p "injEq"))
      || (s.startsWith "eq_" && s.length > 3 && (s.toList.drop 3).all Char.isDigit)
  | _ => false

/-- Constants used by a declaration: its type and its value (theorem, definition or opaque). -/
def usedConsts' (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci with
    | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants | _ => #[])

def jstr' (s : String) : String := (Json.str s).compress

run_meta do
  let env ← getEnv
  let t0 ← IO.monoMsNow
  (← IO.FS.Handle.mk "/private/tmp/claude-501/s/494616407871/scratchpad/stamp_med" .append).putStrLn s!"imported {(← IO.monoMsNow) - t0}ms"
  let mods := env.header.moduleNames
  let modOf (n : Name) : Option Name := (env.getModuleIdxFor? n).bind (fun i => mods[i.toNat]?)
  let ours : List Name := [`Theorems, `Solutions, `Vendor, `Definitions, `Certificates, `P2M, `ForMathlib, `Refutations]
  let isOurs (n : Name) : Bool := match modOf n with
    | some m => ours.contains m.getRoot | none => false
  let mut frozen : Array (Name × Name) := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    let some m := modOf n | continue
    unless (`Theorems).isPrefixOf m || (`Vendor.Whole).isPrefixOf m do continue
    if (`Vendor.Whole).isPrefixOf m && selfWritten env n then continue   -- not a statement of the file
    if let .thmInfo _ := ci then frozen := frozen.push (n, m)
  let frozenSet : NameSet := frozen.foldl (fun s (n, _) => s.insert n) {}
  -- a vendored copy `X_vendored` of a frozen `X` stands for `X`
  let twinOf (n : Name) : Option Name := match n with
    | .str p s =>
      if s.endsWith "_vendored" then
        let x := Name.str p (s.dropEnd "_vendored".length).toString
        if frozenSet.contains x then some x else none
      else none
    | _ => none
  -- the ports (`Ports/GrhCompact`: Lib, New, Statements; `Ports/OpenaiErh`: OAI)
  let ports : List Name := [`Lib, `New, `Statements, `OAI]
  let portMod : Array Bool := mods.map fun m => ports.contains m.getRoot
  let isPort (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => portMod[i.toNat]?.getD false | none => false
  let portThm (n : Name) : Bool := isPort n && !n.isInternal && !selfWritten env n && (match env.find? n with
    | some (.thmInfo _) => true | _ => false)
  let mut portUsed : NameSet := {}
  (← IO.FS.Handle.mk "/private/tmp/claude-501/s/494616407871/scratchpad/stamp_med" .append).putStrLn s!"nodes {frozen.size} {(← IO.monoMsNow) - t0}ms"
  let mut out : Array String := #[]
  let mut nEdges := 0
  for (s, m) in frozen do
    let some ci := env.find? s | continue
    if out.size % 500 == 0 then (← IO.FS.Handle.mk "/private/tmp/claude-501/s/494616407871/scratchpad/stamp_med" .append).putStrLn s!"  {out.size} {(← IO.monoMsNow) - t0}ms"
    let mut seen : NameSet := ({} : NameSet).insert s
    let mut todo : Array Name := usedConsts' ci
    let mut deps : NameSet := {}
    let mut twins : NameSet := {}
    while h : todo.size > 0 do
      let x := todo.back; todo := todo.pop
      if seen.contains x then continue
      seen := seen.insert x
      if frozenSet.contains x then deps := deps.insert x; continue
      if let some t := twinOf x then
        if t != s then deps := deps.insert t; twins := twins.insert t; continue
      if portThm x then deps := deps.insert x; portUsed := portUsed.insert x; continue
      unless isOurs x do continue
      if let some cx := env.find? x then todo := todo ++ usedConsts' cx
    let defs := (ci.type.getUsedConstants.filter fun c =>
      match modOf c with | some mc => (`Definitions).isPrefixOf mc | none => false).toList.eraseDups
    let arr (xs : List Name) := "[" ++ ",".intercalate (xs.map (jstr' ·.toString)) ++ "]"
    let sortN (ns : NameSet) := (ns.toList.map toString |>.toArray.qsort (· < ·)).toList.map String.toName
    nEdges := nEdges + deps.size
    out := out.push ("{" ++ s!"\"name\":{jstr' s.toString},\"namespace\":{jstr' s.getPrefix.toString}," ++
      s!"\"module\":{jstr' m.toString},\"deps\":{arr (sortN deps)},\"twins\":{arr (sortN twins)},\"defs\":{arr defs}" ++ "}")
  (← IO.FS.Handle.mk "/private/tmp/claude-501/s/494616407871/scratchpad/stamp_med" .append).putStrLn s!"walk, port nodes {portUsed.toList.length} {(← IO.monoMsNow) - t0}ms"
  -- the port theorems met above: their edges to each other, read inside the ports in one pass. `below x` is the set (a bit
  -- mask over `portNames`) of the port theorems the proof of `x` reaches first; each port constant is read once.
  let portNames : Array Name := portUsed.toList.toArray.qsort (toString · < toString ·)
  let mut bit : Std.HashMap Name Nat := {}
  for h : k in [0:portNames.size] do bit := bit.insert portNames[k] (1 <<< k)
  let mut kids : Std.HashMap Name (Array Name) := {}
  let mut below : Std.HashMap Name Nat := {}
  for p in portNames do
    let mut todo : Array Name := #[p]
    while h : todo.size > 0 do
      let x := todo.back
      if below.contains x then todo := todo.pop; continue
      if let some ks := kids[x]? then
        todo := todo.pop
        below := below.insert x (ks.foldl (fun a c => a ||| (bit[c]?).getD (below.getD c 0)) 0)
        kids := kids.insert x #[]
      else
        let ks := match env.find? x with | some cx => (usedConsts' cx).filter (fun c => c != x && isPort c) | none => #[]
        kids := kids.insert x ks
        for c in ks do unless bit.contains c || kids.contains c do todo := todo.push c
  (← IO.FS.Handle.mk "/private/tmp/claude-501/s/494616407871/scratchpad/stamp_med" .append).putStrLn s!"ports {below.size} constants {(← IO.monoMsNow) - t0}ms"
  for p in portNames do
    let mask := below.getD p 0
    let ds := portNames.filter fun q => mask &&& bit.getD q 0 != 0
    nEdges := nEdges + ds.size
    out := out.push ("{" ++ s!"\"name\":{jstr' p.toString},\"namespace\":{jstr' p.getPrefix.toString}," ++
      s!"\"module\":{jstr' ((modOf p).getD .anonymous).toString}," ++
      s!"\"deps\":[{",".intercalate (ds.toList.map (jstr' ·.toString))}],\"twins\":[],\"defs\":[]" ++ "}")
  IO.FS.writeFile "/private/tmp/claude-501/s/494616407871/scratchpad/graph_med.jsonl" ("\n".intercalate out.toList ++ "\n")
  logInfo s!"graph: {frozen.size} frozen statements, {portNames.size} port theorems, {nEdges} direct edges"
