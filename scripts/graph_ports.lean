/-
scripts/graph_ports.lean — the edges between the port theorems this workspace uses directly, read inside the ports.
Not run by hand: scripts/graph_update.py compiles it once per port library, with the modules of the listed theorems imported.
  GRAPH_TARGETS  file, one port theorem per line
  GRAPH_OUT      file to write: one JSON line per theorem: name, namespace, module, deps (the listed theorems its proof
                 reaches first, through unlisted port constants), concl (its statement's conclusion)
The rule is that of scripts/graph.lean: `below x` is the set, a bit mask over the list, of the listed theorems reached first.
-/
import Lean
--IMPORTS--
open Lean Meta

def GraphPorts.used (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci with
    | .thmInfo t => t.value.getUsedConstants | .defnInfo d => d.value.getUsedConstants
    | .opaqueInfo d => d.value.getUsedConstants | _ => #[])
def GraphPorts.js (s : String) : String := (Json.str s).compress

open GraphPorts in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option pp.fullNames true in
run_meta do
  let env ← getEnv
  let some tf ← IO.getEnv "GRAPH_TARGETS" | throwError "GRAPH_TARGETS"
  let some outF ← IO.getEnv "GRAPH_OUT" | throwError "GRAPH_OUT"
  let want : Std.HashSet String := (← IO.FS.lines tf).foldl (·.insert ·) {}
  let ports : List Name := [`Lib, `New, `Statements, `OAI, `AlpogeZeros, `AlpogeP05, `OpenaiYm, `YmGapWick, `Development,
    `Formalism, `GroundTheory, `Lemmata, `ReciprocityTheory, `Weil, `StacksFrontier, `StacksCore]
  let mods := env.header.moduleNames
  let portMod : Array Bool := mods.map fun m => ports.contains m.getRoot && !(m.components.contains `Backport)
  let isPort (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => portMod[i.toNat]?.getD false | none => false
  -- the listed names as constants (by the printed name, so names with « » parts are found too)
  let mut portNames : Array Name := #[]
  for h : i in [0:mods.size] do
    if portMod[i]?.getD false then
      for n in (env.header.moduleData[i]!).constNames do
        if want.contains n.toString then portNames := portNames.push n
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
        let ks := match env.find? x with | some cx => (used cx).filter (fun c => c != x && isPort c) | none => #[]
        kids := kids.insert x ks
        for c in ks do unless kids.contains c do todo := todo.push c
  let h ← IO.FS.Handle.mk outF .write
  let mut nE := 0
  for p in portNames do
    let mask := below.getD p 0
    let ds := portNames.filter fun q => q != p && mask &&& bit.getD q 0 != 0
    nE := nE + ds.size
    let m := match env.getModuleIdxFor? p with | some i => mods[i.toNat]!.toString | none => ""
    let concl ← match env.find? p with
      | some ci => forallTelescope ci.type fun _ c => do
          let s := toString (← ppExpr c)
          pure (if s.length > 1000 then (s.take 1000).toString ++ " …" else s)
      | none => pure ""
    h.putStrLn ("{" ++ s!"\"name\":{js p.toString},\"namespace\":{js p.getPrefix.toString},\"module\":{js m}," ++
      s!"\"deps\":[{",".intercalate (ds.toList.map (js ·.toString))}],\"concl\":{js concl}" ++ "}")
  h.flush
  logInfo s!"graph_ports: {portNames.size} of {want.size} port theorems, {nE} edges"
