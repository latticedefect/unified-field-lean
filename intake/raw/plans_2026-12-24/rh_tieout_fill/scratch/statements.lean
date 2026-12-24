import Vendor.Whole.Dec24.TieOutFill.FromTieOut
import Vendor.Whole.Dec24.TieOutFill.Iffs
import Vendor.Whole.Dec24.TieOutFill.Thesis
import Vendor.Whole.Dec24.TieOutFill.SecondRing
import Vendor.Whole.Dec24.TieOutFill.Ramanujan

/-! Quick test: prints, for every theorem of `RH.TieOutFill` in declaration order of its module, the module, the name, the
source named in its docstring, and its statement. Read into the folder's NOTES. -/

open Lean Elab Command Meta

elab "#tie_statements" : command => do
  let env ← getEnv
  for modIdx in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[modIdx]!
    unless (`Vendor.Whole.Dec24.TieOutFill).isPrefixOf mod do continue
    let data := env.header.moduleData[modIdx]!
    for ci in data.constants do
      let n := ci.name
      unless (`RH.TieOutFill).isPrefixOf n && ci matches .thmInfo _ do continue
      let doc := (← findDocString? env n).getD ""
      let fmt ← liftTermElabM <| withOptions (fun o => (o.set `format.width (118 : Nat)).set `pp.fullNames true) <|
        ppExpr ci.type
      logInfo m!"@@ {mod} | {n}\nDOC {doc}\nTYPE {fmt}"

#tie_statements
