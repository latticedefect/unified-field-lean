import Vendor.Whole.Dec24.TieOutFill.FromTieOut
import Vendor.Whole.Dec24.TieOutFill.Iffs
import Vendor.Whole.Dec24.TieOutFill.Thesis
import Vendor.Whole.Dec24.TieOutFill.SecondRing
import Vendor.Whole.Dec24.TieOutFill.Ramanujan

/-! Quick test: which `RH.TieOutFill` theorems have the same statement (the same elaborated type, `==`) as a theorem
already in their import closure, outside `RH.TieOutFill` and `RH.TieOut`, and whether that theorem uses `sorryAx`; and
which of them have the same statement as each other. Also
prints every theorem and the axioms of each. -/

open Lean Elab Command

elab "#tie_dups" : command => do
  let env ← getEnv
  let ours := env.constants.toList.filterMap fun (n, ci) =>
    if (`RH.TieOutFill).isPrefixOf n && ci matches .thmInfo _ then some (n, ci.type) else none
  let mut byType : Std.HashMap Expr (Array Name) := {}
  for (n, t) in ours do byType := byType.insert t ((byType.getD t #[]).push n)
  let mut hits : Std.HashMap Name (Array Name) := {}
  for (n, ci) in env.constants.toList do
    if (`RH.TieOutFill).isPrefixOf n || (`RH.TieOut).isPrefixOf n then continue
    unless ci matches .thmInfo _ do continue
    if let some os := byType.get? ci.type then
      for o in os do hits := hits.insert o ((hits.getD o #[]).push n)
  logInfo m!"{ours.length} theorems in RH.TieOutFill"
  for (_, ns) in byType.toList do
    if ns.size > 1 then logInfo m!"SAME {ns.toList}"
  for (o, ns) in hits.toList do
    let mut parts : Array String := #[]
    for n in ns do
      let ax ← liftCoreM <| Lean.collectAxioms n
      parts := parts.push s!"{n} {if ax.contains ``sorryAx then "(sorry)" else "(no sorry)"}"
    logInfo m!"DUP {o}: {", ".intercalate parts.toList}"
  for (n, _) in ours do
    let ax ← liftCoreM <| Lean.collectAxioms n
    logInfo m!"AX {n}: {ax.toList}"

#tie_dups
