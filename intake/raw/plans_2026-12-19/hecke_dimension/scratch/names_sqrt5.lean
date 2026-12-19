import Vendor.Whole.Dec19.HeckeDimension.WidthSqrtFive
-- Quick test: the names the three new modules declare, to compare with the tree's indexes for clashes.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      if (m == `Vendor.Whole.Dec19.HeckeDimension.WidthSqrtFive || (`Vendor.Whole.Nov12.P2Theta).isPrefixOf m) && !n.isInternalDetail then IO.println n
    | none => pure ()
