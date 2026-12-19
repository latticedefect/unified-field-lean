import Vendor.Whole.Dec19.MordellWeil.RankDoor
-- Quick test: the names this folder's modules declare, to compare with the tree's indexes for clashes.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      if (`Vendor.Whole.Dec19.MordellWeil).isPrefixOf m && !n.isInternalDetail then IO.println n
    | none => pure ()
