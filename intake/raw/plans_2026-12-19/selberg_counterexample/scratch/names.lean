import Vendor.Whole.Dec19.SelbergCounterexample.SelbergZerosFull
-- Quick test: the names this module declares, to compare with the tree's indexes for clashes.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n, _) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      if m == `Vendor.Whole.Dec19.SelbergCounterexample.SelbergZerosFull && !n.isInternalDetail then IO.println n
    | none => pure ()
