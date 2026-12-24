import Vendor.Whole.Dec12.OpenaiErh.AlpoLevel
import Vendor.Whole.Dec12.OpenaiErh.GmJoin
import Vendor.Whole.Dec19.MordellWeil.RankDoor
import Vendor.Whole.Dec19.MordellWeil.Stoll.Mathlib.FractionalIdeal
import Vendor.Whole.Dec19.MordellWeil.Stoll.Mathlib.SIntegers
import Vendor.Whole.Dec19.MordellWeil.Stoll.Mathlib.SelmerGroup
import Vendor.Whole.Dec19.MordellWeil.Stoll.MordellWeil
import Vendor.Whole.Dec19.MordellWeil.Stoll.WeakMordellWeil
import Vendor.Whole.Dec20.BsdRank.RankEquality
import Vendor.Whole.Nov20.ScratchAlpoSkeleton.n4_one_gz
open Lean in
run_meta do
  let env ← getEnv
  let mods := env.header.moduleNames
  let watch : List Name := [`Vendor.Whole.Dec12.OpenaiErh.AlpoLevel,`Vendor.Whole.Dec12.OpenaiErh.GmJoin,`Vendor.Whole.Dec19.MordellWeil.RankDoor,`Vendor.Whole.Dec19.MordellWeil.Stoll.Mathlib.FractionalIdeal,`Vendor.Whole.Dec19.MordellWeil.Stoll.Mathlib.SIntegers,`Vendor.Whole.Dec19.MordellWeil.Stoll.Mathlib.SelmerGroup,`Vendor.Whole.Dec19.MordellWeil.Stoll.MordellWeil,`Vendor.Whole.Dec19.MordellWeil.Stoll.WeakMordellWeil,`Vendor.Whole.Dec20.BsdRank.RankEquality,`Vendor.Whole.Nov20.ScratchAlpoSkeleton.n4_one_gz]
  let mut out : Array String := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if watch.contains mods[idx.toNat]! then
        if !n.isInternal then out := out.push s!"{n} {mods[idx.toNat]!}"
  IO.FS.writeFile "/private/tmp/claude-501/s/353932064416/scratchpad/side_a.txt" ("\n".intercalate out.toList ++ "\n")
