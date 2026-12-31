import Vendor.Whole.Dec20.BsdRank.RankEquality
import Vendor.Whole.Dec29.FormalConjectures.WeakBSD

/-!
# CopiesBsd: one definition written in two or three folders

Tom, 2026-12-30: "we have like 2-3 things of math that are the same thing". The meromorphic continuation of `L(E, s)`: `RH.BsdRank.HasMeromorphicContinuation` (Dec20) and Formal Conjectures' (Dec29) are one definition. Each `copy_k : @A = @B := rfl` is checked by the kernel, so a theorem about one is a theorem about the other.
-/

namespace RH.TreeStitch.CopiesBsd

/-- `RH.BsdRank.HasMeromorphicContinuation` and `RH.FormalConjectures.FC.BSD.HasseWeil.HasMeromorphicContinuation` are one definition. -/
theorem copy_1 : @RH.BsdRank.HasMeromorphicContinuation = @RH.FormalConjectures.FC.BSD.HasseWeil.HasMeromorphicContinuation := rfl

end RH.TreeStitch.CopiesBsd

