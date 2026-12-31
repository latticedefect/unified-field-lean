import Vendor.Whole.Dec28.WeilDischarge.TauWeil
import Vendor.Whole.Dec28.WeilRoots.WeilRoots

/-!
# CopiesWeil: one definition written in two or three folders

Tom, 2026-12-30: "we have like 2-3 things of math that are the same thing". The Weil body: `RH.WeilDischarge.WeilMultisets` (the AxiomWeil side) and `RH.GLnPolarized.WeilRoots.WeilBody` are one definition. Each `copy_k : @A = @B := rfl` is checked by the kernel, so a theorem about one is a theorem about the other.
-/

namespace RH.TreeStitch.CopiesWeil

/-- `RH.WeilDischarge.WeilMultisets` and `RH.GLnPolarized.WeilRoots.WeilBody` are one definition. -/
theorem copy_1 : @RH.WeilDischarge.WeilMultisets = @RH.GLnPolarized.WeilRoots.WeilBody := rfl

end RH.TreeStitch.CopiesWeil

