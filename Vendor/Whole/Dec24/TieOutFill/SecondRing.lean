import Vendor.Whole.Dec24.TieOutFill.Fill
import Vendor.Whole.Nov03.Stitches
import Theorems.Thm_RH_Companion_companionUnitary_of
import Vendor.Whole.Nov03.FoldDoor.FoldDoor
import Vendor.Nov01.WeilBridge
import Vendor.Whole.Nov15.PhotonFreeDoor

/-!
# The second ring: the statements that take what the roots prove

`RH.RootFill` proves photon-free positivity, the fold step and the Ramanujan bound from the roots, and `stability` is Weil's
stability from the leaf. Each statement below takes one of them as a hypothesis; `tie_fill` supplies it (the copies of
`RamanujanBound` in `RH.Plans.Stitches` are matched to `RH.Companion`'s by definitional equality).

* The Weil triangle (Minkowski for `√W` on photon-free windows) and the unitarity of the Hecke companion, in
  `RH.Plans.Stitches` and in `RH.Companion`.
* The fold step pointwise (`RH.FoldDoor`).
* The Weil-parity form of a window's self-convolution is nonnegative (`RH.ConnectLeeYang`).
* Minus the far pairing of a bump with its shift is at most the mean of the two self-pairings (`RH.OneSided`).

Left out: `RH.YMPositivity.nnKernel_of_stability` with `stability` supplied states what `YMPositivity.weilKernel_nnKernel`
(`Iffs`) states, and `RH.Plans.FillM3M7.companionUnitary_iff_mathlibRH` read off the root is in `FromTieOut`.
-/

namespace RH.TieOutFill

/-! ## The Weil triangle and the Hecke companion (`RH.Plans.Stitches`, `RH.Companion`) -/

tie_fill RH.Plans.Stitches.weilTriangle_of_pf as Plans.Stitches.weilTriangle
tie_fill RH.Plans.Stitches.companionUnitary_of_pf_ramanujan as Plans.Stitches.companionUnitary

/-- The Hecke companion is unitary (`RH.Companion.CompanionUnitary`). On the proof path: `RH.Companion.companionUnitary_of`
with photon-free positivity and the Ramanujan bound from the root, and the Weil triangle from photon-free positivity. -/
theorem Companion.companionUnitary : RH.Companion.CompanionUnitary :=
  RH.Companion.companionUnitary_of RH.RootFill.GrossKeatingHeight.photonFree
    RH.RootFill.HeatRamanujan.ramanujanBound Plans.Stitches.weilTriangle

/-! ## The fold step pointwise (`RH.FoldDoor`) -/

tie_fill RH.FoldDoor.foldStepPointwise_of_foldStep as FoldDoor.foldStepPointwise

/-! ## Weil positivity in Weil parity and on far pairings -/

tie_fill RH.ConnectLeeYang.weil_conv_nonneg_of_stability as ConnectLeeYang.weil_conv_nonneg
tie_fill RH.OneSided.neg_weilSB_le_of_photonFree as OneSided.neg_weilSB_le

end RH.TieOutFill
