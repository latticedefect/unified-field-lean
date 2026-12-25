import Vendor.Whole.Dec25.SpectralWeight.DoublingDefect
import Vendor.Whole.Dec25.SpectralWeight.WilsonInfluence

/-!
# `SmallBox 2 β` for `0 ≤ β ≤ 1/8`

`smallBox_of_infl` (`DoublingDefect.lean`) at the influence of Wilson's plaquette on `SU(2)` (`wilson_infl`,
`WilsonInfluence.lean`). The converse road, `RH.OneBox.uniformGap_of_smallBox`, gives the uniform gap again on this range.
-/

set_option autoImplicit false

namespace RH.SpectralWeight

/-- **`SmallBox 2 β` for `0 ≤ β ≤ 1/8`.** -/
theorem smallBox_two_eighth {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 8) : RH.OneBox.SmallBox 2 β :=
  smallBox_of_infl hβ (wilson_infl hβ) (wilson_infl_eighth hβ h)

end RH.SpectralWeight

#print axioms RH.SpectralWeight.smallBox_two_eighth
