import Mathlib
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 8 (September text), §8.5.4: `p₃(T₆) = −168`

Tom, 2027-01-01: "work on the remaining open items". Work list item #128 (last clause).

`T₆ = T₂T₃`, the product of the tree's commuting `B₂(167)`, `B₃(167)` (`t6_comm`). On the constant vector it is `3·4 = 12`;
on the golden plane it is `−1` (`t6_golden`: `λ(−1 − λ) = −λ − λ² = −1` for `λ² + λ − 1 = 0`). So its orbit-b third power sum is
`tr T₆³ − 12³ − 2·(−1)³ = 1558 − 1728 + 2 = −168` (`p3_T6`), the chapter's value, and `168 = |GL(3, 𝔽₂)|`
(`Fano.card_GL32`) up to sign.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Matrix RH.ThesisCh4.HeckeLadder RH.Connect.BrandtCharpoly

theorem t6_comm : brandt167 * B3 = B3 * brandt167 := by decide +kernel

theorem t6_golden : OnGolden (brandt167 * B3) (-1) 0 := by decide +kernel

theorem t6_photon : (brandt167 * B3) *ᵥ (fun _ => (1 : ℤ)) = fun _ => 12 := by decide +kernel

/-- **`p₃(T₆) = −168`.** -/
theorem p3_T6 : ((brandt167 * B3) ^ 3).trace - 12 ^ 3 - 2 * (-1) ^ 3 = -168 := by decide +kernel

end RH.ThesisCh8.Sept
