import Vendor.Whole.Dec25.WeakCoupling.MoveRate
import Vendor.Whole.Dec25.SpectralWeight.DoublingDefect

/-!
# What is left of one doubling of scale, and why the cross-ratio route degrades with the side

The input that is left is `RH.WeakCoupling.MoveRateAt ω f N` (`WeakCoupling/MoveRate.lean`): on the slices of side `2m`, a ratio `e^{-δ}` of
two steps of the bond-moved theory (`movedT ω m`) gives the ratio `e^{-f δ/2}` of `transferW ω (2m)`. By `moveRateAt_iff` it **is**
`DoublesEven ω (mkStep ω) f N`, the doubling of scale on even sides: an equivalent form, not a weaker one.

* **`nLinks_eq`**: a slice of side `L` has `3 L³` links.
* **`cross_exponent_eq`**: so the exponent of the cross ratio of `n + 1` steps (`RH.SpectralWeight.cross_ratio`) is
  `144 L³ s c^{-12}/s^{n+1}`. At a fixed number of steps it grows like `L³`: any ratio read off a cross ratio of this kind (Birkhoff's
  `tanh(Δ/4)`, or Doeblin's) tends to `1` as the side grows, and gives no `Doubles`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpectralWeight

open RH.HurwitzGauge

/-- **The links of a slice**: `3 L³`. -/
theorem nLinks_eq (L : ℕ) [NeZero L] : nLinks L = 3 * (L : ℝ) ^ 3 := by
  unfold nLinks
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ]
  push_cast; ring

/-- **The exponent of the cross ratio grows like the volume of a slice.** -/
theorem cross_exponent_eq {N : ℕ} (ω : PlaqWeight N) (L : ℕ) [NeZero L] (s : ℝ) (n : ℕ) :
    nLinks L * theta ω s (n + 1) = 144 * (L : ℝ) ^ 3 * s * (ω.c⁻¹) ^ 12 / s ^ (n + 1) := by
  rw [nLinks_eq]; unfold theta; ring

end RH.SpectralWeight

#print axioms RH.SpectralWeight.nLinks_eq
#print axioms RH.SpectralWeight.cross_exponent_eq
