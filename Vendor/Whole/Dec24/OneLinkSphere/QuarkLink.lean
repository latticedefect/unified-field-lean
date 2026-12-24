import Vendor.Whole.Dec24.OneLinkSphere.FluxSectors
import Vendor.Whole.Dec24.OneLinkSphere.RotorSphere
import Vendor.Whole.Dec24.ColourLattice.Centre

/-!
# The quark of SU(2) on the one link, and the one centre

* `quark_two_char`: the character of the defining flux `RH.ColourGlue.quark 2` is the spin-½ character
  `YMCentre.Toy2D.chiK 1`; `quark_two_bar`: the antiquark of `SU(2)` has the same character.
* `act_linkKer_quark`: the quark's character is an eigenfunction of the one-link kernel with eigenvalue `κ₁ Z_β`, the
  value whose ratio to `Z_β` is the exact gap `linkKer_hasRatio_exact`.
* `exp_neg_plaq_two`: the Wilson weight `exp(−β plaq 2 g)` of `RH.TransferOperator` is `e^{−β}` times
  `YMCentre.Toy2D.plaqWeight β g`.
* `linkTwist_centre`, `linkTwist_oneBox`: the twist of the sphere's flux sectors is multiplication by the colour centre
  `RH.ColourGlue.centre 2`, which is the box twist `RH.OneBox.negOne` of the four-dimensional box.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLinkSphere

open MeasureTheory StatementsV3 YMCentre.Toy2D

/-- **The quark of `SU(2)` is the spin-½ character**: `(RH.ColourGlue.quark 2).char U = χ₁(U)`.

On the path: the `SU(N)` colour fluxes of `RH.ColourGlue` and the `SU(2)` characters of `YMCentre.Toy2D`, on which
the one-link operator, the sphere and the flux sectors are written, agree at `N = 2`. -/
theorem quark_two_char (U : SUN 2) : (RH.ColourGlue.quark 2).char U = ((chiK 1 U : ℝ) : ℂ) := by
  rw [RH.ColourGlue.char_quark]
  have h1 : chiK 1 U = 2 * YMCentre.Compactified.halfReTr U := by
    rw [← two_halfReTr_mul_chiK_zero, chiK_zero, mul_one]
  apply Complex.ext
  · rw [h1, Complex.ofReal_re, YMCentre.Compactified.halfReTr]
    ring
  · rw [Complex.ofReal_im, YMIRBasin.ConcreteHaar.im_trace]

/-- **The antiquark of `SU(2)` has the quark's character**: `(quark 2).bar.char U = (quark 2).char U`.

On the path: at `N = 2` the flux and its opposite of `RH.ColourGlue` are one character `χ₁`. -/
theorem quark_two_bar (U : SUN 2) : (RH.ColourGlue.quark 2).bar.char U = (RH.ColourGlue.quark 2).char U := by
  rw [RH.ColourGlue.Flux.char_bar, quark_two_char, quark_two_char, chiK_inv]

/-- **The quark is an eigenfunction of the one-link kernel**: `∫ K(x, y) χ_quark(y) dy = κ₁ Z_β χ_quark(x)`, for every
`β`.

On the path: the colour flux `RH.ColourGlue.quark 2` is the eigenvector of the one-link transfer operator whose eigenvalue
`κ₁ Z_β` sets the exact ratio `ĉ₁` of `linkKer_hasRatio_exact`. -/
theorem act_linkKer_quark (β : ℝ) (x : SUN 2) :
    ∫ y, (linkKer β (x, y) : ℂ) * (RH.ColourGlue.quark 2).char y ∂sunHaar 2 =
      ((kappa β 1 * Zβ β : ℝ) : ℂ) * (RH.ColourGlue.quark 2).char x := by
  have h : ∫ y, linkKer β (x, y) * chiK 1 y ∂sunHaar 2 = kappa β 1 * Zβ β * chiK 1 x := by
    have h0 := congrArg (fun f : C(SUN 2, ℝ) => f x) (act_linkKer_chiC β 1)
    simp only [RH.TransferOperator.act_apply, ContinuousMap.smul_apply, smul_eq_mul] at h0
    exact h0
  simp only [quark_two_char, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, h]

/-- **The Wilson weight of `RH.TransferOperator` at `N = 2`**: `exp(−β plaq 2 g) = e^{−β} w_β(g)`.

On the path: the four-dimensional kernels of `RH.TransferOperator` and the two-dimensional weight
`YMCentre.Toy2D.plaqWeight` of the one-link kernel differ by the constant `e^{−β}` per plaquette. -/
theorem exp_neg_plaq_two (β : ℝ) (g : SUN 2) :
    Real.exp (-(β * RH.TransferOperator.plaq 2 g)) = Real.exp (-β) * plaqWeight β g := by
  rw [RH.RotorLeeYang.plaq_eq, plaqWeight, ← Real.exp_add]
  congr 1
  ring

/-- **The twist of the sphere is the colour centre**: `κ x = centre 2 · x`.

On the path: the 't Hooft-twisted sphere `genusZ β 0 n 1` (`linkTwist_tw`) is twisted by the centre of
`RH.ColourGlue`. -/
theorem linkTwist_centre (β : ℝ) (x : SUN 2) : (linkTwist β).κ x = RH.ColourGlue.centre 2 * x := by
  rw [linkTwist_apply, RH.ColourLattice.concreteHaar_negOne_eq_centre]

/-- **The twist of the sphere is the box twist**: `κ x = RH.OneBox.negOne · x`.

On the path: the flux sectors of the sphere (`sphere_sec_eq`) and of the four-dimensional box of `RH.OneBox` are
sectors of one element. -/
theorem linkTwist_oneBox (β : ℝ) (x : SUN 2) : (linkTwist β).κ x = RH.OneBox.negOne * x := by
  rw [linkTwist_centre, RH.ColourLattice.oneBox_negOne_eq_centre]

end RH.OneLinkSphere
