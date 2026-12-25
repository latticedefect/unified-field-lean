import Vendor.Whole.Dec22.HartnollAdelic.SchwarzschildSupersingular
import Vendor.Whole.Dec25.CongruentNumbers.SevenModEight
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDProof
import OAI.NumberTheory.BSD.RADCOM.EC.Defs

/-!
# The Schwarzschild epoch's curve is the congruent-number curve, and the curve OpenAI carries beside every `E`

A join between three bodies of work (`dag/plans/2026-12-25_big_picture.md` §5, C5 and C6).

* Gravity: each epoch `u` of the BKL map has a Legendre curve `y² = x(x − 1)(x + u)` (`RH.BilliardBound.kasner_cubic`); the
  Schwarzschild epoch `u = 1` has `y² = x³ − x`, the Frey curve `E_{1,1}` (`RH.BilliardBound.schwarzschild_curve`).
* Congruent numbers: `RH.CongruentNumber.cn d` is `y² = x³ − d²x`; `cn 1` has rank `0` (`finrank_cn_one`), and its twists by the
  squarefree `n ≡ 5, 7 mod 8` have points of infinite order (`isCongruent_of_mod_eight_eq_five`, `_seven`).
* OpenAI's rank proof: the auxiliary curve `M` (`OAI.NumberTheory.BSD.RADCOM.Curve.aux`), carried beside every `E` in every
  division tower of the lower half, is `y² = x³ − x`.

They are one curve.

* `freyAB_self_eq_cn`: the congruent-number curve of `d` is the Frey curve `E_{d,d}`.
* **`schwarzschild_epoch_eq_cn_one`**, `schwarzschild_frey_eq_cn_one`, **`aux_weier_eq_cn_one`**: the three names of `y² = x³ − x`.
* **`schwarzschild_epoch_rank_zero`**, `schwarzschild_epoch_order_zero`: the Schwarzschild epoch has rank `0`, and its
  `L`-function does not vanish at `1`.
* **`epoch_order_eq_rank`**: for every rational epoch `u ≠ 0, −1` the order at `1` of the `L`-function of the epoch's curve is
  the rank of its rational points (`RH.DensityFunctional.order_curveL_eq_finrank`, from the rank statement of BSD).
-/

set_option autoImplicit false

namespace RH.PictureJoins

open RH.FreyStitch RH.CongruentNumber

/-- **The congruent-number curve of `d` is the Frey curve `E_{d,d}`.** -/
theorem freyAB_self_eq_cn (d : ℤ) : freyAB (d : ℚ) d = cn d := by
  simp only [freyAB, cn]
  congr 1 <;> ring

/-- The Frey curve `E_{1,1}` is the congruent-number curve of `1`. -/
theorem schwarzschild_frey_eq_cn_one : freyAB (1 : ℚ) 1 = cn 1 := by
  simpa using freyAB_self_eq_cn 1

/-- **The Schwarzschild epoch's curve is the congruent-number curve of `1`**, `y² = x³ − x`. -/
theorem schwarzschild_epoch_eq_cn_one :
    RH.CMCorners.legendreCurve (-1 : ℚ) = cn 1 ∧ WeierstrassCurve.legendreCurve (-1 : ℚ) = cn 1 := by
  refine ⟨?_, ?_⟩
  · rw [(RH.BilliardBound.schwarzschild_curve (K := ℚ)).1, schwarzschild_frey_eq_cn_one]
  · rw [(RH.BilliardBound.schwarzschild_curve (K := ℚ)).2, schwarzschild_frey_eq_cn_one]

/-- **OpenAI's auxiliary curve `M` of the rank proof is the Schwarzschild epoch's curve.** -/
theorem aux_weier_eq_cn_one : OAI.NumberTheory.BSD.RADCOM.Curve.aux.weier ℚ = cn 1 := by
  ext <;> simp [OAI.NumberTheory.BSD.RADCOM.Curve.weier, OAI.NumberTheory.BSD.RADCOM.Curve.integral,
    OAI.NumberTheory.BSD.RADCOM.Curve.aux, cn]

/-- **The Schwarzschild epoch has rank `0` over `ℚ`.** -/
theorem schwarzschild_epoch_rank_zero :
    Module.finrank ℤ (RH.CMCorners.legendreCurve (-1 : ℚ)).toAffine.Point = 0 := by
  rw [schwarzschild_epoch_eq_cn_one.1]
  exact finrank_cn_one

/-- **The `L`-function of the Schwarzschild epoch's curve does not vanish at `1`**: its order there is `0`. -/
theorem schwarzschild_epoch_order_zero :
    haveI : (cn 1).IsElliptic := cn_isElliptic one_ne_zero
    analyticOrderNatAt (RH.DensityFunctional.curveL (cn 1)) 1 = 0 := by
  have : (cn 1).IsElliptic := cn_isElliptic one_ne_zero
  rw [RH.DensityFunctional.order_curveL_eq_finrank, finrank_cn_one]

/-- The curve of a rational epoch `u ≠ 0, −1` is elliptic. -/
theorem epoch_isElliptic {u : ℚ} (h0 : u ≠ 0) (h1 : u ≠ -1) : (RH.CMCorners.legendreCurve (-u)).IsElliptic :=
  RH.CMCorners.legendreCurve_isElliptic two_ne_zero (neg_ne_zero.2 h0) (fun h => h1 (by linarith))

/-- **A rank for every rational epoch.** For rational `u ≠ 0, −1` the order at `1` of the `L`-function of the epoch's curve
`y² = x(x − 1)(x + u)` is the rank of its rational points. -/
theorem epoch_order_eq_rank {u : ℚ} (h0 : u ≠ 0) (h1 : u ≠ -1) :
    ∃ _ : (RH.CMCorners.legendreCurve (-u)).IsElliptic,
      analyticOrderNatAt (RH.DensityFunctional.curveL (RH.CMCorners.legendreCurve (-u))) 1 =
        Module.finrank ℤ (RH.CMCorners.legendreCurve (-u)).toAffine.Point :=
  ⟨epoch_isElliptic h0 h1, by
    have := epoch_isElliptic h0 h1
    exact RH.DensityFunctional.order_curveL_eq_finrank _⟩

end RH.PictureJoins
