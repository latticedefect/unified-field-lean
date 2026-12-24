import Vendor.Whole.Dec18.SethWilsonNotes.MigdalJoin
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.MeasurePos

/-!
# Seth's Weyl and Villain coefficients are the Haar character coefficients

`YMCentre.Compactified.charCoeff f n = (2/π) ∫₀^π f(φ) sin(nφ) sin φ dφ` is Seth's Weyl character coefficient of a class
function written in the class angle, and `sliceCoeff` the cosine coefficient on the Cartan slice.

* **`integral_classAngle_chiK`**: for continuous `f`, `∫ f(φ(U)) χ_k(U) dU = charCoeff f (k + 1)` on `sunHaar 2`, `φ` the
  class angle (Weyl's class formula `YMCentre.Toy2D.weyl_class_native`, with `U_k(cos θ) sin θ = sin((k + 1)θ)`).
* **`aW_eq_charCoeff`**: the Wilson coefficient `aW β k = ∫ e^{β ½ Re tr U} χ_k(U) dU` is `charCoeff (e^{β cos ·}) (k + 1)`.
* **`eav_charCoeff`**: the Eigen-Angle Villain weight's Haar coefficient is `charCoeff (villain b) (k + 1)`.
* `aW_eq_slice`, `eav_slice`: with Seth's Theorem B (`charCoeff_eq_sub`) both are differences of slice coefficients,
  `s_k − s_{k+2}`; `sliceCoeff_wilson`: the Wilson slice coefficients are the tree's Bessel integrals, `bJ ν β / π`, so
  `aW β k = (bJ k β − bJ (k + 2) β)/π` (`aW_eq_bessel`).

Why it is here: it joins Seth's compactified (Villain, EAV) coefficients (`YMCentre.Compactified.Basic`) with the Toy2D
and GenusGlue character calculus on the Haar measure (`chiK`, `aW`), and the Wilson slice coefficients with the Bessel
integrals `RH.WilsonBessel.bJ` of the record's Wilson ratios.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeckeCoupling

open Real MeasureTheory StatementsV3
open YMCentre.Compactified (halfReTr classAngle villain eavWeight charCoeff sliceCoeff)

/-- **The Weyl coefficient is the Haar character coefficient**: `∫ f(φ(U)) χ_k(U) dU = charCoeff f (k + 1)`. -/
theorem integral_classAngle_chiK (f : ℝ → ℝ) (hf : Continuous f) (k : ℕ) :
    ∫ U, f (classAngle U) * YMCentre.Toy2D.chiK k U ∂(sunHaar 2) = charCoeff f (k + 1) := by
  have hg : Continuous fun x => f (Real.arccos x) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x :=
    (hf.comp Real.continuous_arccos).mul (Polynomial.Chebyshev.U ℝ (k : ℤ)).continuous
  have h := YMCentre.Toy2D.weyl_class_native _ hg
  show ∫ U, (fun x => f (Real.arccos x) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) (halfReTr U) ∂(sunHaar 2) = _
  rw [h, charCoeff]
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  have hc := RH.WilsonLoops.cu_cos_mul_sin θ k
  rw [RH.MigdalJoin.cu_eq_chebyshevU] at hc
  rw [Real.arccos_cos hθ.1 hθ.2]
  push_cast
  calc f θ * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ ^ 2
      = f θ * ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ) * Real.sin θ := by ring
    _ = f θ * Real.sin (((k : ℝ) + 1) * θ) * Real.sin θ := by rw [hc]

/-- **The Wilson coefficient is Seth's Weyl coefficient of `e^{β cos}`**. -/
theorem aW_eq_charCoeff (β : ℝ) (k : ℕ) :
    YMCentre.Toy2D.aW β k = charCoeff (fun φ => Real.exp (β * Real.cos φ)) (k + 1) := by
  rw [← integral_classAngle_chiK _ (by fun_prop) k, YMCentre.Toy2D.aW]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [YMCentre.Toy2D.plaqWeight, RH.MigdalJoin.cos_classAngle]

/-- **The Eigen-Angle Villain weight's Haar coefficient is Seth's Weyl coefficient of the Villain weight**. -/
theorem eav_charCoeff {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ U, eavWeight b U * YMCentre.Toy2D.chiK k U ∂(sunHaar 2) = charCoeff (villain b) (k + 1) :=
  integral_classAngle_chiK _ (YMCentre.Compactified.villain_continuous hb) k

/-- With Theorem B, the Wilson coefficient is a difference of slice coefficients: `aW β k = s_k − s_{k+2}`. -/
theorem aW_eq_slice (β : ℝ) (k : ℕ) :
    YMCentre.Toy2D.aW β k = sliceCoeff (fun φ => Real.exp (β * Real.cos φ)) k -
      sliceCoeff (fun φ => Real.exp (β * Real.cos φ)) (k + 2) := by
  rw [aW_eq_charCoeff, YMCentre.Compactified.charCoeff_eq_sub _ (by fun_prop) (k + 1) (by omega), Nat.add_sub_cancel]

/-- The same for the Eigen-Angle Villain weight: its Haar coefficient is `s_k − s_{k+2}` of the Villain weight. -/
theorem eav_slice {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ U, eavWeight b U * YMCentre.Toy2D.chiK k U ∂(sunHaar 2) = sliceCoeff (villain b) k - sliceCoeff (villain b) (k + 2) := by
  rw [eav_charCoeff hb, YMCentre.Compactified.charCoeff_eq_sub _ (YMCentre.Compactified.villain_continuous hb) (k + 1)
    (by omega), Nat.add_sub_cancel]

/-- **The Wilson slice coefficients are the tree's Bessel integrals**: `s_ν(e^{β cos}) = bJ ν β / π`. -/
theorem sliceCoeff_wilson (β : ℝ) (ν : ℕ) :
    sliceCoeff (fun φ => Real.exp (β * Real.cos φ)) ν = RH.WilsonBessel.bJ ν β / π := by
  unfold sliceCoeff RH.WilsonBessel.bJ
  ring

/-- `aW β k = (bJ k β − bJ (k + 2) β)/π`. -/
theorem aW_eq_bessel (β : ℝ) (k : ℕ) :
    YMCentre.Toy2D.aW β k = (RH.WilsonBessel.bJ k β - RH.WilsonBessel.bJ (k + 2) β) / π := by
  rw [aW_eq_slice, sliceCoeff_wilson, sliceCoeff_wilson, sub_div]

end RH.HeckeCoupling
