import Vendor.Whole.Dec24.PackingJoins.PackingConstant
import Vendor.Whole.Dec24.PackingJoins.KissingTwentyFour
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MainTheorem
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Scaled
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.RealValued
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Zero
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.MagicFunction.F.Laplace.Apply
import Vendor.Whole.Dec14.LeechLattice.SP.ForMathlib.FourierLinearEquiv

/-!
# The densest packing in dimension 24 is the Leech lattice, at `π¹²/12!`, in OpenAI's constants

What the Lean states.

* The constants. **`spherePackingConstant_twentyFour`**: OpenAI's root `SpherePackingConstant 24` is
  `ENNReal.ofReal π ^ 12 / 12!`. **`packingConstant_twentyFour`**: MetricCodes' `SpherePacking.packingConstant 24` is
  the same number. `periodicSpherePackingConstant_twentyFour`: OpenAI's root `PeriodicSpherePackingConstant 24` is the
  same number. Each comes from Math Inc's `SPPort.SpherePacking.Dim24.SpherePackingConstant_eq_leech_density`
  (`SPPort.SpherePackingConstant 24` is the density of `SPPort.SpherePacking.Dim24.LeechPacking`) and
  `SPPort.SpherePacking.Dim24.LeechPacking_density` (that density is `π¹²/12!`), through the equalities of the constants
  in `PackingConstant.lean`. `leechPacking_eq_dim24`: the `leechPacking` of `PackingConstant.lean` is Math Inc's
  `LeechPacking`. `leech_upperPackingDensity_eq_spherePackingConstant`: read in OpenAI's copy, the Leech packing has
  density `SpherePackingConstant 24`.
* Uniqueness. **`isometricToScaledLeech_of_density_eq`**: an OpenAI periodic packing of `ℝ²⁴` whose upper density is
  `SpherePackingConstant 24` is, read in Math Inc's copy, isometric to a scaled copy of the Leech packing (the second
  half of Math Inc's `SPPort.SpherePacking.Dim24.MainTheorem`).
* The magic function. **`scaledFAdmissible`**: Math Inc's `SPPort.SpherePacking.Dim24.scaledF`, the dimension-24 magic
  function `f` (`(-πi/113218560) a − (i/(262080 π)) b`) precomposed with `x ↦ 2x`, is an admissible function of
  OpenAI's Cohn–Elkies program, `CohnElkies.Admissible 24`. `fourier_scaledF`: its Fourier transform is
  `2⁻²⁴ · 𝓕 f (x/2)` (Math Inc's `fourier_comp_linearEquiv`); `fourier_scaledF_zero`: at `0` it is `2⁻²⁴`.
  **`quotient_scaledFAdmissible`**: its quotient `f(0) / 𝓕f(0)` is `2²⁴`.
* The linear program. `unitBallVolume_twentyFour`: `unitBallVolume 24 = π¹²/12!`. **`linearProgram_twentyFour`**:
  OpenAI's Cohn–Elkies bound in dimension 24 is exact, `CohnElkies.linearProgram 24 = π¹²/12!`. The upper bound is the
  magic function (`π¹²/12! / 2²⁴ · 2²⁴`); the lower bound is `leech_density_le_linearProgram` (OpenAI's inequality
  `SpherePackingConstant ≤ linearProgram` at the Leech packing). `sInf_quotientSet_twentyFour`,
  `isLeast_quotientSet_twentyFour`: the infimum of the quotients is `2²⁴` and the magic function attains it.
  `ofReal_linearProgram_twentyFour`, `leechPacking_density_eq_linearProgram`: the linear program is the packing
  constant and the density of the Leech packing.
* The contact points. **`leechPacking_contact_points`**: the centers of Math Inc's Leech packing at distance
  `separation = 2` from the center `0` are the vectors of norm `2` of the tree's `RH.LeechLattice.Λ`, which is Math
  Inc's `LeechLattice`. `leechPacking_contact_points_ncard`: there are 196560 of them (`RH.LeechLattice.leech_shell_two`,
  the count of `leechMin` through the Golay code). **`leechPacking_contact_points_ncard_eq_kissingNumber`**: their number
  is OpenAI's `SpherePacking.kissingNumber 24` (`kissingNumber_twentyFour`).
  `leechPacking_contact_points_ncard_eq_theta_coeff`: it is the `q²` coefficient of the tree's Leech theta series
  `RH.LeechLock.ThetaLeech` (`RH.LeechLattice.theta_coeff_two`).

What it joins. OpenAI's packing constant and Cohn–Elkies linear program (openai/ten-proofs), Math Inc's formal proof of
the optimality and uniqueness of the Leech packing (the `SPPort` port of the dimension-24 closure of
math-inc/Sphere-Packing-Lean, from the lean_clean thesis copy), and the tree's Leech lattice (`RH.LeechLattice`, built
on Math Inc's lattice, with its shortest vectors counted through the Golay code and its theta series
`E₁₂ − (65520/691)Δ`) are one: the densest packing in dimension 24 is the Leech lattice, at `π¹²/12!`, OpenAI's
linear-programming bound meets it through the magic function of dimension 24, any periodic packing that reaches it is a
scaled Leech packing, and the 196560 balls that touch one ball are the second shell of the tree's Leech lattice, the
kissing number and the `q²` coefficient of its theta series. With `Viazovska.lean` this is dimension 8 and 24 alike.

Names. OpenAI's root constants are written with `_root_.`, Math Inc's names with `SPPort.`; `SPPort` is not opened.
-/

namespace RH.PackingJoins

open scoped FourierTransform SchwartzMap ENNReal

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-! ## The constants in dimension 24 -/

/-- The `leechPacking` of `PackingConstant.lean` is Math Inc's `SPPort.SpherePacking.Dim24.LeechPacking`. -/
theorem leechPacking_eq_dim24 : leechPacking = SPPort.SpherePacking.Dim24.LeechPacking := rfl

/-- **OpenAI's sphere packing constant in dimension 24**: `SpherePackingConstant 24 = π¹²/12!` (from Math Inc's
`SpherePackingConstant_eq_leech_density` and `LeechPacking_density`). -/
theorem spherePackingConstant_twentyFour :
    _root_.SpherePackingConstant 24 = ENNReal.ofReal Real.pi ^ 12 / (Nat.factorial 12) := by
  rw [← spPort_spherePackingConstant_eq, SPPort.SpherePacking.Dim24.SpherePackingConstant_eq_leech_density,
    SPPort.SpherePacking.Dim24.LeechPacking_density]

/-- **MetricCodes' packing constant in dimension 24**: `SpherePacking.packingConstant 24 = π¹²/12!`. -/
theorem packingConstant_twentyFour :
    SpherePacking.packingConstant 24 = ENNReal.ofReal Real.pi ^ 12 / (Nat.factorial 12) := by
  rw [← spPort_spherePackingConstant_eq_packingConstant,
    SPPort.SpherePacking.Dim24.SpherePackingConstant_eq_leech_density, SPPort.SpherePacking.Dim24.LeechPacking_density]

/-- OpenAI's periodic sphere packing constant in dimension 24 is `π¹²/12!`: the Leech packing is periodic, and the
periodic constant is at most the constant. -/
theorem periodicSpherePackingConstant_twentyFour :
    _root_.PeriodicSpherePackingConstant 24 = ENNReal.ofReal Real.pi ^ 12 / (Nat.factorial 12) := by
  rw [← spPort_periodicSpherePackingConstant_eq, ← SPPort.SpherePacking.Dim24.LeechPacking_density]
  refine le_antisymm ?_ ?_
  · rw [← SPPort.SpherePacking.Dim24.SpherePackingConstant_eq_leech_density]
    exact spPort_periodicSpherePackingConstant_le 24
  · exact le_iSup (fun S : SPPort.PeriodicSpherePacking 24 => S.density) SPPort.SpherePacking.Dim24.LeechPacking

/-- The Leech packing read in OpenAI's copy has density `SpherePackingConstant 24`: it is a densest packing. -/
theorem leech_upperPackingDensity_eq_spherePackingConstant :
    (ofSPPortPeriodic leechPacking).upperPackingDensity = _root_.SpherePackingConstant 24 := by
  rw [ofSPPortPeriodic_leechPacking_upperPackingDensity, spherePackingConstant_twentyFour]

/-! ## Uniqueness -/

/-- **Uniqueness of the densest periodic packing in dimension 24**: an OpenAI periodic packing of `ℝ²⁴` with upper
density `SpherePackingConstant 24` is, in Math Inc's copy, isometric to a scaled Leech packing. -/
theorem isometricToScaledLeech_of_density_eq (S : _root_.PeriodicSpherePacking 24)
    (hS : S.upperPackingDensity = _root_.SpherePackingConstant 24) :
    SPPort.SpherePacking.Dim24.IsometricToScaledLeech (toSPPortPeriodic S) := by
  refine SPPort.SpherePacking.Dim24.MainTheorem.2 (toSPPortPeriodic S) ?_
  rw [toSPPortPeriodic_density, hS, ← spPort_spherePackingConstant_eq]
  exact SPPort.SpherePacking.Dim24.MainTheorem.1

/-! ## The magic function of dimension 24 is admissible for OpenAI's Cohn–Elkies program -/

/-- The scaling `x ↦ 2 • x` of `ℝ²⁴`, the one in Math Inc's `scaledF`. -/
noncomputable def twoScale : ℝ²⁴ ≃ₗ[ℝ] ℝ²⁴ :=
  LinearEquiv.smulOfNeZero (K := ℝ) (M := ℝ²⁴) (2 : ℝ) two_ne_zero

/-- `scaledF x = f (2 • x)`. -/
theorem scaledF_apply (x : ℝ²⁴) :
    SPPort.SpherePacking.Dim24.scaledF x = SPPort.SpherePacking.Dim24.f ((2 : ℝ) • x) := by
  simp [SPPort.SpherePacking.Dim24.scaledF]

/-- The determinant of `twoScale` is `2²⁴`. -/
theorem abs_det_twoScale : |LinearMap.det (twoScale : ℝ²⁴ →ₗ[ℝ] ℝ²⁴)| = (2 : ℝ) ^ 24 := by
  have hA : (twoScale : ℝ²⁴ →ₗ[ℝ] ℝ²⁴) = (2 : ℝ) • (LinearMap.id : ℝ²⁴ →ₗ[ℝ] ℝ²⁴) := by
    ext x
    simp [twoScale]
  rw [hA, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace, Fintype.card_fin]
  exact abs_of_nonneg (by positivity)

/-- The Fourier transform of `scaledF` is `2⁻²⁴ · 𝓕 f` at the image of `y` under the adjoint of `twoScale⁻¹`
(Math Inc's `fourier_comp_linearEquiv`). -/
theorem fourier_scaledF (y : ℝ²⁴) :
    𝓕 (⇑SPPort.SpherePacking.Dim24.scaledF) y =
      (|LinearMap.det (twoScale : ℝ²⁴ →ₗ[ℝ] ℝ²⁴)|)⁻¹ •
        𝓕 (⇑SPPort.SpherePacking.Dim24.f) (((twoScale.symm : ℝ²⁴ ≃ₗ[ℝ] ℝ²⁴).toLinearMap).adjoint y) := by
  have h := SPPort.SpherePacking.ForMathlib.Fourier.fourier_comp_linearEquiv (A := twoScale)
    (f := ⇑SPPort.SpherePacking.Dim24.f) (w := y)
  have hfun : (fun x : ℝ²⁴ => SPPort.SpherePacking.Dim24.f (twoScale x)) =
      ⇑SPPort.SpherePacking.Dim24.scaledF := rfl
  rw [hfun] at h
  exact h

/-- The Fourier transform of `scaledF` at `0` is `2⁻²⁴`. -/
theorem fourier_scaledF_zero :
    𝓕 (⇑SPPort.SpherePacking.Dim24.scaledF) (0 : ℝ²⁴) = ((((2 : ℝ) ^ 24)⁻¹ : ℝ) : ℂ) := by
  rw [fourier_scaledF, map_zero, abs_det_twoScale]
  have h0 : 𝓕 (⇑SPPort.SpherePacking.Dim24.f) (0 : ℝ²⁴) = 1 := SPPort.SpherePacking.Dim24.fourier_f_zero
  rw [h0, Complex.real_smul, mul_one]

/-- `scaledF` is real-valued in OpenAI's sense. -/
theorem scaledF_isRealValued : CohnElkies.IsRealValued SPPort.SpherePacking.Dim24.scaledF := by
  intro x
  rw [scaledF_apply, ← SPPort.SpherePacking.Dim24.f_real, Complex.ofReal_im]

/-- `scaledF` is radial in OpenAI's sense: `f` is a function of `‖x‖²` (Math Inc's `f_apply`). -/
theorem scaledF_radial : CohnElkies.IsRadial SPPort.SpherePacking.Dim24.scaledF := by
  intro x y hxy
  rw [scaledF_apply, scaledF_apply, SPPort.SpherePacking.Dim24.LaplaceTmp.LaplaceApply.f_apply,
    SPPort.SpherePacking.Dim24.LaplaceTmp.LaplaceApply.f_apply, norm_smul, norm_smul, hxy]

/-- The Fourier transform of `scaledF` is real-valued in OpenAI's sense (from Math Inc's `f_real_fourier`). -/
theorem fourier_scaledF_isRealValued :
    CohnElkies.IsRealValued (𝓕 SPPort.SpherePacking.Dim24.scaledF) := by
  intro y
  rw [SchwartzMap.fourier_coe, fourier_scaledF, Complex.smul_im]
  have hf := SPPort.SpherePacking.Dim24.f_real_fourier
    (((twoScale.symm : ℝ²⁴ ≃ₗ[ℝ] ℝ²⁴).toLinearMap).adjoint y)
  have him : (𝓕 (⇑SPPort.SpherePacking.Dim24.f)
      (((twoScale.symm : ℝ²⁴ ≃ₗ[ℝ] ℝ²⁴).toLinearMap).adjoint y)).im = 0 := by
    rw [show 𝓕 (⇑SPPort.SpherePacking.Dim24.f) (((twoScale.symm : ℝ²⁴ ≃ₗ[ℝ] ℝ²⁴).toLinearMap).adjoint y) =
      FourierTransform.fourierCLE ℂ (SchwartzMap ℝ²⁴ ℂ) SPPort.SpherePacking.Dim24.f
        (((twoScale.symm : ℝ²⁴ ≃ₗ[ℝ] ℝ²⁴).toLinearMap).adjoint y) from rfl, ← hf, Complex.ofReal_im]
  rw [him, smul_zero]

/-- **The magic function of dimension 24 as an admissible function of OpenAI's Cohn–Elkies program**: real, radial,
with real nonnegative Fourier transform, `𝓕f(0) = 2⁻²⁴ > 0`, and `f(x) ≤ 0` for `‖x‖ ≥ 1`. -/
noncomputable def scaledFAdmissible : CohnElkies.Admissible 24 where
  function := SPPort.SpherePacking.Dim24.scaledF
  real := scaledF_isRealValued
  radial := scaledF_radial
  fourier_real := fourier_scaledF_isRealValued
  fourier_nonneg := fun ξ => SPPort.SpherePacking.Dim24.scaledF_cohnElkies₂ ξ
  fourier_zero_pos := by
    rw [SchwartzMap.fourier_coe, fourier_scaledF_zero, Complex.ofReal_re]
    positivity
  outside_nonpos := fun x hx => SPPort.SpherePacking.Dim24.scaledF_cohnElkies₁ x hx

/-- **The quotient of the magic function is `2²⁴`**: `f(0) / 𝓕f(0) = 1 / 2⁻²⁴`. -/
theorem quotient_scaledFAdmissible : CohnElkies.quotient scaledFAdmissible = (2 : ℝ) ^ 24 := by
  show (SPPort.SpherePacking.Dim24.scaledF 0).re / ((𝓕 SPPort.SpherePacking.Dim24.scaledF) 0).re = (2 : ℝ) ^ 24
  rw [SchwartzMap.fourier_coe, fourier_scaledF_zero, scaledF_apply, smul_zero, SPPort.SpherePacking.Dim24.f_zero,
    Complex.one_re, Complex.ofReal_re, one_div, inv_inv]

/-! ## OpenAI's linear program is exact in dimension 24 -/

/-- The volume of the unit ball of `ℝ²⁴` in OpenAI's formula: `unitBallVolume 24 = π¹²/12!`. -/
theorem unitBallVolume_twentyFour :
    CohnElkies.unitBallVolume 24 = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
  rw [show (24 : ℕ) = 2 * 12 from rfl, CohnElkies.unitBallVolume_even 12]

/-- The infimum of OpenAI's quotients in dimension 24 is at most `2²⁴`, the quotient of the magic function. -/
theorem sInf_quotientSet_twentyFour_le : sInf (CohnElkies.quotientSet 24) ≤ (2 : ℝ) ^ 24 := by
  rw [← quotient_scaledFAdmissible]
  exact csInf_le (CohnElkies.quotientSet_bddBelow 24) ⟨scaledFAdmissible, rfl⟩

/-- The magic function bounds OpenAI's linear program: `linearProgram 24 ≤ π¹²/12! / 2²⁴ · 2²⁴ = π¹²/12!`. -/
theorem linearProgram_twentyFour_le :
    CohnElkies.linearProgram 24 ≤ Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
  have h := sInf_quotientSet_twentyFour_le
  unfold CohnElkies.linearProgram
  rw [unitBallVolume_twentyFour]
  have hpi : 0 ≤ Real.pi ^ 12 / (Nat.factorial 12 : ℝ) / (2 : ℝ) ^ 24 := by positivity
  calc Real.pi ^ 12 / (Nat.factorial 12 : ℝ) / (2 : ℝ) ^ 24 * sInf (CohnElkies.quotientSet 24)
      ≤ Real.pi ^ 12 / (Nat.factorial 12 : ℝ) / (2 : ℝ) ^ 24 * (2 : ℝ) ^ 24 := mul_le_mul_of_nonneg_left h hpi
    _ = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) := by
      rw [div_mul_cancel₀]
      positivity

/-- **OpenAI's Cohn–Elkies bound is exact in dimension 24**: `linearProgram 24 = π¹²/12!`. -/
theorem linearProgram_twentyFour : CohnElkies.linearProgram 24 = Real.pi ^ 12 / (Nat.factorial 12 : ℝ) :=
  le_antisymm linearProgram_twentyFour_le leech_density_le_linearProgram

/-- The infimum of OpenAI's quotients in dimension 24 is `2²⁴`. -/
theorem sInf_quotientSet_twentyFour : sInf (CohnElkies.quotientSet 24) = (2 : ℝ) ^ 24 := by
  have h := linearProgram_twentyFour
  unfold CohnElkies.linearProgram at h
  rw [unitBallVolume_twentyFour] at h
  have hc : Real.pi ^ 12 / (Nat.factorial 12 : ℝ) / (2 : ℝ) ^ 24 ≠ 0 := by positivity
  have h' : Real.pi ^ 12 / (Nat.factorial 12 : ℝ) / (2 : ℝ) ^ 24 * sInf (CohnElkies.quotientSet 24) =
      Real.pi ^ 12 / (Nat.factorial 12 : ℝ) / (2 : ℝ) ^ 24 * (2 : ℝ) ^ 24 := by
    rw [h, div_mul_cancel₀]
    positivity
  exact mul_left_cancel₀ hc h'

/-- `2²⁴` is the least quotient of OpenAI's program in dimension 24, and the magic function attains it. -/
theorem isLeast_quotientSet_twentyFour : IsLeast (CohnElkies.quotientSet 24) ((2 : ℝ) ^ 24) := by
  refine ⟨⟨scaledFAdmissible, quotient_scaledFAdmissible⟩, fun q hq => ?_⟩
  rw [← sInf_quotientSet_twentyFour]
  exact csInf_le (CohnElkies.quotientSet_bddBelow 24) hq

/-- OpenAI's linear program in dimension 24 is OpenAI's sphere packing constant in dimension 24. -/
theorem ofReal_linearProgram_twentyFour :
    ENNReal.ofReal (CohnElkies.linearProgram 24) = _root_.SpherePackingConstant 24 := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial 12 : ℝ) := by exact_mod_cast Nat.factorial_pos 12
  rw [spherePackingConstant_twentyFour, linearProgram_twentyFour, ENNReal.ofReal_div_of_pos hfac_pos,
    ENNReal.ofReal_pow Real.pi_pos.le, ENNReal.ofReal_natCast]

/-- The density of Math Inc's Leech packing is OpenAI's linear program in dimension 24. -/
theorem leechPacking_density_eq_linearProgram :
    SPPort.SpherePacking.Dim24.LeechPacking.density = ENNReal.ofReal (CohnElkies.linearProgram 24) := by
  rw [ofReal_linearProgram_twentyFour, ← spPort_spherePackingConstant_eq,
    SPPort.SpherePacking.Dim24.SpherePackingConstant_eq_leech_density]

/-! ## The contact points of the Leech packing -/

/-- **The balls touching one ball of the Leech packing**: the centers of Math Inc's Leech packing at distance
`separation = 2` from `0` are the vectors of norm `2` of the tree's `RH.LeechLattice.Λ`. -/
theorem leechPacking_contact_points :
    {v | v ∈ SPPort.SpherePacking.Dim24.LeechPacking.centers ∧
        dist v 0 = SPPort.SpherePacking.Dim24.LeechPacking.separation} =
      {v : ℝ²⁴ | v ∈ RH.LeechLattice.Λ ∧ ‖v‖ ^ 2 = 4} := by
  ext v
  simp only [Set.mem_ofPred_eq, dist_zero_right]
  change v ∈ RH.LeechLattice.Λ ∧ ‖v‖ = 2 ↔ v ∈ RH.LeechLattice.Λ ∧ ‖v‖ ^ 2 = 4
  constructor
  · rintro ⟨hv, h2⟩
    exact ⟨hv, by rw [h2]; norm_num⟩
  · rintro ⟨hv, h4⟩
    refine ⟨hv, ?_⟩
    have h0 := norm_nonneg v
    have hf : (‖v‖ - 2) * (‖v‖ + 2) = 0 := by nlinarith
    rcases mul_eq_zero.1 hf with h | h
    · linarith
    · linarith

/-- The Leech packing has 196560 contact points (`RH.LeechLattice.leech_shell_two`). -/
theorem leechPacking_contact_points_ncard :
    {v | v ∈ SPPort.SpherePacking.Dim24.LeechPacking.centers ∧
        dist v 0 = SPPort.SpherePacking.Dim24.LeechPacking.separation}.ncard = 196560 := by
  rw [leechPacking_contact_points, RH.LeechLattice.leech_shell_two]

/-- **The number of contact points of the Leech packing is OpenAI's kissing number in dimension 24.** -/
theorem leechPacking_contact_points_ncard_eq_kissingNumber :
    ({v | v ∈ SPPort.SpherePacking.Dim24.LeechPacking.centers ∧
        dist v 0 = SPPort.SpherePacking.Dim24.LeechPacking.separation}.ncard : ℕ∞) =
      SpherePacking.kissingNumber 24 := by
  rw [leechPacking_contact_points_ncard, kissingNumber_twentyFour]
  rfl

/-- The number of contact points of the Leech packing is the `q²` coefficient of the tree's Leech theta series
`RH.LeechLock.ThetaLeech` (`RH.LeechLattice.theta_coeff_two`). -/
theorem leechPacking_contact_points_ncard_eq_theta_coeff :
    (UpperHalfPlane.qExpansion 1 RH.LeechLock.ThetaLeech).coeff 2 =
      (({v | v ∈ SPPort.SpherePacking.Dim24.LeechPacking.centers ∧
        dist v 0 = SPPort.SpherePacking.Dim24.LeechPacking.separation}.ncard : ℕ) : ℂ) := by
  rw [leechPacking_contact_points]
  exact RH.LeechLattice.theta_coeff_two

end RH.PackingJoins
