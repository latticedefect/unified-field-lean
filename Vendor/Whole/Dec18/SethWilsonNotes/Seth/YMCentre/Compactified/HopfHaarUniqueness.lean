import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.HopfHaarPolar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# `hopfIntegral` Is the Haar Integral on `SU(2)` (`HopfHaarUniqueness.lean`)

`[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]`

Closes `T8` Scope Note `(S2)` / `(S5)(a)`: for every continuous `f : SUN 2 → ℝ`,
`hopfIntegral f = ∫ U, f U ∂(sunHaar 2)` (`hopfIntegral_eq_integral_sunHaar`).

Route: `hopfMeasure` (push-forward of `cos φ sin φ da db dφ` on `hopfBox` under `hopfParam`)
satisfies `map gaussSU gaussMeasure = ½ • hopfMeasure` (`map_gaussSU_eq`, from
`lintegral_gaussSU`), so it is finite and left invariant (`HopfHaarGauss`); Haar uniqueness on the
compact group (`Measure.isMulInvariant_eq_smul_of_compactSpace`) gives `hopfMeasure = c • sunHaar 2`.
On the bounded Hopf box, Fubini and `2π`-periodicity of `hopf` give
`∫ f ∂hopfMeasure = 2π² · hopfIntegral f`; `f = 1` with `hopfIntegral_const` pins `c = 2π²`.

Scope: statement on the pinned objects `StatementsV3.SUN 2`, `StatementsV3.sunHaar 2` and
`YMCentre.Compactified.hopfIntegral`; continuity of `f` is the only hypothesis. This is an exact
`SU(2)` Haar-measure identity (seam-neutral kinematics); it does not by itself prove any Clay seam.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Compactified

open StatementsV3 MeasureTheory Set
open scoped ENNReal Real NNReal

/-- Hopf-coordinate measure on `SU(2)`: push-forward of `cos φ sin φ da db dφ` on `hopfBox`. -/
def hopfMeasure : Measure (SUN 2) :=
  Measure.map hopfParam ((volume.restrict hopfBox).withDensity hopfDens)

/-- **Measure identity** `map gaussSU gaussMeasure = ½ • hopfMeasure`. -/
theorem map_gaussSU_eq :
    Measure.map gaussSU gaussMeasure = ENNReal.ofReal (1 / 2) • hopfMeasure := by
  ext s hs
  have hi : Measurable (s.indicator (1 : SUN 2 → ℝ≥0∞)) := measurable_one.indicator hs
  have hi1 : Measurable fun z => s.indicator (1 : SUN 2 → ℝ≥0∞) (gaussSU z) :=
    hi.comp measurable_gaussSU
  have hi2 : Measurable fun x => s.indicator (1 : SUN 2 → ℝ≥0∞) (hopfParam x) :=
    hi.comp measurable_hopfParam
  rw [Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
    lintegral_map hi measurable_gaussSU, hopfMeasure, lintegral_map hi measurable_hopfParam,
    gaussMeasure, lintegral_withDensity_eq_lintegral_mul _ measurable_gaussDens hi1,
    lintegral_withDensity_eq_lintegral_mul _ measurable_hopfDens hi2]
  exact lintegral_gaussSU _ hi

lemma hopfDens_le_one (x : (ℝ × ℝ) × ℝ) : hopfDens x ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (by
    nlinarith [sq_nonneg (Real.cos x.2 - Real.sin x.2), Real.cos_sq_add_sin_sq x.2])

lemma measurableSet_hopfBox : MeasurableSet hopfBox :=
  (measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo

lemma volume_hopfBox_lt_top : volume hopfBox < ∞ := by
  rw [hopfBox, show (volume : Measure ((ℝ × ℝ) × ℝ)) = volume.prod volume from rfl,
    Measure.prod_prod, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top

instance : IsFiniteMeasure hopfMeasure := ⟨by
  rw [hopfMeasure, Measure.map_apply measurable_hopfParam MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ x, hopfDens x ∂(volume.restrict hopfBox) ≤ ∫⁻ _, 1 ∂(volume.restrict hopfBox) :=
        lintegral_mono hopfDens_le_one
    _ = volume hopfBox := by rw [lintegral_one, Measure.restrict_apply_univ]
    _ < ∞ := volume_hopfBox_lt_top⟩

/-- Left invariance of `hopfMeasure`, transported from the Gaussian push-forward. -/
theorem map_mul_left_hopfMeasure (U : SUN 2) : Measure.map (U * ·) hopfMeasure = hopfMeasure := by
  have h := map_mul_left_map_gaussSU U
  rw [map_gaussSU_eq, Measure.map_smul] at h
  have hc0 : ENNReal.ofReal (1 / 2) ≠ 0 := by norm_num
  ext s _
  have hs := congrArg (fun μ : Measure (SUN 2) => μ s) h
  simp only [Measure.smul_apply, smul_eq_mul] at hs
  exact (ENNReal.mul_right_inj hc0 ENNReal.ofReal_ne_top).mp hs

instance : Measure.IsMulLeftInvariant hopfMeasure := ⟨map_mul_left_hopfMeasure⟩

/-- Haar uniqueness: `hopfMeasure` is a multiple of `sunHaar 2`. -/
theorem hopfMeasure_eq_smul_sunHaar :
    hopfMeasure = Measure.haarScalarFactor hopfMeasure (sunHaar 2) • sunHaar 2 :=
  Measure.isMulInvariant_eq_smul_of_compactSpace hopfMeasure (sunHaar 2)

lemma setIntegral_Ioo_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (k : ℝ → ℝ) :
    ∫ x in Ioo a b, k x = ∫ x in a..b, k x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

lemma hopf_add_two_pi_left (a η ζ : ℝ) : hopf (a + 2 * π) η ζ = hopf a η ζ := by
  apply sun2_ext_col
  · change hopfMat (a + 2 * π) η ζ 0 0 = hopfMat a η ζ 0 0
    rw [hopfMat_zero_zero, hopfMat_zero_zero, exp_ofReal_mul_I_eq, exp_ofReal_mul_I_eq,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  · change hopfMat (a + 2 * π) η ζ 1 0 = hopfMat a η ζ 1 0
    rw [hopfMat_one_zero, hopfMat_one_zero,
      show -(a + 2 * π) + π / 2 + ζ = (-a + π / 2 + ζ) - 2 * π by ring,
      exp_ofReal_mul_I_eq, exp_ofReal_mul_I_eq, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

lemma hopf_add_two_pi_right (a η ζ : ℝ) : hopf a η (ζ + 2 * π) = hopf a η ζ := by
  apply sun2_ext_col
  · change hopfMat a η (ζ + 2 * π) 0 0 = hopfMat a η ζ 0 0
    rw [hopfMat_zero_zero, hopfMat_zero_zero]
  · change hopfMat a η (ζ + 2 * π) 1 0 = hopfMat a η ζ 1 0
    rw [hopfMat_one_zero, hopfMat_one_zero,
      show -a + π / 2 + (ζ + 2 * π) = (-a + π / 2 + ζ) + 2 * π by ring,
      exp_ofReal_mul_I_eq, exp_ofReal_mul_I_eq, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- **Bochner side:** `∫ f ∂hopfMeasure = 2π² · hopfIntegral f` for continuous `f`. -/
theorem integral_hopfMeasure (f : SUN 2 → ℝ) (hf : Continuous f) :
    ∫ U, f U ∂hopfMeasure = 2 * π ^ 2 * hopfIntegral f := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let k : (ℝ × ℝ) × ℝ → ℝ := fun x => Real.cos x.2 * Real.sin x.2 * f (hopfParam x)
  have hkm : Measurable k :=
    (by fun_prop : Continuous fun x : (ℝ × ℝ) × ℝ => Real.cos x.2 * Real.sin x.2).measurable.mul
      (hf.measurable.comp measurable_hopfParam)
  have hkb : ∀ x, ‖k x‖ ≤ C := fun x => by
    have h1 : |Real.cos x.2 * Real.sin x.2| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
    have h2 : ‖f (hopfParam x)‖ ≤ C := hC _ (mem_univ _)
    simp only [k, Real.norm_eq_abs, abs_mul] at h2 ⊢
    calc |Real.cos x.2| * |Real.sin x.2| * |f (hopfParam x)| ≤ 1 * C := by
          rw [← abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hkint : IntegrableOn k ((Ioo (-π) π ×ˢ Ioo (-π) π) ×ˢ Ioo 0 (π / 2))
      ((volume : Measure (ℝ × ℝ)).prod volume) :=
    Measure.integrableOn_of_bounded volume_hopfBox_lt_top.ne hkm.aestronglyMeasurable
      (ae_of_all _ hkb)
  have hK : IntegrableOn (fun θ : ℝ × ℝ => ∫ φ in Ioo 0 (π / 2), k (θ, φ))
      (Ioo (-π) π ×ˢ Ioo (-π) π) ((volume : Measure ℝ).prod volume) := by
    have h := hkint; rw [IntegrableOn, ← Measure.prod_restrict] at h; exact h.integral_prod_left
  have hbox : ∫ U, f U ∂hopfMeasure = ∫ x in hopfBox, k x := by
    have hd : hopfDens = fun x => ((Real.toNNReal (Real.cos x.2 * Real.sin x.2) : ℝ≥0) : ℝ≥0∞) :=
      rfl
    rw [hopfMeasure, integral_map measurable_hopfParam.aemeasurable hf.aestronglyMeasurable, hd,
      integral_withDensity_eq_integral_smul (by fun_prop)]
    refine setIntegral_congr_fun measurableSet_hopfBox fun x hx => ?_
    obtain ⟨hc, hs⟩ := (quadrant_iff ⟨by linarith [hx.2.1, Real.pi_pos],
      by linarith [hx.2.2, Real.pi_pos]⟩).mpr hx.2
    simp only [k, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_pos hc hs).le]
  have hle1 : -π ≤ π := by linarith [Real.pi_pos]
  have hle2 : (0 : ℝ) ≤ π / 2 := by positivity
  rw [hbox, hopfBox, show (volume : Measure ((ℝ × ℝ) × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod _ hkint, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod _ hK]
  simp only [setIntegral_Ioo_eq_intervalIntegral hle1, setIntegral_Ioo_eq_intervalIntegral hle2]
  let I : ℝ → ℝ → ℝ := fun a ζ =>
    ∫ η in (0 : ℝ)..(π / 2), f (hopf a η ζ) * Real.sin (2 * η)
  have hinner : ∀ a b : ℝ,
      ∫ φ in (0 : ℝ)..(π / 2), k ((a, b), φ) = (1 / 2) * I a (b + (a - π / 2)) := by
    intro a b
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext φ
    simp only [k, hopfParam]
    rw [show b + a - π / 2 = b + (a - π / 2) by ring, Real.sin_two_mul]; ring
  have hperI : ∀ a, Function.Periodic (I a) (2 * π) := fun a ζ => by
    simp only [I, hopf_add_two_pi_right]
  have hmid : ∀ a : ℝ, ∫ b in (-π)..π, (1 / 2) * I a (b + (a - π / 2)) =
      (1 / 2) * ∫ ζ in (0 : ℝ)..(2 * π), I a ζ := by
    intro a
    have h := (hperI a).intervalIntegral_add_eq (-π + (a - π / 2)) 0
    rw [show -π + (a - π / 2) + 2 * π = π + (a - π / 2) by ring, zero_add] at h
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (f := I a) (a - π / 2), h]
  have hperJ : Function.Periodic (fun a => ∫ ζ in (0 : ℝ)..(2 * π), I a ζ) (2 * π) := fun a => by
    simp only [I, hopf_add_two_pi_left]
  have hJ : ∫ a in (-π)..π, ∫ ζ in (0 : ℝ)..(2 * π), I a ζ =
      ∫ a in (0 : ℝ)..(2 * π), ∫ ζ in (0 : ℝ)..(2 * π), I a ζ := by
    have h := hperJ.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at h
    exact h
  simp only [hinner, hmid]
  rw [intervalIntegral.integral_const_mul, hJ, hopfIntegral]
  simp only [I]
  field_simp
  ring

/-- **Main theorem (`T8` Scope Note `(S2)` / `(S5)(a)`).** The normalized Hopf-coordinate integral
equals the integral against the normalized Haar measure `sunHaar 2`, for continuous `f`. -/
theorem hopfIntegral_eq_integral_sunHaar (f : SUN 2 → ℝ) (hf : Continuous f) :
    hopfIntegral f = ∫ U, f U ∂(sunHaar 2) := by
  have key : ∀ f : SUN 2 → ℝ, Continuous f → 2 * π ^ 2 * hopfIntegral f =
      (Measure.haarScalarFactor hopfMeasure (sunHaar 2) : ℝ) * ∫ U, f U ∂(sunHaar 2) := by
    intro f hf
    rw [← integral_hopfMeasure f hf]
    conv_lhs => rw [hopfMeasure_eq_smul_sunHaar]
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have h1 := key (fun _ => 1) continuous_const
  rw [hopfIntegral_const] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  have h2 := key f hf
  rw [← h1] at h2
  exact mul_left_cancel₀ (by positivity) h2

end YMCentre.Compactified
