import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteHaarSU2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Gaussian Push-Forward to `SU(2)` and Its Left Invariance (`HopfHaarGauss.lean`)

`[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]`

On `ℂ² = Fin 2 → ℂ` let `gaussMeasure = e^{-(|z₀|² + |z₁|²)} d(Lebesgue)` and let `gaussSU z`
be the `SU(2)` matrix `[[u₀, -ū₁], [u₁, ū₀]]` with first column `u = z / ‖z‖` (`1` at `z = 0`).

* `gaussSU_mulVec`: `gaussSU (U z) = U * gaussSU z` for `z ≠ 0` and `U ∈ SUN 2`.
* `map_mulVec_volume`: `z ↦ U z` preserves Lebesgue measure (its real determinant is
  `Algebra.norm ℝ (det U) = 1`); `map_mulVec_gaussMeasure`: it preserves `gaussMeasure`.
* `map_mul_left_map_gaussSU`: the push-forward `map gaussSU gaussMeasure` is left invariant.

Scope: no normalization or identification with `sunHaar 2` is made here (see
`HopfHaarPolar`, `HopfHaarUniqueness`). Statement objects are the pinned `StatementsV3.SUN 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Compactified

open StatementsV3 MeasureTheory ComplexConjugate
open scoped ENNReal Matrix

/-- Squared Euclidean norm `|z₀|² + |z₁|²` on `ℂ²`. -/
def gNorm (z : Fin 2 → ℂ) : ℝ := Complex.normSq (z 0) + Complex.normSq (z 1)

lemma gNorm_nonneg (z : Fin 2 → ℂ) : 0 ≤ gNorm z :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

lemma gNorm_pos {z : Fin 2 → ℂ} (hz : z ≠ 0) : 0 < gNorm z := by
  refine (gNorm_nonneg z).lt_of_ne fun h => hz ?_
  have h0 := Complex.normSq_nonneg (z 0); have h1 := Complex.normSq_nonneg (z 1)
  have e0 : Complex.normSq (z 0) = 0 := by unfold gNorm at h; linarith
  have e1 : Complex.normSq (z 1) = 0 := by unfold gNorm at h; linarith
  funext i; fin_cases i
  · exact Complex.normSq_eq_zero.mp e0
  · exact Complex.normSq_eq_zero.mp e1

lemma continuous_gNorm : Continuous gNorm :=
  (Complex.continuous_normSq.comp (continuous_apply 0)).add
    (Complex.continuous_normSq.comp (continuous_apply 1))

lemma gNorm_smul (c : ℝ) (z : Fin 2 → ℂ) : gNorm ((c : ℂ) • z) = c ^ 2 * gNorm z := by
  simp only [gNorm, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]; ring

/-- Unit vector `z / ‖z‖` on `ℂ²` (`e₀` at `z = 0`). -/
def unitVec (z : Fin 2 → ℂ) : Fin 2 → ℂ :=
  if z = 0 then ![1, 0] else (((Real.sqrt (gNorm z))⁻¹ : ℝ) : ℂ) • z

lemma unitVec_of_ne {z : Fin 2 → ℂ} (hz : z ≠ 0) :
    unitVec z = (((Real.sqrt (gNorm z))⁻¹ : ℝ) : ℂ) • z := if_neg hz

lemma gNorm_unitVec (z : Fin 2 → ℂ) : gNorm (unitVec z) = 1 := by
  by_cases hz : z = 0
  · simp [unitVec, hz, gNorm]
  · rw [unitVec_of_ne hz, gNorm_smul, inv_pow, Real.sq_sqrt (gNorm_nonneg z),
      inv_mul_cancel₀ (gNorm_pos hz).ne']

lemma unitVec_of_gNorm_eq_one {w : Fin 2 → ℂ} (hw : gNorm w = 1) : unitVec w = w := by
  have hne : w ≠ 0 := by rintro rfl; simp [gNorm] at hw
  rw [unitVec_of_ne hne, hw, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]

/-- The `2 × 2` matrix `[[w₀, -w̄₁], [w₁, w̄₀]]` with first column `w`. -/
def suMat (w : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![w 0, -conj (w 1); w 1, conj (w 0)]

lemma suMat_mem {w : Fin 2 → ℂ} (hw : gNorm w = 1) :
    suMat w ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h : w 0 * conj (w 0) + w 1 * conj (w 1) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast hw
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [suMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      first | ring1 | linear_combination h
  · simp [suMat, Matrix.det_fin_two_of]; linear_combination h

/-- Gaussian normalisation map `ℂ² → SU(2)`, `z ↦ [[u₀, -ū₁], [u₁, ū₀]]`, `u = unitVec z`. -/
def gaussSU (z : Fin 2 → ℂ) : SUN 2 := ⟨suMat (unitVec z), suMat_mem (gNorm_unitVec z)⟩

lemma gaussSU_apply_zero_zero (z : Fin 2 → ℂ) : (gaussSU z).1 0 0 = unitVec z 0 := by
  simp [gaussSU, suMat]

lemma gaussSU_apply_one_zero (z : Fin 2 → ℂ) : (gaussSU z).1 1 0 = unitVec z 1 := by
  simp [gaussSU, suMat]

lemma continuous_suMat : Continuous suMat := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [suMat] <;> fun_prop

lemma continuousOn_gaussSU : ContinuousOn gaussSU {0}ᶜ := by
  have hc :
      ContinuousOn (fun z : Fin 2 → ℂ => (((Real.sqrt (gNorm z))⁻¹ : ℝ) : ℂ) • z) {0}ᶜ := by
    refine ContinuousOn.smul (Complex.continuous_ofReal.comp_continuousOn ?_) continuousOn_id
    exact (Real.continuous_sqrt.comp continuous_gNorm).continuousOn.inv₀ fun z hz =>
      (Real.sqrt_pos.mpr (gNorm_pos hz)).ne'
  have hm : ContinuousOn (fun z => suMat (unitVec z)) {0}ᶜ :=
    continuous_suMat.comp_continuousOn (hc.congr fun z hz => unitVec_of_ne hz)
  exact (Topology.IsInducing.subtypeVal.continuousOn_iff).mpr hm

lemma measurable_gaussSU : Measurable gaussSU :=
  measurable_of_continuousOn_compl_singleton 0 continuousOn_gaussSU

/-- Two `SU(2)` elements with the same first column coincide. -/
lemma sun2_ext_col {M U : SUN 2} (h0 : M.1 0 0 = U.1 0 0) (h1 : M.1 1 0 = U.1 1 0) : M = U := by
  apply Subtype.ext
  have h01 : M.1 0 1 = U.1 0 1 := by
    rw [YMIRBasin.ConcreteHaar.entry_zero_one M, YMIRBasin.ConcreteHaar.entry_zero_one U, h1]
  have h11 : M.1 1 1 = U.1 1 1 := by
    rw [YMIRBasin.ConcreteHaar.entry_one_one M, YMIRBasin.ConcreteHaar.entry_one_one U, h0]
  ext i j; fin_cases i <;> fin_cases j
  · exact h0
  · exact h01
  · exact h1
  · exact h11

/-- Unitarity: `U ∈ SU(2)` preserves `|z₀|² + |z₁|²`. -/
lemma gNorm_mulVec (U : SUN 2) (z : Fin 2 → ℂ) : gNorm (U.1 *ᵥ z) = gNorm z := by
  obtain ⟨a, b, hU, hab⟩ := YMIRBasin.ConcreteHaar.exists_explicit_form U
  have key : gNorm (!![a, -conj b; b, conj a] *ᵥ z) =
      (Complex.normSq a + Complex.normSq b) * gNorm z := by
    simp [gNorm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply]; ring
  rw [hU, key, hab, one_mul]

lemma unitVec_mulVec (U : SUN 2) {z : Fin 2 → ℂ} (hz : z ≠ 0) :
    unitVec (U.1 *ᵥ z) = U.1 *ᵥ unitVec z := by
  have hUz : U.1 *ᵥ z ≠ 0 := by
    intro h; have h' := gNorm_mulVec U z
    have hp := gNorm_pos hz
    rw [h] at h'; simp only [gNorm] at h' hp; simp at h'; linarith
  rw [unitVec_of_ne hUz, unitVec_of_ne hz, gNorm_mulVec, Matrix.mulVec_smul]

/-- Equivariance `gaussSU (U z) = U * gaussSU z` away from `z = 0`. -/
theorem gaussSU_mulVec (U : SUN 2) {z : Fin 2 → ℂ} (hz : z ≠ 0) :
    gaussSU (U.1 *ᵥ z) = U * gaussSU z := by
  apply sun2_ext_col
  · rw [gaussSU_apply_zero_zero, unitVec_mulVec U hz]
    change _ = (U.1 * suMat (unitVec z)) 0 0
    simp [suMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [gaussSU_apply_one_zero, unitVec_mulVec U hz]
    change _ = (U.1 * suMat (unitVec z)) 1 0
    simp [suMat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The `ℝ`-linear map `z ↦ U z` on `ℂ²`. -/
def mulVecR (U : SUN 2) : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 2 → ℂ) :=
  (Matrix.mulVecLin U.1).restrictScalars ℝ

lemma det_mulVecR (U : SUN 2) : LinearMap.det (mulVecR U) = 1 := by
  rw [mulVecR, LinearMap.det_restrictScalars, ← Matrix.toLin'_apply', LinearMap.det_toLin',
    YMIRBasin.ConcreteHaar.det_eq_one U, map_one]

lemma measurable_mulVec (U : SUN 2) : Measurable fun z : Fin 2 → ℂ => U.1 *ᵥ z :=
  (mulVecR U).continuous_of_finiteDimensional.measurable

/-- `z ↦ U z` preserves Lebesgue measure on `ℂ²`. -/
theorem map_mulVec_volume (U : SUN 2) :
    Measure.map (fun z : Fin 2 → ℂ => U.1 *ᵥ z) volume = volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Fin 2 → ℂ)))
    (f := mulVecR U) (by rw [det_mulVecR]; norm_num)
  rw [det_mulVecR, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at h
  exact h

/-- Gaussian density `e^{-(|z₀|² + |z₁|²)}`. -/
def gaussDens (z : Fin 2 → ℂ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-gNorm z))

/-- (Unnormalised) standard Gaussian measure on `ℂ²`. -/
def gaussMeasure : Measure (Fin 2 → ℂ) := volume.withDensity gaussDens

lemma measurable_gaussDens : Measurable gaussDens :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp continuous_gNorm.measurable.neg)

theorem map_mulVec_gaussMeasure (U : SUN 2) :
    Measure.map (fun z : Fin 2 → ℂ => U.1 *ᵥ z) gaussMeasure = gaussMeasure := by
  ext s hs
  rw [Measure.map_apply (measurable_mulVec U) hs]
  calc gaussMeasure ((fun z => U.1 *ᵥ z) ⁻¹' s)
      = ∫⁻ z in (fun z => U.1 *ᵥ z) ⁻¹' s, gaussDens z :=
        withDensity_apply _ (measurable_mulVec U hs)
    _ = ∫⁻ z in (fun z => U.1 *ᵥ z) ⁻¹' s, gaussDens (U.1 *ᵥ z) := by
        simp only [gaussDens, gNorm_mulVec]
    _ = ∫⁻ y in s, gaussDens y ∂(Measure.map (fun z => U.1 *ᵥ z) volume) :=
        (setLIntegral_map hs measurable_gaussDens (measurable_mulVec U)).symm
    _ = gaussMeasure s := by rw [map_mulVec_volume, gaussMeasure, withDensity_apply _ hs]

lemma ae_ne_zero_gaussMeasure : ∀ᵐ z ∂gaussMeasure, z ≠ 0 := by
  unfold gaussMeasure; exact Measure.ae_ne _ 0

/-- **Left invariance** of the Gaussian push-forward `map gaussSU gaussMeasure`. -/
theorem map_mul_left_map_gaussSU (U : SUN 2) :
    Measure.map (U * ·) (Measure.map gaussSU gaussMeasure) = Measure.map gaussSU gaussMeasure := by
  rw [Measure.map_map (measurable_const_mul U) measurable_gaussSU]
  have hae : (fun z => U * gaussSU z) =ᵐ[gaussMeasure] gaussSU ∘ fun z => U.1 *ᵥ z :=
    ae_ne_zero_gaussMeasure.mono fun z hz => (gaussSU_mulVec U hz).symm
  rw [show ((U * ·) ∘ gaussSU) = fun z => U * gaussSU z from rfl, Measure.map_congr hae,
    ← Measure.map_map measurable_gaussSU (measurable_mulVec U), map_mulVec_gaussMeasure]

end YMCentre.Compactified
