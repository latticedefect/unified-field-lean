import Mathlib

/-!
# A function summed along a short straight way, to the second order

`second_order`: near `x` a function with two continuous derivatives is its value, its slope and half its second derivative, up to `ε ‖h‖²`. **`along_limit`**: so its mean along the way from `x + a p` to `x + a (p + q)` is, to the second order in `a`, what the three give there.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLagrangian

open Filter Topology intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem second_order {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : E, ‖h‖ < δ → |f (x + h) - f x - fderiv ℝ f x h - 1 / 2 * fderiv ℝ (fderiv ℝ f) x h h| ≤ ε * ‖h‖ ^ 2 := by
  have c1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := (c1.differentiable one_ne_zero x).hasFDerivAt
  have o := (hasFDerivAt_iff_isLittleO_nhds_zero.1 h2).def hε
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 o
  refine ⟨δ, hδ, fun h hh => ?_⟩
  let g : ℝ → ℝ := fun t => f (x + t • h) - t * fderiv ℝ f x h - t ^ 2 / 2 * fderiv ℝ (fderiv ℝ f) x h h
  have dg : ∀ t, HasDerivAt g ((fderiv ℝ f (x + t • h) - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) x (t • h)) h) t := fun t => by
    have l : HasDerivAt (fun t : ℝ => x + t • h) h t := by simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have a := ((hf.differentiable two_ne_zero (x + t • h)).hasFDerivAt).comp_hasDerivAt t l
    have b := (a.sub ((hasDerivAt_id' t).mul_const (fderiv ℝ f x h))).sub (((hasDerivAt_pow 2 t).div_const 2).mul_const (fderiv ℝ (fderiv ℝ f) x h h))
    refine b.congr_deriv ?_
    simp only [ContinuousLinearMap.sub_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    norm_num
  have B := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g) (C := ε * ‖h‖ ^ 2) (fun t _ => (dg t).hasDerivWithinAt) fun t ht => by
    have n : ‖t • h‖ ≤ ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]; exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
    have q := hb (y := t • h) (by rw [dist_zero_right]; exact n.trans_lt hh)
    calc _ ≤ ‖fderiv ℝ f (x + t • h) - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) x (t • h)‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖t • h‖ * ‖h‖ := mul_le_mul_of_nonneg_right q (norm_nonneg _)
      _ ≤ ε * ‖h‖ * ‖h‖ := by gcongr
      _ = ε * ‖h‖ ^ 2 := by ring
  rw [Real.norm_eq_abs] at B
  convert B using 2
  simp only [g, one_smul, zero_smul, add_zero]; ring

/-- The mean of `f` along the way from `x + a p`, in the direction `q`. -/
def along (f : E → ℝ) (x : E) (a : ℝ) (p q : E) : ℝ := ∫ s in (0 : ℝ)..1, f (x + a • (p + s • q))

/-- The mean of a form of the second degree along the way. -/
def meanForm (H : E →L[ℝ] E →L[ℝ] ℝ) (p q : E) : ℝ := H p p + 1 / 2 * (H p q + H q p) + 1 / 3 * H q q

theorem along_limit {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x p q : E) :
    Tendsto (fun a : ℝ => (along f x a p q - f x - a * fderiv ℝ f x (p + (1 / 2 : ℝ) • q)) / a ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2 * meanForm (fderiv ℝ (fderiv ℝ f) x) p q)) := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have hH : ∀ s : ℝ, H (p + s • q) (p + s • q) = H p p + s * (H p q + H q p) + s ^ 2 * H q q := fun s => by
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
  have iH : ∫ s in (0 : ℝ)..1, H (p + s • q) (p + s • q) = meanForm H p q := by
    simp only [hH]
    rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const, integral_mul_const, integral_mul_const, integral_id, integral_pow, meanForm]
    norm_num
  have iL : ∫ s in (0 : ℝ)..1, fderiv ℝ f x (p + s • q) = fderiv ℝ f x (p + (1 / 2 : ℝ) • q) := by
    simp only [map_add, map_smul, smul_eq_mul]
    rw [integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const, integral_mul_const, integral_id]; norm_num
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let K := ‖p‖ + ‖q‖ + 1
  have K0 : 0 < K := by positivity
  obtain ⟨δ, hδ, hb⟩ := second_order hf x (ε := ε / (2 * K ^ 2)) (by positivity)
  refine ⟨δ / K, by positivity, fun a ha had => ?_⟩
  have a0 : a ≠ 0 := ha
  rw [dist_zero_right, Real.norm_eq_abs] at had
  have sz : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖a • (p + s • q)‖ ≤ |a| * K := fun s hs => by
    rw [Set.uIoc_of_le zero_le_one] at hs
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
    have : ‖s • q‖ ≤ ‖q‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1.le]; exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    simp only [K]; linarith
  have R : |∫ s in (0 : ℝ)..1, (f (x + a • (p + s • q)) - f x - fderiv ℝ f x (a • (p + s • q)) - 1 / 2 * H (a • (p + s • q)) (a • (p + s • q)))| ≤ ε / 2 * a ^ 2 := by
    have := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := ε / 2 * a ^ 2) (f := fun s => f (x + a • (p + s • q)) - f x - fderiv ℝ f x (a • (p + s • q)) - 1 / 2 * H (a • (p + s • q)) (a • (p + s • q))) fun s hs => by
      have z := sz s hs
      have l : |a| * K < δ := (lt_div_iff₀ K0).1 had
      refine (hb _ (z.trans_lt l)).trans ?_
      calc ε / (2 * K ^ 2) * ‖a • (p + s • q)‖ ^ 2 ≤ ε / (2 * K ^ 2) * (|a| * K) ^ 2 := by gcongr
        _ = ε / 2 * a ^ 2 := by rw [mul_pow, sq_abs]; field_simp
    rw [sub_zero, abs_one, mul_one] at this
    exact this
  have fc : Continuous fun s : ℝ => f (x + a • (p + s • q)) := hf.continuous.comp (by fun_prop)
  have split : ∫ s in (0 : ℝ)..1, (f (x + a • (p + s • q)) - f x - fderiv ℝ f x (a • (p + s • q)) - 1 / 2 * H (a • (p + s • q)) (a • (p + s • q))) =
      along f x a p q - f x - a * fderiv ℝ f x (p + (1 / 2 : ℝ) • q) - a ^ 2 * (1 / 2 * meanForm H p q) := by
    have e : ∀ s : ℝ, f (x + a • (p + s • q)) - f x - fderiv ℝ f x (a • (p + s • q)) - 1 / 2 * H (a • (p + s • q)) (a • (p + s • q)) =
        f (x + a • (p + s • q)) - f x - a * fderiv ℝ f x (p + s • q) - (a ^ 2 / 2) * H (p + s • q) (p + s • q) := fun s => by
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
    have i1 : Continuous fun s : ℝ => a * fderiv ℝ f x (p + s • q) := by fun_prop
    have i2 : Continuous fun s : ℝ => a ^ 2 / 2 * H (p + s • q) (p + s • q) := by simp only [hH]; fun_prop
    simp only [e]
    have j0 : IntervalIntegrable (fun s : ℝ => f (x + a • (p + s • q))) MeasureTheory.volume 0 1 := fc.intervalIntegrable _ _
    have j1 : IntervalIntegrable (fun s : ℝ => f (x + a • (p + s • q)) - f x) MeasureTheory.volume 0 1 := (fc.sub continuous_const).intervalIntegrable _ _
    have j2 : IntervalIntegrable (fun s : ℝ => f (x + a • (p + s • q)) - f x - a * fderiv ℝ f x (p + s • q)) MeasureTheory.volume 0 1 := ((fc.sub continuous_const).sub i1).intervalIntegrable _ _
    rw [integral_sub j2 (i2.intervalIntegrable _ _), integral_sub j1 (i1.intervalIntegrable _ _), integral_sub j0 intervalIntegrable_const, integral_const, integral_const_mul, integral_const_mul, iL, iH, along]
    rw [sub_zero, one_smul]; ring
  rw [split] at R
  have a2 : 0 < a ^ 2 := by positivity
  rw [Real.dist_eq, show (along f x a p q - f x - a * fderiv ℝ f x (p + (1 / 2 : ℝ) • q)) / a ^ 2 - 1 / 2 * meanForm H p q =
    (along f x a p q - f x - a * fderiv ℝ f x (p + (1 / 2 : ℝ) • q) - a ^ 2 * (1 / 2 * meanForm H p q)) / a ^ 2 by field_simp, abs_div, abs_of_pos a2, div_lt_iff₀ a2]
  nlinarith

end RH.OneLagrangian

#print axioms RH.OneLagrangian.second_order
#print axioms RH.OneLagrangian.along_limit
