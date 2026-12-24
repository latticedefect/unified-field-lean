import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelResidual

set_option autoImplicit false
set_option maxHeartbeats 160000

open MeasureTheory StatementsV3 YMCentre.Toy2D
open R35.HaarKernel (pairEmbed pairEmbed_sq K)
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2

private theorem pair_cs (a b : K) :
    (∫ x, ∫ y, a (x,y) * b (x,y) ∂H ∂H) ^ 2 ≤
      (∫ x, ∫ y, a (x,y) ^ 2 ∂H ∂H) * (∫ x, ∫ y, b (x,y) ^ 2 ∂H ∂H) := by
  have hi : Integrable (fun z => a z * b z) (Measure.prod H H) :=
    (a.continuous.mul b.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : ⟪pairEmbed a, pairEmbed b⟫ = ∫ x, ∫ y, a (x,y) * b (x,y) ∂H ∂H := by
    rw [L2.inner_def, ← integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards [a.coeFn_toLp (p := 2) (𝕜 := ℝ) (Measure.prod H H),
      b.coeFn_toLp (p := 2) (𝕜 := ℝ) (Measure.prod H H)] with z hz hy
    change pairEmbed a z = a z at hz
    change pairEmbed b z = b z at hy
    rw [hz, hy, Real.inner_apply]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℝ)
    (pairEmbed a) (pairEmbed b)) 2
  rw [he, Real.norm_eq_abs, sq_abs, mul_pow, pairEmbed_sq, pairEmbed_sq] at h
  exact h

/-- Duality leaves a factor of d²−1 after removing the trivial channel. -/
theorem fourth_variance {d v : ℝ} (hd : 1 ≤ d) {a b : G → G → ℝ}
    (ha : Continuous (Function.uncurry a)) (hb : Continuous (Function.uncurry b))
    {f : G → ℝ} (hf : Continuous f) (hv : (∫ x, f x ^ 2 ∂H) = v)
    (ha2 : (∫ x, ∫ y, a x y ^ 2 ∂H ∂H) = v^2 - v^2 / d^2)
    (hb2 : (∫ x, ∫ y, b x y ^ 2 ∂H ∂H) ≤ d^2 / 3 * ∫ x, (f x ^ 2 - v)^2 ∂H)
    (hab : (∫ x, ∫ y, a x y * b x y ∂H ∂H) = ∫ x, (f x ^ 2 - v)^2 ∂H) :
    (∫ x, f x ^ 4 ∂H) ≤ (d^2 + 2) / 3 * v^2 := by
  let R := ∫ x, (f x ^ 2 - v)^2 ∂H
  have hR : 0 ≤ R := integral_nonneg fun _ => sq_nonneg _
  have h1 : R ^ 2 ≤ (v^2 - v^2 / d^2) * (d^2 / 3 * R) := by
    have h2 := mul_le_mul_of_nonneg_left hb2
      (show 0 ≤ ∫ x, ∫ y, a x y ^ 2 ∂H ∂H from
        integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
    rw [← ha2]
    apply le_trans _ h2
    rw [← show (∫ x, ∫ y, a x y * b x y ∂H ∂H) = R from hab]
    exact pair_cs ⟨Function.uncurry a, ha⟩ ⟨Function.uncurry b, hb⟩
  have h2 : R ≤ (d^2 - 1) / 3 * v^2 := by
    rcases hR.eq_or_lt with h | h
    · rw [← h]
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr (one_le_pow₀ hd)) (by norm_num)) (sq_nonneg _)
    apply le_of_mul_le_mul_right _ h
    rw [← sq]
    apply h1.trans_eq
    have hd' := (zero_lt_one.trans_le hd).ne'
    field_simp
  have h3 : R = (∫ x, f x ^ 4 ∂H) - v^2 := by
    have ht (x : G) : (f x ^ 2 - v)^2 = (f x ^ 4 - 2*v*f x ^ 2) + v^2 := by ring
    have h4 : Integrable (fun x => f x ^ 4) H := integrable_sunHaar (hf.pow 4)
    have hi : Integrable (fun x => 2*v*f x ^ 2) H :=
      (integrable_sunHaar (hf.pow 2)).const_mul _
    unfold R
    simp_rw [ht]
    erw [integral_add (h4.sub hi) (integrable_const _), integral_sub h4 hi, integral_const_mul,
      hv, integral_const, probReal_univ, one_smul]
    ring
  linarith only [h2, h3]

end R35.Triangle
