import Mathlib

/-! Quick test of the local factor of hexagon:2612.03876v1, §3: for real `t` with `|t| ≤ 1`,
`P_t(X) = 1 − tX + tX²⁴ − X²⁵` has all its roots on the unit circle. -/

open Complex

namespace SelbergTest

/-- The paper's local denominator. -/
noncomputable def P (t : ℝ) (X : ℂ) : ℂ := 1 - t * X + t * X ^ 24 - X ^ 25

/-- `|1 − tX|² − |X − t|² = (1 − t²)(1 − |X|²)`. -/
theorem normSq_identity (t : ℝ) (X : ℂ) :
    normSq (1 - t * X) - normSq (X - t) = (1 - t ^ 2) * (1 - normSq X) := by
  simp only [normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im, ofReal_re, ofReal_im]
  ring

/-- The reciprocal symmetry `X²⁵ P_t(1/X) = −P_t(X)`. -/
theorem reciprocal (t : ℝ) {X : ℂ} (hX : X ≠ 0) : X ^ 25 * P t X⁻¹ = - P t X := by
  simp only [P]
  field_simp
  ring

/-- No root strictly inside the unit disc. -/
theorem no_root_inside {t : ℝ} (ht : |t| ≤ 1) {X : ℂ} (hX : ‖X‖ < 1) : P t X ≠ 0 := by
  intro h
  have ht2 : t ^ 2 ≤ 1 := by
    have := sq_abs t ▸ pow_le_one₀ (abs_nonneg t) ht
    simpa using this
  -- P = (1 - tX) - X^24 (X - t)
  have hsplit : (1 : ℂ) - t * X = X ^ 24 * (X - t) := by
    have : P t X = (1 - t * X) - X ^ 24 * (X - t) := by simp only [P]; ring
    rw [this] at h
    exact sub_eq_zero.mp h
  have hn := congrArg (fun z : ℂ => ‖z‖) hsplit
  simp only [norm_mul, norm_pow] at hn
  have hX0 : 0 ≤ ‖X‖ := norm_nonneg X
  have hsq : normSq X < 1 := by
    rw [normSq_eq_norm_sq]; nlinarith
  have hle : ‖X - (t : ℂ)‖ ≤ ‖1 - (t : ℂ) * X‖ := by
    have hid := normSq_identity t X
    have h0 : 0 ≤ (1 - t ^ 2) * (1 - normSq X) := mul_nonneg (by linarith) (by linarith)
    have h1 : normSq (X - t) ≤ normSq (1 - t * X) := by linarith
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h1
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  -- 1 - tX ≠ 0 since |tX| < 1
  have hne : ‖1 - (t : ℂ) * X‖ ≠ 0 := by
    intro h0
    have : (1 : ℂ) = t * X := by simpa [sub_eq_zero] using norm_eq_zero.mp h0
    have hn1 := congrArg (fun z : ℂ => ‖z‖) this
    simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn1
    nlinarith [abs_nonneg t]
  have hpos : 0 < ‖1 - (t : ℂ) * X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  have hpow : ‖X‖ ^ 24 < 1 := pow_lt_one₀ hX0 hX (by norm_num)
  nlinarith [norm_nonneg (X - (t : ℂ)), pow_nonneg hX0 24]

/-- **Every root of `P_t` has modulus one**, for `|t| ≤ 1`. -/
theorem root_on_circle {t : ℝ} (ht : |t| ≤ 1) {X : ℂ} (h : P t X = 0) : ‖X‖ = 1 := by
  rcases lt_trichotomy ‖X‖ 1 with hlt | heq | hgt
  · exact absurd h (no_root_inside ht hlt)
  · exact heq
  · exfalso
    have hX : X ≠ 0 := by rintro rfl; simp at hgt; linarith
    have hinv : ‖X⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
    have := reciprocal t hX
    rw [h, neg_zero] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hX (pow_eq_zero_iff (by norm_num) |>.mp h1)
    · exact no_root_inside ht hinv h1

end SelbergTest

#print axioms SelbergTest.root_on_circle
