import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.EXCircle
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.SU2Diag
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DRMix

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Real StatementsV3
open YMCentre.Compactified (cartan sun2_ext_col)
open YMCentre.Toy2D (cartan_zero_zero cartan_zero_one cartan_one_zero cartan_one_one)
noncomputable section
namespace R35.Twist

private theorem dr_circle_eq (s t : ℝ) (hc : cos s = cos t) (hs : sin s = sin t) :
    diagU s = diagU t := by
  unfold diagU
  apply sun2_ext_col
  · rw [cartan_zero_zero, cartan_zero_zero, hc, hs]
  · rw [cartan_one_zero, cartan_one_zero]

private theorem dr_angle (t : ℝ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 2*π ∧ diagU θ = diagU t := by
  let b := arccos (cos t)
  have h₀ : 0 ≤ b := arccos_nonneg _
  have h₁ : b ≤ π := arccos_le_pi _
  have hc : cos b = cos t := cos_arccos (neg_one_le_cos _) (cos_le_one _)
  have hs : sin b ^ 2 = sin t ^ 2 := by rw [sin_sq, hc, ← sin_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact ⟨b, h₀, by linarith [pi_pos], dr_circle_eq b t hc h⟩
  refine ⟨2*π-b, by linarith [pi_pos], by linarith, dr_circle_eq _ _ ?_ ?_⟩
  · rw [cos_sub, cos_two_pi, sin_two_pi, hc, one_mul, zero_mul, add_zero]
  · rw [sin_sub, cos_two_pi, sin_two_pi, h, zero_mul, one_mul, zero_sub, neg_neg]

private theorem dr_mix (x y p : ℝ) (hs : p * sin x = (1-p) * sin y) :
    Mix p (p*cos x + (1-p)*cos y) (diagU x) (diagU (-y)) 1 := by
  change p • (cartan x).val + (1-p) • (cartan (-y)).val =
    (p*cos x + (1-p)*cos y) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [cartan_zero_zero, cartan_zero_one, cartan_one_zero, cartan_one_one] <;>
    simp only [← Complex.ofReal_sin, Complex.ofReal_re] <;>
    linarith only [hs]

private theorem dr_pow (r : SUN 2) (x : ℝ) (k : ℕ) :
    (r * diagU x * r⁻¹)^k = r * diagU ((k:ℝ)*x) * r⁻¹ := by
  induction k with
  | zero => simp [diagU_zero]
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, diagU_add]
    group

theorem balanced_roots (u : SUN 2) (m : ℕ) (hm : 4 ≤ m) :
    ∃ (p a : ℝ) (g h : SUN 2), 0 ≤ p ∧ p ≤ 1 ∧ a ≤ 1 ∧
      1-a ≤ 2*Real.pi^2/(m:ℝ)^2 ∧ Mix p a g h 1 ∧ g^m = u ∧ h^m = u := by
  obtain ⟨r,t,hu⟩ := YMCentre.Toy2D.exists_conj_cartan u
  obtain ⟨θ,h₀,h₁,hθ⟩ := dr_angle t
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0:ℝ) < m := by linarith
  let x := θ / m
  let y := (2*π-θ) / m
  have hx : 0 ≤ x := div_nonneg h₀ hm₀.le
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr h₁) hm₀.le
  have hxy : x + y = 2*π / m := by unfold x y; rw [← add_div]; ring
  have hlt : x+y < π := by
    rw [hxy, div_lt_iff₀ hm₀]
    linarith only [mul_le_mul_of_nonneg_left hm' pi_pos.le, pi_pos]
  have hsx := sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
  have hsy := sin_nonneg_of_nonneg_of_le_pi hy (by linarith)
  have hd : 0 < sin x + sin y := by
    have hpos : 0 < x+y := by rw [hxy]; positivity
    rcases hx.eq_or_lt with h | h
    · exact add_pos_of_nonneg_of_pos hsx (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    · exact add_pos_of_pos_of_nonneg (sin_pos_of_pos_of_lt_pi h (by linarith)) hsy
  let p := sin y / (sin x + sin y)
  have hp : 0 ≤ p := div_nonneg hsy hd.le
  have hp' : p ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have hs : p * sin x = (1-p) * sin y := by
    have he : p * (sin x + sin y) = sin y := div_mul_cancel₀ _ hd.ne'
    linarith only [he]
  have hb (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ x+y) :
      1 - cos s ≤ 2*π^2/(m:ℝ)^2 := by
    rw [hxy] at hs₁
    rw [show 2*π^2/(m:ℝ)^2 = (2*π/m)^2/2 by ring]
    linarith only [one_sub_sq_div_two_le_cos (x := s), pow_le_pow_left₀ hs₀ hs₁ 2]
  refine ⟨p, p*cos x + (1-p)*cos y, r * diagU x * r⁻¹, r * diagU (-y) * r⁻¹,
    hp, hp', ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left (cos_le_one x) hp,
      mul_le_mul_of_nonneg_left (cos_le_one y) (sub_nonneg.mpr hp')]
  · linarith only [mul_le_mul_of_nonneg_left (hb x hx (by linarith)) hp,
      mul_le_mul_of_nonneg_left (hb y hy (by linarith)) (sub_nonneg.mpr hp')]
  · have h := ((dr_mix x y p hs).left r).right r⁻¹
    rwa [mul_one, mul_inv_cancel] at h
  · rw [dr_pow, show (m:ℝ) * x = θ from mul_div_cancel₀ _ hm₀.ne', hθ]
    exact hu.symm
  · have hy' : (m:ℝ) * (-y) = θ - 2*π := by
      unfold y
      rw [mul_neg, mul_div_cancel₀ _ hm₀.ne', neg_sub]
    have he : diagU (θ-2*π) = diagU θ := by
      apply dr_circle_eq
      · rw [cos_sub, cos_two_pi, sin_two_pi, mul_one, mul_zero, add_zero]
      · rw [sin_sub, cos_two_pi, sin_two_pi, mul_one, mul_zero, sub_zero]
    rw [dr_pow, hy', he, hθ]
    exact hu.symm

end R35.Twist
