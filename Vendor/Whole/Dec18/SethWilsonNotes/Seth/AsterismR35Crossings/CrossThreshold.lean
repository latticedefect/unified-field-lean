import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFactor
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossDraw

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace R35.Cross

noncomputable section

/-- D_ST(d,18,0.078) with the exact rational parameter and real exponent. -/
def dst (d : ℕ) : ℝ :=
  Real.sqrt ((d : ℝ) * (d + 1) / 6) * (39/500) *
    (1 - 39/500 : ℝ) ^ ((18 : ℝ) - 1 - (d : ℝ) / 2)

theorem dst_lower {d : ℕ} (hd : 6 ≤ d) : 1/16 ≤ dst d := by
  have hr : (6 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 13/5 ≤ Real.sqrt ((d : ℝ) * (d + 1) / 6) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    nlinarith
  have ht : (1 - 39/500 : ℝ) ^ (14 : ℕ) ≤
      (1 - 39/500 : ℝ) ^ ((18 : ℝ) - 1 - (d : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    push_cast
    linarith
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 39/500))
    ht (by norm_num) (by positivity))
  norm_num

theorem dst_pos {d : ℕ} (hd : 6 ≤ d) : 0 < dst d :=
  lt_of_lt_of_le (by norm_num) (dst_lower hd)

theorem cubic_threshold :
    (1 + (1:ℝ)/25)^12 - 1 - 12*(1/25) - 66*(1/25)^2 ≤ 1/40 := by norm_num

theorem coarse_threshold (n : ℕ) : ceiling (1/500) n ≤ 1/40 := by
  unfold ceiling
  split
  · norm_num
  next h =>
    have ht := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/500)
      (by norm_num : (1:ℝ)/500 ≤ 1) (show 1 ≤ n by omega)
    exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ (1+1/500)^12)).trans (by norm_num)

theorem fac_bounds (n : ℕ) : 0 ≤ fac n ∧ fac n ≤ 1 := by
  have hs : 1 ≤ Real.sqrt 2 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  exact ⟨by unfold fac; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hs)⟩

theorem at_most_four (P : Pattern) : P.masks.card ≤ 4 := by
  rw [Pattern.masks, Finset.card_powerset]
  exact pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) P.io_le

theorem exponent_pos {p : ℝ} (hp : p = 3 ∨ p = 4) : 0 < p := by
  rcases hp with rfl | rfl <;> norm_num

/-- The source's mask factors are included before taking p-th powers. -/
theorem budget_le (P : Pattern) {p : ℝ} (hp : p = 3 ∨ p = 4) :
    budget P p (fun _ => 1/40) ≤ (1/25 : ℝ) ^ p := by
  have hp0 := (exponent_pos hp).le
  calc
    _ ≤ ∑ _S ∈ P.masks, (1/40 : ℝ) ^ p := by
      apply Finset.sum_le_sum
      intro S _
      obtain ⟨hn, hl⟩ := fac_bounds S.card
      exact Real.rpow_le_rpow (mul_nonneg hn (by norm_num))
        (mul_le_of_le_one_left (by norm_num) hl) hp0
    _ = (P.masks.card : ℝ) * (1/40 : ℝ) ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (1/40 : ℝ) ^ p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast at_most_four P) (by positivity)
    _ ≤ _ := by
      rcases hp with rfl | rfl
      · norm_num [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      · norm_num [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]

theorem budget_root_le (P : Pattern) {p : ℝ} (hp : p = 3 ∨ p = 4) :
    (budget P p (fun _ => 1/40)) ^ (1/p) ≤ (1:ℝ)/25 := by
  have hp0 := exponent_pos hp
  have hn : 0 ≤ budget P p (fun _ => 1/40) :=
    Finset.sum_nonneg fun S _ => Real.rpow_nonneg
      (mul_nonneg (fac_bounds S.card).1 (by norm_num)) _
  refine (Real.rpow_le_rpow hn (budget_le P hp) (by positivity : 0 ≤ 1/p)).trans_eq ?_
  rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/25), mul_one_div, div_self hp0.ne', Real.rpow_one]

theorem ratio_le {v : ℝ} {d : ℕ} (hv : v ≤ 1/25) (hd : 6 ≤ d) :
    v / dst d ≤ 16/25 := by
  rw [div_le_iff₀ (dst_pos hd)]
  linarith only [hv, dst_lower hd]

end

end R35.Cross
