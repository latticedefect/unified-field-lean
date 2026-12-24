import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.BesselAngle
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WeightedTail

set_option autoImplicit false

open Filter YMCentre.Toy2D

namespace R35

variable {β s : ℝ}

/-- Two-sided ratio control at every doubled spin for a bare Wilson face. -/
theorem wilson_ratio_bounds (hβ : 0 < β) (k : ℕ) :
    β / (β + 2 * ((k : ℝ) + 2)) ≤ cHat β (k + 1) / cHat β k ∧
      cHat β (k + 1) / cHat β k ≤ β / (2 * ((k : ℝ) + 2)) := by
  have hp := cHat_pos hβ k
  have hr : cHat β k - cHat β (k + 2) = 2 * ((k : ℝ) + 2) / β * cHat β (k + 1) := by
    rw [cHat_eq hβ, cHat_eq hβ, cHat_eq hβ, ← sub_div, J_sub_two hβ.ne' (k + 1),
      mul_div_assoc, Nat.cast_add, Nat.cast_one]
    ring
  have hm : cHat β (k + 2) ≤ cHat β (k + 1) := by
    rw [cHat_eq hβ, cHat_eq hβ]
    exact div_le_div_of_nonneg_right (J_succ_le hβ.le (k + 2)) (J_pos hβ 1).le
  field_simp at hr ⊢
  constructor
  · linarith only [hr, mul_le_mul_of_nonneg_left hm hβ.le]
  · linarith only [hr, mul_pos hβ (cHat_pos hβ (k + 2))]

private theorem square_exp (x : ℝ) (hx : 0 ≤ x) : (x + 1)^2 ≤ Real.exp (2*x) := by
  rw [two_mul, Real.exp_add, ← sq]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) 2

private theorem exp_step (hβ : 0 < β) (hs : 0 < s) (k : ℕ)
    (hk : 128 * (1 + 2 / β) / s^2 ≤ (k : ℝ) + 2) :
    2 * cHat β k ≤ Real.exp (s * (2 * (k : ℝ) + 3) / 4) * cHat β (k + 1) := by
  have h := (div_le_div_iff₀ (by positivity) (cHat_pos hβ k)).mp
    (wilson_ratio_bounds hβ k).1
  have h1 : cHat β k ≤ (1 + 2 * ((k : ℝ) + 2) / β) * cHat β (k + 1) := by
    field_simp
    linarith only [h]
  have h2 : 2 * (1 + 2 * ((k : ℝ) + 2) / β) ≤ Real.exp (s * (2 * (k : ℝ) + 3) / 4) := by
    have hl := (div_le_iff₀ (sq_pos_of_pos hs)).mp hk
    calc
      _ ≤ 2 * (1 + 2 / β) * ((k : ℝ) + 2) := by
        ring_nf
        linarith [Nat.cast_nonneg (α := ℝ) k]
      _ ≤ (s * ((k : ℝ) + 2) / 8)^2 := by
        linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (k : ℝ) + 2 by positivity)]
      _ ≤ (s * ((k : ℝ) + 2) / 8 + 1)^2 := by gcongr; linarith
      _ ≤ Real.exp (2 * (s * ((k : ℝ) + 2) / 8)) := square_exp _ (by positivity)
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        linarith only [hs, mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) k)]
  calc
    _ ≤ 2 * ((1 + 2 * ((k : ℝ) + 2) / β) * cHat β (k + 1)) := by gcongr
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (cHat_pos hβ _).le

private theorem gross_increase (hβ : 0 < β) (hs : 0 < s) (k : ℕ)
    (hk : 128 * (1 + 2 / β) / s^2 ≤ (k : ℝ) + 2) :
    4 * (grossWeight s k * cHat β k ^ 2) ≤ grossWeight s (k + 1) * cHat β (k + 1) ^ 2 := by
  let x := s * (2 * (k : ℝ) + 3) / 4
  have he : grossWeight s (k + 1) = grossWeight s k * Real.exp x ^ 2 := by
    unfold grossWeight x
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [he, mul_assoc, ← mul_pow, mul_left_comm, show (4 : ℝ) = 2 ^ 2 by norm_num, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos (by norm_num) (cHat_pos hβ k)).le (exp_step hβ hs k hk) 2)
    (Real.exp_pos _).le

/-- Divergence holds even without the dimension cost. -/
theorem wilson_gross_diverges (hβ : 0 < β) (hs : 0 < s) :
    ¬ Summable (fun n : ℕ => grossWeight s (n + 3) * cHat β (n + 3) ^ 2) := by
  apply not_summable_of_ratio_norm_eventually_ge (r := 4) (by norm_num)
  · apply Eventually.frequently
    exact Eventually.of_forall fun n =>
      (norm_pos_iff.mpr (mul_pos (Real.exp_pos _) (sq_pos_of_pos (cHat_pos hβ _))).ne').ne'
  · obtain ⟨N, hN⟩ := exists_nat_gt (128 * (1 + 2 / β) / s^2)
    filter_upwards [eventually_ge_atTop N] with n hn
    unfold grossWeight
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact gross_increase hβ hs (n + 3) (by
      push_cast
      linarith [Nat.cast_le (α := ℝ) |>.mpr hn])

/-- Restoring the dimension in the squared coefficient preserves divergence. -/
theorem wilson_gross_mass_diverges (hβ : 0 < β) (hs : 0 < s) :
    ¬ Summable (fun n : ℕ => grossWeight s (n + 3) * (((n : ℝ) + 4) * cHat β (n + 3)) ^ 2) := by
  intro h
  apply wilson_gross_diverges hβ hs
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_ h
  intro n
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact pow_le_pow_left₀ (cHat_pos hβ _).le
    (le_mul_of_one_le_left (cHat_pos hβ _).le (by linarith [Nat.cast_nonneg (α := ℝ) n])) 2

private theorem poly_step (hβ : 0 < β) (n : ℕ) (hn : 8 * β ≤ (n : ℝ)) :
    polyTailWeight (n + 1) * ((((n + 1 : ℕ) : ℝ) + 4) * cHat β (n + 1 + 3)) ^ 2 ≤
      1 / 4 * (polyTailWeight n * (((n : ℝ) + 4) * cHat β (n + 3)) ^ 2) := by
  have hc : cHat β (n + 1 + 3) ≤ cHat β (n + 3) / 16 := by
    have hq := (wilson_ratio_bounds hβ (n + 3)).2
    have hr : β / (2 * (((n + 3 : ℕ) : ℝ) + 2)) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast
      linarith
    have hu := (div_le_iff₀ (cHat_pos hβ (n + 3))).mp (hq.trans hr)
    linarith only [hu]
  have h0 := cHat_pos hβ (n + 1 + 3)
  have h1 := cHat_pos hβ (n + 3)
  unfold polyTailWeight
  push_cast
  calc
    _ ≤ (2 * ((n : ℝ) + 4)) ^ 2 * (2 * (n + 1 : ℝ)) * (2 * (n + 2 : ℝ)) *
        (2 * ((n : ℝ) + 4) * (cHat β (n + 3) / 16)) ^ 2 := by
      gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) n]
    _ = _ := by ring

/-- The polynomial energy of the same untruncated Wilson coefficients is finite. -/
theorem wilson_poly_summable (hβ : 0 < β) :
    Summable (fun n : ℕ => polyTailWeight n * (((n : ℝ) + 4) * cHat β (n + 3)) ^ 2) := by
  apply summable_of_ratio_norm_eventually_le (r := 1/4) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * β)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (mul_nonneg (polyTailWeights.nonneg _) (sq_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg (polyTailWeights.nonneg _) (sq_nonneg _))]
  exact poly_step hβ n (hN.le.trans (Nat.cast_le.mpr hn))

/-- Full absolute character evaluation cost with the polynomial energy constant one. -/
theorem wilson_poly_evaluation (hβ : 0 < β) :
    Summable (fun n : ℕ => ((n : ℝ) + 4) ^ 2 * cHat β (n + 3)) ∧
      (∑' n : ℕ, ((n : ℝ) + 4) ^ 2 * cHat β (n + 3)) ≤
        Real.sqrt (∑' n : ℕ, polyTailWeight n * (((n : ℝ) + 4) * cHat β (n + 3)) ^ 2) := by
  let m (k : ℕ) := (((k : ℝ) + 1) * cHat β k) ^ 2
  have he (n : ℕ) : m (n + 3) = (((n : ℝ) + 4) * cHat β (n + 3)) ^ 2 := by
    unfold m
    push_cast
    ring
  have hs : Summable (fun n : ℕ => polyTailWeight n * m (n + 3)) := by
    simp_rw [he]
    exact wilson_poly_summable hβ
  have hb := polyTailWeights.evaluation (m := m) (fun _ => sq_nonneg _) hs
  have hd (n : ℕ) : ((n : ℝ) + 4) * Real.sqrt (m (n + 3)) = ((n : ℝ) + 4)^2 * cHat β (n + 3) := by
    rw [he, Real.sqrt_sq (mul_pos (by positivity) (cHat_pos hβ _)).le]
    ring
  simp_rw [hd] at hb
  simpa only [he, one_mul] using hb

end R35
