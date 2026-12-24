import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.CharExpansion
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.SU2Diag

/-!
# Scalar character factors for a three-element average

These statements concern character values. They do not identify a Wilson operator
with the scalar factors, or bound the radial part of a conjugation average.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace R35.Cube

noncomputable def traceFactor (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 + 2 * x k / ((k : ℝ) + 1)) / 3

def OrderThreeBounds (x : ℕ → ℝ) : Prop :=
  (∀ k, x (k + 3) = x k) ∧
  (∀ k, 1 ≤ k → 0 ≤ traceFactor x k ∧ traceFactor x k ≤ 1 / 2) ∧
  (∀ l, 1 ≤ l → traceFactor x (2 * l) ≤ 3 / 7) ∧
  traceFactor x 3 = 1 / 2 ∧ traceFactor x 6 = 3 / 7

def OrderThreeLaw : Prop :=
  ∀ x : ℕ → ℝ, x 0 = 1 → x 1 = -1 →
    (∀ k, -x (k + 1) = x (k + 2) + x k) → OrderThreeBounds x

/-- Sharp scalar bounds from the character recurrence at half-trace −1/2. -/
theorem order_three_multiplier : OrderThreeLaw := by
  intro x h0 h1 step
  have h2 : x 2 = 0 := by
    have e : -x 1 = x 2 + x 0 := step 0
    linarith only [e, h0, h1]
  have period (k : ℕ) : x (k + 3) = x k := by
    have e : -x (k + 2) = x (k + 3) + x (k + 1) := step (k + 1)
    linarith only [e, step k]
  have bounds (k : ℕ) : -1 ≤ x k ∧ x k ≤ 1 := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hs : k < 3
      · interval_cases k <;> norm_num [h0, h1, h2]
      rw [show k = k - 3 + 3 by omega, period]
      exact ih (k - 3) (by omega)
  have h3 : x 3 = 1 := (period 0).trans h0
  have h4 : x 4 = -1 := (period 1).trans h1
  have h6 : x 6 = 1 := (period 3).trans h3
  refine ⟨period, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
    constructor
    · have hlow : -1 ≤ 2 * x k / ((k : ℝ) + 1) := by
        apply (le_div_iff₀ (by positivity)).2
        linarith only [h, (bounds k).1]
      unfold traceFactor
      linarith only [hlow]
    · by_cases hs : k < 3
      · interval_cases k <;> norm_num [traceFactor, h1, h2]
      have hlarge : (3 : ℝ) ≤ k := by exact_mod_cast le_of_not_gt hs
      have hu : 2 * x k / ((k : ℝ) + 1) ≤ 1 / 2 := by
        apply (div_le_iff₀ (by positivity)).2
        linarith only [hlarge, (bounds k).2]
      unfold traceFactor
      linarith only [hu]
  · intro l hl
    by_cases hs : l < 3
    · interval_cases l <;> norm_num [traceFactor, h2, h4]
    have hlarge : (6 : ℝ) ≤ ((2 * l : ℕ) : ℝ) := by
      exact_mod_cast (show 6 ≤ 2 * l by omega)
    have hu : 2 * x (2 * l) / (((2 * l : ℕ) : ℝ) + 1) ≤ 2 / 7 := by
      apply (div_le_iff₀ (by positivity)).2
      linarith only [hlarge, (bounds (2 * l)).2]
    unfold traceFactor
    linarith only [hu]
  · norm_num [traceFactor, h3]
  · norm_num [traceFactor, h6]

open StatementsV3 YMCentre.Toy2D
open YMCentre.Compactified (halfReTr cartan)

/-- The native SU(2) characters, indexed by doubled spin. -/
theorem character_three (g : SUN 2) (hg : halfReTr g = -1 / 2) :
    OrderThreeBounds (fun k => chiK k g) := by
  refine order_three_multiplier _ (chiK_zero g) ?_ ?_
  · rw [← two_halfReTr_mul_chiK_zero, hg, chiK_zero]
    norm_num
  · intro k
    rw [← two_halfReTr_mul_chiK, hg]
    ring

theorem character_cartan_three :
    OrderThreeBounds (fun k => chiK k (cartan (2 * Real.pi / 3))) := by
  apply character_three
  rw [halfReTr_cartan, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- At angle π/2 odd characters vanish but even characters alternate signs. -/
theorem character_quarter_turn (n : ℕ) :
    chiK (2 * n) (cartan (Real.pi / 2)) = (-1) ^ n ∧
    chiK (2 * n + 1) (cartan (Real.pi / 2)) = 0 := by
  have ht : halfReTr (cartan (Real.pi / 2)) = 0 := by
    rw [halfReTr_cartan, Real.cos_pi_div_two]
  induction n with
  | zero =>
    constructor
    · exact (chiK_zero _).trans (pow_zero _).symm
    · rw [Nat.mul_zero, Nat.zero_add, ← two_halfReTr_mul_chiK_zero, ht, mul_zero, zero_mul]
  | succ n ih =>
    have e := two_halfReTr_mul_chiK (2 * n) (cartan (Real.pi / 2))
    have f := two_halfReTr_mul_chiK (2 * n + 1) (cartan (Real.pi / 2))
    rw [ht] at e f
    rw [Nat.mul_succ, pow_succ]
    constructor
    · linarith only [e, ih.1]
    · linarith only [f, ih.2]

/-- A three-term conjugation average fixes every radial observable pointwise. -/
theorem radial_fixed (f : ℝ → ℝ) (g U : SUN 2) :
    (f (halfReTr U) + f (halfReTr (g * U * g⁻¹)) + f (halfReTr (g⁻¹ * U * g))) / 3 =
      f (halfReTr U) := by
  have h := halfReTr_conj g⁻¹ U
  rw [inv_inv] at h
  rw [halfReTr_conj, h]
  ring

/-- The fixed radial subspace still contains nonconstant functions after centering. -/
theorem radial_nonconstant (c : ℝ) :
    chiK 2 (cartan 0) - c ≠ chiK 2 (cartan (Real.pi / 2)) - c := by
  rw [chiK_two, chiK_two, halfReTr_cartan, halfReTr_cartan,
    Real.cos_zero, Real.cos_pi_div_two]
  linarith

end R35.Cube
