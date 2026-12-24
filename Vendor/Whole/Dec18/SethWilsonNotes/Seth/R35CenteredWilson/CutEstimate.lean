import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutWeighted

set_option autoImplicit false
set_option maxHeartbeats 200000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cut

theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by positivity)

theorem tanh_mono : Monotone Real.tanh := by
  intro x y h
  rw [Real.tanh_eq, Real.tanh_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have ht : Real.exp x * Real.exp (-y) ≤ Real.exp y * Real.exp (-x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [h])
  linarith only [ht]

variable {L n : ℕ} [NeZero L]

local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

theorem contrast_cap (β : ℝ) (A : Finset (Link L)) (p : Pair L) {M : ℕ}
    (hm : (boundary A).card ≤ M) :
    |contrast β A p| ≤ Real.tanh (2 * |β| * (M:ℝ)) := by
  have hh := (field_cap β A p).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by positivity))
  obtain ⟨hn,hp⟩ := abs_le.mp hh
  unfold contrast
  refine abs_le.mpr ⟨?_, tanh_mono hp⟩
  rw [← Real.tanh_neg]
  exact tanh_mono hn

theorem product_cap (β : ℝ) (A : Fin n → Finset (Link L)) {M : Fin n → ℕ}
    (hm : ∀ i, (boundary (A i)).card ≤ M i) (p : Pair L) :
    |product β A p| ≤ ∏ i, Real.tanh (2 * |β| * (M i:ℝ)) := by
  rw [product, Finset.abs_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    (fun i _ => contrast_cap β (A i) p (hm i))

theorem retained_bound (β : ℝ) (A : Fin n → Finset (Link L)) {c : ℝ}
    (hc : ∀ p, |product β A p| ≤ c) {F : Ω → ℝ} (hf : Continuous F)
    (hzF : E β F = 0) :
    retained β A F ≤ c ^ 2 * E β (fun U => F U ^ 2) := by
  have ht : Continuous (fun p => (product β A p * diff F p)^2) :=
    ((continuous_product β A).mul (diff_cont hf)).pow 2
  have hu : Continuous (fun p => diff F p ^ 2) := (diff_cont hf).pow 2
  rw [← diff_square β hf hzF, retained, average, average, ← mul_div_assoc, ← integral_const_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply integral_mono (average_integrable β ht) ((average_integrable β hu).const_mul _)
  intro p
  simp only [mul_pow]
  rw [mul_left_comm (c ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hc p).trans (le_abs_self c))) (sq_nonneg _))
    (Real.exp_pos _).le

theorem retained_cap {M : ℕ} (β : ℝ) (A : Fin n → Finset (Link L))
    (hm : ∀ i, (boundary (A i)).card ≤ M) {F : Ω → ℝ} (hf : Continuous F) (hzF : E β F = 0) :
    retained β A F ≤ (Real.tanh (2 * |β| * (M:ℝ)) ^ n) ^ 2 * E β (fun U => F U ^ 2) := by
  apply retained_bound β A _ hf hzF
  intro p
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    product_cap β A (M := fun _ => M) hm p

/-- Nonuniform cuts permit different surface sizes at each lag. -/
theorem centered_product {M : Fin n → ℕ} (β : ℝ) (A : Fin n → Finset (Link L))
    (hd : ∀ i j, i ≠ j → Disjoint (boundary (A i)) (boundary (A j)))
    (hm : ∀ i, (boundary (A i)).card ≤ M i)
    {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hF : ∀ i, Supports (A i) F) (hJ : ∀ i, Supports (A i)ᶜ J)
    (hzF : E β F = 0) (hzJ : E β J = 0) :
    |E β (fun U => F U * J U)| ≤ (∏ i, Real.tanh (2 * |β| * (M i:ℝ))) *
      Real.sqrt (E β (fun U => F U ^ 2)) * Real.sqrt (E β (fun U => J U ^ 2)) := by
  let c := ∏ i, Real.tanh (2 * |β| * (M i:ℝ))
  have hc : 0 ≤ c := Finset.prod_nonneg fun _ _ => tanh_nonneg (by positivity)
  have hh := Real.sqrt_le_sqrt (retained_bound β A (product_cap β A hm) hf hzF)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc] at hh
  exact (weighted_centered β A hd hf hj hF hJ hzF hzJ).trans
    (mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _))

theorem centered {M : ℕ} (β : ℝ) (A : Fin n → Finset (Link L))
    (hd : ∀ i j, i ≠ j → Disjoint (boundary (A i)) (boundary (A j)))
    (hm : ∀ i, (boundary (A i)).card ≤ M)
    {F J : Ω → ℝ} (hf : Continuous F) (hj : Continuous J)
    (hF : ∀ i, Supports (A i) F) (hJ : ∀ i, Supports (A i)ᶜ J)
    (hzF : E β F = 0) (hzJ : E β J = 0) :
    |E β (fun U => F U * J U)| ≤ Real.tanh (2 * |β| * (M:ℝ)) ^ n *
      Real.sqrt (E β (fun U => F U ^ 2)) * Real.sqrt (E β (fun U => J U ^ 2)) := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    centered_product (M := fun _ => M) β A hd hm hf hj hF hJ hzF hzJ

end R35.Cut
