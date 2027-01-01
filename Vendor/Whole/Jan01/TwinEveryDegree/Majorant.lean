import Mathlib

/-!
# Majorants of real polynomials

The bound `|[zⁱ] H_h| ≤ r^{−i} · (majorant of H_h)(r)` of Lichtman's main term (p. 2, Cauchy's bound on `|z| = √q`), in coefficient
form: `g` majorises `f` when `g` has nonnegative coefficients and `|fₖ| ≤ gₖ` for every `k`; majorants add and multiply, and
`|fᵢ| rⁱ ≤ g(r)` for `r > 0`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

/-- `g` majorises `f`: `g` has nonnegative coefficients and `|fₖ| ≤ gₖ` for every `k`. -/
def Maj (f g : ℝ[X]) : Prop := (∀ k, 0 ≤ g.coeff k) ∧ ∀ k, |f.coeff k| ≤ g.coeff k

theorem maj_self_of_nonneg {g : ℝ[X]} (hg : ∀ k, 0 ≤ g.coeff k) : Maj g g :=
  ⟨hg, fun k => by rw [abs_of_nonneg (hg k)]⟩

theorem maj_add {f₁ f₂ g₁ g₂ : ℝ[X]} (h₁ : Maj f₁ g₁) (h₂ : Maj f₂ g₂) : Maj (f₁ + f₂) (g₁ + g₂) :=
  ⟨fun k => by rw [coeff_add]; exact add_nonneg (h₁.1 k) (h₂.1 k),
    fun k => by rw [coeff_add, coeff_add]; exact (abs_add_le _ _).trans (add_le_add (h₁.2 k) (h₂.2 k))⟩

theorem maj_neg {f g : ℝ[X]} (h : Maj f g) : Maj (-f) g :=
  ⟨h.1, fun k => by rw [coeff_neg, abs_neg]; exact h.2 k⟩

theorem maj_sub {f₁ f₂ g₁ g₂ : ℝ[X]} (h₁ : Maj f₁ g₁) (h₂ : Maj f₂ g₂) : Maj (f₁ - f₂) (g₁ + g₂) := by
  rw [sub_eq_add_neg]; exact maj_add h₁ (maj_neg h₂)

theorem maj_mul {f₁ f₂ g₁ g₂ : ℝ[X]} (h₁ : Maj f₁ g₁) (h₂ : Maj f₂ g₂) : Maj (f₁ * f₂) (g₁ * g₂) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [coeff_mul]; exact sum_nonneg fun x _ => mul_nonneg (h₁.1 _) (h₂.1 _)
  · rw [coeff_mul, coeff_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (h₁.2 _) (h₂.2 _) (abs_nonneg _) (h₁.1 _)

theorem maj_one : Maj (1 : ℝ[X]) 1 :=
  maj_self_of_nonneg fun k => by rw [coeff_one]; split_ifs <;> norm_num

theorem maj_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ[X]) (h : ∀ i ∈ s, Maj (f i) (g i)) :
    Maj (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using maj_one
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact maj_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem maj_C_mul_X_pow (c : ℝ) (n : ℕ) : Maj (C c * X ^ n) (C |c| * X ^ n) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [coeff_C_mul_X_pow]; split_ifs <;> simp
  · rw [coeff_C_mul_X_pow, coeff_C_mul_X_pow]; split_ifs <;> simp

theorem maj_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ[X]) (h : ∀ i ∈ s, Maj (f i) (g i)) :
    Maj (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun k => by simp, fun k => by simp⟩
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact maj_add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

/-- **A coefficient is bounded by a majorant's value**: `|fᵢ| rⁱ ≤ g(r)` for `r > 0`. -/
theorem coeff_le_eval {f g : ℝ[X]} (h : Maj f g) {r : ℝ} (hr : 0 < r) (i : ℕ) :
    |f.coeff i| * r ^ i ≤ g.eval r := by
  refine (mul_le_mul_of_nonneg_right (h.2 i) (pow_nonneg hr.le i)).trans ?_
  rw [eval_eq_sum_range]
  by_cases hi : i < g.natDegree + 1
  · exact single_le_sum (f := fun k => g.coeff k * r ^ k)
      (fun k _ => mul_nonneg (h.1 k) (pow_nonneg hr.le k)) (mem_range.2 hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    exact sum_nonneg fun k _ => mul_nonneg (h.1 k) (pow_nonneg hr.le k)

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.maj_prod
#print axioms RH.TwinEveryDegree.coeff_le_eval
