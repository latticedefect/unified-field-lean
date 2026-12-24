import Mathlib
import Theorems.Thm_RH_Ruelle_AsanoLemma_asano_general
open Metric
/-- The three-component, degree-one case of the sphere theorem, from the tree's Asano lemma. -/
theorem grace_three_one (A B C D : ℂ)
    (h : ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → A + B * x + C * y + D * (x * y) ≠ 0) : (A + D) / 2 ≠ 0 := by
  have ho : IsOpen {p : ℂ × ℂ | A + B * p.1 + C * p.2 + D * (p.1 * p.2) ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hs : closedBall (0 : ℂ × ℂ) 1 ⊆ {p : ℂ × ℂ | A + B * p.1 + C * p.2 + D * (p.1 * p.2) ≠ 0} := by
    intro p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hp
    exact h p.1 p.2 hp.1 hp.2
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ × ℂ) 1).exists_thickening_subset_open ho hs
  rw [thickening_closedBall hδ zero_le_one] at hsub
  set r : ℝ := δ + 1 with hr
  have hr1 : 1 < r := by linarith
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
  have key := (RH.Ruelle.AsanoLemma.asano_general A (B * r) (C * r) (D * (r * r)) (fun x y hx hy => by
    have hm : ((r : ℂ) * x, (r : ℂ) * y) ∈ ball (0 : ℂ × ℂ) r := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r)]
      constructor <;> nlinarith
    have := hsub hm
    simp only [Set.mem_setOf_eq] at this
    intro h0; apply this; linear_combination h0)).2 (1 / ((r : ℂ) * r)) (by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r), norm_one,
        div_lt_one (by positivity)]
      nlinarith)
  intro h0; apply key
  have : D * (↑r * ↑r) * (1 / (↑r * ↑r)) = D := by field_simp
  rw [this]; linear_combination 2 * h0
#print axioms grace_three_one
