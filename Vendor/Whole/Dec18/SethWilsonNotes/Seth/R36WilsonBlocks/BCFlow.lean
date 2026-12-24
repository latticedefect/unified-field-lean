import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace R35.Block

noncomputable def nextEdge (c : ℝ) : ℝ := c ^ 2 / (1 - 2 * c ^ 2)

noncomputable def stepC (δ : ℝ) : ℝ := 1 / (2 * (1 + δ))

theorem stepC_nonneg {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ stepC δ := by
  unfold stepC
  positivity

theorem stepC_le {δ : ℝ} (hδ : 0 ≤ δ) : stepC δ ≤ 1 / 2 := by
  unfold stepC
  refine one_div_le_one_div_of_le (by norm_num) ?_
  linarith

theorem stepC_lt {δ : ℝ} (hδ : 0 < δ) : stepC δ < 1 / 2 := by
  unfold stepC
  refine one_div_lt_one_div_of_lt (by norm_num) ?_
  linarith

theorem nextEdge_stepC {δ : ℝ} (hδ : 0 ≤ δ) :
    nextEdge (stepC δ) = stepC (4 * δ + 2 * δ ^ 2) := by
  have hs := pow_le_pow_left₀ (stepC_nonneg hδ) (stepC_le hδ) 2
  have hden : 0 < 1 - 2 * stepC δ ^ 2 := by linarith
  rw [nextEdge, div_eq_iff hden.ne']
  unfold stepC
  field_simp
  ring

theorem next_step_le {δ : ℝ} (hδ : 0 ≤ δ) :
    nextEdge (stepC δ) ≤ stepC (4 * δ) := by
  rw [nextEdge_stepC hδ]
  unfold stepC
  refine one_div_le_one_div_of_le (by positivity) ?_
  linarith [sq_nonneg δ]

theorem sq_ratio {c : ℝ} (hc : 0 ≤ c) (hs : c ≤ 1 / 2) :
    let d := Real.sqrt (c ^ 2 / (1 - c ^ 2))
    0 ≤ d ∧ d ^ 2 < 1 / 2 ∧ (Real.sqrt (d ^ 2 / (1 - d ^ 2))) ^ 2 = nextEdge c := by
  intro d
  have hsq := pow_le_pow_left₀ hc hs 2
  have hden : 0 < 1 - c ^ 2 := by linarith
  have hd : d ^ 2 = c ^ 2 / (1 - c ^ 2) := Real.sq_sqrt (div_nonneg (sq_nonneg c) hden.le)
  have hlim : d ^ 2 < 1 / 2 := by
    rw [hd, div_lt_iff₀ hden]
    linarith
  refine ⟨Real.sqrt_nonneg _, hlim, ?_⟩
  have hpos : 0 < 1 - d ^ 2 := by linarith
  have hend : 0 < 1 - 2 * c ^ 2 := by linarith
  rw [Real.sq_sqrt (div_nonneg (sq_nonneg d) hpos.le), nextEdge,
    div_eq_div_iff hpos.ne' hend.ne']
  linear_combination (eq_div_iff hden.ne').mp hd

end R35.Block
