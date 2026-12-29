import Vendor.Whole.Dec24.FourRows.FourRows

/-!
# Formal Conjectures' weak Hall conjecture, from the tree's Hall bound

Formal Conjectures (@dafc97c4), `FormalConjectures/Wikipedia/Hall.lean`: `Hall.weak_hall_conjecture`, one of its 100 headline
open problems: for every `ε > 0` there is `C > 0` with `|y² − x³| > C |x|^{1/2 − ε}` whenever `y² ≠ x³`.

The tree's `RH.FourRows.hall_of_abc` (from OpenAI's abc and Alpöge's implications) gives, for every `δ > 0`, a `C₀` with
`|x| ≤ C₀ |x³ − y²|^{2+δ}`. With `e = ½ − ε` and `δ = 1/e − 2`, raising to the power `e` gives `|x|^e ≤ C₀^e |x³ − y²|`. For
`ε ≥ ½` the exponent is `≤ 0`, `|x|^e ≤ 1`, and `|y² − x³| ≥ 1` does it.
-/

set_option autoImplicit false

namespace RH.FormalConjectures

namespace FC.Hall

/-- Formal Conjectures' `Hall.HallIneq`. -/
def HallIneq (C : ℝ) (e : ℝ) : Prop :=
  ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 → |y ^ 2 - x ^ 3| > C * (|x| : ℝ) ^ e

/-- Formal Conjectures' `Hall.HallConjectureExp`. -/
def HallConjectureExp (e : ℝ) : Prop := ∃ C : ℝ, C > 0 ∧ HallIneq C e

end FC.Hall

/-- `|x|^e ≤ 1` for an integer `x` and `e ≤ 0`. -/
theorem abs_int_rpow_le_one {x : ℤ} {e : ℝ} (he : e ≤ 0) : (|(x : ℝ)|) ^ e ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [Int.cast_zero, abs_zero]
    rcases eq_or_lt_of_le he with h | h
    · rw [h, Real.rpow_zero]
    · rw [Real.zero_rpow h.ne]; norm_num
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hx
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 he

/-- **Formal Conjectures' weak Hall conjecture**: `Hall.weak_hall_conjecture`, in their words. -/
theorem weak_hall_conjecture (ε : ℝ) (hε : ε > 0) : FC.Hall.HallConjectureExp (2⁻¹ - ε) := by
  set e : ℝ := 2⁻¹ - ε with he_def
  rcases le_or_gt e 0 with hle | hlt
  · refine ⟨1 / 2, by norm_num, fun x y hxy => ?_⟩
    have hD : (1 : ℝ) ≤ |((y ^ 2 - x ^ 3 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hxy)
    have hb := abs_int_rpow_le_one (x := x) hle
    push_cast at hD ⊢
    nlinarith
  · -- `0 < e < ½`
    have he2 : e < 1 / 2 := by rw [he_def]; linarith
    set δ : ℝ := 1 / e - 2 with hδ_def
    have hδ : 0 < δ := by
      rw [hδ_def, sub_pos, lt_div_iff₀ hlt]; linarith
    have h2δ : (2 + δ) * e = 1 := by rw [hδ_def]; field_simp; ring
    obtain ⟨C₀, hC₀⟩ := RH.FourRows.hall_of_abc δ hδ
    set C₁ : ℝ := max C₀ 1 with hC₁
    have hC₁pos : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨(C₁ ^ e)⁻¹ / 2, by positivity, fun x y hxy => ?_⟩
    have hne : x ^ 3 ≠ y ^ 2 := fun h => hxy h.symm
    set D : ℝ := |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| with hD_def
    have hD1 : 1 ≤ D := by
      rw [hD_def, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have hD0 : 0 ≤ D := le_trans zero_le_one hD1
    have hx : |(x : ℝ)| ≤ C₁ * D ^ (2 + δ) := by
      have := hC₀ x y hne
      refine this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hD0 _))
    have hxe : |(x : ℝ)| ^ e ≤ C₁ ^ e * D := by
      calc |(x : ℝ)| ^ e ≤ (C₁ * D ^ (2 + δ)) ^ e :=
            Real.rpow_le_rpow (abs_nonneg _) hx hlt.le
        _ = C₁ ^ e * (D ^ (2 + δ)) ^ e := Real.mul_rpow hC₁pos.le (Real.rpow_nonneg hD0 _)
        _ = C₁ ^ e * D := by rw [← Real.rpow_mul hD0, h2δ, Real.rpow_one]
    have hCe : 0 < C₁ ^ e := Real.rpow_pos_of_pos hC₁pos e
    have hyx : |((y ^ 2 - x ^ 3 : ℤ) : ℝ)| = D := by
      rw [hD_def, ← abs_neg]; push_cast; ring_nf
    have key : (C₁ ^ e)⁻¹ / 2 * |(x : ℝ)| ^ e < D := by
      have h3 : (C₁ ^ e)⁻¹ * |(x : ℝ)| ^ e ≤ D := by
        rw [inv_mul_le_iff₀ hCe]; exact hxe
      have h4 : 0 ≤ (C₁ ^ e)⁻¹ * |(x : ℝ)| ^ e := by positivity
      linarith
    have hgoal : (C₁ ^ e)⁻¹ / 2 * |(x : ℝ)| ^ e < |((y ^ 2 - x ^ 3 : ℤ) : ℝ)| := by rw [hyx]; exact key
    push_cast at hgoal ⊢
    exact hgoal

end RH.FormalConjectures

#print axioms RH.FormalConjectures.weak_hall_conjecture
