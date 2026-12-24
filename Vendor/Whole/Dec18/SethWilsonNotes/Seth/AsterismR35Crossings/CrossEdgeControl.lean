import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFactor

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3 YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

namespace R35.Cross

local notation "G" => SUN 2
local notation "H" => sunHaar 2

theorem mean_trace : (∫ U, halfReTr U ∂H) = 0 := by
  have hχ := char_orthonormal openSU2CharacterStatements 1 0
  simp only [← two_halfReTr_mul_chiK_zero, chiK_zero, mul_one, integral_const_mul,
    if_neg (by decide : (1 : ℕ) ≠ 0)] at hχ
  linarith

variable {β : ℝ}

private theorem trace_bound (hβ : 0 ≤ β) (U : G) : |β * halfReTr U| ≤ β := by
  rw [abs_mul, abs_of_nonneg hβ]
  exact mul_le_of_le_one_right hβ (abs_halfReTr_le U)

private theorem plaquette_upper (hβ : 0 ≤ β) (hs : β ≤ 1) (U : G) :
    plaqWeight β U ≤ β * halfReTr U + (1 + β ^ 2) := by
  have h := trace_bound hβ U
  have hr := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (h.trans hs))
  have hq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hq
  unfold plaqWeight
  linarith only [hr, hq]

/-- The zero trace mean removes the linear term in the normalizer. -/
theorem Z_bounds (hβ : 0 ≤ β) (hs : β ≤ 1) : 1 ≤ Zβ β ∧ Zβ β ≤ 1 + β ^ 2 := by
  have hi := (integrable_sunHaar continuous_halfReTr).const_mul β
  have hj := integrable_sunHaar (continuous_plaqWeight β)
  have hlo := integral_mono (hi.add (integrable_const (1 : ℝ))) hj
    (fun U => Real.add_one_le_exp (β * halfReTr U))
  have hhi := integral_mono hj (hi.add (integrable_const (1 + β ^ 2))) (plaquette_upper hβ hs)
  erw [integral_add hi (integrable_const _), integral_const_mul, mean_trace, integral_const,
    probReal_univ, one_smul, mul_zero, zero_add] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem density_error (hβ : 0 ≤ β) (hs : β ≤ 1) (U : G) :
    |Triangle.D β U - 1| ≤ β + β ^ 2 := by
  obtain ⟨hl, hu⟩ := Z_bounds hβ hs
  have hp : β * halfReTr U + 1 ≤ plaqWeight β U := Real.add_one_le_exp _
  obtain ⟨ht, ht'⟩ := abs_le.mp (trace_bound hβ U)
  have h : |plaqWeight β U - Zβ β| ≤ β + β^2 := by
    apply abs_le.mpr
    constructor <;> linarith only [ht, ht', hp, hl, hu, plaquette_upper hβ hs U]
  rw [Triangle.D, div_sub_one (Zβ_pos β).ne', abs_div, abs_of_pos (Zβ_pos β)]
  exact (div_le_self (abs_nonneg _) hl).trans h

theorem label_error (hβ : 0 ≤ β) (hs : β ≤ 1) :
    EdgeControl β (41/50) (50/41 * (β + β ^ 2)) := by
  intro a ha U
  have hw : |((41/50 : ℝ)^a)| ≤ 50/41 := by
    rcases ha with rfl | rfl | rfl <;> norm_num
  rw [abs_mul]
  exact mul_le_mul hw (density_error hβ hs U) (abs_nonneg _) (by norm_num)

private theorem edge_at {t δ : ℝ} (hβ : 0 ≤ β) (h : β ≤ t) (ht : t ≤ 1)
    (hd : 50/41 * (t + t^2) ≤ δ) : EdgeControl β (41/50) δ := by
  intro a ha U
  apply (label_error hβ (h.trans ht) a ha U).trans
  apply le_trans _ hd
  gcongr

theorem edge_control32 (hβ : 0 ≤ β) (h : β ≤ 1/32) : EdgeControl β (41/50) (1/25) :=
  edge_at hβ h (by norm_num) (by norm_num)

theorem edge_control1000 (hβ : 0 ≤ β) (h : β ≤ 1/1000) : EdgeControl β (41/50) (1/500) :=
  edge_at hβ h (by norm_num) (by norm_num)

end R35.Cross
