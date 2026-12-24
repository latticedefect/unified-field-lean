import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCInterface

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 R35.Cross R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace

namespace R35.Block

variable {L : ℕ} [NeZero L] (d : Fin 4) (β : ℝ)
local notation "Ω" => LatticeConfig 2 L

private theorem rim_physical_smul (a : ℝ) (F : C(Ω, ℝ)) :
    physical d β (a • F) = a • physical d β F := by
  unfold physical state
  rw [← map_smul]
  apply congrArg (embed (latticeHaar 2 L))
  ext U
  simp [amplitude, orient, mul_left_comm]

omit [NeZero L] in
private theorem rim_support_smul {S : Finset (Link L)} {F : C(Ω, ℝ)}
    (a : ℝ) (hf : Supports S F) : Supports S (a • F) :=
  fun x y he => congrArg (fun t : ℝ => a • t) (hf x y he)

private theorem rim_center_smul {S : Finset (Link L)} {F : C(Ω, ℝ)}
    (a : ℝ) (hf : CenteredOff d β S F) : CenteredOff d β S (a • F) := by
  intro J hj
  rw [rim_physical_smul, real_inner_smul_right, hf J hj, mul_zero]

/-- Crosswise scaling gives the product bound without changing either rim or
the common exterior. Vanishing physical vectors need no rescaling. -/
theorem rim_of_energy (A B : Finset (Link L)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ U V : C(Ω, ℝ), Supports (rim A B) U → Supports (rim B A) V →
      CenteredOff d β (A ∪ B) U → CenteredOff d β (A ∪ B) V →
      2 * ⟪physical d β U, physical d β V⟫ ≤
        c * (‖physical d β U‖ ^ 2 + ‖physical d β V‖ ^ 2)) :
    RimTest d β A B c := by
  intro U V hu hv hu0 hv0
  rcases (norm_nonneg (physical d β U)).eq_or_lt with hz | hp
  · rw [norm_eq_zero.mp hz.symm, inner_zero_left]
    exact mul_nonneg (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)
  rcases (norm_nonneg (physical d β V)).eq_or_lt with hz | hq
  · rw [norm_eq_zero.mp hz.symm, inner_zero_right]
    exact mul_nonneg (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)
  have hs := h (‖physical d β V‖ • U) (‖physical d β U‖ • V)
    (rim_support_smul _ hu) (rim_support_smul _ hv)
    (rim_center_smul d β _ hu0) (rim_center_smul d β _ hv0)
  simp only [rim_physical_smul, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hq] at hs
  refine le_of_mul_le_mul_left ?_ (mul_pos hp hq)
  linarith only [hs]

/-- The quadratic bound has the same constant as the rim test. -/
theorem rim_energy (A B : Finset (Link L)) {c : ℝ} (hc : 0 ≤ c)
    (ht : RimTest d β A B c) (U V : C(Ω, ℝ))
    (hu : Supports (rim A B) U) (hv : Supports (rim B A) V)
    (hu0 : CenteredOff d β (A ∪ B) U) (hv0 : CenteredOff d β (A ∪ B) V) :
    2 * ⟪physical d β U, physical d β V⟫ ≤
      c * (‖physical d β U‖ ^ 2 + ‖physical d β V‖ ^ 2) := by
  linarith only [ht U V hu hv hu0 hv0,
    mul_nonneg hc (sq_nonneg (‖physical d β U‖ - ‖physical d β V‖))]

end R35.Block
