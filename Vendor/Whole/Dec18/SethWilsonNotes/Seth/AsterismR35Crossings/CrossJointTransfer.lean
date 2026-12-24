import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossJoint
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossTriangleBound
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossProbe

set_option autoImplicit false
set_option maxHeartbeats 200000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Cross

local notation "G" => SUN 2

theorem signed_le {A B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (s : Finset A) (f : A → B) {w : A → ℝ} (hw : ∀ i ∈ s, |w i| ≤ 1) :
    ‖∑ i ∈ s, w i • f i‖ ≤ ∑ i ∈ s, ‖f i‖ := by
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i hi => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw i hi)

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {Ω : Type} [TopologicalSpace Ω] (P : Pattern) (Z : C(Ω × X × Y, E → G))
  {β : ℝ}

/-- All masks share one envelope because each nonempty subgraph lies
in exactly one mask. No decoupling of the two side coordinates is used. -/
theorem joint_norm (hβ : 0 ≤ β) (h : β ≤ 3/50) (U : Ω) :
    (∑ S ∈ P.masks, ‖T μ ν β (41/50) P S Z U‖) ≤ 1/40 := by
  apply le_trans _ (joint_sum P)
  refine Finset.sum_le_sum fun S hS => ?_
  have hb := kernel_triangle (edge_control50 hβ h) hS
  have hn := (abs_nonneg _).trans (hb 1)
  exact (act_le μ ν (slice _ _ _ _ Z U)).trans
    ((ContinuousMap.norm_le _ hn).mpr fun z => hb (Z (U,z)))

/-- A coherent sum of actual operators. The coefficients may include
the crossing factors and signs, or all equal one. -/
def combine (β α : ℝ) (w : Finset E → ℝ) (U : Ω) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  ∑ S ∈ P.masks, w S • T μ ν β α P S Z U

theorem combine_le (hβ : 0 ≤ β) (h : β ≤ 3/50) {w : Finset E → ℝ}
    (hw : ∀ S ∈ P.masks, |w S| ≤ 1) (U : Ω) :
    ‖combine μ ν P Z β (41/50) w U‖ ≤ 1/40 :=
  (signed_le _ _ hw).trans (joint_norm μ ν P Z hβ h U)

theorem combine_ae (β α : ℝ) (w : Finset E → ℝ) (U : Ω) (f : Lp ℝ 2 ν) :
    ∀ᵐ x ∂μ, combine μ ν P Z β α w U f x =
      ∫ y, (∑ S ∈ P.masks, w S * kernel β α P S (Z (U,x,y))) * f y ∂ν := by
  have ht := operator_ae μ ν (∑ S ∈ P.masks, w S • slice β α P S Z U) f
  simp only [map_sum, map_smul, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul] at ht
  exact ht

theorem normalized_sum_le (hβ : 0 ≤ β) (h : β ≤ 3/50) {d : ℕ} (hd : 6 ≤ d) (U : Ω) :
    (∑ S ∈ P.masks,
      ‖(fac S.card / dst d) • T μ ν β (41/50) P S Z U‖) ≤ 2/5 := by
  apply le_trans (b := (∑ S ∈ P.masks, ‖T μ ν β (41/50) P S Z U‖) / dst d)
  · rw [Finset.sum_div]
    refine Finset.sum_le_sum fun S _ => ?_
    obtain ⟨h0,h1⟩ := fac_bounds S.card
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 (dst_pos hd).le),
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) h1) (dst_pos hd).le
  rw [div_le_iff₀ (dst_pos hd)]
  exact (joint_norm μ ν P Z hβ h U).trans (by linarith only [dst_lower hd])

end R35.Cross
