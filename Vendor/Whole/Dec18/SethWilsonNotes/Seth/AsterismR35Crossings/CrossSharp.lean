import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPowers
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossContraction
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossJointTransfer

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

namespace R35.Cross

noncomputable section

local notation "G" => SUN 2

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L : ℕ} [NeZero L] {β p : ℝ}

/-- A single joint operator envelope controls any real exponent at least one. -/
theorem joint_powers {Ω : Type} [TopologicalSpace Ω]
    (hβ : 0 ≤ β) (h : β ≤ 3/50) (hp : 1 ≤ p)
    (P : Pattern) (Z : C(Ω × X × Y, E → G)) (U : Ω) :
    mass μ ν β (41/50) p P Z U ≤ ((1:ℝ)/40) ^ p := by
  apply sum_powers_le _ _ hp (fun S _ => mul_nonneg (fac_nonneg S.card) (norm_nonneg _))
  apply le_trans _ (joint_norm μ ν P Z hβ h U)
  exact Finset.sum_le_sum fun S _ => mul_le_of_le_one_left (norm_nonneg _) (fac_bounds S.card).2

private theorem root_bound {r : ℝ} (hp : 1 ≤ p) (h0 : 0 ≤ r) (h : r ≤ ((1:ℝ)/40)^p) :
    r ^ (1/p) ≤ 1/40 := by
  have hp0 := zero_lt_one.trans_le hp
  have ht := Real.rpow_le_rpow h0 h (by positivity : 0 ≤ 1/p)
  rwa [one_div, Real.rpow_rpow_inv (by positivity) hp0.ne', ← one_div] at ht

theorem joint_config {Ω : Type} [TopologicalSpace Ω]
    (hβ : 0 ≤ β) (h : β ≤ 3/50) (hp : 1 ≤ p)
    (P : Pattern) (Z : C(Ω × X × Y, E → G)) (U : Ω) :
    atConfig μ ν β p P Z U ≤ 1/40 :=
  root_bound hp (mass_nonneg μ ν β (41/50) p P Z U) (joint_powers μ ν hβ h hp P Z U)

/-- The full Wilson action is retained in both the numerator and the normalizer. -/
theorem joint_wilson (hβ : 0 ≤ β) (h : β ≤ 3/50) (hp : 1 ≤ p)
    (P : Pattern) (Z : C(LatticeConfig 2 L × X × Y, E → G)) :
    let f := mass μ ν β (41/50) p P Z
    Integrable (fun U => f U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      wilsonValue μ ν β p P Z ≤ 1/40 := by
  intro f
  let w := fun U => Real.exp (-wilsonAction 2 L β U)
  have hw : Continuous w := Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg
  have hi := (wilson_mass_le μ ν Z (zero_le_one.trans hp) (triangle_uniform hβ h P)).1
  refine ⟨hi, root_bound hp (wilson_mass_nonneg μ ν β (41/50) p P Z) ?_⟩
  apply (div_le_iff₀ (wilsonPartitionFunction_pos 2 L β)).mpr
  change (∫ U, f U * w U ∂(latticeHaar 2 L)) ≤
    ((1:ℝ)/40) ^ p * ∫ U, w U ∂(latticeHaar 2 L)
  rw [← integral_const_mul]
  exact integral_mono hi ((integrable_config_of_continuous hw).const_mul _)
    fun U => mul_le_mul_of_nonneg_right (joint_powers μ ν hβ h hp P Z U) (Real.exp_pos _).le

theorem joint_response (hβ : 0 ≤ β) (h : β ≤ 3/50) (hp : 1 ≤ p)
    (P : Pattern) (j : Fin 4) (Z : C(LatticeConfig 2 L × X × Y, E → G)) :
    let d := dst (din P.m j)
    (∀ U, atConfig μ ν β p P Z U ≤ 2/5 * d) ∧ wilsonValue μ ν β p P Z ≤ 2/5 * d := by
  have he : (1:ℝ)/40 ≤ 2/5 * dst (din P.m j) := by linarith only [dst_lower (six_le_din P.m j)]
  exact ⟨fun U => (joint_config μ ν hβ h hp P Z U).trans he,
    (joint_wilson μ ν hβ h hp P Z).2.trans he⟩

end

end R35.Cross
