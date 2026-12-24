import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossSharp

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3

namespace R35.Cross

noncomputable section

local notation "G" => SUN 2

theorem draw_joint {u : Draw → ℝ} (hu : ∀ ω, u ω ≤ 1/40) : drawMean u ≤ 1/40 := by
  have he : (∑ ω, logFloor (u ω)) ≤ ∑ _ω : Draw, Real.log (1/40) := by
    refine Finset.sum_le_sum fun ω _ => Real.log_le_log ?_ (max_le (hu ω) (by norm_num))
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10^30) (le_max_right _ _)
  rw [Finset.sum_const, Finset.card_univ, card_draw, nsmul_eq_mul] at he
  push_cast at he
  refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (by norm_num : (0:ℝ) < 1/40))
  linarith only [he]

theorem profile_joint (m j : Fin 4) (v : Pattern → ℝ)
    (hv : ∀ P, P.m = m → v P ≤ 1/40) :
    profileValue m v / dst (din m j) ≤ 2/5 := by
  have ht : profileValue m v ≤ 1/40 := by
    unfold profileValue
    split
    · exact hv _ rfl
    · exact Finset.sup'_le _ _ fun τ _ => draw_joint fun ω => hv _ rfl
  rw [div_le_iff₀ (dst_pos (six_le_din m j))]
  linarith only [ht, dst_lower (six_le_din m j)]

private theorem profile_exponent (j : Fin 4) : 1 ≤ exponent j := by
  rcases exponent_cases j with h | h <;> rw [h] <;> norm_num

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L : ℕ} [NeZero L] {β : ℝ}

/-- The joint estimate charges each nonempty subgraph once over the entire mask family. -/
theorem joint_profiles (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (Z : Fin 4 → Fin 4 → Pattern → C(LatticeConfig 2 L × X × Y, E → G)) :
    (∀ U, maxRatio (fun m j P => atConfig μ ν β (exponent j) P (Z m j P) U) ≤ 2/5) ∧
      maxRatio (fun m j P => wilsonValue μ ν β (exponent j) P (Z m j P)) ≤ 2/5 := by
  constructor
  · intro U
    exact Finset.sup'_le _ _ fun mj _ => profile_joint mj.1 mj.2 _ fun P _ =>
      joint_config μ ν hβ h (profile_exponent mj.2) P (Z mj.1 mj.2 P) U
  · exact Finset.sup'_le _ _ fun mj _ => profile_joint mj.1 mj.2 _ fun P _ =>
      (joint_wilson μ ν hβ h (profile_exponent mj.2) P (Z mj.1 mj.2 P)).2

/-- Both maxima use the same assignments of actual Wilson plaquettes, boundary
multipliers and mask families. Shared links and repeated probes are permitted. -/
theorem joint_plaquette_contraction (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (x : Fin 4 → Fin 4 → Pattern → E → LatticeSite L)
    (i j : Fin 4 → Fin 4 → Pattern → E → Fin 4)
    (a b : Fin 4 → Fin 4 → Pattern → C(X × Y, E → G)) :
    let Z := fun m n P => plaquettes (x m n P) (i m n P) (j m n P) (a m n P) (b m n P)
    (∀ U, maxRatio (fun m n P => atConfig μ ν β (exponent n) P (Z m n P) U) ≤ 2/5) ∧
      maxRatio (fun m n P => wilsonValue μ ν β (exponent n) P (Z m n P)) ≤ 2/5 ∧
      (2:ℝ)/5 < 1 := by
  intro Z
  have he := joint_profiles μ ν hβ h Z
  exact ⟨he.1, he.2, by norm_num⟩

end

end R35.Cross
