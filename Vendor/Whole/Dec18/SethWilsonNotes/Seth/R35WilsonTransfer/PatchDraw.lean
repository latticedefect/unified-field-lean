import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchPlacement
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.PatchTransfer

set_option autoImplicit false
set_option maxHeartbeats 300000

open MeasureTheory StatementsV3

noncomputable section
namespace R35.Cross.Placement

local notation "G" => SUN 2
local notation "Ω" => LatticeConfig 2

variable (R : Placement)

/-- For two or more extra sites, maximize over time labels after taking
the geometric mean of all 384 draws with their original multiplicities.
Extending a time assignment to unused vertices repeats the same choice
when the probes also ignore those vertices. -/
def value (v : Times → Draw → ℝ) : ℝ :=
  if R.k2 < 2 then v (fun _ => 0) (1, fun _ => false)
  else Finset.univ.sup' Finset.univ_nonempty fun τ : Times => drawMean (v τ)

theorem value_le (v : Times → Draw → ℝ) (hv : ∀ τ ω, v τ ω ≤ 2/5 * dst R.d) :
    R.value v / dst R.d ≤ 2/5 := by
  have hd := Patch.dst_three R.counts.2.2.2.2
  have hp : 0 < dst R.d := by linarith only [hd]
  rw [div_le_iff₀ hp]
  unfold value
  split
  · exact hv _ _
  refine Finset.sup'_le _ _ fun τ _ => ?_
  have hf : (1:ℝ)/10^30 ≤ 2/5 * dst R.d := by linarith only [hd]
  have he : (∑ ω, logFloor (v τ ω)) ≤ ∑ _ω : Draw, Real.log (2/5 * dst R.d) := by
    refine Finset.sum_le_sum fun ω _ => Real.log_le_log ?_ (max_le (hv τ ω) hf)
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10^30) (le_max_right _ _)
  rw [Finset.sum_const, Finset.card_univ, card_draw, nsmul_eq_mul] at he
  push_cast at he
  refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log (by positivity : 0 < 2/5 * dst R.d))
  linarith only [he]

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {L : ℕ} [NeZero L] {β p : ℝ}

/-- Every placement, including forests, triangles and all larger cores.
The temporal integral precedes the boundary operator. The two estimates
use the same probes and differ in whether the full Wilson moment is taken. -/
theorem contraction (hL : 2 ≤ L) (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (x : LatticeSite L) (hp : 1 ≤ p) (Z : Times → Draw → C(Ω L × X × Y, E → G)) :
    let f := fun τ ω => (R.patch τ ω).mass μ ν β p x (Z τ ω)
    (∀ U, R.value (fun τ ω => f τ ω U ^ (1/p)) / dst R.d ≤ 2/5) ∧
      R.value (fun τ ω => (wilsonExpectation 2 L β (f τ ω)) ^ (1/p)) / dst R.d ≤ 2/5 := by
  intro f
  have ht (τ : Times) (ω : Draw) :=
    (R.patch τ ω).wilson_moment μ ν hL hβ h x (Z τ ω) (R.supported τ ω)
      R.counts.2.2.2.1 R.counts.2.2.2.2 hp
  exact ⟨fun U => R.value_le _ (fun τ ω => (ht τ ω).2.1 U),
    R.value_le _ (fun τ ω => (ht τ ω).2.2)⟩

/-- The noted nontriangle representative of the 0330 profile. -/
theorem pathCore_signed (hL : 2 ≤ L) (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (x : LatticeSite L) (Z : C(Ω L × X × Y, E → G)) (U : Ω L)
    (τ : Times) (ω : Draw) {w : Finset E → ℝ}
    (hw : ∀ S ∈ (pathCore.patch τ ω).masks, |w S| ≤ 1) :
    ‖∑ S ∈ (pathCore.patch τ ω).masks, w S •
      ((fac S.card / dst 9) • (pathCore.patch τ ω).T μ ν β x S Z U)‖ ≤ 2/5 :=
  (pathCore.patch τ ω).signed_norm μ ν hL hβ h x Z
    (pathCore.supported τ ω) (by decide : pathCore.A.card ≤ 9) (by decide) U hw

end R35.Cross.Placement
