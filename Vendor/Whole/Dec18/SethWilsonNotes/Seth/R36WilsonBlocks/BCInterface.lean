import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCExact
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCRim
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCBridge

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L] (d : Fin 4) (β : ℝ)
local notation "Ω" => LatticeConfig 2 L

/-- Orthogonality to every test of the exterior, not merely to constants. -/
def CenteredOff (S : Finset (Link L)) (U : C(Ω, ℝ)) : Prop :=
  ∀ J : C(Ω, ℝ), Supports Sᶜ J → ⟪physical d β J, physical d β U⟫ = 0

/-- An upper covariance test on two facing sets of links, allowing arbitrary
dependence on the common exterior. All pairings use the full Wilson law. -/
def RimTest (A B : Finset (Link L)) (c : ℝ) : Prop :=
  ∀ U V : C(Ω, ℝ), Supports (rim A B) U → Supports (rim B A) V →
    CenteredOff d β (A ∪ B) U → CenteredOff d β (A ∪ B) V →
    ⟪physical d β U, physical d β V⟫ ≤ c * ‖physical d β U‖ * ‖physical d β V‖

omit [NeZero L] in
private theorem weaken_support {X Y : Finset (Link L)} {F : C(Ω, ℝ)}
    (hf : Supports X F) (hs : X ⊆ Y) : Supports Y F :=
  fun x y he => hf x y (fun k hk => he k (hs hk))

private theorem off_left (A B : Finset (Link L)) : (A ∪ B)ᶜ ⊆ Aᶜ := by
  intro k hk
  exact Finset.mem_compl.mpr fun ha => Finset.mem_compl.mp hk (Finset.mem_union_left B ha)

private theorem off_right (A B : Finset (Link L)) : (A ∪ B)ᶜ ⊆ Bᶜ := by
  intro k hk
  exact Finset.mem_compl.mpr fun hb => Finset.mem_compl.mp hk (Finset.mem_union_right A hb)

/-- In the boundary test the two functions can be taken to be the first
conditional innovation and its opposite conditional average. -/
theorem rim_gain (A B : Finset (Link L)) {c : ℝ} (hc : 0 ≤ c) (ht : RimTest d β A B c)
    (F : C(Ω, ℝ)) (hf : Supports Bᶜ F) :
    ‖physical d β (conditionalMean β A F - conditionalMean β (A ∪ B) F)‖ ≤
      c * ‖physical d β F‖ := by
  let M := conditionalMean β (A ∪ B) F
  let U := conditionalMean β A F - M
  let V := conditionalMean β B U
  have hm : Supports (A ∪ B)ᶜ M := mean_outside _ _ _
  have hu : Supports (rim A B) U := by
    intro x y he
    exact congrArg₂ (fun a b : ℝ => a - b) (mean_rim β A B F hf x y he)
      (hm x y fun k hk => he k (rim_common A B hk))
  have hua := weaken_support hu (rim_out A B)
  have hv : Supports (rim B A) V := mean_rim β B A U hua
  have huc : CenteredOff d β (A ∪ B) U := by
    intro J hj
    change ⟪physical d β J, physical d β (conditionalMean β A F - conditionalMean β (A ∪ B) F)⟫ = 0
    rw [physical_sub, inner_sub_right, ← mean_pair d β A J F (weaken_support hj (off_left A B)),
      ← mean_pair d β (A ∪ B) J F hj, sub_self]
  have hvc : CenteredOff d β (A ∪ B) V := by
    intro J hj
    exact (mean_pair d β B J U (weaken_support hj (off_right A B))).symm.trans (huc J hj)
  apply bridge_corr hc (physical d β F) (physical d β U) (physical d β V)
  · rw [real_inner_comm, mean_pair d β A U F hua]
    have he : ⟪physical d β U, physical d β U⟫ =
        ⟪physical d β U, physical d β (conditionalMean β A F)⟫ -
          ⟪physical d β U, physical d β M⟫ :=
      by rw [← inner_sub_right, ← physical_sub]
    rw [← real_inner_comm (physical d β U) (physical d β M), huc M hm, sub_zero,
      real_inner_self_eq_norm_sq] at he
    exact he.symm
  · rw [real_inner_comm, mean_pair d β B V U (mean_outside β B U)]
    exact real_inner_self_eq_norm_sq _
  · exact mean_pair d β B F U hf
  · exact ht U V hu hv huc hvc

variable {n h : ℕ} [NeZero (n*h)]

theorem rim_mean (i j : Fin n) {c : ℝ} (hc : 0 ≤ c)
    (ht : RimTest d β (mask (h := h) d i) (mask (h := h) d j) c) :
    MeanTest d β h i j c := by
  intro F hF
  have hg : ‖physical d β (innovation d β i j F)‖ ≤ c * ‖physical d β F‖ :=
    rim_gain d β _ _ hc ht F ((exterior_iff d j F).mp hF)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hg 2
  rw [mul_pow] at hs
  simpa only [sq, ← physical_entry d, real_inner_self_eq_norm_sq] using hs

/-- The reduction is lossless for this sufficient criterion. It does not
claim necessity of the criterion for a gap in the full generator. -/
theorem rim_iff_mean (i j : Fin n) {c : ℝ} (hc : 0 ≤ c) :
    RimTest d β (mask (h := h) d i) (mask (h := h) d j) c ↔ MeanTest d β h i j c := by
  refine ⟨rim_mean d β i j hc, ?_⟩
  intro ht U V hu hv huc _
  let A := mask (h := h) d i
  let B := mask (h := h) d j
  have hu' : Supports Aᶜ U := weaken_support hu (rim_out A B)
  have hv' : ExteriorFn d j V := (exterior_iff d j V).mpr (weaken_support hv (rim_out B A))
  have hz := huc (conditionalMean β (A ∪ B) V) (mean_outside _ _ _)
  have he : ⟪physical d β U, physical d β V⟫ =
      ⟪physical d β U, physical d β (innovation d β i j V)⟫ := by
    rw [innovation, physical_sub, inner_sub_right, ← real_inner_comm (physical d β U)
      (physical d β (conditionalMean β (A ∪ B) V)), hz, sub_zero]
    exact mean_pair d β A U V hu'
  have hb : ‖physical d β (innovation d β i j V)‖ ≤ c * ‖physical d β V‖ := by
    rw [physical_norm, physical_norm]
    have hr := Real.sqrt_le_sqrt (ht V hv')
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc] at hr
    exact hr
  rw [he]
  calc
    _ ≤ _ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖physical d β U‖ * (c * ‖physical d β V‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring

theorem RimTest.swap {A B : Finset (Link L)} {c : ℝ}
    (ht : RimTest d β A B c) : RimTest d β B A c := by
  intro U V hu hv huc hvc
  rw [Finset.union_comm B A] at huc hvc
  rw [real_inner_comm, mul_right_comm]
  exact ht V U hv hu hvc huc

def InterfaceTest (n h : ℕ) [NeZero (n*h)] (c : ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ Apart i j →
    RimTest d β (mask (h := h) d i) (mask (h := h) d j) c

theorem interface_neighbor {c : ℝ} (hc : 0 ≤ c) (ht : InterfaceTest d β n h c) :
    NeighborTest d β n h c :=
  fun i j hij ha => rim_mean d β i j hc (ht i j hij ha)

theorem interface_stride (b : ℕ → ℝ) {τ c : ℝ} (hτ : 0 < τ) (hc : 0 ≤ c) (hs : c < 1/2)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop, InterfaceTest 0 (b k) (v+8) (k+2) c) :
    let a := fun k : ℕ => τ / ((4 * (k+2) : ℕ) : ℝ)
    (∀ k, 0 < a k ∧ a k * ((4 * (k+2) : ℕ) : ℝ) = τ) ∧ Tendsto a atTop (𝓝 0) ∧
    volumeFirst (fun k v => (v+8)*(k+2)) b (fun k => 4*(k+2)) ≤ 1/2+c ∧
    1/2+c < 1 := by
  apply neighbor_stride b hτ hc hs
  filter_upwards [ht] with k hk
  filter_upwards [hk] with v hv
  exact interface_neighbor 0 (b k) hc hv

end R35.Block
