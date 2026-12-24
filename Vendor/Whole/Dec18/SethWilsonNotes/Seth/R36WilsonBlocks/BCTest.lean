import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCSeparated
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCDense

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
local notation "Ω" => LatticeConfig 2 (n*h)
local notation "W" => Space (n*h)
local notation "K" => (exterior (n := n) (h := h) d β)
local notation "A" => (mask (n := n) (h := h) d)

/-- Subtract the component visible completely outside both blocks. -/
def innovation (i j : Fin n) (F : C(Ω, ℝ)) : C(Ω, ℝ) :=
  conditionalMean β (A i) F - conditionalMean β (A i ∪ A j) F

/-- Only continuous observables insensitive to j are tested. The squared
conditional discrepancy is averaged under the full Wilson law. -/
def MeanTest (h : ℕ) [NeZero (n*h)] (i j : Fin n) (c : ℝ) : Prop :=
  ∀ F : C(LatticeConfig 2 (n*h), ℝ), ExteriorFn d j F →
    wilsonExpectation 2 (n*h) β (fun U => innovation d β i j F U ^ 2) ≤
      c ^ 2 * wilsonExpectation 2 (n*h) β (fun U => F U ^ 2)

theorem outside_union (i j : Fin n) (F : C(Ω, ℝ)) :
    physical d β (conditionalMean β (A i ∪ A j) F) ∈ K i ⊓ K j := by
  have ht := mean_outside β (A i ∪ A j) F
  constructor
  · apply exterior_generator
    apply (exterior_iff _ _ _).mpr
    intro x y he
    apply ht
    exact fun k hk => he k (Finset.mem_compl.mpr fun hi =>
      Finset.mem_compl.mp hk (Finset.mem_union_left _ hi))
  · apply exterior_generator
    apply (exterior_iff _ _ _).mpr
    intro x y he
    apply ht
    exact fun k hk => he k (Finset.mem_compl.mpr fun hj =>
      Finset.mem_compl.mp hk (Finset.mem_union_right _ hj))

theorem pairing_innovation (i j : Fin n) (F : C(Ω, ℝ)) (p : W)
    (hp : p ∈ K i) (hp' : p ∈ (K i ⊓ K j)ᗮ) :
    ⟪p, physical d β F⟫ = ⟪p, physical d β (innovation d β i j F)⟫ := by
  have hu := Submodule.inner_left_of_mem_orthogonal (outside_union d β i j F) hp'
  have he := Submodule.inner_right_of_mem_orthogonal hp
    (same_fiber d β i F _ (mean_fiber β (A i) F))
  rw [inner_sub_right, sub_eq_zero] at he
  rw [innovation, physical_sub, inner_sub_right, hu, sub_zero]
  exact he

theorem mean_angle (i j : Fin n) {c : ℝ} (hc : 0 ≤ c)
    (ht : MeanTest d β h i j c)
    (p : W) (hp : p ∈ K i) (hp' : p ∈ (K i ⊓ K j)ᗮ)
    (q : W) (hq : q ∈ K j) : ⟪p,q⟫ ≤ c * ‖p‖ * ‖q‖ := by
  let S := {v : W | ⟪p,v⟫ ≤ c * ‖p‖ * ‖v‖}
  have hs : IsClosed S :=
    isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
  refine (closure_minimal ?_ hs) (exterior_closure d β j hq)
  rintro _ ⟨F,hF,rfl⟩
  have hb : ‖physical d β (innovation d β i j F)‖ ≤ c * ‖physical d β F‖ := by
    rw [physical_norm, physical_norm]
    have hq' := Real.sqrt_le_sqrt (ht F hF)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc] at hq'
    exact hq'
  change ⟪p,physical d β F⟫ ≤ c * ‖p‖ * ‖physical d β F‖
  rw [pairing_innovation d β i j F p hp hp']
  calc
    _ ≤ _ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖p‖ * (c * ‖physical d β F‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg p)
    _ = _ := by ring

end R35.Block
