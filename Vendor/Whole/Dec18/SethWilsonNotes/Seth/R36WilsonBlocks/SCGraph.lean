import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTInverse
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPMain

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]

open Classical in
/-- Charge each endpoint at most 64 times, even for a sum over a rectangle.
The diagonal is retained when the two sets overlap. -/
private theorem graph_rect (R : ι → ι → Prop)
    (hsym : ∀ i j, R i j → R j i)
    (hdeg : ∀ i, (Finset.univ.filter (R i)).card ≤ 64)
    (X : ι → E)
    (hf : ∀ i j, i ≠ j → ¬ R i j → 0 ≤ ⟪X i, X j⟫)
    (hn : ∀ i j, i ≠ j → R i j →
      -(1/256 : ℝ)*(‖X i‖^2 + ‖X j‖^2) ≤ 2*⟪X i, X j⟫)
    (A B : Finset ι) :
    (∑ i ∈ A, ∑ j ∈ B, if i = j then ‖X j‖^2 else 0) ≤
      ⟪∑ i ∈ A, X i, ∑ j ∈ B, X j⟫ +
        (1/8 : ℝ)*((∑ i ∈ A, ‖X i‖^2) + ∑ j ∈ B, ‖X j‖^2) := by
  let cost := fun i j => if R i j then (1/512 : ℝ)*‖X i‖^2 else 0
  have budget (S T : Finset ι) :
      (∑ i ∈ S, ∑ j ∈ T, cost i j) ≤ (1/8 : ℝ)*(∑ i ∈ S, ‖X i‖^2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hs : T.filter (R i) ⊆ Finset.univ.filter (R i) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    have hc : ((T.filter (R i)).card : ℝ) ≤ 64 := by
      exact_mod_cast (Finset.card_le_card hs).trans (hdeg i)
    unfold cost
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ 64 * ((1/512 : ℝ)*‖X i‖^2) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have pair (i j : ι) :
      (if i = j then ‖X j‖^2 else 0) ≤ ⟪X i, X j⟫ + cost i j + cost j i := by
    by_cases he : i = j
    · subst j
      rw [if_pos rfl, real_inner_self_eq_norm_sq]
      have hz : 0 ≤ cost i i := by unfold cost; split <;> positivity
      linarith only [hz]
    rw [if_neg he]
    by_cases hr : R i j
    · simp only [cost, if_pos hr, if_pos (hsym i j hr)]
      linarith only [hn i j he hr]
    · have hr' : ¬ R j i := fun h => hr (hsym j i h)
      simpa only [cost, if_neg hr, if_neg hr', add_zero] using hf i j he hr
  have hs : (∑ i ∈ A, ∑ j ∈ B, if i = j then ‖X j‖^2 else 0) ≤
      ∑ i ∈ A, ∑ j ∈ B, (⟪X i, X j⟫ + cost i j + cost j i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair i j
  have hswap : (∑ i ∈ A, ∑ j ∈ B, cost j i) = ∑ j ∈ B, ∑ i ∈ A, cost j i :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib] at hs
  rw [hswap] at hs
  rw [sum_inner]
  simp only [inner_sum]
  linarith only [hs, budget A B, budget B A]

variable [CompleteSpace E] (K : ι → Submodule ℝ E) (R : ι → ι → Prop)

open Classical in
theorem graph_angle
    (hsym : ∀ i j, R i j → R j i)
    (hdeg : ∀ i, (Finset.univ.filter (R i)).card ≤ 64)
    (hfar : ∀ i j, i ≠ j → ¬ R i j → ∀ x : E,
      0 ≤ ⟪lossMap K i x, lossMap K j x⟫)
    (hnear : ∀ i j, i ≠ j → R i j → ∀ x : E,
      -(1/256 : ℝ)*(‖lossMap K i x‖^2 + ‖lossMap K j x‖^2) ≤
        2*⟪lossMap K i x, lossMap K j x⟫)
    (A : Finset ι) (u v : E)
    (hu : u ∈ (LinearMap.ker (generator K).toLinearMap)ᗮ)
    (huA : ∀ i ∈ A, u ∈ K i) (hvB : ∀ i ∉ A, v ∈ K i) :
    ⟪u,v⟫ ≤ (15/34 : ℝ)*‖u‖*‖v‖ := by
  have rect (x : E) := graph_rect R hsym hdeg (fun i => lossMap K i x)
    (fun i j h r => hfar i j h r x) (fun i j h r => hnear i j h r x)
  have hb : SignedBound K (3/4) := by
    intro x
    have hall := rect x Finset.univ Finset.univ
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, real_inner_self_eq_norm_sq] at hall
    rw [← square]
    simp only [generator, sum_apply]
    linarith only [hall]
  obtain ⟨x, hx⟩ := gen_preimage K (by norm_num : (0:ℝ) < 3/4) hb u hu
  let p := ∑ i ∈ A, lossMap K i x
  let q := ∑ i ∈ Aᶜ, lossMap K i x
  have hsplit : p + q = u := by
    unfold p q
    rw [Finset.sum_add_sum_compl]
    simpa only [generator, sum_apply] using hx
  have hpu : ⟪p,u⟫ = 0 := by
    rw [real_inner_comm]
    unfold p
    rw [inner_sum]
    exact Finset.sum_eq_zero fun i hi => (K i)ᗮ.starProjection_apply_mem x u (huA i hi)
  have hqv : ⟪q,v⟫ = 0 := by
    rw [real_inner_comm]
    unfold q
    rw [inner_sum]
    exact Finset.sum_eq_zero fun i hi =>
      (K i)ᗮ.starProjection_apply_mem x v (hvB i (Finset.mem_compl.mp hi))
  have hcross : 0 ≤ ⟪p,q⟫ + (1/8 : ℝ)*(∑ i, ‖lossMap K i x‖^2) := by
    have h := rect x A Aᶜ
    have hz : (∑ i ∈ A, ∑ j ∈ Aᶜ, if i = j then ‖lossMap K j x‖^2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => if_neg ?_
      intro he
      exact Finset.mem_compl.mp hj (he ▸ hi)
    rw [hz, Finset.sum_add_sum_compl] at h
    exact h
  have he := hb x
  rw [← square, hx] at he
  rw [← hsplit, inner_add_right, real_inner_self_eq_norm_sq] at hpu
  have hp : ‖p‖ ≤ (15/34 : ℝ)*‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow]
    linarith only [hcross, hpu, he, sq_nonneg ‖u‖]
  rw [← hsplit, inner_add_left, hqv, add_zero, hsplit]
  exact (real_inner_le_norm p v).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

end R35.Block
