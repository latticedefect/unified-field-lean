import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCGap

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Block
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ι : Type*} [Fintype ι]

/-- K i consists of observables insensitive to the i-th update. -/
def lossMap (K : ι → Submodule ℝ E) (i : ι) : E →L[ℝ] E := (K i)ᗮ.starProjection

def generator (K : ι → Submodule ℝ E) : E →L[ℝ] E := ∑ i, lossMap K i

variable (K : ι → Submodule ℝ E)

omit [Fintype ι] in
theorem loss_zero (i : ι) {x : E} (h : x ∈ K i) : lossMap K i x = 0 := by
  apply ((K i)ᗮ.starProjection_apply_eq_zero_iff).mpr
  exact Submodule.le_orthogonal_orthogonal _ h

theorem gen_symmetric : (generator K).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪generator K x, y⟫ = ⟪x, generator K y⟫
  simp only [generator, sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ => (K i)ᗮ.starProjection_isSymmetric x y

theorem energy (x : E) : ⟪x, generator K x⟫ = ∑ i, ‖lossMap K i x‖ ^ 2 := by
  simp only [generator, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  exact (K i)ᗮ.re_inner_starProjection_eq_normSq x

/-- All ordered pairs including both signs of interference. -/
theorem square (x : E) :
    ‖generator K x‖ ^ 2 = ∑ i, ∑ j, ⟪lossMap K i x, lossMap K j x⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [generator, sum_apply, sum_inner, inner_sum]
  exact Finset.sum_comm

def SignedBound (K : ι → Submodule ℝ E) (ρ : ℝ) : Prop :=
  ∀ x : E, ρ * (∑ i, ‖lossMap K i x‖ ^ 2) ≤
    ∑ i, ∑ j, ⟪lossMap K i x, lossMap K j x⟫

theorem energy_floor {ρ : ℝ} (hρ : 0 < ρ) (hb : SignedBound K ρ)
    {x : E} (hx : x ∈ (LinearMap.ker (generator K).toLinearMap)ᗮ) :
    ρ * ‖x‖ ^ 2 ≤ ∑ i, ‖lossMap K i x‖ ^ 2 := by
  rw [← energy]
  apply curvature_gap _ (gen_symmetric K) _ hρ _ _ hx
  · intro y
    rw [energy]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  · intro y
    rw [energy, square]
    exact hb y

end R35.Block
