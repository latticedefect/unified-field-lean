import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCRefresh
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCInvariant

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

def mass (β : ℝ) : C(Ω, ℝ) :=
  ⟨fun x => Real.exp (-wilsonAction 2 L β x),
    Real.continuous_exp.comp (wilsonAction_continuous 2 L β).neg⟩

theorem pairing (d : Fin 4) (β : ℝ) (A : Finset (Link L)) (J F : C(Ω, ℝ))
    (hj : Supports Aᶜ J) :
    ⟪physical d β J, physical d β F⟫ =
      (∫ x, J x * refresh A (F * mass β) x ∂H) / wilsonPartitionFunction 2 L β := by
  rw [physical_entry, wilsonExpectation, ← refresh_mul A _ _ hj]
  simp only [mass, ContinuousMap.coe_mk, ContinuousMap.mul_apply, mul_assoc]

theorem refresh_twice (A : Finset (Link L)) (F : C(Ω, ℝ)) :
    refresh A (refresh A F) = refresh A F := by
  ext x
  change (∫ u, refresh A F (splice A x u) ∂H) = refresh A F x
  simp_rw [unchanged (refresh_support A F) x]
  simp

variable {n h : ℕ} [NeZero (n*h)]

/-- Equality of weighted fiber integrals is enough to identify the entire
exterior projection. The spanning tests need not exhaust the ambient space. -/
theorem same_fiber (d : Fin 4) (β : ℝ) (i : Fin n) (F G : C(LatticeConfig 2 (n*h), ℝ))
    (he : refresh (mask (h := h) d i) (F * mass β) =
      refresh (mask (h := h) d i) (G * mass β)) :
    physical d β F - physical d β G ∈ (exterior (h := h) d β i)ᗮ := by
  unfold exterior
  apply orthogonal_closed_span
  rintro _ ⟨J, hj, rfl⟩
  have hs := (exterior_iff d i J).mp hj
  rw [inner_sub_right, pairing d β _ J F hs, pairing d β _ J G hs, he, sub_self]

private theorem loss_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ι : Type*} (K : ι → Submodule ℝ E) (i : ι)
    {x y : E} (hm : y ∈ K i) (he : x - y ∈ (K i)ᗮ) : lossMap K i x = x - y := by
  apply Submodule.eq_starProjection_of_mem_orthogonal he
  rw [sub_sub_cancel]
  exact Submodule.le_orthogonal_orthogonal _ hm

/-- The loss applied to a generator is its difference from the fiber mean. -/
theorem loss_fiber (d : Fin 4) (β : ℝ) (i : Fin n) (F G : C(LatticeConfig 2 (n*h), ℝ))
    (hg : ExteriorFn d i G)
    (he : refresh (mask (h := h) d i) (F * mass β) =
      refresh (mask (h := h) d i) (G * mass β)) :
    lossMap (exterior (n := n) (h := h) d β) i (physical d β F) =
      physical d β F - physical d β G := by
  have hm : physical d β G ∈ exterior (h := h) d β i :=
    (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨G, hg, rfl⟩)
  exact loss_diff _ i hm (same_fiber d β i F G he)

end R35.Block
