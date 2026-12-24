import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCWilson

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace R35.Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- It suffices to test invariance of a closed span on its generators. -/
theorem invariant_closed_span (L : E →L[ℝ] E) (S : Set E)
    (h : ∀ y ∈ S, L y ∈ (Submodule.span ℝ S).topologicalClosure) :
    ∀ y ∈ (Submodule.span ℝ S).topologicalClosure,
      L y ∈ (Submodule.span ℝ S).topologicalClosure := by
  let V := Submodule.span ℝ S
  have hs : V ≤ V.topologicalClosure.comap L.toLinearMap :=
    Submodule.span_le.mpr (fun y hy => h y hy)
  have hc : V.topologicalClosure ≤ V.topologicalClosure.comap L.toLinearMap :=
    V.topologicalClosure_minimal hs (V.isClosed_topologicalClosure.preimage L.continuous)
  exact fun _ hy => hc hy

/-- Orthogonality to each generator extends to the closed span. -/
theorem orthogonal_closed_span (S : Set E) (x : E) (h : ∀ y ∈ S, ⟪y, x⟫ = 0) :
    x ∈ (Submodule.span ℝ S).topologicalClosureᗮ := by
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal']
  have hs : Submodule.span ℝ S ≤ (innerSL ℝ x).ker := by
    apply Submodule.span_le.mpr
    intro y hy
    change ⟪x, y⟫ = 0
    rw [real_inner_comm, h y hy]
  exact fun _ hy => hs hy

variable [CompleteSpace E] {ι : Type*}

/-- By symmetry the first loss preserves the orthogonal complement of the
second exterior. Projection uniqueness then gives commutation. -/
theorem loss_commute (K : ι → Submodule ℝ E) (i j : ι)
    (h : ∀ y ∈ K j, lossMap K i y ∈ K j) (x : E) :
    lossMap K i (lossMap K j x) = lossMap K j (lossMap K i x) := by
  have hs (u v : E) : ⟪lossMap K i u, v⟫ = ⟪u, lossMap K i v⟫ :=
    (K i)ᗮ.inner_starProjection_left_eq_right u v
  have hp (v : E) (hv : v ∈ (K j)ᗮ) : lossMap K i v ∈ (K j)ᗮ := by
    intro w hw
    rw [← hs]
    exact Submodule.inner_right_of_mem_orthogonal (h w hw) hv
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hp _ ((K j)ᗮ.starProjection_apply_mem x)) ?_
  intro w hw
  rw [← map_sub, hs]
  exact Submodule.starProjection_inner_eq_zero x _ (hp w hw)

end R35.Block
