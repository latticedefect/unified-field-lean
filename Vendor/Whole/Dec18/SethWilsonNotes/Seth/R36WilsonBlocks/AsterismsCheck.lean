import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCWilson

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open R35.Spokes
namespace R35.Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ι : Type*} (K : ι → Submodule ℝ E)

/-- The signed cross term is a square plus a single exterior pairing.
This identity does not assume commutation or any estimate on the pair. -/
theorem pair_residual (i j : ι) (x : E) :
    let D := lossMap K
    ⟪D i x, D j x⟫ = ‖D i (D j x)‖ ^ 2 +
      ⟪x - D j x, D i (D j x) - D j (D i (D j x))⟫ := by
  let D := lossMap K
  let z := D i (D j x)
  change ⟪D i x, D j x⟫ = ‖z‖ ^ 2 + ⟪x - D j x, z - D j z⟫
  have hs : ⟪D i x, D j x⟫ = ⟪x, z⟫ :=
    (K i)ᗮ.inner_starProjection_left_eq_right x (D j x)
  have hp : ⟪D j x, z⟫ = ‖z‖ ^ 2 := by
    rw [real_inner_comm]
    exact (K i)ᗮ.re_inner_starProjection_eq_normSq (D j x)
  have ho : ⟪x - D j x, D j z⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ ((K j)ᗮ.starProjection_apply_mem z)
  rw [hs, inner_sub_right, ho, sub_zero, inner_sub_left, hp]
  ring

/-- Only the tested vector needs to have zero residual. -/
theorem pair_square (i j : ι) (x : E)
    (h : lossMap K i (lossMap K j x) ∈ (K j)ᗮ) :
    ⟪lossMap K i x, lossMap K j x⟫ = ‖lossMap K i (lossMap K j x)‖ ^ 2 := by
  have he : lossMap K j (lossMap K i (lossMap K j x)) = lossMap K i (lossMap K j x) :=
    Submodule.starProjection_eq_self_iff.mpr h
  simpa only [he, sub_self, inner_zero_right, add_zero] using pair_residual K i j x

/-- A direct application to the Wilson subspaces. Commutation here is
a hypothesis just on x. It is not inferred from separation of blocks. -/
theorem wilson_pair_nonneg {n h : ℕ} [NeZero (n * h)]
    (d : Fin 4) (β : ℝ) (i j : Fin n) (x : Space (n*h)) :
    let D := lossMap (exterior (n := n) (h := h) d β)
    D i (D j x) = D j (D i x) → 0 ≤ ⟪D i x, D j x⟫ := by
  let V := exterior (n := n) (h := h) d β
  intro D hc
  have hm : D i (D j x) ∈ (V j)ᗮ := by
    rw [hc]
    exact (V j)ᗮ.starProjection_apply_mem _
  exact (sq_nonneg _).trans (pair_square V i j x hm).ge

end R35.Block

#print axioms R35.Block.pair_residual
#print axioms R35.Block.pair_square
#print axioms R35.Block.wilson_pair_nonneg
