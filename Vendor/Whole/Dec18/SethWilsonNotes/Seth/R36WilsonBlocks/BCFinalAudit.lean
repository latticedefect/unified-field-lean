import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCContract
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCExact

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter R35.Block R35.Spokes
open scoped RealInnerProductSpace Topology

#print axioms R35.Block.mask
#print axioms R35.Block.mem_mask
#print axioms R35.Block.exterior_iff
#print axioms R35.Block.refresh
#print axioms R35.Block.refresh_haar
#print axioms R35.Block.refresh_support
#print axioms R35.Block.unchanged
#print axioms R35.Block.refresh_mul
#print axioms R35.Block.invariant_closed_span
#print axioms R35.Block.orthogonal_closed_span
#print axioms R35.Block.loss_commute
#print axioms R35.Block.vacuum_of_continuous
#print axioms R35.Block.Apart
#print axioms R35.Block.Apart.symm
#print axioms R35.Block.mask_disjoint
#print axioms R35.Block.plaq_apart
#print axioms R35.Block.pair_residual
#print axioms R35.Block.pair_square
#print axioms R35.Block.wilson_pair_nonneg
#print axioms R35.Block.mass
#print axioms R35.Block.pairing
#print axioms R35.Block.refresh_twice
#print axioms R35.Block.same_fiber
#print axioms R35.Block.loss_fiber
#print axioms R35.Block.refresh_cover_zero
#print axioms R35.Block.kernel_orth
#print axioms R35.Block.undo
#print axioms R35.Block.undo_mass
#print axioms R35.Block.mass_undo
#print axioms R35.Block.continuous_vacuum
#print axioms R35.Block.wilson_vacuum
#print axioms R35.Block.pull
#print axioms R35.Block.nearFaces
#print axioms R35.Block.piece
#print axioms R35.Block.piece_support
#print axioms R35.Block.far_support
#print axioms R35.Block.mass_split
#print axioms R35.Block.denom_pos
#print axioms R35.Block.conditionalMean
#print axioms R35.Block.mean_outside
#print axioms R35.Block.refresh_mass
#print axioms R35.Block.mean_fiber
#print axioms R35.Block.refresh_preserves
#print axioms R35.Block.mean_preserves
#print axioms R35.Block.exterior_generator
#print axioms R35.Block.separated_invariance
#print axioms R35.Block.separated_commute
#print axioms R35.Block.separated_square
#print axioms R35.Block.physical_sub
#print axioms R35.Block.exterior_closure
#print axioms R35.Block.angle_loss
#print axioms R35.Block.cycle_lower
#print axioms R35.Block.innovation
#print axioms R35.Block.MeanTest
#print axioms R35.Block.outside_union
#print axioms R35.Block.pairing_innovation
#print axioms R35.Block.mean_angle
#print axioms R35.Block.NeighborTest
#print axioms R35.Block.neighbor_signed
#print axioms R35.Block.block_of_signed
#print axioms R35.Block.neighbor_norm
#print axioms R35.Block.neighbor_stride
#print axioms R35.Block.signed_decomposition

example : ¬ Apart (7 : Fin 8) 0 := by unfold Apart; decide
example : Apart (7 : Fin 8) 1 := by unfold Apart; decide

variable {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
local notation "K" => (exterior (n := n) (h := h) d β)

example (hn : 8 ≤ n) (hh : 2 ≤ h) (t : ZMod (n*h)) : VacuumOn d β K t :=
  wilson_vacuum d β hn hh t

example (hn : 8 ≤ n) (hh : 2 ≤ h) (i j : Fin n) (ha : Apart i j) (x : Space (n*h)) :
    ⟪lossMap K i x,lossMap K j x⟫ = ‖lossMap K i (lossMap K j x)‖ ^ 2 :=
  separated_square d β hn hh ha x

example (hn : 8 ≤ n) (hh : 2 ≤ h) (ht : NeighborTest d β n h (1/4)) :
    ‖rowTransfer d β (0 : ZMod (n*h)) ((4*h : ℕ) : ZMod (n*h))‖ ≤ 3/4 := by
  have hh' := neighbor_norm d β hn hh (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) ht
  convert hh' using 1
  norm_num

example (b : ℕ → ℝ) {τ c : ℝ} (hτ : 0 < τ) (hc : 0 ≤ c) (hs : c < 1/2)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop, NeighborTest 0 (b k) (v+8) (k+2) c) :
    volumeFirst (fun k v => (v+8)*(k+2)) b (fun k => 4*(k+2)) < 1 :=
  lt_of_le_of_lt (neighbor_stride b hτ hc hs ht).2.2.1 (neighbor_stride b hτ hc hs ht).2.2.2
