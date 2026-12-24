import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCRefine

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter R35.Block R35.Spokes
open scoped RealInnerProductSpace Topology

#print axioms R35.Block.curvature_gap
#print axioms R35.Block.lossMap
#print axioms R35.Block.generator
#print axioms R35.Block.loss_zero
#print axioms R35.Block.gen_symmetric
#print axioms R35.Block.energy
#print axioms R35.Block.square
#print axioms R35.Block.SignedBound
#print axioms R35.Block.energy_floor
#print axioms R35.Block.missed
#print axioms R35.Block.compare_nonneg
#print axioms R35.Block.compare_abs
#print axioms R35.Block.Hits
#print axioms R35.Block.cover
#print axioms R35.Block.hits_zero
#print axioms R35.Block.hits_four
#print axioms R35.Block.no_both
#print axioms R35.Block.active
#print axioms R35.Block.active_le
#print axioms R35.Block.outside
#print axioms R35.Block.ExteriorFn
#print axioms R35.Block.exterior
#print axioms R35.Block.boundary_le_exterior
#print axioms R35.Block.VacuumOn
#print axioms R35.Block.wilson_unit
#print axioms R35.Block.wilson_norm
#print axioms R35.Block.BlockTest
#print axioms R35.Block.block_stride
#print axioms R35.Block.refining_stride

-- The zero operator passes the curvature test but has no energy on a unit vector.
example : (∀ x : ℝ, 1 * ⟪x, (0 : ℝ →L[ℝ] ℝ) x⟫ ≤ ‖(0 : ℝ →L[ℝ] ℝ) x‖ ^ 2) ∧
    ¬ (1 * ‖(1:ℝ)‖ ^ 2 ≤ ⟪(1 : ℝ), (0 : ℝ →L[ℝ] ℝ) 1⟫) := by
  simp

-- First admissible block geometry, including the wrap at the origin.
example : Hits 2 (7 : Fin 8) 0 := by
  refine ⟨2, by decide, ?_⟩
  decide

example (i : Fin 8) (hz : Hits 2 i 0) : ¬ Hits 2 i ((4*2 : ℕ) : ZMod (8*2)) :=
  no_both (by decide) (by decide) hz

example (t : ZMod (8 * 2)) : ∃ i : Fin 8, Hits 2 i t :=
  cover (by decide) (by decide) t

example (n h : ℕ) [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h) (β : ℝ)
    (ht : BlockTest n h β 1) : rowNorm (n*h) β (4*h) ≤ 1/2 := by
  calc
    _ ≤ 1 - (1:ℝ)/2 := wilson_norm 0 β hn hh (by norm_num) (by norm_num) ht.1 ht.2.1 ht.2.2
    _ = _ := by norm_num

example (b : ℕ → ℝ)
    (hb : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop, BlockTest (v+8) (k+2) (b k) 1) :
    volumeFirst (fun k v => (v+8)*(k+2)) b (fun k => 4*(k+2)) ≤ 1 - (1:ℝ)/2 :=
  (refining_stride b (τ := 1) (ρ := 1) (by norm_num) (by norm_num) (by norm_num) hb).2.2.1
