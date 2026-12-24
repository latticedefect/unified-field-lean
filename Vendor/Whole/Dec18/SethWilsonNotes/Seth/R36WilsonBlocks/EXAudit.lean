import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.EXTrial

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open R35.Twist R35.Block Filter

#print axioms R35.Twist.diagU_add
#print axioms R35.Twist.diagU_zero
#print axioms R35.Twist.diagU_pi
#print axioms R35.Twist.diagU_cos
#print axioms R35.Twist.rot_marker
#print axioms R35.Twist.free_time
#print axioms R35.Twist.covered
#print axioms R35.Twist.clock_pt
#print axioms R35.Twist.space_pt
#print axioms R35.Twist.turned
#print axioms R35.Twist.splice_slab
#print axioms R35.Twist.boundary_loops
#print axioms R35.Twist.boundary_marker
#print axioms R35.Twist.diagU_inv
#print axioms R35.Twist.slab_plaquette
#print axioms R35.Twist.row_curl
#print axioms R35.Twist.space_next
#print axioms R35.Twist.tile_curl
#print axioms R35.Twist.slab_budget
#print axioms R35.Twist.rollover
#print axioms R35.Twist.other_curl
#print axioms R35.Twist.exterior_faces
#print axioms R35.Twist.field_trial
#print axioms R35.Twist.fixed_obstruction
#print axioms R35.Twist.fixed_threshold
#print axioms R35.Block.pinned_iff
#print axioms R35.Twist.trial_obstruction
#print axioms R35.Twist.trial_threshold
#print axioms ZMod.val_natCast_of_lt

example {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∀ᶠ β : ℝ in atTop, ¬ PinnedTest 0 β n h c :=
  fixed_obstruction hn hh hc hc'

example {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h) :
    ∀ᶠ β : ℝ in atTop, ∀ (δ : ℝ), 0 ≤ δ → ∀ r : ℕ,
      ¬ PinnedTest 0 β n h (stepC (δ/4^r)) :=
  fixed_threshold hn hh

example : ∀ᶠ β : ℝ in atTop, ¬ PinnedTest 0 β 8 2 (1/2) :=
  fixed_obstruction (by decide) (by decide) (by norm_num) (by norm_num)

example {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∀ᶠ β : ℝ in atTop, ¬ InterfaceTest 0 β n h c := by
  filter_upwards [fixed_obstruction hn hh hc hc'] with β hβ
  exact fun he => hβ ((pinned_iff 0 β hh hc).mpr he)
