import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.TWDeficit

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open R35.Twist R35.Spokes R35.Block Filter R35.Cut StatementsV3 YMIRBasin.ConcreteLink

#print axioms R35.Twist.cold_sign
#print axioms R35.Twist.phase_mul
#print axioms R35.Twist.phase_conj
#print axioms R35.Twist.phase_inv
#print axioms R35.Twist.phase_one
#print axioms R35.Twist.cos_phase
#print axioms R35.Twist.trace_ext_one
#print axioms R35.Twist.pt_time
#print axioms R35.Twist.pt_space
#print axioms R35.Twist.pt_wrap
#print axioms R35.Twist.stripHol_succ
#print axioms R35.Twist.stripHol_le
#print axioms R35.Twist.strip
#print axioms R35.Twist.energy_cont
#print axioms R35.Twist.mass_at
#print axioms R35.Twist.symmetry_zero
#print axioms R35.Twist.cold_deficit
#print axioms R35.Twist.cold_obstruction
#print axioms R35.Twist.faces_of_masks
#print axioms R35.Twist.reading_support
#print axioms R35.Twist.negI_mul_self
#print axioms R35.Twist.negI_comm
#print axioms R35.Twist.flip_twice
#print axioms R35.Twist.flip_measure
#print axioms R35.Twist.flip_plaquette
#print axioms R35.Twist.flip_action
#print axioms R35.Twist.reading_flip
#print axioms R35.Twist.reading_gauge
#print axioms R35.Twist.turn_measure
#print axioms R35.Twist.turn_splice
#print axioms R35.Twist.obstruction
#print axioms R35.Twist.tile_inj
#print axioms R35.Twist.frozen_times
#print axioms R35.Twist.frozen_loops
#print axioms R35.Twist.tiled_faces
#print axioms R35.Twist.decompose
#print axioms R35.Twist.rigid_of_trial
#print axioms R35.Twist.trial_obstruction
#print axioms R35.Twist.trial_threshold
#print axioms R35.Twist.angular_cost
#print axioms R35.Twist.cylinder_rigidity
#print axioms R35.Twist.trace_split
#print axioms R35.Twist.marker_product
#print axioms R35.Twist.marker_sq
#print axioms R35.Twist.same_sign
#print axioms R35.Twist.mixed_inv
#print axioms R35.Twist.mixed_conj
#print axioms R35.Twist.carried_dist
#print axioms R35.Twist.carried_bound
#print axioms R35.Twist.locked
#print axioms R35.Twist.flat_marker
#print axioms R35.Twist.reading_locked
#print axioms InnerProductGeometry.angle_le_angle_add_angle
#print axioms strictConcaveOn_cos_Icc
#print axioms StrictConcaveOn.eq_of_map_sum_eq
#print axioms Finset.sum_eq_sum_iff_of_le

example (a b : SUN 2) : phase (a*b) ≤ phase a + phase b := phase_mul a b

example {L : ℕ} [NeZero L] (U : LatticeConfig 2 L) (z : LatticeSite L) {h : ℕ}
    (hn : 8 ≤ 3*h*L) (hs : Saturated U z h) :
    reading z h U = reading z (2*h) U ∧ (reading z h U)^2 = 3/4 :=
  reading_locked U z hn hs

example {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1)
    (x : LatticeConfig 2 (n*h)) (z : LatticeSite (n*h)) (hz : z 0 = -1)
    (g : SUN 2) (hx : turn (z 2) g x = x)
    (w : LatticeConfig 2 (n*h))
    (hw : Trial (mask (h:=h) 0 i ∪ mask (h:=h) 0 j) x z (3*h) w) :
    ∀ᶠ β : ℝ in atTop, ∀ (δ : ℝ), 0 ≤ δ → ∀ r : ℕ,
      ¬ PinnedTest 0 β n h (stepC (δ/4^r)) :=
  trial_threshold hn hh i j hi hj x z hz g hx w hw
