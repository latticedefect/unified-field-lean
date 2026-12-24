import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.PMSign

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter R35.Twist R35.Block R35.Cut R35.Spokes StatementsV3 YMIRBasin.ConcreteLink

#print axioms MeasureTheory.MeasurePreserving.integral_comp'
#print axioms tendsto_pow_const_mul_const_pow_of_lt_one
#print axioms tendsto_pow_atTop_nhds_zero_of_lt_one
#print axioms R35.Twist.toggle_cont
#print axioms R35.Twist.toggle_comm
#print axioms R35.Twist.damp_bounds
#print axioms R35.Twist.bias_abs
#print axioms R35.Twist.bias_fixed
#print axioms R35.Twist.bias_weight
#print axioms R35.Twist.strand_card
#print axioms R35.Twist.strand_in
#print axioms R35.Twist.strand_separated
#print axioms R35.Twist.reading_odd
#print axioms R35.Twist.reading_fixed
#print axioms R35.Twist.compose_cost
#print axioms R35.Twist.eventual_cost
#print axioms R35.Twist.total_eq
#print axioms R35.Twist.total_const
#print axioms R35.Twist.total_nonneg
#print axioms R35.Twist.total_mono
#print axioms R35.Twist.total_odd
#print axioms R35.Twist.total_many
#print axioms R35.Twist.total_swap
#print axioms R35.Twist.swing_cont
#print axioms R35.Twist.swing_comm
#print axioms R35.Twist.total_seam
#print axioms R35.Twist.eventual_seam
#print axioms R35.Twist.swing_fixed
#print axioms R35.Twist.seam_signed
#print axioms R35.Twist.total_centeredAt
#print axioms R35.Twist.centered_seam
#print axioms R35.Twist.centered_strand
#print axioms R35.Twist.centered_readings
#print axioms R35.Twist.facing_readings
#print axioms R35.Twist.signed_total
#print axioms R35.Twist.sign_stable
#print axioms R35.Twist.rim_invariant
#print axioms R35.Twist.far_of_bad
#print axioms R35.Twist.volume_readings
#print axioms R35.Twist.volume_exclusion

example (β : ℕ → ℝ) (n : ℕ → ℕ → ℕ) (h : ℕ → ℕ)
    [∀ k v, NeZero (n k v * h k)] (hh : ∀ k, 2 ≤ h k)
    (hn : ∀ k, Tendsto (n k) atTop atTop) :
    ∀ k, ∀ᶠ v in atTop, ∀ i j : Fin (n k v), i.val = 0 → j.val = 1 →
      ∀ x : LatticeConfig 2 (n k v * h k), ∀ z : LatticeSite (n k v * h k), z 0 = -1 →
      let S := mask (h:=h k) 0 i ∪ mask (h:=h k) 0 j
      let E := fun F => conditionalMean (β k) S F x
      let X := reading z (2*h k) - ContinuousMap.const _ (E (reading z (2*h k)))
      let Y := reading z (h k) - ContinuousMap.const _ (E (reading z (h k)))
      2 * E (X * Y) ≤ 15/34 * (E (X*X) + E (Y*Y)) := by
  intro k
  filter_upwards [volume_readings β n h hh hn k] with v hv
  intro i j hi hj x z hz
  exact sub_nonpos.mp (hv i j hi hj x z hz)

example (β : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (x : LatticeConfig 2 N) (A B : Finset (Link N))
      (X Y : C(LatticeConfig 2 N, ℝ)), Supports (spatialRim 0 B A) Y →
      conditionalMean β (A ∪ B) Y x = 0 → 0 < signedPair β (A ∪ B) (15/34) X Y x →
      ∀ l : List (Wire (A ∪ B)), l.length ≤ N^2 → (∀ b ∈ l, b.links ⊆ B) →
      ∀ U : C(LatticeConfig 2 N, ℝ), coherent l U → (∀ u, U (swing l u) = -U u) →
      let W := centeredAt β (A ∪ B) x U
      refresh (A ∪ B) (X*X*mass β) x <
        6 * refresh (A ∪ B) ((X-W)*(X-W)*mass β) x :=
  volume_exclusion β
