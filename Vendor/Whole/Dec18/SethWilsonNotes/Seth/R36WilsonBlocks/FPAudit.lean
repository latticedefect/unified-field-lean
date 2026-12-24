import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPMain

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open R35.Spokes R35.Block Filter R35.Cut StatementsV3 YMIRBasin.ConcreteLink

#print axioms R35.Block.local_le
#print axioms R35.Block.centered_iff
#print axioms R35.Block.pin
#print axioms R35.Block.pin_support
#print axioms R35.Block.removeMean
#print axioms R35.Block.remove_support
#print axioms R35.Block.remove_zero
#print axioms R35.Block.remove_pin
#print axioms R35.Block.rim_of_energy
#print axioms R35.Block.rim_energy
#print axioms R35.Block.FixOff
#print axioms R35.Block.Quiet
#print axioms R35.Block.quiet_of_off
#print axioms R35.Block.quiet_sub
#print axioms R35.Block.quiet_pin
#print axioms R35.Block.quiet_mean
#print axioms R35.Block.deficit
#print axioms R35.Block.deficit_apply
#print axioms R35.Block.deficit_support
#print axioms R35.Block.deficit_integral
#print axioms R35.Block.rim_point
#print axioms R35.Block.fiber_congr
#print axioms R35.Block.deficit_congr
#print axioms R35.Block.frozen_necessary
#print axioms R35.Block.of_fiber_bound
#print axioms R35.Block.Frozen
#print axioms R35.Block.pin_same
#print axioms R35.Block.frozen_bound
#print axioms R35.Block.odd_cancel
#print axioms R35.Block.siteGauge
#print axioms R35.Block.fixOff_site
#print axioms R35.Block.fixOff_offset
#print axioms R35.Block.fixOff_first
#print axioms R35.Block.fixOff_stride
#print axioms R35.Block.time_cross
#print axioms R35.Block.hits_next
#print axioms R35.Block.spatialRim
#print axioms R35.Block.spatial_support
#print axioms R35.Block.onCollar
#print axioms R35.Block.collar_mean
#print axioms R35.Block.pinned_mass_pos
#print axioms R35.Block.collar_weight
#print axioms R35.Block.signedPair
#print axioms R35.Block.collar_deficit
#print axioms R35.Block.QuietTest
#print axioms R35.Block.quiet_test_mean
#print axioms R35.Block.SpatialTest
#print axioms R35.Block.spatial_of_frozen
#print axioms R35.Block.spatial_frozen
#print axioms R35.Block.frozen_iff
#print axioms R35.Block.spatial_iff
#print axioms R35.Block.PinnedTest
#print axioms R35.Block.pinned_iff
#print axioms R35.Block.pin_obstruction
#print axioms R35.Block.pinned_stride

example (β c : ℝ) (hc : 0 ≤ c) :
    SpatialTest 0 β (mask (h:=2) 0 (7 : Fin 8)) (mask (h:=2) 0 (0 : Fin 8)) c ↔
      MeanTest 0 β 2 (7 : Fin 8) 0 c :=
  (spatial_iff 0 β _ _ (by decide : 2 ≤ 2) hc).trans (rim_iff_mean 0 β _ _ hc)

example (β : ℝ) (ht : PinnedTest 0 β (2^2*8) 2 (8/17)) :
    ‖rowTransfer 0 β (0 : ZMod (2^2*8*2)) (32 : ZMod (2^2*8*2))‖ ≤ 3/4 := by
  have hi := (pinned_iff 0 β (by decide : 2 ≤ 2) (by norm_num : (0:ℝ) ≤ 8/17)).mp ht
  have hv : InterfaceTest 0 β (2^2*8) 2 (stepC (1/4^2)) := by
    rw [show stepC (1/4^2) = 8/17 by norm_num [stepC]]
    exact hi
  have hb := dyadic_norm 2 0 β (by decide : 8 ≤ 8) (by decide : 2 ≤ 2)
    (by norm_num : (0:ℝ) < 1) hv
  norm_num [stepC] at hb
  exact hb

example (b : ℕ → ℝ) (r H : ℕ → ℕ) [∀ k, NeZero (H k)] {τ δ : ℝ}
    (hτ : 0 < τ) (hd : 0 < δ) (hh : ∀ k, 2 ≤ H k)
    (href : Tendsto (fun k => 2^(r k)*H k) atTop atTop)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      PinnedTest 0 (b k) (2^(r k)*(v+8)) (H k) (stepC (δ/4^(r k)))) :
    volumeFirst (fun k v => 2^(r k)*(v+8)*H k) b (fun k => 4*(2^(r k)*H k)) < 1 := by
  obtain ⟨_,_,_,hb,hs⟩ := pinned_stride b r H hτ hd hh href ht
  exact hb.trans_lt hs
