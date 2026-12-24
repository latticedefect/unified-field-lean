import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCInterface

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter R35.Block R35.Spokes
open scoped RealInnerProductSpace Topology

#print axioms R35.Block.rim
#print axioms R35.Block.rim_out
#print axioms R35.Block.rim_common
#print axioms R35.Block.mean_rim
#print axioms R35.Block.mean_pair
#print axioms R35.Block.bridge_corr
#print axioms R35.Block.CenteredOff
#print axioms R35.Block.RimTest
#print axioms R35.Block.rim_gain
#print axioms R35.Block.rim_mean
#print axioms R35.Block.rim_iff_mean
#print axioms R35.Block.RimTest.swap
#print axioms R35.Block.InterfaceTest
#print axioms R35.Block.interface_neighbor
#print axioms R35.Block.interface_stride

variable {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)

example (i j : Fin n) {c : ℝ} (hc : 0 ≤ c) (ht : MeanTest d β h i j c) :
    MeanTest d β h j i c :=
  rim_mean d β j i hc (RimTest.swap d β ((rim_iff_mean d β i j hc).mpr ht))

example (hn : 8 ≤ n) (hh : 2 ≤ h) {c : ℝ} (hc : 0 ≤ c) (hs : c < 1/2)
    (ht : InterfaceTest d β n h c) :
    ‖rowTransfer d β (0 : ZMod (n*h)) ((4*h : ℕ) : ZMod (n*h))‖ ≤ 1/2 + c :=
  neighbor_norm d β hn hh hc hs (interface_neighbor d β hc ht)

example (b : ℕ → ℝ) {τ c : ℝ} (hτ : 0 < τ) (hc : 0 ≤ c) (hs : c < 1/2)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop, InterfaceTest 0 (b k) (v+8) (k+2) c) :
    volumeFirst (fun k v => (v+8)*(k+2)) b (fun k => 4*(k+2)) < 1 :=
  lt_of_le_of_lt (interface_stride b hτ hc hs ht).2.2.1 (interface_stride b hτ hc hs ht).2.2.2
