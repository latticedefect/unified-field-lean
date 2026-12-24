import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCPhysical

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open R35.Spokes R35.Block Filter

#print axioms R35.Block.gram3
#print axioms R35.Block.nextEdge
#print axioms R35.Block.stepC
#print axioms R35.Block.stepC_nonneg
#print axioms R35.Block.stepC_le
#print axioms R35.Block.stepC_lt
#print axioms R35.Block.nextEdge_stepC
#print axioms R35.Block.next_step_le
#print axioms R35.Block.sq_ratio
#print axioms R35.Block.Edge
#print axioms R35.Block.edge_product
#print axioms R35.Block.edge_attach
#print axioms R35.Block.Red
#print axioms R35.Block.Red.reverse
#print axioms R35.Block.Red.both
#print axioms R35.Block.Red.nonneg
#print axioms R35.Block.Edge.mono
#print axioms R35.Block.Edge.reverse
#print axioms R35.Block.edge_five
#print axioms R35.Block.squeeze
#print axioms R35.Block.Strip
#print axioms R35.Block.Strip.squeeze_step
#print axioms R35.Block.family_norm
#print axioms R35.Block.slab
#print axioms R35.Block.slab_fin
#print axioms R35.Block.slab_periodic
#print axioms R35.Block.slab_sub
#print axioms R35.Block.slab_strip
#print axioms R35.Block.Joint
#print axioms R35.Block.to_vac
#print axioms R35.Block.slab_joint
#print axioms R35.Block.joint_squeeze
#print axioms R35.Block.dyadic_family
#print axioms R35.Block.dyadic_norm
#print axioms R35.Block.dyadic_stride
#print axioms R35.Block.flexible_stride
#print axioms R35.Block.initial_deficit
#print axioms R35.Block.final_deficit

example : nextEdge (1/2) = 1/2 := by norm_num [nextEdge]
example : nextEdge (2/5) = 4/17 := by norm_num [nextEdge]
example : stepC (1 / 4^2) = 8/17 := by norm_num [stepC]

example {n h : ℕ} (k : ℕ) [NeZero (2^k*n*h)] (d : Fin 4) (β : ℝ)
    (hn : 8 ≤ n) (hh : 2 ≤ h)
    (ht : InterfaceTest d β (2^k*n) h (stepC (1/4^k))) :
    ‖rowTransfer d β (0 : ZMod (2^k*n*h)) ((4*(2^k*h) : ℕ) : ZMod (2^k*n*h))‖ ≤
      3/4 := by
  have hb := dyadic_norm k d β hn hh (by norm_num : (0:ℝ) < 1) ht
  norm_num [stepC] at hb
  exact hb

example (b : ℕ → ℝ) {τ δ : ℝ} (hτ : 0 < τ) (hd : 0 < δ)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      InterfaceTest 0 (b k) (2^k*(v+8)) 2 (1/2 - δ/(2*(4^k+δ)))) :
    volumeFirst (fun k v => 2^k*(v+8)*2) b (fun k => 4*(2^k*2)) ≤ 1 - δ/(2*(1+δ)) := by
  rw [← final_deficit hd]
  have ht' : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      InterfaceTest 0 (b k) (2^k*(v+8)) 2 (stepC (δ/4^k)) := by
    filter_upwards [ht] with k hk
    rwa [initial_deficit k hd]
  exact (dyadic_stride b hτ hd ht').2.2.2.1

example (b : ℕ → ℝ) (r H : ℕ → ℕ) [∀ k, NeZero (H k)] {τ δ : ℝ}
    (hτ : 0 < τ) (hd : 0 < δ) (hh : ∀ k, 2 ≤ H k)
    (href : Tendsto (fun k => 2^(r k)*H k) atTop atTop)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      InterfaceTest 0 (b k) (2^(r k)*(v+8)) (H k) (stepC (δ/4^(r k)))) :
    volumeFirst (fun k v => 2^(r k)*(v+8)*H k) b (fun k => 4*(2^(r k)*H k)) < 1 := by
  obtain ⟨_,_,_,hb,hs⟩ := flexible_stride b r H hτ hd hh href ht
  exact hb.trans_lt hs
