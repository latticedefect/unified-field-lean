import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SCPhysical

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open R35.Spokes R35.Block R35.Block.Reflected R35.Cut Filter StatementsV3 YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace

#print axioms R35.Block.coface
#print axioms R35.Block.coface_symm
#print axioms R35.Block.single_count
#print axioms R35.Block.coface_count
#print axioms R35.Block.offSpace
#print axioms R35.Block.singles
#print axioms R35.Block.off_mem
#print axioms R35.Block.off_fiber
#print axioms R35.Block.restricted_kernel
#print axioms R35.Block.graph_angle
#print axioms R35.Block.exp_window
#print axioms R35.Block.single_density
#print axioms R35.Block.density_pair
#print axioms R35.Block.sc_continuous
#print axioms R35.Block.single_edge
#print axioms R35.Block.single_far
#print axioms R35.Block.single_near
#print axioms R35.Block.small_masks
#print axioms R35.Block.small_pinned
#print axioms R35.Block.small_decay_physical
#print axioms R35.Block.Reflected.small_reflected_refinement
#print axioms R35.Block.small_vanish_even
#print axioms R35.Block.small_vanish
#print axioms R35.Block.Reflected.shifted_volume
#print axioms R35.Block.Reflected.pin_budget
#print axioms R35.Block.Reflected.pin_violation
#print axioms R35.Block.Reflected.loss_of_signal
#print axioms R35.Block.Reflected.small_loss_of_signal
#print axioms one_add_mul_le_pow
#print axioms Real.add_one_le_exp
#print axioms Submodule.orthogonal_orthogonal_eq_closure

example (x : ℝ) (hx : |x| ≤ 1/1024) : |Real.exp x - 1| ≤ 1/512 := exp_window x hx

example {L : ℕ} [NeZero L] (d : Fin 4) (β : ℝ) (hb : |β| ≤ 1/32768)
    (A B : Finset (Link L)) (U V : C(LatticeConfig 2 L, ℝ))
    (hu : Supports Aᶜ U) (hv : Supports Bᶜ V)
    (hc : CenteredOff d β (A ∪ B) U) :
    ⟪physical d β U, physical d β V⟫ ≤ 15/34 * ‖physical d β U‖ * ‖physical d β V‖ :=
  small_masks d β hb A B U V hu hv hc

example {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (hh : 2 ≤ h) :
    PinnedTest d (1/32768) n h (15/34) :=
  small_pinned d _ hh (by norm_num)

example (b : ℕ → ℝ) (hb : ∀ᶠ k in atTop, |b k| ≤ 1/32768)
    (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) :
    volumeFirst (fun _ v : ℕ => (v+8)*2) b p = 0 := small_vanish b hb p hp

example (M n : ℕ → ℕ) (h : ℕ) [∀ v, NeZero (M v)] [∀ v, NeZero (n v*h)]
    (β t : ℝ) (s j m : ℕ) (F : ∀ v, C(LatticeConfig 2 (2*M v), ℝ))
    (hh : 2 ≤ h) (ht : 0 < t) (hm : Tendsto M atTop atTop) (hl : ∀ v, 2*M v = n v*h)
    (hp : ∀ᶠ v in atTop, PinnedTest 0 β (n v) h (stepC (t^2)))
    (hf : ∀ᶠ v in atTop, InTimes 0 (fun p => p < s*h) (F v))
    {C η B : ℝ} (hc : ∀ᶠ v in atTop, sigmaW β (F v) ≤ C) (he : 0 < η)
    (hb : limsup (fun v => connected β (F v) h j) atTop ≤ B)
    (hs : η ≤ limsup (fun v => connected β (F v) h (j+m)) atTop) :
    η * (1 + (m:ℝ) * t)^2 ≤ B :=
  pin_budget M n h β hh ht s F hm hl hp hf hc j m he hb hs
