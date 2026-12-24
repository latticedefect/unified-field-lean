import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RSDecay
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.EXTrial

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter R35.Twist R35.Block R35.Block.Reflected R35.Cut R35.Spokes StatementsV3
open YMCentre.Twist.ElectricRP

#print axioms R35.Twist.mid_hit
#print axioms R35.Twist.rescue_ne
#print axioms R35.Twist.mid_pair
#print axioms R35.Twist.toggle_twice
#print axioms R35.Twist.toggle_measure
#print axioms R35.Twist.toggle_splice
#print axioms R35.Twist.toggle_mass
#print axioms R35.Twist.wire_toggle
#print axioms R35.Twist.wire_support
#print axioms R35.Twist.wire_boundary
#print axioms R35.Twist.tilt_bounds
#print axioms R35.Twist.level_bounds
#print axioms R35.Twist.rate_bounds
#print axioms R35.Twist.one_factor
#print axioms R35.Twist.all_factors
#print axioms R35.Twist.bounded_sector
#print axioms R35.Twist.bump_one
#print axioms R35.Twist.bump_pair
#print axioms R35.Twist.hood_bounds
#print axioms R35.Twist.hood_sq
#print axioms R35.Twist.hood_full
#print axioms R35.Twist.hood_flip
#print axioms R35.Twist.hood_support
#print axioms R35.Twist.untouched
#print axioms R35.Twist.hood_mean
#print axioms R35.Twist.rescue_distinct
#print axioms R35.Twist.mid_distinct
#print axioms R35.Twist.rescue_outside
#print axioms R35.Twist.match_support
#print axioms R35.Twist.match_mean
#print axioms R35.Twist.two_updates
#print axioms R35.Twist.actual_twist
#print axioms R35.Twist.relabel_mean
#print axioms R35.Twist.relabel_support
#print axioms R35.Twist.mean_union
#print axioms R35.Twist.union_three
#print axioms R35.Twist.view_time
#print axioms R35.Twist.view_twice
#print axioms R35.Twist.cover_sq
#print axioms R35.Twist.cover_bounds
#print axioms R35.Twist.gate_active
#print axioms R35.Twist.cover_active
#print axioms R35.Twist.keep_support
#print axioms R35.Twist.cost_refresh
#print axioms R35.Twist.three_axes
#print axioms R35.Twist.rotated_twist
#print axioms R35.Twist.rescue_from_residual
#print axioms R35.Twist.volume_quota
#print axioms R35.Twist.residual_decay
#print axioms R35.Twist.tolerance
#print axioms R35.Twist.score_large
#print axioms R35.Twist.defects_covered
#print axioms R35.Twist.wire_permuted
#print axioms R35.Twist.permuted_twist
#print axioms R35.Twist.suppression
#print axioms R35.Twist.rate_exact
#print axioms R35.Block.Reflected.rare_decay
#print axioms MeasureTheory.MeasurePreserving.integral_comp'
#print axioms Finset.prod_le_prod
#print axioms tendsto_pow_atTop_nhds_zero_of_lt_one
#print axioms R35.Twist.fixed_threshold

example (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (n h : ℕ) [NeZero (n*h)], 8 ≤ n → 2 ≤ h → L₀ ≤ n*h →
      ∀ i j : Fin n, i ≠ j →
      ∀ a : Fin 3 → (ZMod (n*h) × ZMod (n*h)) → ℝ,
      let B := exceptional β a (mid h (rescue i j)) (mid h (rescue j i))
      ∀ x, conditionalMean β (mask (h:=h) 0 (rescue i j)) B x < ε ∧
           conditionalMean β (mask (h:=h) 0 (rescue j i)) B x < ε :=
  suppression β hε

example {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h) {i j : Fin n} (hne : i ≠ j)
    (β : ℝ) (a : Fin 3 → (ZMod (n*h) × ZMod (n*h)) → ℝ) :
    let B := exceptional β a (mid h (rescue i j)) (mid h (rescue j i))
    (∀ x, conditionalMean β (mask (h:=h) 0 (rescue i j)) B x ≤ 3 * rate β ^ (n*h*(n*h))) ∧
    (∀ x, conditionalMean β (mask (h:=h) 0 (rescue j i)) B x ≤ 3 * rate β ^ (n*h*(n*h))) :=
  three_axes hn hh hne β a

example {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1)
    (β : ℝ) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    let t := mid h (rescue i j)
    let s := mid h (rescue j i)
    ∀ᶠ u in nhds (axisConfig σ (boundary (L:=n*h) (3*h))),
      exceptional β (fun _ _ => -2) t s u = 1 :=
  permuted_twist hn hh i j hi hj β σ hσ

example {L : ℕ} [NeZero L] (β : ℝ) (a : Fin 3 → ZMod L × ZMod L → ℝ) (t s : ZMod L)
    (u : LatticeConfig 2 L) {m : ℕ} (hm : (level β/2)^m ≤ 1/2)
    (bad : Finset (ZMod L × ZMod L)) (hc : m * bad.card ≤ L*L) (d : Fin 3)
    (halign : ∀ p, p ∉ bad → 1 ≤ a d p *
      (wire t p (axisConfig (view d) u) * wire s p (axisConfig (view d) u))) :
    exceptional β a t s u = 1 :=
  defects_covered β a t s u hm bad hc d halign

example (M n : ℕ → ℕ → ℕ) (H s : ℕ → ℕ)
    [∀ k v, NeZero (M k v)] [∀ k v, NeZero (n k v*H k)]
    (β : ℕ → ℝ)
    (F : ∀ k v, C(LatticeConfig 2 (2*M k v), ℝ))
    (hh : ∀ k, 2 ≤ H k) (hvol : ∀ k, Tendsto (M k) atTop atTop)
    (hL : ∀ k v, 2*M k v = n k v*H k)
    (ht : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      Residual (β k) (n k v) (H k))
    (hF : ∀ᶠ k in atTop, ∀ᶠ v in atTop, InTimes 0 (fun p => p < s k*H k) (F k v))
    (hC : ∀ᶠ k in atTop, ∃ C : ℝ, ∀ᶠ v in atTop, sigmaW (β k) (F k v) ≤ C)
    {B : ℝ} (hB : ∀ᶠ k in atTop,
      limsup (fun v => connected (β k) (F k v) (H k) 0) atTop ≤ B) (m : ℕ) :
    let G := fun j k => limsup (fun v => connected (β k) (F k v) (H k) j) atTop
    0 ≤ limsup (G m) atTop ∧
      limsup (G m) atTop ≤ (16/25:ℝ)^m * limsup (G 0) atTop :=
  residual_decay M n H s β F hh hvol hL ht hF hC hB m
