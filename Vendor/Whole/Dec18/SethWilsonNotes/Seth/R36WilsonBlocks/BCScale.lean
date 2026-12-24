import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCWilson
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open R35.Spokes

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter
open scoped Topology

namespace R35.Block

variable {N : ℕ → ℕ → ℕ} [∀ k v, NeZero (N k v)] (b : ℕ → ℝ) (p : ℕ → ℕ)

/-- First pass to compatible larger volumes at the fixed cutoff.
The outer limsup then refines the cutoff. -/
private theorem norm_volume {c : ℝ}
    (h : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      rowNorm (N k v) (b k) (p k) ≤ c) :
    volumeFirst N b p ≤ c := by
  have hlo (k : ℕ) : 0 ≤ limsup (fun v => rowNorm (N k v) (b k) (p k)) atTop := by
    have hu (v) : 0 ≤ rowNorm (N k v) (b k) (p k) := norm_nonneg _
    have hb (v) : rowNorm (N k v) (b k) (p k) ≤ 1 := row_le_one _ _ _ _
    exact le_limsup_of_frequently_le (Eventually.of_forall hu).frequently
      ⟨1, eventually_map.mpr (Eventually.of_forall hb)⟩
  unfold volumeFirst
  apply limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
    ⟨0, eventually_map.mpr (Eventually.of_forall hlo)⟩)
  filter_upwards [h] with k hk
  apply limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
    ⟨0, eventually_map.mpr (Eventually.of_forall (fun v => norm_nonneg _))⟩)
  filter_upwards [hk] with v hv
  exact hv

/-- The physical separation is measured by the shorter periodic arc.
The eventual norm bound is an explicit hypothesis. -/
private theorem norm_stride {a : ℕ → ℝ} {τ c : ℝ}
    (hτ : 0 < τ) (ha : Tendsto (fun k => a k * (p k : ℝ)) atTop (𝓝 τ))
    (hn : ∀ k, Tendsto (N k) atTop atTop) (h₁ : c < 1)
    (h : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      rowNorm (N k v) (b k) (p k) ≤ c) :
    volumeFirst N b p ≤ c ∧ c < 1 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ v in atTop,
        let l := R35.Cut.lag (0 : ZMod (N k v)) (p k : ZMod (N k v))
        0 < l ∧ |a k * (l : ℝ) - τ| < ε ∧ rowNorm (N k v) (b k) (p k) ≤ c := by
  refine ⟨norm_volume b p h, h₁, ?_⟩
  intro ε hε
  filter_upwards [h, ha.eventually_const_lt hτ, Metric.tendsto_nhds.mp ha ε hε]
    with k hk hp he
  filter_upwards [hk, (hn k).eventually (eventually_gt_atTop (2 * p k))] with v hv hl
  dsimp only
  rw [lag_step (p k) hl]
  refine ⟨?_, ?_, hv⟩
  · by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, mul_zero] at hp
    exact (lt_irrefl _) hp
  · rwa [Real.dist_eq] at he

/-- All tests use the same exterior projections in the same Wilson law. -/
def BlockTest (n h : ℕ) [NeZero (n*h)] (β ρ : ℝ) : Prop :=
  let K := exterior (n := n) (h := h) 0 β
  SignedBound K ρ ∧ VacuumOn 0 β K 0 ∧ VacuumOn 0 β K ((4*h : ℕ) : ZMod (n*h))

/-- One fixed curvature constant, first increasing the number of blocks at
each cutoff, then refining. Neither a curvature estimate nor vacuum
identification is inferred from the choice of geometry. -/
theorem block_stride (n : ℕ → ℕ → ℕ) (h : ℕ → ℕ) [∀ k v, NeZero (n k v * h k)]
    {a : ℕ → ℝ} {τ ρ : ℝ}
    (hτ : 0 < τ) (ha : Tendsto (fun k => a k * ((4*h k : ℕ) : ℝ)) atTop (𝓝 τ))
    (hn : ∀ k, Tendsto (n k) atTop atTop)
    (hh : ∀ᶠ k in atTop, 2 ≤ h k)
    (hρ : 0 < ρ) (hr : ρ ≤ 2)
    (hb : ∀ᶠ k in atTop, ∀ᶠ v in atTop, BlockTest (n k v) (h k) (b k) ρ) :
    volumeFirst (fun k v => n k v * h k) b (fun k => 4*h k) ≤ 1 - ρ / 2 ∧
    1 - ρ / 2 < 1 ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      let l := R35.Cut.lag (0 : ZMod (n k v * h k)) ((4*h k : ℕ) : ZMod (n k v * h k))
      0 < l ∧ |a k * (l : ℝ) - τ| < ε ∧
        rowNorm (n k v * h k) (b k) (4*h k) ≤ 1 - ρ / 2 := by
  apply norm_stride (N := fun k v => n k v * h k) b (fun k => 4*h k) hτ ha _ (by linarith)
  · filter_upwards [hh, hb] with k hk ht
    filter_upwards [ht, (hn k).eventually (eventually_ge_atTop 8)] with v hv hu
    exact wilson_norm 0 (b k) hu hk hρ hr hv.1 hv.2.1 hv.2.2
  · intro k
    have hp : 0 < h k := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (n k 0 * h k)))
    exact tendsto_atTop_mono (fun v => Nat.le_mul_of_pos_right _ hp) (hn k)

end R35.Block
