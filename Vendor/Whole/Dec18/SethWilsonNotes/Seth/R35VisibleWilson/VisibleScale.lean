import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleRow

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false

open Filter
open scoped Topology

namespace R35.Spokes

variable {N : ℕ → ℕ → ℕ} [∀ k v, NeZero (N k v)] (b : ℕ → ℝ) (p : ℕ → ℕ)

/-- First pass to compatible larger volumes at the fixed cutoff.
The outer limsup then refines the cutoff. -/
theorem visible_volume {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      VisibleTest (b k) (0 : ZMod (N k v)) (p k : ZMod (N k v)) c) :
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
  exact visible_row _ _ _ hc hv

/-- The physical separation is measured by the shorter periodic arc.
The uniform gain from the ordered projections is an explicit hypothesis. -/
theorem visible_stride {a : ℕ → ℝ} {τ c : ℝ}
    (hτ : 0 < τ) (ha : Tendsto (fun k => a k * (p k : ℝ)) atTop (𝓝 τ))
    (hn : ∀ k, Tendsto (N k) atTop atTop) (hc : 0 ≤ c) (h₁ : c < 1)
    (h : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      VisibleTest (b k) (0 : ZMod (N k v)) (p k : ZMod (N k v)) c) :
    volumeFirst N b p ≤ c ∧ c < 1 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ v in atTop,
        let l := R35.Cut.lag (0 : ZMod (N k v)) (p k : ZMod (N k v))
        0 < l ∧ |a k * (l : ℝ) - τ| < ε ∧ rowNorm (N k v) (b k) (p k) ≤ c := by
  refine ⟨visible_volume b p hc h, h₁, ?_⟩
  intro ε hε
  filter_upwards [h, ha.eventually_const_lt hτ, Metric.tendsto_nhds.mp ha ε hε]
    with k hk hp he
  filter_upwards [hk, (hn k).eventually (eventually_gt_atTop (2 * p k))] with v hv hl
  dsimp only
  rw [lag_step (p k) hl]
  refine ⟨?_, ?_, visible_row _ _ _ hc hv⟩
  · by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, mul_zero] at hp
    exact (lt_irrefl _) hp
  · rwa [Real.dist_eq] at he

end R35.Spokes
