import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterSigned

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option maxHeartbeats 240000

open StatementsV3 R35.Cut Filter
open scoped Topology

noncomputable section
namespace R35.Spokes

variable {L : ℕ} [NeZero L]

/-- Only source observables occur in this quantitative test. -/
def SourceTest (β : ℝ) (s t : ZMod L) (c : ℝ) : Prop :=
  ∀ F : C(Slice 0 s, ℝ), rowMean β F = 0 →
    score β (slab s t) (probe F) ≤
      c ^ 2 * wilsonExpectation 2 L β (fun U => probe F U ^ 2)

theorem source_finite (β : ℝ) (s t : ZMod L) : SourceTest β s t (arcCap β s t) := by
  intro F hz
  exact (score_le_retained β _ (probe F).continuous).trans
    (retained_cap β _ (slab_card s t) (probe F).continuous hz)

theorem lag_step (p : ℕ) (h : 2*p < L) : lag (0 : ZMod L) (p : ZMod L) = p := by
  rw [lag, sub_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

def rowNorm (L : ℕ) [NeZero L] (β : ℝ) (p : ℕ) : ℝ :=
  ‖rowTransfer 0 β (0 : ZMod L) (p : ZMod L)‖

variable {N : ℕ → ℕ → ℕ} [∀ k v, NeZero (N k v)]
    (b : ℕ → ℝ) (p : ℕ → ℕ)

/-- The inner limsup is along the compatible volume family supplied at a
fixed cutoff. Refinement is taken outside that operation. -/
def volumeFirst (N : ℕ → ℕ → ℕ) [∀ k v, NeZero (N k v)] (b : ℕ → ℝ) (p : ℕ → ℕ) :=
  limsup (fun k => limsup (fun v => rowNorm (N k v) (b k) (p k)) atTop) atTop

theorem volume_bound {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      SourceTest (b k) (0 : ZMod (N k v)) (p k : ZMod (N k v)) c) :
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
  exact row_signed _ _ _ hc hv

/-- Conditional physical-scale implication. The uniform source test stays
explicit. The realized shortest arc has physical length approaching τ. -/
theorem physical_stride {a : ℕ → ℝ} {τ c : ℝ}
    (hτ : 0 < τ) (ha : Tendsto (fun k => a k * (p k : ℝ)) atTop (𝓝 τ))
    (hn : ∀ k, Tendsto (N k) atTop atTop) (hc : 0 ≤ c) (h₁ : c < 1)
    (h : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      SourceTest (b k) (0 : ZMod (N k v)) (p k : ZMod (N k v)) c) :
    volumeFirst N b p ≤ c ∧ c < 1 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ v in atTop,
        let l := lag (0 : ZMod (N k v)) (p k : ZMod (N k v))
        0 < l ∧ |a k * (l : ℝ) - τ| < ε ∧ rowNorm (N k v) (b k) (p k) ≤ c := by
  refine ⟨volume_bound b p hc h, h₁, ?_⟩
  intro ε hε
  filter_upwards [h, ha.eventually_const_lt hτ, Metric.tendsto_nhds.mp ha ε hε]
    with k hk hp he
  filter_upwards [hk, (hn k).eventually (eventually_gt_atTop (2 * p k))] with v hv hl
  dsimp only
  rw [lag_step (p k) hl]
  refine ⟨?_, ?_, row_signed _ _ _ hc hv⟩
  · by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, mul_zero] at hp
    exact (lt_irrefl _) hp
  · rwa [Real.dist_eq] at he

/-- No fixed c below one can certify this volume-first test merely by
using the explicit worst-case estimate, even for a fixed positive cutoff. -/
theorem cap_obstruction {k : ℕ} (hn : Tendsto (N k) atTop atTop) (hb : b k ≠ 0)
    {c : ℝ} (hc : c < 1) :
    ∀ᶠ v in atTop, c < arcCap (b k) (0 : ZMod (N k v)) (p k : ZMod (N k v)) :=
  (fixed_cutoff_cap (N := N k) hb (fun _ => 0) (fun v => (p k : ZMod (N k v))) hn).eventually_const_lt hc

end R35.Spokes
