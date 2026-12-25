import Vendor.Whole.Dec25.MagneticPath.BondPath
import Vendor.Whole.Dec25.WeakCoupling.MoveRate

/-!
# `MoveRateAbove` from the bond-moving inequality along the path of couplings

A join, nothing else. `MoveRate.lean` leaves `MoveRateAbove β₀` open: on one lattice, a ratio of the bond-moved theory gives a ratio of the
uniform one, with factors `1 - η` whose product stays bounded below. `MagneticPath/BondPath.lean` (another session, the same day) has the path of
couplings between the two theories (`bondT_zero`, `bondT_one`) and the inequality `MoveBound` along it, with `one_doubling_rate`.

* `MoveBoundAt ω η N`: `MoveBound` along the whole path, at every side from `N` on, with loss `η δ` at the rate `δ` of the moved theory.
* **`moveRateAt_of_moveBound`**: it gives `MoveRateAt ω (1 - η) N`.
* **`moveRateAbove_of_moveBound`**: so `MoveBoundAbove β₀` gives `MoveRateAbove β₀`.

**`MoveBoundAbove` is a hypothesis and is not proved.** It is stated at one level and at one point of the path at a time, where `MoveRateAbove` speaks of
ratios at the two ends. No converse is proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeakCoupling

open Set RH.HurwitzGauge RH.TransferOperator RH.MagneticPath

/-- The bond-moving inequality along the whole path, at every even side `2m`, `m ≥ N`, with loss `η δ` (a hypothesis). -/
def MoveBoundAt (ω : PlaqWeight 2) (η : ℝ) (N : ℕ) : Prop :=
  ∀ (m : ℕ) [NeZero m] [NeZero (2 * m)], N ≤ m → ∀ δ : ℝ, 0 < δ → HasRatio (movedT ω m) (Real.exp (-δ)) →
    ∀ u ∈ Ico (0 : ℝ) 1, MoveBound ω m u (η * δ) (Real.exp (-δ) * Real.exp (η * δ * u))

/-- **The same-lattice comparison from the inequality along the path.** -/
theorem moveRateAt_of_moveBound {ω : PlaqWeight 2} {η : ℝ} {N : ℕ} (h0 : 0 ≤ η) (h1 : η < 1) (h : MoveBoundAt ω η N) :
    MoveRateAt ω (1 - η) N := fun m _ _ hm δ hδ hr =>
  one_doubling_rate ω m hδ h0 h1
    ((moved_hasRatio_iff ω m (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_neg_of_pos hδ))).1 hr) (h m hm δ hδ hr)

/-- The bond-moving inequality along the blocking flow, before the entry, with losses whose product stays bounded below (a hypothesis, not proved). -/
def MoveBoundAbove (β₀ : ℝ) : Prop :=
  ∃ (η : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, 0 ≤ η j) ∧ (∀ j, η j < 1) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, (1 - η j)) ∧
    ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∀ i, i < blockSteps hβ →
      ∃ N : ℕ, MoveBoundAt (mkIter i (wilson 2 hβ)) (η (blockSteps hβ - 1 - i)) N

/-- **`MoveRateAbove` from the inequality along the path.** -/
theorem moveRateAbove_of_moveBound {β₀ : ℝ} (h : MoveBoundAbove β₀) : MoveRateAbove β₀ := by
  obtain ⟨η, κ, hκ, h0, h1, hp, hb⟩ := h
  refine ⟨η, κ, hκ, h1, hp, fun β hβ hβ₀ i hi => ?_⟩
  obtain ⟨N, hN⟩ := hb β hβ hβ₀ i hi
  exact ⟨N, moveRateAt_of_moveBound (h0 _) (h1 _) hN⟩

end RH.WeakCoupling

#print axioms RH.WeakCoupling.moveRateAt_of_moveBound
#print axioms RH.WeakCoupling.moveRateAbove_of_moveBound
