import Vendor.Whole.Dec25.WeakCoupling.MovedSlice

/-!
# The open input on one lattice: how bond moving changes the ratio

`MoveRateAbove β₀` compares, on the slices of one side `2m`, two steps of the theory with the weight `ω` with two steps of its bond-moved theory,
along the blocking flow before the entry. **It is an equivalent form of the one-step hypothesis at even sides, on one lattice, not a weaker
input** (`moveRateAbove_iff`). Neither is proved.

**The odd sides.** `OneStepAbove` (`OneStep.lean`) also speaks of odd fine sides `L`, against the coarse side `⌊L/2⌋`, where there is no
bond-moved theory on the same lattice. `OneStepAboveEven` leaves them out; `OneStepAbove.even`: it asks less.
* **`gap_multiples`**: `OneStepAboveEven β₀` gives, at each `β ≥ β₀`, one ratio `e^{-δ}` at every large side divisible by `2^k`,
  `k = blockSteps hβ`.
* The other sides are not reached: `SideFillAbove β₀` (**a hypothesis, not proved**) is exactly what is missing, that a ratio at all large
  multiples of `2^k` gives `UniformGap 2 β`. It is implied by the gap itself (`sideFill_of_uniformGap`).
* `uniformGap_weak_of_moveRate`: the two together give the gap at weak coupling.

**A check.** `doublesEven_of_gap`: if the finer theory has a uniform gap and the coarser one a mass bounded in the volume, then one doubling
holds with **some** factor `f > 0`. So one doubling with an unspecified factor says no more than the gap at that weight; the content of the
hypothesis is that the factors have a product bounded below, uniformly in `β`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.TransferOperator

/-- One doubling of scale at even fine sides. -/
def DoublesEven (ω ω' : PlaqWeight 2) (f : ℝ) (N : ℕ) : Prop :=
  ∀ (m : ℕ) [NeZero m] [NeZero (2 * m)], N ≤ m → ∀ δ : ℝ, 0 < δ →
    HasRatio (transferW ω' m) (Real.exp (-δ)) → HasRatio (transferW ω (2 * m)) (Real.exp (-(f * δ / 2)))

/-- **Bond moving on one lattice**: on the slices of side `2m`, a ratio `e^{-δ}` of two steps of the bond-moved theory gives the ratio
`e^{-f δ/2}` of one step of the theory with the weight `ω`. -/
def MoveRateAt (ω : PlaqWeight 2) (f : ℝ) (N : ℕ) : Prop :=
  ∀ (m : ℕ) [NeZero m] [NeZero (2 * m)], N ≤ m → ∀ δ : ℝ, 0 < δ →
    HasRatio (movedT ω m) (Real.exp (-δ)) → HasRatio (transferW ω (2 * m)) (Real.exp (-(f * δ / 2)))

theorem moveRateAt_iff (ω : PlaqWeight 2) (f : ℝ) (N : ℕ) : MoveRateAt ω f N ↔ DoublesEven ω (mkStep ω) f N := by
  have h : ∀ (m : ℕ) [NeZero m] [NeZero (2 * m)] (δ : ℝ), 0 < δ →
      (HasRatio (movedT ω m) (Real.exp (-δ)) ↔ HasRatio (transferW (mkStep ω) m) (Real.exp (-δ))) := fun m _ _ δ hδ =>
    moved_hasRatio_iff ω m (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_neg_of_pos hδ))
  exact ⟨fun H m _ _ hm δ hδ hr => H m hm δ hδ ((h m δ hδ).2 hr), fun H m _ _ hm δ hδ hr => H m hm δ hδ ((h m δ hδ).1 hr)⟩

/-- **The one-step hypothesis at even sides (not proved).** -/
def OneStepAboveEven (β₀ : ℝ) : Prop :=
  ∃ (η : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, η j < 1) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, (1 - η j)) ∧
    ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∀ i, i < blockSteps hβ →
      ∃ N : ℕ, DoublesEven (mkIter i (wilson 2 hβ)) (mkIter (i + 1) (wilson 2 hβ)) (1 - η (blockSteps hβ - 1 - i)) N

/-- **The input on one lattice (not proved)**: along the blocking flow from Wilson's weight at `β ≥ β₀`, before the entry. -/
def MoveRateAbove (β₀ : ℝ) : Prop :=
  ∃ (η : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, η j < 1) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, (1 - η j)) ∧
    ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∀ i, i < blockSteps hβ →
      ∃ N : ℕ, MoveRateAt (mkIter i (wilson 2 hβ)) (1 - η (blockSteps hβ - 1 - i)) N

/-- **The two forms are equivalent.** -/
theorem moveRateAbove_iff (β₀ : ℝ) : MoveRateAbove β₀ ↔ OneStepAboveEven β₀ := by
  unfold MoveRateAbove OneStepAboveEven
  simp only [moveRateAt_iff, mkIter_succ]

theorem OneStepAbove.even {β₀ : ℝ} (h : OneStepAbove β₀) : OneStepAboveEven β₀ := by
  obtain ⟨η, κ, hκ, hη, hp, h⟩ := h
  refine ⟨η, κ, hκ, hη, hp, fun β hβ hβ₀ i hi => ?_⟩
  obtain ⟨N, hN⟩ := h β hβ hβ₀ i hi
  refine ⟨N, fun m _ _ hm δ hδ hr => ?_⟩
  have e : 2 * m / 2 = m := by omega
  have : NeZero (2 * m / 2) := ⟨by rw [e]; exact NeZero.ne m⟩
  refine hN (2 * m) (by omega) δ hδ ?_
  have hr' : RatioAt (mkIter (i + 1) (wilson 2 hβ)) (2 * m / 2) (Real.exp (-δ)) := by
    rw [e]; exact fun _ => hr
  exact hr' this

/-- **The doublings at even sides compose** along the sides `2^k m`. -/
theorem doublesEven_iterate (K : ℕ) : ∀ (ω : ℕ → PlaqWeight 2) (f : ℕ → ℝ) (N m : ℕ), (∀ i, 0 < f i) →
    (∀ i, i < K → DoublesEven (ω i) (ω (i + 1)) (f i) N) → N ≤ m → 1 ≤ m → ∀ δ : ℝ, 0 < δ → RatioAt (ω K) m (Real.exp (-δ)) →
      RatioAt (ω 0) (2 ^ K * m) (Real.exp (-((∏ i ∈ Finset.range K, f i) * δ / 2 ^ K))) := by
  induction K with
  | zero =>
    intro ω f N m _ _ _ _ δ _ h
    simpa using h
  | succ K ih =>
    intro ω f N m hf hd hm hm1 δ hδ h
    have h1 := ih (fun i => ω (i + 1)) (fun i => f (i + 1)) N m (fun i => hf _) (fun i hi => hd (i + 1) (by omega)) hm hm1 δ hδ h
    have hP0 : 0 < ∏ i ∈ Finset.range K, f (i + 1) := Finset.prod_pos fun i _ => hf _
    have hp : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have : NeZero (2 ^ K * m) := ⟨by positivity⟩
    have : NeZero (2 * (2 ^ K * m)) := ⟨by positivity⟩
    have h3 := hd 0 (by omega) (2 ^ K * m) (hm.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      ((∏ i ∈ Finset.range K, f (i + 1)) * δ / 2 ^ K) (by positivity) (h1 inferInstance)
    have e2 : f 0 * ((∏ i ∈ Finset.range K, f (i + 1)) * δ / 2 ^ K) / 2 = (∏ i ∈ Finset.range (K + 1), f i) * δ / 2 ^ (K + 1) := by
      rw [Finset.prod_range_succ', pow_succ]; field_simp
    rw [e2] at h3
    have e3 : 2 ^ (K + 1) * m = 2 * (2 ^ K * m) := by ring
    rw [e3]
    exact fun _ => h3

/-- One ratio at every large multiple of `q`. -/
def GapAtMultiples (β : ℝ) (q : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ _ : NeZero (q * n), HasRatio (transfer 2 (q * n) β) (Real.exp (-δ))

/-- **The even statement gives the gap at the sides divisible by `2^k`.** -/
theorem gap_multiples {β₀ : ℝ} (h : OneStepAboveEven β₀) {β : ℝ} (hβ : 0 ≤ β) (hβ₀ : β₀ ≤ β) : GapAtMultiples β (2 ^ blockSteps hβ) := by
  obtain ⟨η, κ, hκ, hη, hprod, h⟩ := h
  set K := blockSteps hβ with hK
  have h' : ∀ i, ∃ N : ℕ, i < K → DoublesEven (mkIter i (wilson 2 hβ)) (mkIter (i + 1) (wilson 2 hβ)) (1 - η (K - 1 - i)) N := fun i => by
    by_cases hi : i < K
    · obtain ⟨N, hN⟩ := h β hβ hβ₀ i hi
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose N hN using h'
  obtain ⟨δ, hδ, L₀, hg⟩ := blocked_uniformGapW hβ
  refine ⟨κ * δ / 2 ^ K, by positivity, ∑ i ∈ Finset.range K, N i + L₀ + 1, fun n hn _ => ?_⟩
  have h1 := doublesEven_iterate K (fun i => mkIter i (wilson 2 hβ)) (fun i => 1 - η (K - 1 - i)) (∑ i ∈ Finset.range K, N i) n
    (fun i => by linarith [hη (K - 1 - i)])
    (fun i hi m _ _ hm => hN i hi m ((Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)).trans hm))
    (by omega) (by omega) δ hδ (fun _ => hasRatio_of_renorm (hg n (by omega)))
  have h2 : HasRatio (transfer 2 (2 ^ K * n) β) (Real.exp (-((∏ i ∈ Finset.range K, (1 - η (K - 1 - i))) * δ / 2 ^ K))) := by
    rw [← transferW_wilson hβ]; exact h1 inferInstance
  refine h2.mono (Real.exp_le_exp.2 (neg_le_neg ?_))
  rw [Finset.prod_range_reflect (fun j => 1 - η j) K]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hprod K) hδ.le) (by positivity)

/-- **What the even sides leave open (a hypothesis, not proved)**: a ratio at all large multiples of `2^k` gives one at all large sides. -/
def SideFillAbove (β₀ : ℝ) : Prop :=
  ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → GapAtMultiples β (2 ^ blockSteps hβ) → UniformGap 2 β

/-- It is implied by the gap. -/
theorem sideFill_of_uniformGap {β₀ : ℝ} (h : ∀ β, 0 ≤ β → β₀ ≤ β → UniformGap 2 β) : SideFillAbove β₀ := fun β hβ hβ₀ _ => h β hβ hβ₀

/-- The gap at weak coupling from the input on one lattice and the side filling. -/
theorem uniformGap_weak_of_moveRate (h : ∃ β₁ : ℝ, MoveRateAbove β₁ ∧ SideFillAbove β₁) : ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → UniformGap 2 β := by
  obtain ⟨β₁, h1, h2⟩ := h
  refine ⟨max β₁ 0, fun β hβ => ?_⟩
  have a := (le_max_left _ _).trans hβ
  have b := (le_max_right _ _).trans hβ
  exact h2 β b a (gap_multiples ((moveRateAbove_iff β₁).1 h1) b a)

/-- The rates of the theory with the weight `ω` are bounded in the volume. -/
def MassAtMost (ω : PlaqWeight 2) (M : ℝ) (N : ℕ) : Prop :=
  ∀ (m : ℕ) [NeZero m], N ≤ m → ∀ δ : ℝ, 0 < δ → HasRatio (transferW ω m) (Real.exp (-δ)) → δ ≤ M

/-- **One doubling with some factor is no more than the gap of the finer theory**, when the coarser one has a finite mass. -/
theorem doublesEven_of_gap {ω ω' : PlaqWeight 2} (h : UniformGapW ω) {M : ℝ} (hM : 0 < M) {N : ℕ} (hm : MassAtMost ω' M N) :
    ∃ f : ℝ, 0 < f ∧ ∃ N' : ℕ, DoublesEven ω ω' f N' := by
  obtain ⟨δ₀, hδ₀, L₀, hg⟩ := h
  refine ⟨2 * δ₀ / M, by positivity, max N L₀, fun m _ _ hN δ hδ hr => ?_⟩
  have h1 := hm m ((le_max_left _ _).trans hN) δ hδ hr
  refine (hg (2 * m) (((le_max_right _ _).trans hN).trans (by omega))).mono (Real.exp_le_exp.2 (neg_le_neg ?_))
  calc 2 * δ₀ / M * δ / 2 = δ₀ * (δ / M) := by ring
    _ ≤ δ₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM).2 h1) hδ₀.le
    _ = δ₀ := mul_one _

end RH.WeakCoupling

#print axioms RH.WeakCoupling.moveRateAt_iff
#print axioms RH.WeakCoupling.moveRateAbove_iff
#print axioms RH.WeakCoupling.OneStepAbove.even
#print axioms RH.WeakCoupling.gap_multiples
#print axioms RH.WeakCoupling.uniformGap_weak_of_moveRate
#print axioms RH.WeakCoupling.doublesEven_of_gap
