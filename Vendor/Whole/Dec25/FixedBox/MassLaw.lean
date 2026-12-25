import Vendor.Whole.Dec25.FixedBox.BestRate

/-!
# `MoveRateAbove` as a law on the masses of the blocked weights, and what a lower bound of Wilson's mass alone gives

`K = blockSteps β`, `ω_i = mkIter i (wilson 2 β)`. **Without any assumption on limits** (finite sides):
* `WilsonFloor β₀`: `κ · volRate ω_K m ≤ 2^K · volRate ω_0 (2^K m)` at all large `m`, one `κ` for all `β ≥ β₀`. `wilsonFloor_of_moveRate`:
  `MoveRateAbove β₀` gives it. **`gapAtMultiples_of_floor`**: it is all that `gap_multiples` uses.

**Where the masses exist** (`MassesExist β₀ μ`, a hypothesis, not proved: `volRate ω_i L → μ β i` as `L → ∞`):
* **`moveRateAbove_iff_masses`**: `MoveRateAbove β₀ ↔ SharedLaw β₀ μ`: `f_j μ_{i+1} ≤ 2 μ_i`, `j = K - 1 - i`, with factors shared by all `β`.
* **`ownLaw_iff`**: if the factors may depend on `β` and only their full product is bounded below, the law is **exactly** the lower bound
  `κ μ_K ≤ 2^K μ_0` of Wilson's mass together with `μ_i > 0` for the weights in between. **`floor_iff_two_pow`**: with the mass at the entry between two
  positive constants, that bound is `c 2^{-K} ≤ μ_0`.
* `shared_is_more`: for numbers, sharing the factors is not a consequence of such bounds, even when they hold at every number of steps left and
  from both sides. (An example of numbers, not of blocked weights.)

Nothing here proves `MoveRateAbove`, `WilsonFloor` or `MassesExist`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FixedBox

open Filter Topology RH.TransferOperator RH.HurwitzGauge RH.WeakCoupling

/-! ## Finite sides -/

/-- **A lower bound of Wilson's rate alone** (a hypothesis, not proved). -/
def WilsonFloor (β₀ : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∃ N : ℕ, ∀ m, N ≤ m →
    κ * volRate (mkIter (blockSteps hβ) (wilson 2 hβ)) m ≤ 2 ^ blockSteps hβ * volRate (wilson 2 hβ) (2 ^ blockSteps hβ * m)

theorem wilsonFloor_of_moveRate {β₀ : ℝ} (h : MoveRateAbove β₀) : WilsonFloor β₀ := by
  obtain ⟨κ, hκ, h⟩ := floor_of_moveRate h
  refine ⟨κ, hκ, fun β hβ hβ₀ => ?_⟩
  obtain ⟨N, hN⟩ := h β hβ hβ₀ _ le_rfl
  refine ⟨N, fun m hm => ?_⟩
  have := hN m hm
  rwa [Nat.sub_self, mkIter_zero] at this

/-- The weight at the entry has a uniform gap. -/
theorem entry_gap {β : ℝ} (hβ : 0 ≤ β) : UniformGapW (mkIter (blockSteps hβ) (wilson 2 hβ)) := by
  obtain ⟨δ, hδ, L₀, h⟩ := blocked_uniformGapW hβ
  exact ⟨δ, hδ, L₀, fun L _ hL => hasRatio_of_renorm (h L hL)⟩

/-- **The floor alone gives the gap on the multiples of `2^K`**, which is what `gap_multiples` draws from `MoveRateAbove`. -/
theorem gapAtMultiples_of_floor {β₀ : ℝ} (h : WilsonFloor β₀) {β : ℝ} (hβ : 0 < β) (hβ₀ : β₀ ≤ β) :
    GapAtMultiples β (2 ^ blockSteps hβ.le) := by
  obtain ⟨κ, hκ, h⟩ := h
  obtain ⟨N, hN⟩ := h β hβ.le hβ₀
  obtain ⟨δ, hδ, L₀, hg⟩ := (uniformGapW_iff_rate (spin_iter hβ _)).1 (entry_gap hβ.le)
  set K := blockSteps hβ.le
  have hp : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  refine ⟨κ * δ / 2 ^ K, by positivity, N + L₀ + 2, fun m hm _ => ?_⟩
  have h2 : 2 ≤ 2 ^ K * m := (by omega : 2 ≤ m).trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [← transferW_wilson hβ.le]
  refine (hasRatio_exp_iff (spin_iter hβ 0) h2 _).2 ?_
  rw [div_le_iff₀ (by positivity), mul_comm (volRate _ _)]
  exact (mul_le_mul_of_nonneg_left (hg m (by omega)) hκ.le).trans (hN m (by omega))

/-! ## The masses -/

/-- The rates converge to `μ` as the side grows. -/
def HasMass (ω : PlaqWeight 2) (μ : ℝ) : Prop := Tendsto (volRate ω) atTop (𝓝 μ)

/-- The masses of the weights on the way exist (a hypothesis, not proved). -/
def MassesExist (β₀ : ℝ) (μ : ℝ → ℕ → ℝ) : Prop :=
  ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∀ i, i ≤ blockSteps hβ → HasMass (mkIter i (wilson 2 hβ)) (μ β i)

/-- The law with factors shared by all couplings. -/
def SharedLaw (β₀ : ℝ) (μ : ℝ → ℕ → ℝ) : Prop :=
  ∃ (f : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, 0 < f j) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, f j) ∧
    ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∀ i, i < blockSteps hβ → f (blockSteps hβ - 1 - i) * μ β (i + 1) ≤ 2 * μ β i

/-- The law with factors of each coupling's own, and only the full product bounded below. -/
def OwnLaw (β₀ : ℝ) (μ : ℝ → ℕ → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∃ f : ℕ → ℝ, (∀ j, 0 < f j) ∧ κ ≤ ∏ j ∈ Finset.range (blockSteps hβ), f j ∧
    ∀ i, i < blockSteps hβ → f (blockSteps hβ - 1 - i) * μ β (i + 1) ≤ 2 * μ β i

theorem SharedLaw.own {β₀ : ℝ} {μ : ℝ → ℕ → ℝ} (h : SharedLaw β₀ μ) : OwnLaw β₀ μ := by
  obtain ⟨f, κ, hκ, hf, hp, h⟩ := h
  exact ⟨κ, hκ, fun β hβ hβ₀ => ⟨f, hf, hp _, h β hβ hβ₀⟩⟩

theorem pos_of_step {β : ℝ} {hβ : 0 ≤ β} {i : ℕ} (hi : i < blockSteps hβ) : 0 < β := by
  by_contra hcon
  exact oneStep_vacuous hβ (by linarith) i hi

/-- The mass at the entry is positive. -/
theorem entry_mass_pos {β₀ : ℝ} {μ : ℝ → ℕ → ℝ} (hM : MassesExist β₀ μ) {β : ℝ} (hβ : 0 < β) (hβ₀ : β₀ ≤ β) :
    0 < μ β (blockSteps hβ.le) := by
  obtain ⟨δ, hδ, L₀, hg⟩ := (uniformGapW_iff_rate (spin_iter hβ _)).1 (entry_gap hβ.le)
  exact hδ.trans_le (ge_of_tendsto (hM β hβ.le hβ₀ _ le_rfl) (eventually_atTop.2 ⟨L₀, hg⟩))

/-- Going down from the entry. -/
theorem telescope {K : ℕ} {M f : ℕ → ℝ} (hf : ∀ j, 0 < f j) (h : ∀ i, i < K → f (K - 1 - i) * M (i + 1) ≤ 2 * M i) :
    ∀ k, k ≤ K → (∏ j ∈ Finset.range k, f j) * M K ≤ 2 ^ k * M (K - k) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := h (K - (k + 1)) (by omega)
    rw [show K - 1 - (K - (k + 1)) = k by omega, show K - (k + 1) + 1 = K - k by omega] at h2
    rw [Finset.prod_range_succ]
    calc _ = f k * ((∏ j ∈ Finset.range k, f j) * M K) := by ring
      _ ≤ f k * (2 ^ k * M (K - k)) := mul_le_mul_of_nonneg_left h1 (hf k).le
      _ = 2 ^ k * (f k * M (K - k)) := by ring
      _ ≤ 2 ^ k * (2 * M (K - (k + 1))) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring

/-- So every mass on the way is positive. -/
theorem mass_pos {K : ℕ} {M f : ℕ → ℝ} (hf : ∀ j, 0 < f j) (h : ∀ i, i < K → f (K - 1 - i) * M (i + 1) ≤ 2 * M i) (hK : 0 < M K) {i : ℕ}
    (hi : i ≤ K) : 0 < M i := by
  have h1 := telescope hf h (K - i) (by omega)
  rw [show K - (K - i) = i by omega] at h1
  have h2 : 0 < (∏ j ∈ Finset.range (K - i), f j) * M K := mul_pos (Finset.prod_pos fun j _ => hf j) hK
  exact pos_of_mul_pos_right (h2.trans_le h1) (by positivity)

/-- Factors a little below one whose products stay above `1/2`. -/
theorem prod_slack (k : ℕ) : ∏ j ∈ Finset.range k, (1 - 1 / ((j : ℝ) + 2) ^ 2) = ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    push_cast
    field_simp
    ring

/-- **Where the masses exist, `MoveRateAbove` is one inequality on the sequence of masses.** -/
theorem moveRateAbove_iff_masses {β₀ : ℝ} {μ : ℝ → ℕ → ℝ} (hM : MassesExist β₀ μ) : MoveRateAbove β₀ ↔ SharedLaw β₀ μ := by
  have two : ∀ {ω : PlaqWeight 2} {a : ℝ}, HasMass ω a → Tendsto (fun m : ℕ => 2 * volRate ω (2 * m)) atTop (𝓝 (2 * a)) := fun h =>
    (h.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))).const_mul 2
  rw [moveRateAbove_iff_rates]
  constructor
  · rintro ⟨f, κ, hκ, hf, hp, h⟩
    refine ⟨f, κ, hκ, hf, hp, fun β hβ hβ₀ i hi => ?_⟩
    obtain ⟨N, hN⟩ := h β hβ hβ₀ i hi
    exact le_of_tendsto_of_tendsto ((hM β hβ hβ₀ (i + 1) (by omega)).const_mul _) (two (hM β hβ hβ₀ i hi.le)) (eventually_atTop.2 ⟨N, hN⟩)
  · rintro ⟨f, κ, hκ, hf, hp, h⟩
    have hs : ∀ j : ℕ, 0 < 1 - 1 / ((j : ℝ) + 2) ^ 2 ∧ 1 - 1 / ((j : ℝ) + 2) ^ 2 < 1 := fun j => by
      have h1 : (1 : ℝ) < ((j : ℝ) + 2) ^ 2 := by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have h2 : 1 / ((j : ℝ) + 2) ^ 2 < 1 := (div_lt_one (by positivity)).2 h1
      have h3 : 0 < 1 / ((j : ℝ) + 2) ^ 2 := by positivity
      constructor <;> linarith
    refine ⟨fun j => f j * (1 - 1 / ((j : ℝ) + 2) ^ 2), κ / 2, by positivity, fun j => mul_pos (hf j) (hs j).1, fun k => ?_, fun β hβ hβ₀ i hi => ?_⟩
    · rw [Finset.prod_mul_distrib, prod_slack]
      have h1 : (1 : ℝ) / 2 ≤ ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      calc κ / 2 = κ * (1 / 2) := by ring
        _ ≤ _ := mul_le_mul (hp k) h1 (by norm_num) (hκ.le.trans (hp k))
    · have hβ0 := pos_of_step hi
      have hK := entry_mass_pos hM hβ0 hβ₀
      have h1 := mass_pos hf (h β hβ hβ₀) hK (i := i + 1) (by omega)
      have h2 : f (blockSteps hβ - 1 - i) * (1 - 1 / (((blockSteps hβ - 1 - i : ℕ) : ℝ) + 2) ^ 2) * μ β (i + 1) < 2 * μ β i := by
        refine lt_of_lt_of_le ?_ (h β hβ hβ₀ i hi)
        have h3 := mul_pos (hf (blockSteps hβ - 1 - i)) h1
        have h4 := (hs (blockSteps hβ - 1 - i)).2
        nlinarith
      have h5 := ((hM β hβ hβ₀ (i + 1) (by omega)).const_mul (f (blockSteps hβ - 1 - i) *
        (1 - 1 / (((blockSteps hβ - 1 - i : ℕ) : ℝ) + 2) ^ 2))).eventually_lt (two (hM β hβ hβ₀ i hi.le)) h2
      obtain ⟨N, hN⟩ := eventually_atTop.1 h5
      exact ⟨N, fun m hm => (hN m hm).le⟩

/-- **With factors of its own at each coupling, the law is the lower bound of Wilson's mass and the gaps in between, exactly.** -/
theorem ownLaw_iff {β₀ : ℝ} {μ : ℝ → ℕ → ℝ} (hM : MassesExist β₀ μ) : OwnLaw β₀ μ ↔
    (∃ κ : ℝ, 0 < κ ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → κ * μ β (blockSteps hβ) ≤ 2 ^ blockSteps hβ * μ β 0) ∧
      ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∀ i, i < blockSteps hβ → 0 < μ β i := by
  have h0 : ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → 0 ≤ μ β (blockSteps hβ) := fun β hβ hβ₀ =>
    ge_of_tendsto' (hM β hβ hβ₀ _ le_rfl) fun L => volRate_nonneg _ L
  constructor
  · rintro ⟨κ, hκ, h⟩
    refine ⟨⟨κ, hκ, fun β hβ hβ₀ => ?_⟩, fun β hβ hβ₀ i hi => ?_⟩
    · obtain ⟨f, hf, hp, hl⟩ := h β hβ hβ₀
      have h1 := telescope hf hl _ le_rfl
      rw [Nat.sub_self] at h1
      exact (mul_le_mul_of_nonneg_right hp (h0 β hβ hβ₀)).trans h1
    · obtain ⟨f, hf, -, hl⟩ := h β hβ hβ₀
      exact mass_pos hf hl (entry_mass_pos hM (pos_of_step hi) hβ₀) hi.le
  · rintro ⟨⟨κ, hκ, h⟩, hpos⟩
    refine ⟨min κ 1, lt_min hκ one_pos, fun β hβ hβ₀ => ?_⟩
    set K := blockSteps hβ with hKdef
    rcases Nat.eq_zero_or_pos K with hK | hK
    · refine ⟨fun _ => 1, fun _ => one_pos, by simp, fun i hi => absurd hi (by omega)⟩
    have hβ0 : 0 < β := pos_of_step (hβ := hβ) (i := 0) (by omega)
    have hp : ∀ i, i ≤ K → 0 < μ β i := fun i hi => by
      rcases hi.lt_or_eq with h1 | h1
      · exact hpos β hβ hβ₀ i h1
      · rw [h1]; exact entry_mass_pos hM hβ0 hβ₀
    refine ⟨fun j => if j < K then 2 * μ β (K - 1 - j) / μ β (K - j) else 1, fun j => ?_, ?_, fun i hi => ?_⟩
    · dsimp only
      split_ifs with hj
      · exact div_pos (mul_pos two_pos (hp _ (by omega))) (hp _ (by omega))
      · exact one_pos
    · have hprod : ∀ k, k ≤ K → ∏ j ∈ Finset.range k, (if j < K then 2 * μ β (K - 1 - j) / μ β (K - j) else 1) = 2 ^ k * μ β (K - k) / μ β K := by
        intro k
        induction k with
        | zero => intro _; simp [(hp K le_rfl).ne']
        | succ k ih =>
          intro hk
          rw [Finset.prod_range_succ, ih (by omega), if_pos (by omega), show K - 1 - k = K - (k + 1) by omega]
          have := (hp (K - k) (by omega)).ne'
          have := (hp K le_rfl).ne'
          field_simp
          ring
      rw [hprod K le_rfl, Nat.sub_self, le_div_iff₀ (hp K le_rfl)]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hp K le_rfl).le).trans (h β hβ hβ₀)
    · dsimp only
      rw [if_pos (by omega), show K - 1 - (K - 1 - i) = i by omega, show K - (K - 1 - i) = i + 1 by omega,
        div_mul_cancel₀ _ (hp (i + 1) (by omega)).ne']

/-- **With the mass at the entry between two positive constants, the bound is `c 2^{-K} ≤ μ_0`.** -/
theorem floor_iff_two_pow {β₀ a A : ℝ} {μ : ℝ → ℕ → ℝ} (ha : 0 < a) (hA : 0 < A)
    (hE : ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → a ≤ μ β (blockSteps hβ) ∧ μ β (blockSteps hβ) ≤ A) :
    (∃ κ : ℝ, 0 < κ ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → κ * μ β (blockSteps hβ) ≤ 2 ^ blockSteps hβ * μ β 0) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → c / 2 ^ blockSteps hβ ≤ μ β 0 := by
  constructor
  · rintro ⟨κ, hκ, h⟩
    refine ⟨κ * a, by positivity, fun β hβ hβ₀ => ?_⟩
    rw [div_le_iff₀ (by positivity), mul_comm (μ β 0)]
    exact (mul_le_mul_of_nonneg_left (hE β hβ hβ₀).1 hκ.le).trans (h β hβ hβ₀)
  · rintro ⟨c, hc, h⟩
    refine ⟨c / A, by positivity, fun β hβ hβ₀ => ?_⟩
    have h1 := h β hβ hβ₀
    rw [div_le_iff₀ (by positivity), mul_comm (μ β 0)] at h1
    calc c / A * μ β (blockSteps hβ) ≤ c / A * A := mul_le_mul_of_nonneg_left (hE β hβ hβ₀).2 (by positivity)
      _ = c := by field_simp
      _ ≤ _ := h1

/-- **Sharing the factors is more, for numbers**: masses `M b j` (`j` steps left, member `b` of a family with `b + 1` steps) with
`1 ≤ 2^j M b j ≤ 2` throughout and no shared factors with products bounded below. -/
theorem shared_is_more : ∃ M : ℕ → ℕ → ℝ, (∀ b j, 1 ≤ 2 ^ j * M b j ∧ 2 ^ j * M b j ≤ 2) ∧
    ¬ ∃ (f : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, 0 < f j) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, f j) ∧
      ∀ b j, j < b + 1 → f j * M b j ≤ 2 * M b (j + 1) := by
  refine ⟨fun b j => (if j ≤ b then 2 else 1) / 2 ^ j, fun b j => ?_, ?_⟩
  · have e : (2 : ℝ) ^ j * ((if j ≤ b then 2 else 1) / 2 ^ j) = if j ≤ b then 2 else 1 := by field_simp
    rw [e]
    split_ifs <;> norm_num
  · rintro ⟨f, κ, hκ, hf, hp, h⟩
    have h1 : ∀ j, f j ≤ 1 / 2 := fun j => by
      have h2 := h j j (by omega)
      dsimp only at h2
      rw [if_pos le_rfl, if_neg (by omega), pow_succ] at h2
      have h3 : (0 : ℝ) < 2 ^ j := by positivity
      rw [show f j * (2 / 2 ^ j) = 2 * f j / 2 ^ j by ring, show 2 * (1 / (2 ^ j * 2)) = (1 : ℝ) / 2 ^ j by field_simp,
        div_le_div_iff_of_pos_right h3] at h2
      linarith
    refine no_floor_of_le (η := fun j => 1 - f j) (q := 1 / 2) (by norm_num) (fun j => by simpa using hf j) (fun j => by simpa using h1 j) ?_
    exact ⟨κ, hκ, fun k => by simpa using hp k⟩

end RH.FixedBox

#print axioms RH.FixedBox.wilsonFloor_of_moveRate
#print axioms RH.FixedBox.gapAtMultiples_of_floor
#print axioms RH.FixedBox.moveRateAbove_iff_masses
#print axioms RH.FixedBox.ownLaw_iff
#print axioms RH.FixedBox.floor_iff_two_pow
#print axioms RH.FixedBox.shared_is_more
