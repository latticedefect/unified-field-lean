import Vendor.Whole.Dec25.WeakCoupling.BlockFlow
import Vendor.Whole.Dec25.SpectralWeight.SlabRatio

/-!
# The 4D theory with the blocked weight has a volume-uniform gap, from Wilson's weight at every coupling

**This is the 4D lattice theory with the blocked weight, not Wilson's theory at the coupling `β`.** `blocked hβ` is the plaquette weight
that the Migdal–Kadanoff step `mkStep` (`BlockFlow.lean`) makes out of Wilson's weight at `β` after `blockSteps hβ` steps, divided by its
maximum. `blockSteps hβ` is the first number of steps at which the weight is in the region of `RH.SpectralWeight.uniformGapW_of_infl`.

* `renorm ω`: the weight over its maximum, with its least value as floor.
* **`mk_infl`**: for every `β ≥ 0` some number of steps gives `14 (1 - c)/(1 + c) < 1`, `c` the floor. No hypothesis.
* **`mk_uniformGapW`**, `blocked_uniformGapW`: so the 4D theory with the blocked weight has a volume-uniform gap. No hypothesis.
* `blockSteps_le`: a bound on the number of steps, `k` as soon as `β (1 - gain (4β))^k π² < log (15/13)`. It is far above the count `4β - 1`
  of ym_gap's laboratory (`scratch_mkflow`).

The comparison with Wilson's theory at `β` is **not proved**:
* `BlockRateAbove β₀` (a hypothesis; `BlockRate` at `β₀ = 0`): with one `κ > 0` for all `β ≥ β₀`, on every large side `L` the rate of Wilson's transfer operator is at least `κ/2^k`
  times the rate of the blocked theory on the side `⌊L/2^k⌋`, `k = blockSteps hβ`. It is the shape of ym_gap's `ModelRate.ModelRateAbove`
  (a rate in the coarse side), stated for the transfer operators.
* `uniformGap_of_blockRate`: `BlockRate` gives `UniformGap 2 β` at every `β ≥ 0`. `uniformGap_weak_of_blockRateAbove`: from some coupling on, the gap at
  weak coupling. All the content about Wilson's theory at weak coupling is in the hypothesis.

Recalled from the literature, not checked: K. R. Ito, Phys. Rev. Lett. 55 (1985), on hierarchical Migdal–Kadanoff models; Müller and
Schiemann, Commun. Math. Phys. (1985), on the convergence of the Migdal–Kadanoff iteration. Nothing here rests on them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.TransferOperator RH.SpectralWeight

theorem exists_max (ω : PlaqWeight 2) : ∃ m, ∀ g, ω.w g ≤ ω.w m := by
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : SUN 2), trivial⟩ ω.cont.continuousOn
  exact ⟨m, fun g => hm (Set.mem_univ g)⟩

theorem exists_min (ω : PlaqWeight 2) : ∃ m, ∀ g, ω.w m ≤ ω.w g := by
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SUN 2), trivial⟩ ω.cont.continuousOn
  exact ⟨m, fun g => hm (Set.mem_univ g)⟩

/-- The weight divided by its maximum, with its least value as floor. -/
def renorm (ω : PlaqWeight 2) : PlaqWeight 2 where
  w g := ω.w g / ω.w (exists_max ω).choose
  cont := ω.cont.div_const _
  conj g h := by rw [ω.conj]
  inv g := by rw [ω.inv]
  c := ω.w (exists_min ω).choose / ω.w (exists_max ω).choose
  c_pos := div_pos (ω.w_pos _) (ω.w_pos _)
  lo g := div_le_div_of_nonneg_right ((exists_min ω).choose_spec g) (ω.w_pos _).le
  hi g := (div_le_one (ω.w_pos _)).2 ((exists_max ω).choose_spec g)

/-- The weight is in the region of `uniformGapW_of_infl`. -/
def Entered (ω : PlaqWeight 2) : Prop := 14 * ((1 - (renorm ω).c) / (1 + (renorm ω).c)) < 1

theorem entered_of_floor {ω : PlaqWeight 2} (h : 13 / 15 < (renorm ω).c) : Entered ω := by
  unfold Entered
  rw [← mul_div_assoc, div_lt_one (by linarith)]
  linarith

theorem entered_of_peak {K : ℝ} (hK : 0 ≤ K) (hK1 : K * Real.pi ^ 2 < Real.log (15 / 13)) {ω : PlaqWeight 2} (h : Peak K ω) :
    Entered ω := by
  refine entered_of_floor (lt_of_lt_of_le ?_ ((le_div_iff₀ (ω.w_pos _)).2 (peak_osc hK h _ _)))
  rw [show (13 / 15 : ℝ) = Real.exp (-Real.log (15 / 13)) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
  exact Real.exp_lt_exp.2 (neg_lt_neg hK1)

/-- **From Wilson's weight at every coupling the flow enters the region of the gap.** -/
theorem mk_infl {β : ℝ} (hβ : 0 ≤ β) : ∃ k : ℕ, Entered (mkStep^[k] (wilson 2 hβ)) := by
  have hg := gain_le_half (by linarith : 0 ≤ 4 * β)
  have hg0 := gain_pos (by linarith : 0 ≤ 4 * β)
  have ht : Tendsto (fun k : ℕ => β * (1 - gain (4 * β)) ^ k * Real.pi ^ 2) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - gain (4 * β)) (by linarith)
    simpa using (h1.const_mul β).mul_const (Real.pi ^ 2)
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds (Real.log_pos (by norm_num : (1 : ℝ) < 15 / 13)))).exists
  exact ⟨k, entered_of_peak (mul_nonneg hβ (pow_nonneg (by linarith) k)) hk (peak_iterate hβ k)⟩

theorem uniformGapW_of_entered {ω : PlaqWeight 2} (h : Entered ω) : UniformGapW (renorm ω) :=
  uniformGapW_of_infl _ (infl_floor _) h

/-- **At every starting coupling some number of blocking steps gives a 4D theory with a volume-uniform gap.** -/
theorem mk_uniformGapW {β : ℝ} (hβ : 0 ≤ β) : ∃ k : ℕ, UniformGapW (renorm (mkStep^[k] (wilson 2 hβ))) :=
  let ⟨k, hk⟩ := mk_infl hβ
  ⟨k, uniformGapW_of_entered hk⟩

open Classical in
/-- The first number of steps at which the weight is in the region. -/
def blockSteps {β : ℝ} (hβ : 0 ≤ β) : ℕ := Nat.find (mk_infl hβ)

open Classical in
theorem entered_blockSteps {β : ℝ} (hβ : 0 ≤ β) : Entered (mkStep^[blockSteps hβ] (wilson 2 hβ)) := Nat.find_spec (mk_infl hβ)

open Classical in
/-- **A bound on the number of steps.** -/
theorem blockSteps_le {β : ℝ} (hβ : 0 ≤ β) {k : ℕ} (hk : β * (1 - gain (4 * β)) ^ k * Real.pi ^ 2 < Real.log (15 / 13)) :
    blockSteps hβ ≤ k := by
  have hg := gain_le_half (by linarith : 0 ≤ 4 * β)
  exact Nat.find_min' _ (entered_of_peak (mul_nonneg hβ (pow_nonneg (by linarith) k)) hk (peak_iterate hβ k))

/-- The blocked weight of the coupling `β`. -/
def blocked {β : ℝ} (hβ : 0 ≤ β) : PlaqWeight 2 := renorm (mkStep^[blockSteps hβ] (wilson 2 hβ))

/-- **The 4D theory with the blocked weight has a volume-uniform gap, at every starting coupling.** -/
theorem blocked_uniformGapW {β : ℝ} (hβ : 0 ≤ β) : UniformGapW (blocked hβ) := uniformGapW_of_entered (entered_blockSteps hβ)

/-! ## The comparison that is left -/

/-- **The comparison of Wilson's theory with the blocked theory at the couplings `β ≥ β₀` (a hypothesis, not proved)**: one `κ > 0`
for all of them, such that on every large side `L` a ratio `e^{-δ}` of the blocked theory on the side `⌊L/2^k⌋`, `k = blockSteps hβ`,
gives the ratio `e^{-κ δ/2^k}` of Wilson's transfer operator on the side `L`. -/
def BlockRateAbove (β₀ : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β → ∃ L₁ : ℕ,
    ∀ (L : ℕ) [NeZero L] [NeZero (L / 2 ^ blockSteps hβ)], L₁ ≤ L →
      ∀ δ : ℝ, 0 < δ → HasRatio (transferW (blocked hβ) (L / 2 ^ blockSteps hβ)) (Real.exp (-δ)) →
        HasRatio (transfer 2 L β) (Real.exp (-(κ * δ / 2 ^ blockSteps hβ)))

/-- The comparison at every coupling (a hypothesis, not proved). -/
def BlockRate : Prop := BlockRateAbove 0

theorem BlockRateAbove.uniformGap {β₀ : ℝ} (h : BlockRateAbove β₀) {β : ℝ} (hβ : 0 ≤ β) (hβ₀ : β₀ ≤ β) : UniformGap 2 β := by
  obtain ⟨κ, hκ, h⟩ := h
  obtain ⟨L₁, h⟩ := h β hβ hβ₀
  obtain ⟨δ, hδ, L₀, hg⟩ := blocked_uniformGapW hβ
  have hp : 0 < 2 ^ blockSteps hβ := by positivity
  refine ⟨κ * δ / 2 ^ blockSteps hβ, by positivity, max L₁ (2 ^ blockSteps hβ * (L₀ + 1)), fun L _ hL => ?_⟩
  have h1 : L₀ + 1 ≤ L / 2 ^ blockSteps hβ :=
    (Nat.le_div_iff_mul_le hp).2 (by rw [mul_comm]; exact (le_max_right _ _).trans hL)
  have : NeZero (L / 2 ^ blockSteps hβ) := ⟨by omega⟩
  exact h L ((le_max_left _ _).trans hL) δ hδ (hg _ (by omega))

/-- The comparison at every coupling gives the uniform gap of Wilson's theory at every coupling. -/
theorem uniformGap_of_blockRate (h : BlockRate) : ∀ β : ℝ, 0 ≤ β → UniformGap 2 β := fun _ hβ => h.uniformGap hβ hβ

/-- The comparison from some coupling on gives the uniform gap at weak coupling. -/
theorem uniformGap_weak_of_blockRateAbove (h : ∃ β₁ : ℝ, BlockRateAbove β₁) : ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → UniformGap 2 β := by
  obtain ⟨β₁, h⟩ := h
  exact ⟨max β₁ 0, fun β hβ => h.uniformGap ((le_max_right _ _).trans hβ) ((le_max_left _ _).trans hβ)⟩

end RH.WeakCoupling

#print axioms RH.WeakCoupling.mk_infl
#print axioms RH.WeakCoupling.mk_uniformGapW
#print axioms RH.WeakCoupling.blockSteps_le
#print axioms RH.WeakCoupling.blocked_uniformGapW
#print axioms RH.WeakCoupling.uniformGap_of_blockRate
#print axioms RH.WeakCoupling.uniformGap_weak_of_blockRateAbove
