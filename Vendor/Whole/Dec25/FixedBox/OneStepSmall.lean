import Vendor.Whole.Dec25.FixedBox.FiniteMass
import Vendor.Whole.Dec25.SpectralWeight.WilsonInfluence

/-!
# One doubling of scale where the gap is known, and what it does not give

`Doubles ω ω' f N`: a ratio `e^{-δ}` of the coarse theory `ω'` on the side `⌊L/2⌋` gives the ratio `e^{-fδ/2}` of the fine theory `ω` on `L`.
With a finite mass of the coarse theory (`FiniteMass.lean`) the `δ` that can occur are bounded, so:

* `doubles_of_ratio`: a gap of the fine theory gives `Doubles` with an explicit `f > 0`. **`doubles_iff_gap`**: if the coarse theory has a
  volume-uniform gap, `Doubles` for some `f > 0` holds **exactly when** the fine theory has one. So one doubling is no weaker than the gap.
* `doubles_factor_le`: conversely `f` is bounded by the two masses.
* **`doubles_eighth`**: `Doubles (wilson 2 β) (mkStep (wilson 2 β)) (stepFactor β) 4` for `0 < β ≤ 1/8`, with
  `stepFactor β = 2 log(2 - 14 τ(β)) / (-log rhoLow)`.
* **`stepFactor_le`**: `stepFactor β ≤ 1/8`; **`no_floor_of_le`**: factors at most `q < 1` at every step have products that go to `0`, so a factor
  of this size at every step cannot serve in `OneStepAbove`, whose products stay above one `κ > 0`.
* `blockSteps_le_one`: for `β ≤ 1/8` there is at most one step before the entry. **`oneStep_upto_eighth`**: so the statement of `OneStepAbove`
  holds on the couplings `0 ≤ β ≤ 1/8`, with one `κ`.

**What this is not.** On `β ≤ 1/8` the gap of the fine theory is an input (`wilson_two_hasRatio`), not a consequence of the doubling. Nothing
here compares the two theories at a coupling where the gap is not already known, and `OneStepAbove β₀` for large `β₀` is not touched.

Used by name: `ratio_ge`, `cf_mkStep_wilson`, `wilson_two_hasRatio`, `wilson_infl_eighth`, `second_moment`, `oneStep_vacuous`, `entered_of_floor`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FixedBox

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.HurwitzGauge RH.WeakCoupling RH.SpectralWeight YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

/-! ## One doubling against the two masses -/

/-- The bound of `δ` from the finite mass. -/
theorem delta_le (ω : PlaqWeight 2) {L : ℕ} [NeZero L] (hL : 2 ≤ L) {n : ℕ} (hn : 1 ≤ n) (hcf : cf ω.w n ≠ 0) {δ : ℝ}
    (h : HasRatio (transferW ω L) (Real.exp (-δ))) : δ ≤ -Real.log (rhoLow ω n) := by
  have h1 := Real.log_le_log (rhoLow_pos ω hcf) (ratio_ge ω hL hn hcf h)
  rw [Real.log_exp] at h1
  linarith

/-- **A ratio of the fine theory gives one doubling**, with any `f` up to the quotient of the two masses. -/
theorem doubles_of_ratio (ω ω' : PlaqWeight 2) {n : ℕ} (hn : 1 ≤ n) (hcf : cf ω'.w n ≠ 0) {r₀ : ℝ} (hr₀ : 0 < r₀) {N : ℕ} (hN : 4 ≤ N)
    (h : ∀ (L : ℕ) [NeZero L], N ≤ L → HasRatio (transferW ω L) r₀) {f : ℝ} (hf : 0 ≤ f)
    (hf1 : f * -Real.log (rhoLow ω' n) / 2 ≤ -Real.log r₀) : Doubles ω ω' f N := by
  intro L _ _ hL δ _ hδr
  have h1 := delta_le ω' (by omega : 2 ≤ L / 2) hn hcf hδr
  refine (h L hL).mono ?_
  rw [← Real.log_le_log_iff hr₀ (Real.exp_pos _), Real.log_exp]
  have h2 := mul_le_mul_of_nonneg_left h1 hf
  linarith

/-- **The factor of a doubling is at most the quotient of the two masses.** -/
theorem doubles_factor_le (ω ω' : PlaqWeight 2) {n : ℕ} (hn : 1 ≤ n) (hcf : cf ω.w n ≠ 0) {δ' : ℝ} (hδ' : 0 < δ') {L₀ : ℕ}
    (hg : ∀ (L : ℕ) [NeZero L], L₀ ≤ L → HasRatio (transferW ω' L) (Real.exp (-δ'))) {f : ℝ} {N : ℕ} (h : Doubles ω ω' f N) :
    f * δ' / 2 ≤ -Real.log (rhoLow ω n) := by
  set L := N + 2 * L₀ + 2 with hL
  have : NeZero L := ⟨by omega⟩
  have : NeZero (L / 2) := ⟨by omega⟩
  exact delta_le ω (by omega : 2 ≤ L) hn hcf (h L (by omega) δ' hδ' (hg (L / 2) (by omega)))

/-- **One doubling is the gap**: when the coarse theory has a volume-uniform gap, some factor `f > 0` serves exactly when the fine theory has
one. -/
theorem doubles_iff_gap (ω ω' : PlaqWeight 2) {n : ℕ} (hn : 1 ≤ n) (hcf : cf ω'.w n ≠ 0) (hg : UniformGapW ω') :
    (∃ f : ℝ, 0 < f ∧ ∃ N : ℕ, Doubles ω ω' f N) ↔ UniformGapW ω := by
  obtain ⟨δ', hδ', L₀, hg⟩ := hg
  constructor
  · rintro ⟨f, hf, N, h⟩
    refine ⟨f * δ' / 2, by positivity, N + 2 * L₀ + 2, fun L _ hL => ?_⟩
    have : NeZero (L / 2) := ⟨by omega⟩
    exact h L (by omega) δ' hδ' (hg (L / 2) (by omega))
  · rintro ⟨δ, hδ, L₁, h⟩
    set M := max (-Real.log (rhoLow ω' n)) 1 with hM
    have hM0 : 0 < M := one_pos.trans_le (le_max_right _ _)
    refine ⟨2 * δ / M, by positivity, L₁ + 4, doubles_of_ratio ω ω' hn hcf (Real.exp_pos (-δ)) (by omega)
      (fun L _ hL => h L (by omega)) (by positivity) ?_⟩
    rw [Real.log_exp, neg_neg]
    calc 2 * δ / M * -Real.log (rhoLow ω' n) / 2 ≤ 2 * δ / M * M / 2 := by
          have : 0 ≤ 2 * δ / M := by positivity
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) this) (by norm_num)
      _ = δ := by field_simp

/-! ## The explicit factor for `β ≤ 1/8` -/

/-- The influence of Wilson's plaquette (`wilson_infl`). -/
def tauB (β : ℝ) : ℝ := β * Real.cosh (2 * β) * Real.sqrt (vB β)

/-- **The factor of the doubling**: twice the known gap of Wilson's theory over the bound of the mass of the blocked theory. -/
def stepFactor {β : ℝ} (hβ : 0 ≤ β) : ℝ := 2 * Real.log (2 - 14 * tauB β) / -Real.log (rhoLow (mkStep (wilson 2 hβ)) 1)

theorem halfReTr_eq_chi (Z : SUN 2) : chiK 1 Z = 2 * halfReTr Z := by
  rw [← two_halfReTr_mul_chiK_zero, chiK_zero, mul_one]

/-- A coefficient at spin `1/2` of a weight is at most `1/2`. -/
theorem cf_one_le (ω : PlaqWeight 2) : cf ω.w 1 ≤ 1 / 2 := by
  have h1 : cf ω.w 1 = ∫ Z, ω.w Z * halfReTr Z ∂sunHaar 2 := by
    unfold cf
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    simp only
    rw [halfReTr_eq_chi]; push_cast; ring
  have i1 : Integrable (fun Z : SUN 2 => halfReTr Z ^ 2) (sunHaar 2) := int_c (continuous_halfReTr.pow 2)
  have h2 : ∫ Z, ω.w Z * halfReTr Z ∂sunHaar 2 ≤ ∫ Z, (halfReTr Z ^ 2 + 1 / 4) ∂sunHaar 2 := by
    refine integral_mono (int_c (ω.cont.mul continuous_halfReTr)) (i1.add (integrable_const _)) fun Z => ?_
    have a1 := ω.hi Z
    have a2 := (ω.w_pos Z).le
    simp only
    nlinarith [sq_nonneg (halfReTr Z - 1 / 2), sq_nonneg (halfReTr Z), mul_nonneg a2 (sq_nonneg (halfReTr Z - 1 / 2)),
      mul_nonneg (sub_nonneg.2 a1) (sq_nonneg (halfReTr Z)), mul_nonneg (sub_nonneg.2 a1) (sq_nonneg (halfReTr Z - 1 / 2))]
  rw [integral_add i1 (integrable_const _), second_moment] at h2
  rw [h1]
  refine h2.trans (le_of_eq ?_)
  simp; norm_num

/-- The bound of the mass of the blocked theory is at least `16 log 2`. -/
theorem rhoLow_mk_le {β : ℝ} (hβ : 0 < β) : rhoLow (mkStep (wilson 2 hβ.le)) 1 ≤ (1 / 2) ^ 16 := by
  set ω := mkStep (wilson 2 hβ.le) with hω
  have hc : (ω.c ^ 48) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg ω.c_pos.le _) (pow_le_one₀ ω.c_pos.le ω.c_le_one)
  have h1 : cf ω.w 1 ≤ (1 / 2) ^ 4 := by
    rw [hω, cf_mkStep_wilson]
    exact pow_le_pow_left₀ (cf_wilson_pos (by linarith : 0 < 4 * β) 1).le (cf_one_le _) 4
  have h0 := (cf_mkStep_wilson_pos hβ 1).le
  have h2 : cf ω.w 1 ^ 4 ≤ (1 / 2) ^ 16 := by
    calc _ ≤ ((1 / 2 : ℝ) ^ 4) ^ 4 := pow_le_pow_left₀ h0 h1 4
      _ = _ := by norm_num
  unfold rhoLow
  calc _ ≤ 1 * cf ω.w 1 ^ 4 := mul_le_mul hc (min_le_right _ _) (le_min (pow_nonneg (cf_zero_pos ω).le 4) (pow_nonneg h0 4)) zero_le_one
    _ ≤ _ := by rw [one_mul]; exact h2

theorem mass_mk_ge {β : ℝ} (hβ : 0 < β) : 16 * Real.log 2 ≤ -Real.log (rhoLow (mkStep (wilson 2 hβ.le)) 1) := by
  have h := Real.log_le_log (rhoLow_pos _ (cf_mkStep_wilson_pos hβ 1).ne') (rhoLow_mk_le hβ)
  rw [Real.log_pow, one_div, Real.log_inv] at h
  push_cast at h
  linarith

theorem tauB_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ tauB β := by unfold tauB; have := Real.cosh_pos (2 * β); positivity

theorem stepFactor_pos {β : ℝ} (hβ : 0 < β) (h : β ≤ 1 / 8) : 0 < stepFactor hβ.le := by
  have h1 : 14 * tauB β < 1 := wilson_infl_eighth hβ.le h
  have h2 := mass_mk_ge hβ
  have h3 := Real.log_pos one_lt_two
  exact div_pos (mul_pos two_pos (Real.log_pos (by linarith))) (by linarith)

/-- **The factor is at most `1/8`.** -/
theorem stepFactor_le {β : ℝ} (hβ : 0 < β) (h : β ≤ 1 / 8) : stepFactor hβ.le ≤ 1 / 8 := by
  have h1 : 14 * tauB β < 1 := wilson_infl_eighth hβ.le h
  have h0 := tauB_nonneg hβ.le
  have h2 := mass_mk_ge hβ
  have h3 := Real.log_pos one_lt_two
  have h4 : Real.log (2 - 14 * tauB β) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
  unfold stepFactor
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **One doubling of scale for Wilson's theory at `0 < β ≤ 1/8`**, with an explicit factor, from the side `4` on. -/
theorem doubles_eighth {β : ℝ} (hβ : 0 < β) (h : β ≤ 1 / 8) :
    Doubles (wilson 2 hβ.le) (mkStep (wilson 2 hβ.le)) (stepFactor hβ.le) 4 := by
  have h1 : 14 * tauB β < 1 := wilson_infl_eighth hβ.le h
  have h2 := mass_mk_ge hβ
  have h3 := Real.log_pos one_lt_two
  refine doubles_of_ratio _ _ le_rfl (cf_mkStep_wilson_pos hβ 1).ne' (r₀ := (2 - 14 * tauB β)⁻¹) (inv_pos.2 (by linarith)) le_rfl
    (fun L _ hL => wilson_two_hasRatio hβ.le h L (by omega)) (stepFactor_pos hβ h).le ?_
  rw [Real.log_inv, neg_neg]
  unfold stepFactor
  have h4 : -Real.log (rhoLow (mkStep (wilson 2 hβ.le)) 1) ≠ 0 := by linarith
  rw [div_mul_cancel₀ _ h4]
  linarith

/-- **Factors bounded by one `q < 1` have no floor for their products**, so they cannot serve in `OneStepAbove` over an unbounded number of
steps. -/
theorem no_floor_of_le {η : ℕ → ℝ} {q : ℝ} (hq : q < 1) (h0 : ∀ j, 0 < 1 - η j) (h : ∀ j, 1 - η j ≤ q) :
    ¬ ∃ κ : ℝ, 0 < κ ∧ ∀ k, κ ≤ ∏ j ∈ Finset.range k, (1 - η j) := by
  rintro ⟨κ, hκ, hk⟩
  have hq0 : 0 ≤ q := (h0 0).le.trans (h 0)
  obtain ⟨k, hk1⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).eventually (gt_mem_nhds hκ)).exists
  have h2 : ∏ j ∈ Finset.range k, (1 - η j) ≤ q ^ k := by
    calc _ ≤ ∏ _j ∈ Finset.range k, q := Finset.prod_le_prod (fun j _ => (h0 j).le) fun j _ => h j
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  linarith [hk k]

/-! ## At most one step before the entry -/

/-- **A convolution is close to the square of the mean**, in the mean square of the weight about any constant. -/
theorem conv_dev (ω : PlaqWeight 2) {m V : ℝ} (hV : ∫ g, (ω.w g - m) ^ 2 ∂sunHaar 2 ≤ V) (x : SUN 2) :
    |(convW ω).w x - (∫ g, ω.w g ∂sunHaar 2) ^ 2| ≤ V := by
  set a := ∫ g, ω.w g ∂sunHaar 2 with ha
  have c0 := ω.cont
  have c2 : Continuous fun g : SUN 2 => ω.w (g⁻¹ * x) := ω.cont.comp (by fun_prop)
  have hinv : ∀ {F : SUN 2 → ℝ}, ∫ g, F (g⁻¹ * x) ∂sunHaar 2 = ∫ g, F g ∂sunHaar 2 := fun {F} => by
    rw [integral_inv_eq_self (fun g => F (g * x)), integral_mul_right_eq_self (fun g => F g)]
  -- the variance is the least mean square
  have hvar : ∫ g, (ω.w g - a) ^ 2 ∂sunHaar 2 ≤ V := by
    refine le_trans ?_ hV
    have i1 : Integrable (fun g => (ω.w g - a) ^ 2) (sunHaar 2) := int_c ((c0.sub continuous_const).pow 2)
    have i2 : Integrable (fun g => 2 * (a - m) * (ω.w g - a)) (sunHaar 2) := int_c (continuous_const.mul (c0.sub continuous_const))
    have i3 : Integrable (fun g => (ω.w g - a) ^ 2 + 2 * (a - m) * (ω.w g - a)) (sunHaar 2) := i1.add i2
    have e : ∀ g, (ω.w g - m) ^ 2 = (ω.w g - a) ^ 2 + 2 * (a - m) * (ω.w g - a) + (a - m) ^ 2 := fun g => by ring
    have h0 : ∫ g, (ω.w g - a) ∂sunHaar 2 = 0 := by
      rw [integral_sub (int_c c0) (integrable_const _), ← ha]; simp
    simp only [e]
    rw [integral_add i3 (integrable_const _), integral_add i1 i2, integral_const_mul, h0]
    simp only [mul_zero, add_zero, integral_const, probReal_univ, one_smul]
    linarith [sq_nonneg (a - m)]
  have j1 : Integrable (fun g => ω.w g * ω.w (g⁻¹ * x)) (sunHaar 2) := int_c (c0.mul c2)
  have j2 : Integrable (fun g => a * ω.w g) (sunHaar 2) := int_c (continuous_const.mul c0)
  have j3 : Integrable (fun g => a * ω.w (g⁻¹ * x)) (sunHaar 2) := int_c (continuous_const.mul c2)
  have j4 : Integrable (fun g => ω.w g * ω.w (g⁻¹ * x) - a * ω.w g) (sunHaar 2) := j1.sub j2
  have j5 : Integrable (fun g => ω.w g * ω.w (g⁻¹ * x) - a * ω.w g - a * ω.w (g⁻¹ * x)) (sunHaar 2) := j4.sub j3
  have e : ∫ g, (ω.w g - a) * (ω.w (g⁻¹ * x) - a) ∂sunHaar 2 = (convW ω).w x - a ^ 2 := by
    have e1 : ∀ g, (ω.w g - a) * (ω.w (g⁻¹ * x) - a) =
        ω.w g * ω.w (g⁻¹ * x) - a * ω.w g - a * ω.w (g⁻¹ * x) + a ^ 2 := fun g => by ring
    simp only [e1]
    rw [integral_add j5 (integrable_const _), integral_sub j4 j3, integral_sub j1 j2, integral_const_mul, integral_const_mul,
      hinv (F := fun g => ω.w g), ← ha, convW_w]
    simp; ring
  rw [← e]
  have k1 : Integrable (fun g => (ω.w g - a) ^ 2) (sunHaar 2) := int_c ((c0.sub continuous_const).pow 2)
  have k2 : Integrable (fun g => (ω.w (g⁻¹ * x) - a) ^ 2) (sunHaar 2) := int_c ((c2.sub continuous_const).pow 2)
  have h3 : ∫ g, ((ω.w g - a) ^ 2 + (ω.w (g⁻¹ * x) - a) ^ 2) / 2 ∂sunHaar 2 = ∫ g, (ω.w g - a) ^ 2 ∂sunHaar 2 := by
    rw [integral_div, integral_add k1 k2, hinv (F := fun g => (ω.w g - a) ^ 2)]; ring
  calc |∫ g, (ω.w g - a) * (ω.w (g⁻¹ * x) - a) ∂sunHaar 2| ≤ ∫ g, |(ω.w g - a) * (ω.w (g⁻¹ * x) - a)| ∂sunHaar 2 :=
        abs_integral_le_integral_abs
    _ ≤ ∫ g, ((ω.w g - a) ^ 2 + (ω.w (g⁻¹ * x) - a) ^ 2) / 2 ∂sunHaar 2 := by
        refine integral_mono (int_c ((c0.sub continuous_const).mul (c2.sub continuous_const)).abs) ((k1.add k2).div_const 2) fun g => ?_
        simp only
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (ω.w g - a + (ω.w (g⁻¹ * x) - a)), sq_nonneg (ω.w g - a - (ω.w (g⁻¹ * x) - a))]
    _ ≤ V := by rw [h3]; exact hvar

theorem integral_convW (ω : PlaqWeight 2) : ∫ x, (convW ω).w x ∂sunHaar 2 = (∫ g, ω.w g ∂sunHaar 2) ^ 2 := by
  have h := cf_convW ω 0
  simpa [cf, chiK_zero] using h

theorem integral_halfReTr : ∫ Z, halfReTr Z ∂sunHaar 2 = 0 := by
  have h := integral_chiK_zero le_rfl (n := 1) 1 1
  simp only [one_mul, mul_one, halfReTr_eq_chi] at h
  rw [integral_const_mul] at h
  linarith

/-- **For `β ≤ 1/8` the first blocking step enters the region of the gap.** -/
theorem entered_one {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 8) : Entered (mkStep (wilson 2 hβ)) := by
  set ω := powW (wilson 2 hβ) with hω
  set K := 4 * β with hK
  have hK0 : 0 ≤ K := by linarith
  have hK1 : K ≤ 1 / 2 := by linarith
  have hw : ∀ g, ω.w g = Real.exp (-K) * Real.exp (K * halfReTr g) := fun g => by
    rw [hω, powW_wilson, wilson_w]; rfl
  -- the mean square about `e^{-K}`
  have hV : ∫ g, (ω.w g - Real.exp (-K)) ^ 2 ∂sunHaar 2 ≤ 1 / 16 := by
    have hpt : ∀ g, (ω.w g - Real.exp (-K)) ^ 2 ≤ K ^ 2 * halfReTr g ^ 2 := fun g => by
      set y := K * halfReTr g with hy
      have hyK : |y| ≤ K := by
        rw [hy, abs_mul, abs_of_nonneg hK0]; exact mul_le_of_le_one_right hK0 (abs_halfReTr_le g)
      have h1 : |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
        rcases le_total 0 y with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith [Real.add_one_le_exp y])]
          have := Real.add_one_le_exp (-y)
          have h2 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos y]
        · rw [abs_of_nonpos h0, abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h0])]
          have h2 := Real.add_one_le_exp y
          have h3 : 1 ≤ Real.exp (-y) := Real.one_le_exp (by linarith)
          nlinarith
      have h4 : ω.w g - Real.exp (-K) = Real.exp (-K) * (Real.exp y - 1) := by rw [hw]; ring
      have h5 : |ω.w g - Real.exp (-K)| ≤ |y| := by
        rw [h4, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc _ ≤ Real.exp (-K) * (|y| * Real.exp |y|) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = |y| * Real.exp (|y| - K) := by rw [Real.exp_sub, Real.exp_neg]; ring
          _ ≤ |y| * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) (abs_nonneg _)
          _ = _ := mul_one _
      calc _ = |ω.w g - Real.exp (-K)| ^ 2 := (sq_abs _).symm
        _ ≤ |y| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h5 2
        _ = _ := by rw [sq_abs, hy, mul_pow]
    have h1 : ∫ g, (ω.w g - Real.exp (-K)) ^ 2 ∂sunHaar 2 ≤ ∫ g, K ^ 2 * halfReTr g ^ 2 ∂sunHaar 2 :=
      integral_mono (int_c ((ω.cont.sub continuous_const).pow 2))
        (int_c (continuous_const.mul (continuous_halfReTr.pow 2))) hpt
    rw [integral_const_mul, second_moment] at h1
    refine h1.trans ?_
    nlinarith
  set a := ∫ g, ω.w g ∂sunHaar 2 with ha
  have ha1 : Real.exp (-K) ≤ a := by
    have h1 : ∫ g, Real.exp (-K) * (K * halfReTr g + 1) ∂sunHaar 2 ≤ a := by
      refine integral_mono (int_c (continuous_const.mul ((continuous_const.mul continuous_halfReTr).add continuous_const)))
        (int_c ω.cont) fun g => ?_
      simp only
      rw [hw]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
    have i1 : Integrable (fun g : SUN 2 => K * halfReTr g) (sunHaar 2) := int_c (continuous_const.mul continuous_halfReTr)
    rw [integral_const_mul, integral_add i1 (integrable_const _), integral_const_mul, integral_halfReTr] at h1
    simpa using h1
  -- two convolutions
  have d1 := conv_dev ω hV
  have d2 : ∀ x, |(convW (convW ω)).w x - (a ^ 2) ^ 2| ≤ 1 / 256 := fun x => by
    have h1 : ∫ g, ((convW ω).w g - a ^ 2) ^ 2 ∂sunHaar 2 ≤ 1 / 256 := by
      have h2 := integral_mono (μ := sunHaar 2) (int_c (((convW ω).cont.sub continuous_const).pow 2)) (integrable_const (1 / 256 : ℝ))
        fun g => by
          show ((convW ω).w g - a ^ 2) ^ 2 ≤ 1 / 256
          rw [← sq_abs]
          calc _ ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (d1 g) 2
            _ = _ := by norm_num
      simpa using h2
    have h3 := conv_dev (convW ω) h1 x
    rwa [integral_convW, ← ha] at h3
  have ha4 : 1 / 8 ≤ (a ^ 2) ^ 2 := by
    have h1 : Real.exp (-K) ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le ha1 4
    have h2 : Real.exp (-2) ≤ Real.exp (-K) ^ 4 := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
    have h3 : 1 / 8 ≤ Real.exp (-2) := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (Real.exp_pos _) ?_
      have := Real.exp_one_lt_d9
      calc Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2.7182818286 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le this.le 2
        _ ≤ _ := by norm_num
    calc _ ≤ a ^ 4 := h3.trans (h2.trans h1)
      _ = _ := by ring
  refine entered_of_floor ((lt_div_iff₀ (PlaqWeight.w_pos _ _)).2 ?_)
  have b1 := (abs_le.1 (d2 (exists_min (mkStep (wilson 2 hβ))).choose)).1
  have b2 := (abs_le.1 (d2 (exists_max (mkStep (wilson 2 hβ))).choose)).2
  show 13 / 15 * (convW (convW ω)).w _ < (convW (convW ω)).w _
  linarith

open Classical in
/-- **At most one step before the entry for `β ≤ 1/8`.** -/
theorem blockSteps_le_one {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 8) : blockSteps hβ ≤ 1 := Nat.find_min' _ (entered_one hβ h)

/-! ## The one-step statement on `β ≤ 1/8` -/

/-- `e^y ≤ 1 + y + y²/2` for `y ≤ 0`. -/
theorem exp_le_quad {y : ℝ} (hy : y ≤ 0) : Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ -y)
  have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 < 1 + y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y + 1)]
  have h4 : Real.exp y * (1 + -y + (-y) ^ 2 / 2) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le).trans h2.le
  have h5 : 0 < 1 + -y + (-y) ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  refine le_of_mul_le_mul_right (h4.trans ?_) h5
  nlinarith [sq_nonneg (y ^ 2)]

/-- A lower bound of the coefficient of Wilson's weight at spin `1/2`. -/
theorem cf_wilson_ge {K : ℝ} (hK : 2 / 7 ≤ K) (hK1 : K ≤ 1 / 2) : 1 / 40 ≤ cf (wilson 2 (by linarith : 0 ≤ K)).w 1 := by
  have hK0 : 0 ≤ K := by linarith
  have h1 : cf (wilson 2 hK0).w 1 = Real.exp (-K) * ∫ Z, Real.exp (K * halfReTr Z) * halfReTr Z ∂sunHaar 2 := by
    unfold cf
    rw [← integral_div, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    simp only
    rw [wilson_w, halfReTr_eq_chi]; unfold plaqWeight; push_cast; ring
  have cx := continuous_halfReTr
  have i1 : Integrable (fun Z : SUN 2 => halfReTr Z) (sunHaar 2) := int_c cx
  have i2 : Integrable (fun Z : SUN 2 => (K - K ^ 2 / 2) * halfReTr Z ^ 2) (sunHaar 2) := int_c (continuous_const.mul (cx.pow 2))
  have h2 : ∫ Z, (halfReTr Z + (K - K ^ 2 / 2) * halfReTr Z ^ 2) ∂sunHaar 2 ≤ ∫ Z, Real.exp (K * halfReTr Z) * halfReTr Z ∂sunHaar 2 := by
    refine integral_mono (i1.add i2) (int_c ((Real.continuous_exp.comp (continuous_const.mul cx)).mul cx)) fun Z => ?_
    set x := halfReTr Z
    have hx := abs_le.1 (abs_halfReTr_le Z)
    simp only
    have h3 : 0 ≤ K ^ 2 / 2 * (x ^ 2 * (1 + x)) := mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (by linarith [hx.1]))
    rcases le_total 0 x with h0 | h0
    · have h4 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hK0 h0)
      have h5 := mul_le_mul_of_nonneg_right h4 h0
      nlinarith
    · have h4 := exp_le_quad (mul_nonpos_of_nonneg_of_nonpos hK0 h0)
      have h5 := mul_le_mul_of_nonpos_right h4 h0
      nlinarith
  rw [integral_add i1 i2, integral_const_mul, integral_halfReTr, second_moment] at h2
  have h6 : 1 / 2 ≤ Real.exp (-K) := by linarith [Real.add_one_le_exp (-K)]
  have h7 : 1 / 20 ≤ ∫ Z, Real.exp (K * halfReTr Z) * halfReTr Z ∂sunHaar 2 := by nlinarith
  rw [h1]
  calc (1 / 40 : ℝ) = 1 / 2 * (1 / 20) := by norm_num
    _ ≤ _ := mul_le_mul h6 h7 (by norm_num) (Real.exp_pos _).le

/-- A lower bound of `rhoLow` of the blocked weight for `1/14 ≤ β ≤ 1/8`. -/
theorem rhoLow_mk_ge {β : ℝ} (hβ : 0 ≤ β) (h0 : 1 / 14 ≤ β) (h : β ≤ 1 / 8) :
    (Real.exp (-4) ^ 48) ^ 2 * ((1 / 40) ^ 4) ^ 4 ≤ rhoLow (mkStep (wilson 2 hβ)) 1 := by
  set ω := mkStep (wilson 2 hβ) with hω
  have hc : Real.exp (-4) ≤ ω.c := by
    show Real.exp (-4) ≤ ((Real.exp (-(2 * β)) ^ 4) ^ 2) ^ 2
    rw [← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have h1 : (1 / 40 : ℝ) ^ 4 ≤ cf ω.w 1 := by
    rw [hω, cf_mkStep_wilson]
    exact pow_le_pow_left₀ (by norm_num) (cf_wilson_ge (by linarith) (by linarith)) 4
  have h2 : (1 / 40 : ℝ) ^ 4 ≤ cf ω.w 0 := by
    have h3 : ω.c ≤ cf ω.w 0 := by
      have h4 := integral_mono (μ := sunHaar 2) (integrable_const ω.c) (int_c ω.cont) ω.lo
      simpa [cf, chiK_zero] using h4
    refine le_trans ?_ (hc.trans h3)
    have h5 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by norm_num))
    calc (1 / 40 : ℝ) ^ 4 ≤ (1 / 3) ^ 4 := by norm_num
      _ ≤ Real.exp (-1) ^ 4 := pow_le_pow_left₀ (by norm_num) h5 4
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  unfold rhoLow
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le hc 48) 2)
    (le_min (pow_le_pow_left₀ (by positivity) h2 4) (pow_le_pow_left₀ (by positivity) h1 4)) (by positivity) (by positivity)

theorem tauB_mono {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 8) : tauB β ≤ tauB (1 / 8) := by
  have c1 : Real.cosh (2 * β) ≤ Real.cosh (2 * (1 / 8)) := Real.cosh_le_cosh.2 (by
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by norm_num)]; linarith)
  have c2 : Real.cosh (6 * β) ≤ Real.cosh (6 * (1 / 8)) := Real.cosh_le_cosh.2 (by
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by norm_num)]; linarith)
  have p1 := Real.cosh_pos (2 * β)
  have p2 := Real.cosh_pos (6 * β)
  have hv : vB β ≤ vB (1 / 8) := by
    unfold vB
    gcongr
  unfold tauB
  have := Real.sqrt_le_sqrt hv
  gcongr

/-- **The statement of `OneStepAbove` holds on the couplings `0 ≤ β ≤ 1/8`**, with one `κ > 0`. There the gap of Wilson's theory is known; this
is a check that the hypothesis is met where it can be tested, not a step towards weak coupling. -/
theorem oneStep_upto_eighth :
    ∃ (η : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, η j < 1) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, (1 - η j)) ∧
      ∀ (β : ℝ) (hβ : 0 ≤ β), β ≤ 1 / 8 → ∀ i, i < blockSteps hβ →
        ∃ N : ℕ, Doubles (mkIter i (wilson 2 hβ)) (mkIter (i + 1) (wilson 2 hβ)) (1 - η (blockSteps hβ - 1 - i)) N := by
  have hτ : 14 * tauB (1 / 8) < 1 := wilson_infl_eighth (by norm_num) le_rfl
  have hG : 0 < Real.log (2 - 14 * tauB (1 / 8)) := Real.log_pos (by linarith)
  set ρ : ℝ := (Real.exp (-4) ^ 48) ^ 2 * ((1 / 40) ^ 4) ^ 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set M := max (-Real.log ρ) 1 with hM
  have hM0 : 0 < M := one_pos.trans_le (le_max_right _ _)
  set f := min 1 (2 * Real.log (2 - 14 * tauB (1 / 8)) / M) with hf
  have hf0 : 0 < f := lt_min one_pos (by positivity)
  have hf1 : f ≤ 1 := min_le_left _ _
  refine ⟨fun j => if j = 0 then 1 - f else 0, f, hf0, fun j => by dsimp only; split_ifs <;> linarith, fun k => ?_, fun β hβ h i hi => ?_⟩
  · cases k with
    | zero => simpa using hf1
    | succ k =>
      rw [Finset.prod_range_succ']
      simp
  · have h1 := blockSteps_le_one hβ h
    have hi0 : i = 0 := by omega
    subst hi0
    have e : blockSteps hβ - 1 - 0 = 0 := by omega
    have hβ14 : 1 / 14 < β := by
      by_contra hcon
      exact oneStep_vacuous hβ (not_lt.1 hcon) 0 hi
    have hβ0 : 0 < β := by linarith
    refine ⟨4, ?_⟩
    rw [e, mkIter_succ, mkIter_zero]
    simp only [if_true, sub_sub_cancel]
    have hmono := tauB_mono hβ h
    refine doubles_of_ratio _ _ le_rfl (cf_mkStep_wilson_pos hβ0 1).ne' (r₀ := (2 - 14 * tauB (1 / 8))⁻¹) (inv_pos.2 (by linarith)) le_rfl
      (fun L _ hL => (wilson_two_hasRatio hβ h L (by omega)).mono (inv_anti₀ (by linarith) (by
        show 2 - 14 * tauB (1 / 8) ≤ 2 - 14 * tauB β; linarith))) hf0.le ?_
    rw [Real.log_inv, neg_neg]
    have h2 := Real.log_le_log hρ0 (rhoLow_mk_ge hβ hβ14.le h)
    have h3 : -Real.log (rhoLow (mkStep (wilson 2 hβ)) 1) ≤ M := le_trans (by linarith) (le_max_left _ _)
    calc f * -Real.log (rhoLow (mkStep (wilson 2 hβ)) 1) / 2 ≤ f * M / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hf0.le) (by norm_num)
      _ ≤ 2 * Real.log (2 - 14 * tauB (1 / 8)) / M * M / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hM0.le) (by norm_num)
      _ = _ := by field_simp

end RH.FixedBox

#print axioms RH.FixedBox.doubles_iff_gap
#print axioms RH.FixedBox.doubles_factor_le
#print axioms RH.FixedBox.doubles_eighth
#print axioms RH.FixedBox.stepFactor_le
#print axioms RH.FixedBox.no_floor_of_le
#print axioms RH.FixedBox.blockSteps_le_one
#print axioms RH.FixedBox.oneStep_upto_eighth
