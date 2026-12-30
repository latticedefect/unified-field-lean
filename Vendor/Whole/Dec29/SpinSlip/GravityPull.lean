import Vendor.Whole.Dec29.SpinSlip.SeaValue
import Vendor.Whole.Dec26.ScratchAlpha.Selects

/-!
# Gravity's pull: it does give the running a resting point, one and only one, and trades `α` for the strength of the pull

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics. No value of `α` is derived.

Tom, 2026-12-29: "I want to know all the 3": the three ideas for light's strength at the cut. This is the second, "Gravity's pull".

**What the tree had**, used here by name: `RH.RunningElectron.pulled` and `three_fates` (`Dec26/ScratchAlpha/Selects.lean`), a pull of one fixed strength `f` from the start, and the only `1/α` that neither breaks nor dies, `c/f`; `no_value_follows` (the seas alone give no value).

**What goes in now.** The scale is `t`, the logarithm of the energy. The seas lower `u = 1/α` at the rate `c t > 0`, whatever they are, and gravity pulls it back in proportion with any strength `F t`, nothing at low energy if one likes: `u' = −c + F u`.
* `held_law`, `held_only`: the solution, and that it is the only one.
* **`fates`**: let `a` be the total need, `∫₀^∞ c e^{−∫F}`. Below `a` light breaks at a finite scale, `1/α = 0`; from `a` on it never does.
* **`one_value`**: let the pull be at least `f > 0` from some scale on, and the seas' rate at most `C`. Then `1/α` stays positive and bounded for ever if and only if it starts at `a`. **`gravity_selects`**: so there is one such start, and only one.
* **`no_pull`**: without the pull every start breaks. This is what the sea alone does (`RH.RunningElectron.ends`).
* **`sharp_need`**: for a pull `f` that sets in at the scale `t₀`: `a = c t₀ + c/f`. The first is the seas' share up to that scale, the second is what `SeaValue.lean` called the strength without the sea.
* **`any_pull`**: so every value above the seas' share comes from one strength of the pull, and only one.

**In numbers, outside Lean.** From rest to Planck's scale the known particles take `1/α_Y` from `98.4`, at the mass of the Z, to `55.5`, at the rate `c = 41/12π = 1.088`. So the pull that is needed is `f = 1.088/55.5 = 0.0196`. What sets `f` is in `PullSource.lean`: it is `4 − D`, `D` the dimension light sees, and with the tree's gravity it comes to `1/6`, too hard.
Eichhorn and Versteegen (arXiv:1709.07252) estimate it, and get an upper bound on the charge about 35 parts in a hundred above the measured one.

**What it teaches.** This passes the test that the seas failed: there is a point of rest, and it needs no corner. But starts above `a` are not forbidden, there light only dies away at short distances; so the pull gives a bound on `α`, and a value only if light must not die. And the value is as good as `f`: `α` has become a question
about gravity, how hard it pulls on light.

**Put in:** that gravity's pull is in proportion to `1/α` (proved in `PullSource.lean`, `dimension_pull`, for a pull that is a lack of dimensions); its strength `F`; the seas' rate `c`.

**Triviality check.** A linear equation of the first order. The content is that a pull which is absent at low energy and only bounded below at high energy still singles out one start.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set MeasureTheory Filter Topology RH.RunningElectron

/-! ## The running with a pull -/

/-- The pull summed up to the scale `t`. -/
def lift (F : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, F s

/-- What the seas need up to the scale `t`, seen from the start. -/
def need (c F : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, c s * exp (-lift F s)

/-- `1/α` at the scale `t`, from `u₀`. -/
def held (c F : ℝ → ℝ) (u₀ t : ℝ) : ℝ := exp (lift F t) * (u₀ - need c F t)

variable {c F : ℝ → ℝ}

theorem lift_deriv (hF : Continuous F) (t : ℝ) : HasDerivAt (lift F) (F t) t :=
  intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable 0 t) (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt

theorem lift_cont (hF : Continuous F) : Continuous (lift F) := continuous_iff_continuousAt.2 fun t => (lift_deriv hF t).continuousAt

theorem want_cont (hc : Continuous c) (hF : Continuous F) : Continuous fun s => c s * exp (-lift F s) := hc.mul (Real.continuous_exp.comp (lift_cont hF).neg)

theorem need_deriv (hc : Continuous c) (hF : Continuous F) (t : ℝ) : HasDerivAt (need c F) (c t * exp (-lift F t)) t := by
  have h := want_cont hc hF
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t) (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem need_cont (hc : Continuous c) (hF : Continuous F) : Continuous (need c F) := continuous_iff_continuousAt.2 fun t => (need_deriv hc hF t).continuousAt

theorem need_zero (c F : ℝ → ℝ) : need c F 0 = 0 := intervalIntegral.integral_same

theorem need_strict (hc : Continuous c) (hF : Continuous F) (hp : ∀ t, 0 < c t) : StrictMono (need c F) :=
  strictMono_of_hasDerivAt_pos (fun t => need_deriv hc hF t) fun t => mul_pos (hp t) (exp_pos _)

/-- **The law**: the seas pull down at the rate `c`, gravity pulls up in proportion. -/
theorem held_law (hc : Continuous c) (hF : Continuous F) (u₀ t : ℝ) : HasDerivAt (held c F u₀) (-c t + F t * held c F u₀ t) t ∧ held c F u₀ 0 = u₀ := by
  constructor
  · refine ((lift_deriv hF t).exp.mul ((need_deriv hc hF t).const_sub u₀)).congr_deriv ?_
    have e : exp (lift F t) * exp (-lift F t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [held]; linear_combination (-c t) * e
  · rw [held, need_zero, lift, intervalIntegral.integral_same, exp_zero, sub_zero, one_mul]

/-- **Nothing else obeys it.** -/
theorem held_only (hc : Continuous c) (hF : Continuous F) {u₀ : ℝ} {v : ℝ → ℝ} (hv : ∀ t, HasDerivAt v (-c t + F t * v t) t) (h0 : v 0 = u₀) (t : ℝ) : v t = held c F u₀ t := by
  have hd : ∀ s, HasDerivAt (fun s => exp (-lift F s) * v s + need c F s) 0 s := fun s => by
    refine (((lift_deriv hF s).fun_neg.exp.fun_mul (hv s)).fun_add (need_deriv hc hF s)).congr_deriv ?_
    ring
  have h1 := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [need_zero, lift, intervalIntegral.integral_same, neg_zero, exp_zero, one_mul, add_zero, h0] at h1
  have e : exp (lift F t) * exp (-lift F t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h2 : exp (-lift F t) * v t + need c F t = u₀ := h1
  rw [held]; linear_combination exp (lift F t) * h2 - v t * e

/-! ## The fates -/

/-- **Below the total need light breaks at a finite scale; from there on it never does.** -/
theorem fates (hc : Continuous c) (hF : Continuous F) (hp : ∀ t, 0 < c t) {a : ℝ} (ha : Tendsto (need c F) atTop (𝓝 a)) (u₀ : ℝ) :
    (0 < u₀ → u₀ < a → ∃ t > 0, held c F u₀ t = 0) ∧ (a ≤ u₀ → ∀ t, 0 < held c F u₀ t) := by
  constructor
  · intro h0 h1
    obtain ⟨t₁, h2, h3⟩ := ((ha.eventually (lt_mem_nhds h1)).and (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc h3 (need_cont hc hF).continuousOn (show u₀ ∈ Icc (need c F 0) (need c F t₁) from ⟨by rw [need_zero]; exact h0.le, h2.le⟩)
    refine ⟨t, lt_of_le_of_ne ht.1 fun h => ?_, by rw [held, e, sub_self, mul_zero]⟩
    rw [← h, need_zero] at e; exact h0.ne e
  · intro h t
    have h1 : need c F t < need c F (t + 1) := need_strict hc hF hp (by linarith)
    have h2 := (need_strict hc hF hp).monotone.ge_of_tendsto ha (t + 1)
    exact mul_pos (exp_pos _) (by linarith)

section Pulled

variable {f C T : ℝ}

/-- What is still needed past the scale `t` is at most `C/f`, seen from there. -/
theorem need_falls (hc : Continuous c) (hF : Continuous F) (hf : 0 < f) (hC : ∀ t, c t ≤ C) (hC0 : 0 < C) (hT : ∀ t, T ≤ t → f ≤ F t) :
    AntitoneOn (fun t => need c F t + C / f * exp (-lift F t)) (Ici T) := by
  have hd : ∀ t, HasDerivAt (fun t => need c F t + C / f * exp (-lift F t)) (c t * exp (-lift F t) + C / f * (exp (-lift F t) * -F t)) t := fun t =>
    (need_deriv hc hF t).fun_add ((lift_deriv hF t).fun_neg.exp.const_mul (C / f))
  refine antitoneOn_of_deriv_nonpos (convex_Ici T) (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(hd t).deriv]
  have h1 : C ≤ C / f * F t := by
    have := mul_le_mul_of_nonneg_left (hT t (le_of_lt ht)) (div_pos hC0 hf).le
    rwa [div_mul_cancel₀ _ hf.ne'] at this
  nlinarith [mul_nonneg (exp_pos (-lift F t)).le (show 0 ≤ C / f * F t - c t by linarith [hC t])]

/-- With a pull the total need is finite. -/
theorem need_finite (hc : Continuous c) (hF : Continuous F) (hp : ∀ t, 0 < c t) (hf : 0 < f) (hC : ∀ t, c t ≤ C) (hT : ∀ t, T ≤ t → f ≤ F t) : ∃ a, 0 < a ∧ Tendsto (need c F) atTop (𝓝 a) := by
  have hC0 : 0 < C := (hp 0).trans_le (hC 0)
  have hm := (need_strict hc hF hp).monotone
  have hb : BddAbove (range (need c F)) := by
    refine ⟨need c F T + C / f * exp (-lift F T), ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := need_falls hc hF hf hC hC0 hT (mem_Ici.2 le_rfl) (mem_Ici.2 (le_max_left T t)) (le_max_left T t)
    have h2 := hm (le_max_right T t)
    have h3 : 0 < C / f * exp (-lift F (max T t)) := by positivity
    simp only at h1; linarith
  refine ⟨_, ?_, tendsto_atTop_ciSup hm hb⟩
  have h1 := need_strict hc hF hp one_pos
  rw [need_zero] at h1
  exact h1.trans_le (le_ciSup hb 1)

/-- **One start, and only one, never breaks and never dies**: with a pull of at least `f > 0` from the scale `T` on, `1/α` stays positive and bounded exactly when it starts at the total need. -/
theorem one_value (hc : Continuous c) (hF : Continuous F) (hp : ∀ t, 0 < c t) (hf : 0 < f) (hC : ∀ t, c t ≤ C) (hT : ∀ t, T ≤ t → f ≤ F t) {a : ℝ} (ha : Tendsto (need c F) atTop (𝓝 a)) {u₀ : ℝ} (hu : 0 < u₀) :
    (∃ B, ∀ t, 0 ≤ t → 0 < held c F u₀ t ∧ held c F u₀ t ≤ B) ↔ u₀ = a := by
  have hC0 : 0 < C := (hp 0).trans_le (hC 0)
  constructor
  · rintro ⟨B, hB⟩
    rcases lt_trichotomy u₀ a with h | h | h
    · obtain ⟨t, ht, e⟩ := (fates hc hF hp ha u₀).1 hu h
      exact absurd e (hB t ht.le).1.ne'
    · exact h
    · exfalso
      have hl : ∀ t, T ≤ t → lift F T + f * (t - T) ≤ lift F t := fun t ht => by
        have h1 : ∫ s in T..t, f ≤ ∫ s in T..t, F s := intervalIntegral.integral_mono_on ht intervalIntegrable_const (hF.intervalIntegrable _ _) fun s hs => hT s hs.1
        have h2 := intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (μ := volume) 0 T) (hF.intervalIntegrable T t)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        rw [lift, lift, ← h2]; linarith
      have h1 : Tendsto (lift F) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_left atTop (lift F T) ((tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop hf))
        filter_upwards [eventually_ge_atTop T] with t ht using hl t ht
      have h2 := (tendsto_exp_atTop.comp h1).atTop_mul_const (show 0 < u₀ - a by linarith)
      obtain ⟨t, h3, h4⟩ := ((h2.eventually_gt_atTop B).and (eventually_ge_atTop (0 : ℝ))).exists
      have h5 := (need_strict hc hF hp).monotone.ge_of_tendsto ha t
      have h6 := (hB t h4).2
      have h7 : exp (lift F t) * (u₀ - a) ≤ held c F u₀ t := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      simp only [Function.comp] at h3
      linarith
  · rintro rfl
    have hlate : ∀ t, T ≤ t → held c F u₀ t ≤ C / f := fun t ht => by
      have h1 : u₀ ≤ need c F t + C / f * exp (-lift F t) := by
        refine le_of_tendsto ha ?_
        filter_upwards [eventually_ge_atTop t] with s hs
        have h2 := need_falls hc hF hf hC hC0 hT (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hs)) hs
        have h3 : 0 < C / f * exp (-lift F s) := by positivity
        simp only at h2; linarith
      have e : exp (lift F t) * exp (-lift F t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      calc held c F u₀ t ≤ exp (lift F t) * (C / f * exp (-lift F t)) := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ = C / f := by linear_combination C / f * e
    have hcont : Continuous (held c F u₀) := continuous_iff_continuousAt.2 fun t => (held_law hc hF u₀ t).1.continuousAt
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max T 0)).bddAbove_image hcont.continuousOn
    refine ⟨max B (C / f), fun t ht => ⟨(fates hc hF hp ha u₀).2 le_rfl t, ?_⟩⟩
    rcases le_total t (max T 0) with h | h
    · exact (hB (mem_image_of_mem _ ⟨ht, h⟩)).trans (le_max_left _ _)
    · exact (hlate t ((le_max_left _ _).trans h)).trans (le_max_right _ _)

/-- **Gravity's pull selects**: whatever the seas and whatever the pull at low energy, there is one start, and only one, from which light neither breaks nor dies. -/
theorem gravity_selects (hc : Continuous c) (hF : Continuous F) (hp : ∀ t, 0 < c t) (hf : 0 < f) (hC : ∀ t, c t ≤ C) (hT : ∀ t, T ≤ t → f ≤ F t) :
    ∃! u₀, 0 < u₀ ∧ ∃ B, ∀ t, 0 ≤ t → 0 < held c F u₀ t ∧ held c F u₀ t ≤ B := by
  obtain ⟨a, h0, ha⟩ := need_finite hc hF hp hf hC hT
  exact ⟨a, ⟨h0, (one_value hc hF hp hf hC hT ha h0).2 rfl⟩, fun u hu => (one_value hc hF hp hf hC hT ha hu.1).1 hu.2⟩

end Pulled

/-- **Without the pull every start breaks**: seas of at least some rate `r > 0` bring `1/α` to zero at a finite scale. -/
theorem no_pull (hc : Continuous c) {r : ℝ} (hr : 0 < r) (h : ∀ t, r ≤ c t) {u₀ : ℝ} (hu : 0 < u₀) : ∃ t > 0, held c (fun _ => 0) u₀ t = 0 := by
  have hl : ∀ t, lift (fun _ => 0) t = 0 := fun t => intervalIntegral.integral_zero
  have hn : ∀ t, 0 ≤ t → r * t ≤ need c (fun _ => 0) t := fun t ht => by
    have h1 : ∫ _ in (0 : ℝ)..t, r ≤ ∫ s in (0 : ℝ)..t, c s := intervalIntegral.integral_mono_on ht intervalIntegrable_const (hc.intervalIntegrable _ _) fun s _ => h s
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    simp only [need, hl, neg_zero, exp_zero, mul_one]; linarith
  have hT : 0 < u₀ / r := div_pos hu hr
  have h1 := hn _ hT.le
  rw [mul_div_cancel₀ _ hr.ne'] at h1
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hT.le (need_cont hc continuous_const).continuousOn (show u₀ ∈ Icc (need c (fun _ => 0) 0) (need c (fun _ => 0) (u₀ / r)) from ⟨by rw [need_zero]; exact hu.le, h1⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 fun h => ?_, by rw [held, e, sub_self, mul_zero]⟩
  rw [← h, need_zero] at e; exact hu.ne e

/-! ## A pull that sets in at one scale -/

/-- **The value is the seas' share up to gravity's scale, and `c/f`**: one rate `c`, a pull `f` that sets in at `t₀`. -/
theorem sharp_need (c : ℝ) {f t₀ : ℝ} (hf : 0 < f) (h0 : 0 ≤ t₀) : Tendsto (fun t => ∫ s in (0 : ℝ)..t, c * exp (-(f * max 0 (s - t₀)))) atTop (𝓝 (c * t₀ + c / f)) := by
  have hc : Continuous fun s : ℝ => c * exp (-(f * max 0 (s - t₀))) := by fun_prop
  have h1 : ∀ᶠ t in atTop, c * t₀ + c / f - c / f * exp (-(f * (t - t₀))) = ∫ s in (0 : ℝ)..t, c * exp (-(f * max 0 (s - t₀))) := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 t₀) (hc.intervalIntegrable t₀ t)]
    have e1 : ∫ s in (0 : ℝ)..t₀, c * exp (-(f * max 0 (s - t₀))) = c * t₀ := by
      rw [intervalIntegral.integral_congr (g := fun _ => c) fun s hs => ?_, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      rw [uIcc_of_le h0] at hs
      simp only [max_eq_left (show s - t₀ ≤ 0 by linarith [hs.2]), mul_zero, neg_zero, exp_zero, mul_one]
    have e2 : ∫ s in t₀..t, c * exp (-(f * max 0 (s - t₀))) = c / f - c / f * exp (-(f * (t - t₀))) := by
      have hd : ∀ s ∈ uIcc t₀ t, HasDerivAt (fun s => -(c / f) * exp (-(f * (s - t₀)))) (c * exp (-(f * max 0 (s - t₀)))) s := fun s hs => by
        rw [uIcc_of_le ht] at hs
        rw [max_eq_right (show 0 ≤ s - t₀ by linarith [hs.1])]
        refine (((((hasDerivAt_id' s).sub_const t₀).const_mul f).fun_neg.exp).const_mul (-(c / f))).congr_deriv ?_
        have := hf.ne'; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable t₀ t)]
      simp; ring
    rw [e1, e2]; ring
  refine Tendsto.congr' h1 ?_
  have h2 : Tendsto (fun t : ℝ => exp (-(f * (t - t₀)))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).const_mul_atTop hf)
  have h3 := (h2.const_mul (c / f)).const_sub (c * t₀ + c / f)
  rwa [mul_zero, sub_zero] at h3

/-- **One number for another, again**: every value above the seas' share comes from one strength of the pull, and only one. -/
theorem any_pull {c t₀ a : ℝ} (hc : 0 < c) (ha : c * t₀ < a) : ∃! f, 0 < f ∧ c * t₀ + c / f = a := by
  have h : 0 < a - c * t₀ := by linarith
  refine ⟨c / (a - c * t₀), ⟨div_pos hc h, ?_⟩, ?_⟩
  · rw [div_div_cancel₀ hc.ne']; ring
  · rintro f ⟨hf, e⟩
    rw [← e, add_sub_cancel_left, div_div_cancel₀ hc.ne']

end RH.SpinSlip

end
