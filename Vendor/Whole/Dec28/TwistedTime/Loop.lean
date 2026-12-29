import Vendor.Whole.Dec28.TwistedTime.Existence
import Vendor.Whole.Dec25.HoleComplexTime.GaussMean

/-!
# The loop of ordinary time is twice the universe's conformal length

Tom, 2026-12-28: "Prove the length".

`RH.AeonCurve.aeon_length` has the conformal time an aeon of curvature `K < 2` takes from the bang to infinite size, `∫₀^∞ da/√(a⁴ − K a² + 1)`, and
`RH.GaussMean.aeon_life` its value `π/M(2, √(2 − K))`, `M` Gauss's mean. `Existence.lean` has the scale factor over complex time and that its periods are a
lattice. Here the two are joined.

* `clock_run`: along ordinary time from the bang the size measures the time, `∫₀^{a(t)} da/√(a⁴ − K a² + 1) = t`, as long as the universe has not turned.
* **`end_of_time`**: for `K < 2` the scale factor is analytic and positive for `0 < t < life K`, and has its pole at `life K`.
* `real_glued_of_lt`: for `K < 2` the real times that bring `a` back up to sign are the multiples of twice that time, and they are periods.
* `turn`: for `K > 2` the universe grows to its largest size in the time `∫₀^α da/√(a⁴ − K a² + 1)`, is symmetric about it, and after twice that time, at
  the crunch, is on the other sheet.
* `life K`: the conformal length of the universe, from the bang to infinite size or to the crunch. **`real_period_iff`**: the periods of ordinary time are
  the multiples of `2 · life K`. **`period_iff`**: all the periods are the rectangle lattice with sides `2 · life K` and `2 · life (−K) · i`.

The closed forms and the constants `λ, κ, r` are in `Periods.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTime

open Complex Filter Topology Set MeasureTheory
open RH.AeonCurve (clock)

variable {a : ℂ → ℂ}

/-! ## 1. The scale factor with its removable points filled in -/

/-- Every scale factor agrees off isolated points with one that is analytic wherever it has a finite limit. -/
theorem IsAeon.exists_normal {K : ℂ} (ha : IsAeon K a) :
    ∃ b, IsAeon K b ∧ Same a b ∧ ∀ x v, Tendsto b (𝓝[≠] x) (𝓝 v) → AnalyticAt ℂ b x := by
  set b : ℂ → ℂ := fun x => limUnder (𝓝[≠] x) a with hb
  have hlim : ∀ {x v}, Tendsto a (𝓝[≠] x) (𝓝 v) → b x = v := fun h => h.limUnder_eq
  have hab : Same a b := fun x => by
    filter_upwards [(ha.mero x).eventually_analyticAt] with z hz
    exact (hlim (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).symm
  have han : ∀ x v, Tendsto a (𝓝[≠] x) (𝓝 v) → AnalyticAt ℂ b x := fun x v h => by
    refine ((ha.mero x).congr (hab x)).analyticAt ?_
    rw [continuousAt_iff_punctured_nhds, hlim h]
    exact hab.tendsto h
  have h0 : Tendsto a (𝓝[≠] 0) (𝓝 0) := by
    have := ha.analytic.continuousAt.tendsto
    rw [ha.bang] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hn : a =ᶠ[𝓝 0] b := by
    have h1 := eventually_nhdsWithin_iff.1 (hab 0)
    filter_upwards [h1] with z hz
    by_cases h : z = 0
    · subst h; rw [ha.bang, hlim h0]
    · exact hz h
  exact ⟨b, ⟨fun x => (ha.mero x).congr (hab x), han 0 0 h0, hlim h0, by rw [← hn.deriv_eq, ha.rate], ha.friedmann.congr hab⟩, hab,
    fun x v h => han x v (hab.symm.tendsto h)⟩

theorem glued_congr {a b : ℂ → ℂ} (h : Same a b) : glued a = glued b := by
  ext ω
  exact ⟨fun h1 => h1.elim (fun h1 => Or.inl (h1.congr h)) fun h1 => Or.inr (h1.congr h),
    fun h1 => h1.elim (fun h1 => Or.inl (h1.congr h.symm)) fun h1 => Or.inr (h1.congr h.symm)⟩

namespace IsAeon

variable {K : ℝ} {b : ℂ → ℂ}

/-! ## 2. Along ordinary time -/

/-- At a real time where `b` is analytic: `b` and its speed are real, and Friedmann's equation holds. -/
theorem real_at (hb : IsAeon K b) {t : ℝ} (ht : AnalyticAt ℂ b t) :
    ((b t).re : ℂ) = b t ∧ ((deriv b t).re : ℂ) = deriv b t ∧
      (deriv b t).re ^ 2 = (b t).re ^ 4 - K * (b t).re ^ 2 + 1 ∧ HasDerivAt (fun s : ℝ => (b s).re) (deriv b t).re t := by
  have h1 := ht.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(t : ℂ)}ᶜ))
  have h2 := ht.deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(t : ℂ)}ᶜ))
  have e1 := conj_eq_iff_re.1 (hb.real_of_real h1)
  have e2 := conj_eq_iff_re.1 (hb.real_deriv_of_real h2)
  obtain ⟨d, hd, hdv⟩ := hb.friedmann.at_limit (hb.mero t) h1
  rw [tendsto_nhds_unique hd h2, ← e1, ← e2] at hdv
  refine ⟨e1, e2, ?_, ht.differentiableAt.hasDerivAt.real_of_complex⟩
  exact_mod_cast hdv

theorem measurable_clock (K : ℝ) : Measurable (clock K) := by
  unfold RH.AeonCurve.clock
  fun_prop

theorem continuousAt_clock {x : ℝ} (hx : 0 < x ^ 4 - K * x ^ 2 + 1) : ContinuousAt (clock K) x := by
  have h1 : ContinuousAt (fun x : ℝ => √(x ^ 4 - K * x ^ 2 + 1)) x := (Real.continuous_sqrt.comp (by fun_prop)).continuousAt
  exact continuousAt_const.div h1 (Real.sqrt_pos.2 hx).ne'

/-- **The size measures the time.** If `b` is analytic and does not turn on `[0, T]`, then on it `b` increases from `0`, and the conformal time to reach the
size `b(t)` is `t`. -/
theorem clock_run (hb : IsAeon K b) {T : ℝ} (hT : ∀ s ∈ Icc 0 T, AnalyticAt ℂ b (s : ℝ) ∧ (deriv b (s : ℝ)).re ≠ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < (deriv b t).re ∧ 0 ≤ (b t).re ∧ (0 < t → 0 < (b t).re) ∧ (∀ x ∈ Icc 0 (b t).re, 0 < x ^ 4 - K * x ^ 2 + 1) ∧
      ∫ x in (0 : ℝ)..(b t).re, clock K x = t := by
  set u : ℝ → ℝ := fun s => (b s).re with hu
  set v : ℝ → ℝ := fun s => (deriv b s).re with hv
  have hsub : ∀ {s r : ℝ}, r ∈ Icc 0 T → s ∈ Icc 0 r → s ∈ Icc 0 T := fun hr hs => ⟨hs.1, hs.2.trans hr.2⟩
  have hd : ∀ s ∈ Icc 0 T, HasDerivAt u (v s) s := fun s hs => (hb.real_at (hT s hs).1).2.2.2
  have hq : ∀ s ∈ Icc 0 T, v s ^ 2 = u s ^ 4 - K * u s ^ 2 + 1 := fun s hs => (hb.real_at (hT s hs).1).2.2.1
  have hvc : ContinuousOn v (Icc 0 T) := fun s hs =>
    (continuous_re.continuousAt.comp ((hT s hs).1.deriv.continuousAt.comp (f := fun s : ℝ => (s : ℂ)) continuous_ofReal.continuousAt)).continuousWithinAt
  have huc : ContinuousOn u (Icc 0 T) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hu0 : u 0 = 0 := by simp [hu, hb.bang]
  have hv0 : v 0 = 1 := by simp [hv, hb.rate]
  -- the speed keeps its sign
  have hpos : ∀ s ∈ Icc 0 T, 0 < v s := by
    intro s hs
    by_contra h
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' hs.1 (hvc.mono fun x hx => hsub hs hx) (show (0 : ℝ) ∈ Icc (v s) (v 0) from
      ⟨not_lt.1 h, by rw [hv0]; exact zero_le_one⟩)
    exact (hT r (hsub hs hr)).2 hr0
  have hmono : StrictMonoOn u (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 T) huc fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s ⟨hs.1.le, hs.2.le⟩).deriv]
    exact hpos s ⟨hs.1.le, hs.2.le⟩
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  -- the polynomial is positive on the sizes passed
  have hquart : ∀ s ∈ Icc 0 T, ∀ x ∈ Icc 0 (u s), 0 < x ^ 4 - K * x ^ 2 + 1 := by
    intro s hs x hx
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hs.1 (huc.mono fun x hx => hsub hs hx) (by rwa [hu0])
    rw [← hq r (hsub hs hr)]
    exact pow_pos (hpos r (hsub hs hr)) 2
  have hcl : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => ∫ x in (0 : ℝ)..u s, clock K x) 1 s := by
    intro s hs
    have hus : 0 ≤ u s := by rw [← hu0]; exact hmono.monotoneOn h0T hs hs.1
    have hco : ∀ x ∈ Icc 0 (u s), ContinuousAt (clock K) x := fun x hx => continuousAt_clock (hquart s hs x hx)
    have hint : IntervalIntegrable (clock K) volume 0 (u s) :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hus]; exact fun x hx => (hco x hx).continuousWithinAt)
    have h1 := intervalIntegral.integral_hasDerivAt_right hint (measurable_clock K).stronglyMeasurable.stronglyMeasurableAtFilter
      (hco _ ⟨hus, le_rfl⟩)
    have h2 := h1.comp s (hd s hs)
    have h3 : clock K (u s) * v s = 1 := by
      unfold RH.AeonCurve.clock
      rw [← hq s hs, Real.sqrt_sq (hpos s hs).le, one_div, inv_mul_cancel₀ (hpos s hs).ne']
    rwa [h3] at h2
  have hrun : ∫ x in (0 : ℝ)..u t, clock K x = t := by
    have h1 := constant_of_has_deriv_right_zero (f := fun s => (∫ x in (0 : ℝ)..u s, clock K x) - s) (a := 0) (b := t)
      (fun s hs => ((hcl s (hsub ht hs)).continuousAt.sub continuousAt_id).continuousWithinAt)
      (fun s hs => by
        have h2 : HasDerivAt (fun s => (∫ x in (0 : ℝ)..u s, clock K x) - s) (1 - 1) s :=
          (hcl s (hsub ht ⟨hs.1, hs.2.le⟩)).sub (hasDerivAt_id s)
        rw [sub_self] at h2
        exact h2.hasDerivWithinAt) t ⟨ht.1, le_rfl⟩
    simp only [hu0, intervalIntegral.integral_same, sub_zero] at h1
    linarith
  refine ⟨hpos t ht, ?_, fun h => ?_, hquart t ht, hrun⟩
  · show 0 ≤ u t
    rw [← hu0]; exact hmono.monotoneOn h0T ht ht.1
  · show 0 < u t
    rw [← hu0]; exact hmono h0T ht h

/-! ## 3. The universe that never turns -/

/-- The conformal time from the bang to infinite size, for `K < 2`. -/
def toInfinity (K : ℝ) : ℝ := ∫ t in Ioi 0, clock K t

theorem partial_lt (hK : K < 2) (x : ℝ) (hx : 0 ≤ x) : ∫ t in (0 : ℝ)..x, clock K t < toInfinity K := by
  have hi := RH.AeonCurve.integrableOn_clock hK
  have h1 := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := x) hi (hi.mono_set (Ioi_subset_Ioi hx))
  have h2 : 0 < ∫ t in Ioi x, clock K t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (RH.AeonCurve.clock_pos hK x).le) (hi.mono_set (Ioi_subset_Ioi hx))]
    have : Function.support (clock K) = univ := eq_univ_of_forall fun x => (RH.AeonCurve.clock_pos hK x).ne'
    rw [this, univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  unfold toInfinity
  linarith

/-- For `K < 2` the universe does not turn. -/
theorem speed_ne (hb : IsAeon K b) (hK : K < 2) {t : ℝ} (ht : AnalyticAt ℂ b t) : (deriv b t).re ≠ 0 := by
  intro h
  have h1 := (hb.real_at ht).2.2.1
  rw [h] at h1
  have := RH.AeonCurve.quartic_pos hK (b t).re
  linarith

/-- **The end of time.** For `K < 2` the scale factor is analytic and positive for `0 < t < ∫₀^∞ da/√(a⁴ − K a² + 1)`, and there it has a pole. -/
theorem end_of_time (hb : IsAeon K b) (hn : ∀ x v, Tendsto b (𝓝[≠] x) (𝓝 v) → AnalyticAt ℂ b x) (hK : K < 2) :
    0 < toInfinity K ∧ (∀ t ∈ Ioo 0 (toInfinity K), AnalyticAt ℂ b (t : ℝ) ∧ 0 < (b (t : ℝ)).re) ∧
      Tendsto (fun z => (b z)⁻¹) (𝓝[≠] ((toInfinity K : ℝ) : ℂ)) (𝓝 0) := by
  set S : Set ℝ := {t | 0 ≤ t ∧ ∀ s ∈ Icc 0 t, AnalyticAt ℂ b (s : ℝ)} with hS
  have hrun : ∀ t ∈ S, ∀ s ∈ Icc 0 t, _ := fun t ht s hs =>
    hb.clock_run (T := t) (fun r hr => ⟨ht.2 r hr, hb.speed_ne hK (ht.2 r hr)⟩) hs
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, fun s hs => by
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    simpa using hb.analytic⟩
  have hbd : ∀ t ∈ S, t < toInfinity K := fun t ht => by
    obtain ⟨-, h1, -, -, h2⟩ := hrun t ht t ⟨ht.1, le_rfl⟩
    rw [← h2]
    exact partial_lt hK _ h1
  have hB : BddAbove S := ⟨_, fun t ht => (hbd t ht).le⟩
  set T := sSup S with hT
  have hlt : ∀ s, 0 ≤ s → s < T → s ∈ S := fun s hs hsT => by
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hsT
    exact ⟨hs, fun r hr => ht.2 r ⟨hr.1, hr.2.trans hst.le⟩⟩
  have hT0 : 0 ≤ T := le_csSup hB h0
  have hnot : ¬ AnalyticAt ℂ b (T : ℝ) := by
    intro h
    have h1 : ∀ᶠ s : ℝ in 𝓝 T, AnalyticAt ℂ b (s : ℝ) := (continuous_ofReal.tendsto T).eventually h.eventually_analyticAt
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 h1
    have h2 : T + δ / 2 ∈ S := ⟨by linarith, fun s hs => by
      by_cases hsT : s < T
      · exact (hlt s hs.1 hsT).2 s ⟨hs.1, le_rfl⟩
      · refine H ?_
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.2, not_lt.1 hsT]⟩
    linarith [le_csSup hB h2]
  have hpole : Tendsto (fun z => (b z)⁻¹) (𝓝[≠] ((T : ℝ) : ℂ)) (𝓝 0) :=
    (limit_or_pole (hb.mero T)).resolve_left fun ⟨v, hv⟩ => hnot (hn _ v hv)
  have hTpos : 0 < T := lt_of_le_of_ne hT0 fun h => hnot (by rw [← h]; simpa using hb.analytic)
  -- the size goes to infinity, so the time is the whole integral
  have hinf : Tendsto (fun t : ℝ => (b t).re) (𝓝[<] T) atTop := by
    have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] T) (𝓝[≠] ((T : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto T).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht => by simpa using (ne_of_lt ht)⟩
    have h2 := (tendsto_zero_iff_norm_tendsto_zero.1 (hpole.comp h1))
    have h3 : ∀ᶠ t : ℝ in 𝓝[<] T, 0 < (b t).re ∧ ‖((fun z => (b z)⁻¹) ∘ fun t : ℝ => (t : ℂ)) t‖ = ((b t).re)⁻¹ := by
      filter_upwards [Ioo_mem_nhdsLT hTpos] with t ht
      have hm := hlt t ht.1.le ht.2
      have h4 := (hrun t hm t ⟨ht.1.le, le_rfl⟩).2.2.1 ht.1
      refine ⟨h4, ?_⟩
      show ‖(b t)⁻¹‖ = _
      rw [← (hb.real_at (hm.2 t ⟨ht.1.le, le_rfl⟩)).1, norm_inv, norm_real, Real.norm_of_nonneg h4.le, ofReal_re]
    have h5 : Tendsto (fun t : ℝ => ((b t).re)⁻¹) (𝓝[<] T) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h2.congr' (h3.mono fun t ht => ht.2), h3.mono fun t ht => inv_pos.2 ht.1⟩
    exact (tendsto_inv_nhdsGT_zero.comp h5).congr fun t => inv_inv _
  have hTe : T = toInfinity K := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 (RH.AeonCurve.integrableOn_clock hK) hinf
    have h2 : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
    refine tendsto_nhds_unique h2 (h1.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hTpos] with t ht
    exact (hrun t (hlt t ht.1.le ht.2) t ⟨ht.1.le, le_rfl⟩).2.2.2.2
  rw [← hTe]
  refine ⟨hTpos, fun t ht => ?_, hpole⟩
  have hm := hlt t ht.1.le ht.2
  exact ⟨hm.2 t ⟨ht.1.le, le_rfl⟩, (hrun t hm t ⟨ht.1.le, le_rfl⟩).2.2.1 ht.1⟩

/-! ## 4. The real shifts -/

/-- The shifts that bring `a` back up to sign, as a group. -/
def _root_.RH.TwistedTime.gluedGroup (a : ℂ → ℂ) : AddSubgroup ℂ where
  carrier := glued a
  add_mem' := glued_add
  zero_mem' := Or.inl fun x => Eventually.of_forall fun z => by simp
  neg_mem' := glued_neg

/-- The periods, as a group. -/
def _root_.RH.TwistedTime.periodGroup (a : ℂ → ℂ) : AddSubgroup ℂ where
  carrier := {ω | Shift a 1 ω}
  add_mem' := fun h h' => by simpa using Shift.add h h'
  zero_mem' := fun x => Eventually.of_forall fun z => by simp
  neg_mem' := fun h => Shift.neg (by norm_num) h

theorem _root_.RH.TwistedTime.mem_glued_mul {ω : ℂ} (h : ω ∈ glued a) (n : ℤ) : (n : ℂ) * ω ∈ glued a := by
  have := (gluedGroup a).zsmul_mem (x := ω) h n
  rwa [zsmul_eq_mul] at this

theorem _root_.RH.TwistedTime.shift_one_mul {ω : ℂ} (h : Shift a 1 ω) (n : ℤ) : Shift a 1 ((n : ℂ) * ω) := by
  have := (periodGroup a).zsmul_mem (x := ω) h n
  rwa [zsmul_eq_mul] at this

/-- If `2p` is a shift, and no shift lies in `(0, p]`, the real shifts are the multiples of `2p`. -/
theorem _root_.RH.TwistedTime.real_glued_of_gap {p : ℝ} (hp : 0 < p) (h2 : ((2 * p : ℝ) : ℂ) ∈ glued a)
    (hgap : ∀ t ∈ Ioc 0 p, ((t : ℝ) : ℂ) ∉ glued a) (t : ℝ) : (t : ℂ) ∈ glued a ↔ ∃ n : ℤ, t = n * (2 * p) := by
  constructor
  · intro ht
    have h2p : 0 < 2 * p := by linarith
    refine ⟨⌊t / (2 * p)⌋, ?_⟩
    set n := ⌊t / (2 * p)⌋ with hn
    have h3 : ((t - n * (2 * p) : ℝ) : ℂ) ∈ glued a := by
      have h4 := glued_add ht (glued_neg (mem_glued_mul h2 n))
      push_cast at h4 ⊢
      rwa [← sub_eq_add_neg] at h4
    have h5 : 0 ≤ t - n * (2 * p) := by
      have := (le_div_iff₀ h2p).1 (Int.floor_le (t / (2 * p)))
      linarith
    have h6 : t - n * (2 * p) < 2 * p := by
      have := (div_lt_iff₀ h2p).1 (Int.lt_floor_add_one (t / (2 * p)))
      rw [← hn] at this
      linarith
    by_contra hne
    have h7 : 0 < t - n * (2 * p) := lt_of_le_of_ne h5 fun h => hne (by linarith)
    by_cases h8 : t - n * (2 * p) ≤ p
    · exact hgap _ ⟨h7, h8⟩ h3
    · refine hgap (2 * p - (t - n * (2 * p))) ⟨by linarith, by linarith [not_le.1 h8]⟩ ?_
      have h9 := glued_add h2 (glued_neg h3)
      rw [← sub_eq_add_neg, ← ofReal_sub] at h9
      exact h9
  · rintro ⟨n, rfl⟩
    have := mem_glued_mul h2 n
    push_cast at this ⊢
    exact this

/-- A crossover done twice is a period. -/
theorem shift_two_of_pole {K : ℂ} (ha : IsAeon K a) {x : ℂ} (hx : Tendsto (fun z => (a z)⁻¹) (𝓝[≠] x) (𝓝 0)) : Shift a 1 (2 * x) := by
  obtain ⟨ε, hε, hs⟩ := ha.inv_of_pole hx
  have h1 := Same.add hs x
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  intro y
  filter_upwards [hs y, h1 y] with z h2 h3
  have h4 : a (z + x) = (ε * a z)⁻¹ := by rw [← h2, inv_inv]
  rw [h4] at h3
  have h5 : a (z + x + x) = (ε * (ε * a z)⁻¹)⁻¹ := by rw [← h3, inv_inv]
  rw [show z + 2 * x = z + x + x by ring, h5, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ hε0]

/-- **For `K < 2` the real shifts are the multiples of twice the time to infinite size, and they are periods.** -/
theorem real_glued_of_lt (hb : IsAeon K b) (hK : K < 2) (t : ℝ) :
    ((t : ℂ) ∈ glued b ↔ ∃ n : ℤ, t = n * (2 * toInfinity K)) ∧ (Shift b 1 t ↔ ∃ n : ℤ, t = n * (2 * toInfinity K)) := by
  obtain ⟨c, hc, hbc, hn⟩ := hb.exists_normal
  obtain ⟨hpos, hin, hpole⟩ := hc.end_of_time hn hK
  have h1 : Shift c 1 ((2 * toInfinity K : ℝ) : ℂ) := by
    have := hc.shift_two_of_pole hpole
    push_cast; exact this
  have h2 := real_glued_of_gap hpos (Or.inl h1) (fun s hs h => by
    obtain ⟨ε, -, hsh⟩ := mem_glued_iff.1 h
    have h3 := hc.zero_of_shift hsh
    rcases hs.2.lt_or_eq with h4 | h4
    · obtain ⟨h5, h6⟩ := hin s ⟨hs.1, h4⟩
      rw [tendsto_nhds_unique (h5.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h3] at h6
      simp at h6
    · rw [h4] at h3
      exact hc.not_both h3 hpole) t
  rw [glued_congr hbc]
  refine ⟨h2, ⟨fun h => h2.1 (Or.inl (h.congr hbc)), ?_⟩⟩
  rintro ⟨n, rfl⟩
  have h3 := shift_one_mul h1 n
  refine Shift.congr hbc.symm ?_
  push_cast at h3 ⊢
  exact h3

/-! ## 5. The universe that recollapses -/

/-- `b'' = 2 b³ − K b` near a point where `b` is analytic. -/
theorem second_order {K : ℂ} (hb : IsAeon K b) {x : ℂ} (hx : AnalyticAt ℂ b x) :
    ∀ᶠ z in 𝓝 x, deriv (deriv b) z = 2 * b z ^ 3 - K * b z := by
  -- the speed is not zero off isolated points
  have hne : ∀ᶠ z in 𝓝[≠] x, deriv b z ≠ 0 := by
    refine hx.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => ?_
    have h1 : Same (fun z => deriv b (z + x)) fun _ => 0 := by
      refine same_zero (fun y => ((hb.mero (y + x)).deriv).comp_analyticAt (g := fun z => z + x) (by fun_prop)) ?_
      have h2 := lim_add (l := 𝓝[≠] x) x (tendsto_id (x := 𝓝[≠] x))
      rw [sub_self] at h2
      exact h2.eventually (h.filter_mono nhdsWithin_le_nhds)
    have h2 : deriv b =ᶠ[𝓝[≠] 0] fun _ => 0 := by simpa using h1.add (-x) 0
    have h3 := (hb.analytic.deriv.frequently_eq_iff_eventually_eq analyticAt_const).1 h2.frequently
    have h4 := h3.self_of_nhds
    rw [hb.rate] at h4
    exact one_ne_zero h4
  have h4 : ∀ᶠ z in 𝓝[≠] x, ∀ᶠ w in 𝓝 z, deriv b w ^ 2 = b w ^ 4 - K * b w ^ 2 + 1 := by
    filter_upwards [eventually_eventually_nhdsWithin.2 (hb.friedmann x), eventually_mem_nhdsWithin] with z hz hz0
    exact (IsOpen.nhdsWithin_eq isOpen_compl_singleton hz0) ▸ hz
  have key : deriv (deriv b) =ᶠ[𝓝[≠] x] fun z => 2 * b z ^ 3 - K * b z := by
    filter_upwards [hne, h4, hx.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z k2 k4 k3
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero k2) ?_
    have hA := k3.differentiableAt.hasDerivAt
    have hR : HasDerivAt (fun w => b w ^ 4 - K * b w ^ 2 + 1) _ z := ((hA.fun_pow 4).sub ((hA.fun_pow 2).const_mul K)).add_const 1
    have h6 := (k3.deriv.differentiableAt.hasDerivAt.fun_pow 2).unique (hR.congr_of_eventuallyEq k4)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h6
    rw [h6]
    ring
  exact (hx.deriv.deriv.frequently_eq_iff_eventually_eq
    ((analyticAt_const.mul (hx.pow 3)).sub (analyticAt_const.mul hx))).1 key.frequently

/-- **Where the universe turns it is symmetric**: if `b'(ρ) = 0` then `2ρ` performs the sheet swap. -/
theorem swap_of_turn {K : ℂ} (hb : IsAeon K b) {ρ : ℂ} (hρ : AnalyticAt ℂ b ρ) (hd : deriv b ρ = 0) : Shift b (-1) (2 * ρ) := by
  -- the difference of the two sides vanishes
  set h : ℂ → ℂ := fun w => b (w + ρ) - b (-w + ρ) with hh
  have e1 : (0 : ℂ) + ρ = ρ := zero_add ρ
  have e2 : -(0 : ℂ) + ρ = ρ := by simp
  have f1 : AnalyticAt ℂ (fun w => b (w + ρ)) 0 := AnalyticAt.comp (g := b) (f := fun w => w + ρ) (by rwa [e1]) (by fun_prop)
  have f2 : AnalyticAt ℂ (fun w => b (-w + ρ)) 0 := AnalyticAt.comp (g := b) (f := fun w => -w + ρ) (by rwa [e2]) (by fun_prop)
  have han : AnalyticAt ℂ h 0 := f1.sub f2
  have t1 : Tendsto (fun w : ℂ => w + ρ) (𝓝 0) (𝓝 ρ) := by
    have : ContinuousAt (fun w : ℂ => w + ρ) 0 := by fun_prop
    simpa [ContinuousAt] using this
  have t2 : Tendsto (fun w : ℂ => -w + ρ) (𝓝 0) (𝓝 ρ) := by
    have : ContinuousAt (fun w : ℂ => -w + ρ) 0 := by fun_prop
    simpa [ContinuousAt] using this
  have hd1 : deriv h =ᶠ[𝓝 0] fun w => deriv b (w + ρ) + deriv b (-w + ρ) := by
    filter_upwards [t1.eventually hρ.eventually_analyticAt, t2.eventually hρ.eventually_analyticAt] with w h1 h2
    have g1 : HasDerivAt (fun w => b (w + ρ)) (deriv b (w + ρ)) w := by
      simpa using h1.differentiableAt.hasDerivAt.comp_add_const w ρ
    have g2 : HasDerivAt (fun w => b (-w + ρ)) (deriv b (-w + ρ) * -1) w :=
      HasDerivAt.comp w h2.differentiableAt.hasDerivAt ((hasDerivAt_neg w).add_const ρ)
    have := (g1.sub g2).deriv
    rw [mul_neg_one, sub_neg_eq_add] at this
    exact this
  have hd2 : deriv (deriv h) =ᶠ[𝓝 0] fun w => h w * (2 * (b (w + ρ) ^ 2 + b (w + ρ) * b (-w + ρ) + b (-w + ρ) ^ 2) - K) := by
    filter_upwards [hd1.deriv, t1.eventually hρ.deriv.eventually_analyticAt, t2.eventually hρ.deriv.eventually_analyticAt,
      t1.eventually (hb.second_order hρ), t2.eventually (hb.second_order hρ)] with w h0 h1 h2 h3 h4
    have g1 : HasDerivAt (fun w => deriv b (w + ρ)) (deriv (deriv b) (w + ρ)) w := by
      simpa using h1.differentiableAt.hasDerivAt.comp_add_const w ρ
    have g2 : HasDerivAt (fun w => deriv b (-w + ρ)) (deriv (deriv b) (-w + ρ) * -1) w :=
      HasDerivAt.comp (h₂ := deriv b) (h := fun w => -w + ρ) w h2.differentiableAt.hasDerivAt ((hasDerivAt_neg w).add_const ρ)
    rw [h0, show deriv (fun w => deriv b (w + ρ) + deriv b (-w + ρ)) w = _ from (g1.add g2).deriv, h3, h4]
    simp only [hh]
    ring
  have hQ : AnalyticAt ℂ (fun w => 2 * (b (w + ρ) ^ 2 + b (w + ρ) * b (-w + ρ) + b (-w + ρ) ^ 2) - K) 0 :=
    (analyticAt_const.mul (((f1.pow 2).add (f1.mul f2)).add (f2.pow 2))).sub analyticAt_const
  have h0 : h 0 = 0 := by simp [hh]
  have h0' : deriv h 0 = 0 := by rw [hd1.self_of_nhds]; simp [hd]
  have o1 : analyticOrderAt (deriv h) 0 + 1 = analyticOrderAt h 0 := by simpa [h0] using han.analyticOrderAt_deriv_add_one
  have o2 : analyticOrderAt (deriv (deriv h)) 0 + 1 = analyticOrderAt (deriv h) 0 := by
    simpa [h0'] using han.deriv.analyticOrderAt_deriv_add_one
  have o3 := analyticOrderAt_congr hd2
  rw [show (fun w => h w * (2 * (b (w + ρ) ^ 2 + b (w + ρ) * b (-w + ρ) + b (-w + ρ) ^ 2) - K)) =
    h * fun w => 2 * (b (w + ρ) ^ 2 + b (w + ρ) * b (-w + ρ) + b (-w + ρ) ^ 2) - K from rfl, analyticOrderAt_mul han hQ] at o3
  have hzero : ∀ᶠ w in 𝓝 0, h w = 0 := by
    refine analyticOrderAt_eq_top.1 ?_
    by_contra hne
    have hd' : analyticOrderAt (deriv (deriv h)) 0 ≠ ⊤ := by
      intro h'; rw [h', top_add] at o2; rw [← o2, top_add] at o1; exact hne o1.symm
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hd'
    have hle : analyticOrderAt h 0 ≤ analyticOrderAt (deriv (deriv h)) 0 := o3 ▸ le_self_add
    rw [← o1, ← o2, ← hn] at hle
    have : n + 1 + 1 ≤ n := by exact_mod_cast hle
    omega
  -- so the two sides agree everywhere
  have hS : Same h fun _ => 0 := by
    refine same_zero (fun x => ?_) (hzero.filter_mono nhdsWithin_le_nhds)
    exact ((hb.mero (x + ρ)).comp_analyticAt (f := b) (g := fun w => w + ρ) (by fun_prop)).sub
      ((hb.mero (-x + ρ)).comp_analyticAt (f := b) (g := fun w => -w + ρ) (by fun_prop))
  have hS' := hS.add ρ
  intro x
  filter_upwards [hS' x, hb.odd x] with z h1 h2
  have h3 : b (z + ρ + ρ) = b (-(z + ρ) + ρ) := sub_eq_zero.1 h1
  rw [show z + 2 * ρ = z + ρ + ρ by ring, h3, show -(z + ρ) + ρ = -z by ring, h2]
  ring

/-- **The universe that recollapses.** For `K > 2`: `b` is analytic along ordinary time, grows from the bang to a largest size `α`, the first zero of
`x⁴ − K x² + 1`, at the time `ρ = ∫₀^α dx/√(x⁴ − K x² + 1)`, and after `2ρ` it is on the other sheet. -/
theorem turn (hb : IsAeon K b) (hn : ∀ x v, Tendsto b (𝓝[≠] x) (𝓝 v) → AnalyticAt ℂ b x) (hK : 2 < K) :
    ∃ ρ α : ℝ, 0 < ρ ∧ 0 < α ∧ (∀ t ∈ Ioc 0 ρ, AnalyticAt ℂ b (t : ℝ) ∧ 0 < (b (t : ℝ)).re) ∧ α ^ 4 - K * α ^ 2 + 1 = 0 ∧
      (∀ x ∈ Ico 0 α, 0 < x ^ 4 - K * x ^ 2 + 1) ∧ Shift b (-1) (2 * (ρ : ℂ)) ∧ ∫ x in (0 : ℝ)..α, clock K x = ρ ∧
      b ρ = α ∧ deriv b ρ = 0 := by
  have han : ∀ t : ℝ, AnalyticAt ℂ b t := fun t => by
    rcases limit_or_pole (hb.mero t) with ⟨v, hv⟩ | hp
    · exact hn _ v hv
    · linarith [hb.le_two_of_pole hp]
  set u : ℝ → ℝ := fun s => (b s).re with hu
  set v : ℝ → ℝ := fun s => (deriv b s).re with hv
  have hd : ∀ s, HasDerivAt u (v s) s := fun s => (hb.real_at (han s)).2.2.2
  have hq : ∀ s, v s ^ 2 = u s ^ 4 - K * u s ^ 2 + 1 := fun s => (hb.real_at (han s)).2.2.1
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun s =>
    continuous_re.continuousAt.comp ((han s).deriv.continuousAt.comp (f := fun s : ℝ => (s : ℂ)) continuous_ofReal.continuousAt)
  have huc : Continuous u := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hu0 : u 0 = 0 := by simp [hu, hb.bang]
  have hv0 : v 0 = 1 := by simp [hv, hb.rate]
  -- the universe turns
  have hK4 : K ^ 2 ≠ 4 := by nlinarith
  obtain ⟨t₀, ht₀⟩ := (hb.swap_real_iff (hb.exists_swap (by exact_mod_cast hK4)) hK4).2 hK
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ v c = 0 := by
    have ht0 : t₀ ≠ 0 := by
      rintro rfl
      refine hb.not_one_and_neg (ω := 0) (fun x => Eventually.of_forall fun z => by simp) (by simpa using ht₀)
    have hz : ∀ t : ℝ, Shift b (-1) t → u t = 0 := fun t ht => by
      have h1 := tendsto_nhds_unique ((han t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hb.zero_of_shift ht)
      simp [hu, h1]
    have hab : Shift b (-1) ((|t₀| : ℝ) : ℂ) := by
      rcases abs_choice t₀ with h | h <;> rw [h]
      · exact ht₀
      · push_cast; exact ht₀.neg (by norm_num)
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_zero (abs_pos.2 ht0) huc.continuousOn (by rw [hu0, hz _ hab]) fun s _ => hd s
    exact ⟨c, hc.1, hc'⟩
  set R : Set ℝ := {t | 0 ≤ t ∧ v t = 0} with hR
  have hRc : IsClosed R := isClosed_Ici.inter (isClosed_singleton.preimage hvc)
  have hRb : BddBelow R := ⟨0, fun t ht => ht.1⟩
  set ρ := sInf R with hρ
  have hρR : ρ ∈ R := hRc.csInf_mem ⟨c, hc0.le, hc⟩ hRb
  have hρ0 : 0 < ρ := lt_of_le_of_ne hρR.1 fun h => by
    have := hρR.2; rw [← h, hv0] at this; exact one_ne_zero this
  have hne : ∀ s, 0 ≤ s → s < ρ → v s ≠ 0 := fun s h0 h1 h2 => absurd (csInf_le hRb (show s ∈ R from ⟨h0, h2⟩)) (not_le.2 h1)
  have hrun : ∀ t ∈ Ico 0 ρ, _ := fun t ht =>
    hb.clock_run (T := t) (fun s hs => ⟨han s, hne s hs.1 (hs.2.trans_lt ht.2)⟩) (t := t) ⟨ht.1, le_rfl⟩
  have hmono : StrictMonoOn u (Icc 0 ρ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 ρ) huc.continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hd s).deriv]
    exact (hrun s ⟨hs.1.le, hs.2⟩).1
  have h0ρ : (0 : ℝ) ∈ Icc 0 ρ := ⟨le_rfl, hρ0.le⟩
  have hρρ : ρ ∈ Icc 0 ρ := ⟨hρ0.le, le_rfl⟩
  have hα0 : 0 < u ρ := by rw [← hu0]; exact hmono h0ρ hρρ hρ0
  have hquart : ∀ x ∈ Ico 0 (u ρ), 0 < x ^ 4 - K * x ^ 2 + 1 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hρ0.le huc.continuousOn (show x ∈ Icc (u 0) (u ρ) from ⟨by rw [hu0]; exact hx.1, hx.2.le⟩)
    have h1 : t < ρ := lt_of_le_of_ne ht.2 fun h => by rw [h] at hx; exact lt_irrefl _ hx.2
    rw [← hq t]
    exact pow_pos (hrun t ⟨ht.1, h1⟩).1 2
  have hdρ : deriv b ρ = 0 := by
    rw [← (hb.real_at (han ρ)).2.1]
    exact_mod_cast hρR.2
  refine ⟨ρ, u ρ, hρ0, hα0, fun t ht => ⟨han t, ?_⟩, ?_, hquart, hb.swap_of_turn (han ρ) hdρ, ?_, (hb.real_at (han ρ)).1.symm, hdρ⟩
  · show 0 < u t
    rw [← hu0]; exact hmono h0ρ ⟨ht.1.le, ht.2⟩ ht.1
  · rw [← hq ρ, hρR.2]; norm_num
  · -- the time to the largest size, as a limit from below
    set τ : ℕ → ℝ := fun n => ρ - ρ / (n + 2) with hτ
    have hτm : ∀ n, τ n ∈ Ico 0 ρ := fun n => by
      have h1 : (0 : ℝ) < n + 2 := by positivity
      have h2 : ρ / (n + 2) ≤ ρ := div_le_self hρ0.le (by linarith)
      exact ⟨by simp only [hτ]; linarith, by simp only [hτ]; linarith [div_pos hρ0 h1]⟩
    have hτl : Tendsto τ atTop (𝓝 ρ) := by
      have h1 : Tendsto (fun n : ℕ => ρ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [hτ] using h1.const_sub ρ
    have hul : Tendsto (fun n => u (τ n)) atTop (𝓝 (u ρ)) := (huc.tendsto ρ).comp hτl
    have hcq : ∀ n, ∀ x ∈ Icc 0 (u (τ n)), 0 < x ^ 4 - K * x ^ 2 + 1 := fun n => (hrun _ (hτm n)).2.2.2.1
    have hint : ∀ n, IntegrableOn (clock K) (Ioc 0 (u (τ n))) := fun n => by
      refine (ContinuousOn.integrableOn_Icc fun x hx => ?_).mono_set Ioc_subset_Icc_self
      exact (continuousAt_clock (hcq n x hx)).continuousWithinAt
    have hI : IntegrableOn (clock K) (Ioc 0 (u ρ)) := by
      refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (I := ρ) hint hul (Eventually.of_forall fun n => ?_)
      have h1 : ∫ x in Ioc 0 (u (τ n)), ‖clock K x‖ = ∫ x in (0 : ℝ)..u (τ n), clock K x := by
        rw [intervalIntegral.integral_of_le (hrun _ (hτm n)).2.1]
        exact setIntegral_congr_fun measurableSet_Ioc fun x _ => Real.norm_of_nonneg (one_div_nonneg.2 (Real.sqrt_nonneg _))
      rw [h1, (hrun _ (hτm n)).2.2.2.2]
      exact (hτm n).2.le
    have hprim := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := u ρ) (f := clock K) (μ := volume)
      (by rw [uIcc_of_le hα0.le, integrableOn_Icc_iff_integrableOn_Ioc]; exact hI)
    rw [uIcc_of_le hα0.le] at hprim
    have h2 : Tendsto (fun n => ∫ x in (0 : ℝ)..u (τ n), clock K x) atTop (𝓝 (∫ x in (0 : ℝ)..u ρ, clock K x)) := by
      refine (hprim (u ρ) ⟨hα0.le, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hul, Eventually.of_forall fun n => ?_⟩)
      exact ⟨(hrun _ (hτm n)).2.1, hmono.monotoneOn ⟨(hτm n).1, (hτm n).2.le⟩ hρρ (hτm n).2.le⟩
    exact tendsto_nhds_unique (h2.congr fun n => (hrun _ (hτm n)).2.2.2.2) hτl

/-! ## 6. The life of a universe -/

/-- The largest size of a universe with `K > 2`: the smaller positive root of `x⁴ − K x² + 1`. -/
def maxSize (K : ℝ) : ℝ := √((K - √(K ^ 2 - 4)) / 2)

/-- **The conformal length of the universe of curvature `K`**: from the bang to infinite size if it never turns, and from the bang to the crunch, twice the
time to its largest size, if it does. -/
def life (K : ℝ) : ℝ := if K < 2 then toInfinity K else 2 * ∫ x in (0 : ℝ)..maxSize K, clock K x

theorem eq_maxSize (hK : 2 < K) {α : ℝ} (hα : 0 < α) (h0 : α ^ 4 - K * α ^ 2 + 1 = 0)
    (hq : ∀ x ∈ Ico 0 α, 0 < x ^ 4 - K * x ^ 2 + 1) : α = maxSize K := by
  have h1 : α ≤ 1 := by
    by_contra h
    have h2 : (1 : ℝ) < α := not_le.1 h
    have h3 := hq 1 ⟨zero_le_one, h2⟩
    norm_num at h3
    linarith
  have h2 : α ^ 2 ≤ 1 := pow_le_one₀ hα.le h1
  have h3 : √(K ^ 2 - 4) = K - 2 * α ^ 2 := by
    rw [show K ^ 2 - 4 = (K - 2 * α ^ 2) ^ 2 by linear_combination (-4 : ℝ) * h0]
    exact Real.sqrt_sq (by linarith)
  rw [maxSize, h3, show (K - (K - 2 * α ^ 2)) / 2 = α ^ 2 by ring, Real.sqrt_sq hα.le]

/-- The real shifts of every universe off the two static ones. -/
theorem real_shifts (hb : IsAeon K b) (hK : K ^ 2 ≠ 4) :
    0 < life K ∧ (∀ t : ℝ, Shift b 1 t ↔ ∃ n : ℤ, t = n * (2 * life K)) ∧ (2 < K → Shift b (-1) (life K)) := by
  rcases lt_or_ge K 2 with h | h
  · obtain ⟨c, hc, -, hn⟩ := hb.exists_normal
    have hl : life K = toInfinity K := if_pos h
    rw [hl]
    exact ⟨(hc.end_of_time hn h).1, fun t => (hb.real_glued_of_lt h t).2, fun h' => absurd h (not_lt.2 h'.le)⟩
  · have h' : 2 < K := lt_of_le_of_ne h fun e => hK (by rw [← e]; norm_num)
    obtain ⟨c, hc, hbc, hn⟩ := hb.exists_normal
    obtain ⟨ρ, α, hρ, hα, hin, h0, hq, hsw, hint, -, -⟩ := hc.turn hn h'
    have hl : life K = 2 * ρ := by rw [life, if_neg (not_lt.2 h), ← eq_maxSize h' hα h0 hq, hint]
    have hs : Shift b (-1) ((2 * ρ : ℝ) : ℂ) := by push_cast; exact hsw.congr hbc.symm
    have h1 : Shift b 1 ((2 * (2 * ρ) : ℝ) : ℂ) := by
      have := hs.add hs
      rw [show (-1 : ℂ) * -1 = 1 by norm_num, ← ofReal_add, ← two_mul] at this
      exact this
    have hG := real_glued_of_gap hρ (Or.inr (by push_cast; exact hsw)) (a := c) (fun t ht h2 => by
      obtain ⟨ε, -, hsh⟩ := mem_glued_iff.1 h2
      obtain ⟨h5, h6⟩ := hin t ht
      rw [tendsto_nhds_unique (h5.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hc.zero_of_shift hsh)] at h6
      simp at h6)
    rw [hl]
    refine ⟨by linarith, fun t => ⟨fun ht => ?_, ?_⟩, fun _ => hs⟩
    · obtain ⟨n, hn'⟩ := (hG t).1 (Or.inl (ht.congr hbc))
      rcases Int.even_or_odd' n with ⟨m, hm | hm⟩
      · exact ⟨m, by rw [hn', hm]; push_cast; ring⟩
      · exfalso
        have h2 := (shift_one_mul h1 m).add hs
        rw [one_mul] at h2
        refine hb.not_one_and_neg ht ?_
        convert h2 using 1
        rw [hn', hm]; push_cast; ring
    · rintro ⟨n, rfl⟩
      have := shift_one_mul h1 n
      push_cast at this ⊢
      exact this

/-- **The loop of ordinary time is twice the conformal length of the universe**: the real periods of the scale factor are the multiples of `2 · life K`. -/
theorem real_period_iff (hb : IsAeon K b) (hK : K ^ 2 ≠ 4) (t : ℝ) : Shift b 1 t ↔ ∃ n : ℤ, t = n * (2 * life K) := (hb.real_shifts hK).2.1 t

theorem shift_rot_iff {ε : ℂ} {t : ℝ} : Shift (fun z => -I * b (I * z)) ε t ↔ Shift b ε ((t : ℂ) * I) := by
  refine ⟨fun h => ?_, shift_rot⟩
  have h1 := Same.comp h (φ := fun z => -I * z) (continuous_const.mul continuous_id) (mul_right_injective₀ (neg_ne_zero.2 I_ne_zero))
  intro x
  filter_upwards [h1 x] with z hz
  have e1 : I * (-I * z + (t : ℂ)) = z + (t : ℂ) * I := by linear_combination (-z) * I_sq
  have e2 : I * (-I * z) = z := by linear_combination (-z) * I_sq
  rw [e1, e2] at hz
  exact mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (hz.trans (by ring))

/-- **The loop of imaginary time is twice the conformal length of the universe of opposite curvature.** -/
theorem imag_shifts (hb : IsAeon K b) (hK : K ^ 2 ≠ 4) :
    0 < life (-K) ∧ (∀ t : ℝ, Shift b 1 ((t : ℂ) * I) ↔ ∃ n : ℤ, t = n * (2 * life (-K))) ∧ (K < -2 → Shift b (-1) ((life (-K) : ℂ) * I)) := by
  have hr : IsAeon ((-K : ℝ) : ℂ) fun z => -I * b (I * z) := by push_cast; exact hb.rot
  obtain ⟨h1, h2, h3⟩ := hr.real_shifts (by rwa [neg_sq])
  exact ⟨h1, fun t => shift_rot_iff.symm.trans (h2 t), fun h => shift_rot_iff.1 (h3 (by linarith))⟩

/-- **The periods of the universe.** For every `K` with `K² ≠ 4` the periods of the scale factor over complex time are the rectangle lattice with sides
`2 · life K` in ordinary and `2 · life (−K)` in imaginary time. -/
theorem period_iff (hb : IsAeon K b) (hK : K ^ 2 ≠ 4) (ω : ℂ) :
    Shift b 1 ω ↔ ∃ m n : ℤ, ω = m * (2 * life K : ℝ) + n * (2 * life (-K) : ℝ) * I := by
  obtain ⟨hl, hre, hswr⟩ := hb.real_shifts hK
  obtain ⟨hl', him, hswi⟩ := hb.imag_shifts hK
  constructor
  · intro h
    have hc := hb.shift_conj (Or.inl rfl) h
    -- twice each part is a period
    obtain ⟨m, hm⟩ := (hre (2 * ω.re)).1 (by
      have h1 := h.add hc
      rwa [one_mul, show ω + (starRingEnd ℂ) ω = ((2 * ω.re : ℝ) : ℂ) by apply Complex.ext <;> simp [two_mul]] at h1)
    obtain ⟨n, hn⟩ := (him (2 * ω.im)).1 (by
      have h1 := h.add (hc.neg (by norm_num))
      rwa [one_mul, show ω + -((starRingEnd ℂ) ω) = ((2 * ω.im : ℝ) : ℂ) * I by apply Complex.ext <;> simp [two_mul]] at h1)
    have hm' : ω.re = m * life K := by linarith
    have hn' : ω.im = n * life (-K) := by linarith
    have hnotR : ¬ Shift b 1 (life K) := fun h1 => by
      obtain ⟨k, hk⟩ := (hre _).1 h1
      have h2 : (1 : ℝ) = 2 * k := by
        have : life K * 1 = life K * (2 * k) := by linarith
        exact mul_left_cancel₀ hl.ne' this
      have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
      omega
    have hnotI : ¬ Shift b 1 ((life (-K) : ℂ) * I) := fun h1 => by
      obtain ⟨k, hk⟩ := (him _).1 h1
      have h2 : (1 : ℝ) = 2 * k := by
        have : life (-K) * 1 = life (-K) * (2 * k) := by linarith
        exact mul_left_cancel₀ hl'.ne' this
      have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
      omega
    have pR : ∀ k : ℤ, Shift b 1 ((k * (2 * life K) : ℝ) : ℂ) := fun k => (hre _).2 ⟨k, rfl⟩
    have pI : ∀ k : ℤ, Shift b 1 (((k * (2 * life (-K)) : ℝ) : ℂ) * I) := fun k => (him _).2 ⟨k, rfl⟩
    have hω : ω = ((m * life K : ℝ) : ℂ) + ((n * life (-K) : ℝ) : ℂ) * I := by rw [← hm', ← hn', re_add_im]
    rcases Int.even_or_odd' m with ⟨m', rfl | rfl⟩ <;> rcases Int.even_or_odd' n with ⟨n', rfl | rfl⟩
    · refine ⟨m', n', ?_⟩
      rw [hω]; push_cast; ring
    · refine absurd ?_ hnotI
      have h1 := (h.add ((pR m').neg (by norm_num))).add ((pI n').neg (by norm_num))
      rw [one_mul, one_mul] at h1
      convert h1 using 1
      rw [hω]; push_cast; ring
    · refine absurd ?_ hnotR
      have h1 := (h.add ((pR m').neg (by norm_num))).add ((pI n').neg (by norm_num))
      rw [one_mul, one_mul] at h1
      convert h1 using 1
      rw [hω]; push_cast; ring
    · -- half a loop along each time is not a period
      exfalso
      have h0 : Shift b 1 ((life K : ℂ) + (life (-K) : ℂ) * I) := by
        have h1 := (h.add ((pR m').neg (by norm_num))).add ((pI n').neg (by norm_num))
        rw [one_mul, one_mul] at h1
        convert h1 using 1
        rw [hω]; push_cast; ring
      rcases lt_or_gt_of_ne hK with h4 | h4
      · -- it is the swap
        obtain ⟨p, q, k1, k2, k3, k4, k5⟩ := hb.half_loops (hb.exists_swap (by exact_mod_cast hK)) h4
        obtain ⟨i, hi⟩ := (hre (2 * p)).1 (by push_cast; exact k2)
        obtain ⟨j, hj⟩ := (him (2 * q)).1 (by push_cast; rw [mul_assoc]; exact k3)
        have hp : p = i * life K := by linarith
        have hq : q = j * life (-K) := by linarith
        rcases Int.even_or_odd' i with ⟨i', rfl | rfl⟩
        · refine k4 (Or.inl ?_)
          have := pR i'
          convert this using 1
          rw [hp]; push_cast; ring
        rcases Int.even_or_odd' j with ⟨j', rfl | rfl⟩
        · refine k5 (Or.inl ?_)
          have := pI j'
          convert this using 1
          rw [hq]; push_cast; ring
        have h5 := (h0.add (pR i')).add (pI j')
        rw [one_mul, one_mul] at h5
        refine hb.not_one_and_neg h5 ?_
        convert k1 using 1
        rw [hp, hq]; push_cast; ring
      · rcases lt_or_ge K 0 with h5 | h5
        · -- `K < −2`: imaginary time alone performs the swap
          have h6 : K < -2 := by nlinarith
          have h7 := (hswi h6).neg (by norm_num)
          have h8 := h0.add h7
          rw [add_neg_cancel_right] at h8
          have h9 : ((life K : ℝ) : ℂ) ∈ glued b := Or.inr (by simpa using h8)
          obtain ⟨k, hk⟩ := (hb.real_glued_of_lt (by linarith) _).1.1 h9
          exact hnotR ((hre _).2 ⟨k, by rw [life, if_pos (by linarith : K < 2)] at hk ⊢; exact hk⟩)
        · -- `K > 2`: ordinary time alone performs the swap
          have h6 : 2 < K := by nlinarith
          have h7 := (hswr h6).neg (by norm_num)
          have h8 := h0.add h7
          rw [show (life K : ℂ) + (life (-K) : ℂ) * I + -(life K : ℂ) = (life (-K) : ℂ) * I by ring] at h8
          have hr : IsAeon ((-K : ℝ) : ℂ) fun z => -I * b (I * z) := by push_cast; exact hb.rot
          have h9 : ((life (-K) : ℝ) : ℂ) ∈ glued fun z => -I * b (I * z) := Or.inr (shift_rot_iff.2 (by simpa using h8))
          obtain ⟨k, hk⟩ := (hr.real_glued_of_lt (by linarith) _).1.1 h9
          exact hnotI ((him _).2 ⟨k, by rw [life, if_pos (by linarith : -K < 2)] at hk ⊢; exact hk⟩)
  · rintro ⟨m, n, rfl⟩
    have h1 : Shift b 1 (((m * (2 * life K) : ℝ)) : ℂ) := (hre _).2 ⟨m, rfl⟩
    have h2 : Shift b 1 (((n * (2 * life (-K)) : ℝ) : ℂ) * I) := (him _).2 ⟨n, rfl⟩
    have h3 := h1.add h2
    rw [one_mul] at h3
    convert h3 using 1
    push_cast; ring

end IsAeon

end RH.TwistedTime
