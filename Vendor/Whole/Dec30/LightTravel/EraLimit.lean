import Vendor.Whole.Dec30.LightTravel.LightTravel
import Vendor.Whole.Dec30.LightTravel.EraAverage

/-!
# The light of an era is the light of vacuum universes with a far third wall

`EraAverage.lean` averages `eraLight p q c w = e^(p + q)/A`. Here that number is obtained from solutions of Einstein's vacuum equations.

* `Start β u b`: the vacuum Bianchi IX universe `b` on `t < 0` that starts, at `t = 0`, from the logarithms `β` of its sides with the velocities
  `u` (`exists_mixmaster`).
* `Start.rate_near`: over a time `T` into the past the logarithm of the rate of light is the straight line `β₀ + β₁ + a t`, up to an error that
  the third wall `e^(2β₂)` controls (`Flow.pair_accel`).
* **`travel_tendsto`**: as the third wall goes away, `β₂ → −∞`, the angle light covers in the time `T` tends to that of the straight line.
* **`era_light`**: for two sides `e^p ≠ e^q`, a rate `c > 0` and a direction `w` there are vacuum universes with a third side tending to `0` whose
  light over the time `T` tends to `eraPart p q c w T`, and this tends to `eraLight p q c w` as `T → ∞`.

**Triviality check.** The universes have all three walls, and exist by the constraint (`era_light` constructs them). The order of the limits is
the wall first, then the time: for one universe with a third wall the era ends, and the light after its end is not counted here. The limit is
taken for each direction `w` by itself, with no rate that is uniform in `w`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightTravel

open RH.GravityLaw RH.GravityLaw.BianchiNine
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (exp log)
open Filter Set MeasureTheory
open scoped BigOperators Topology

/-! ## 1. A vacuum universe from its data -/

/-- The vacuum universe on `t < 0` that starts at `t = 0` from the logarithms `β` of the sides with the velocities `u`. -/
structure Start (β u : Fin 3 → ℝ) (b : Fin 3 → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ 2 (b i) (Iio 0)
  mix : IsMixmaster b (Iio 0)
  flow : Flow b (fun i => deriv (b i)) 0
  side : ∀ i, Tendsto (b i) (𝓝[<] 0) (𝓝 (β i))
  speed : ∀ i, Tendsto (deriv (b i)) (𝓝[<] 0) (𝓝 (u i))

theorem exists_start {β u : Fin 3 → ℝ} (hc : dewitt u + wallPot β = 0) (hs : 0 < ∑ i, u i) : ∃ b, Start β u b := by
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := exists_mixmaster hc hs
  exact ⟨b, h1, h2, IsMixmaster.flow h1 h2 h3, h4, h5⟩

theorem Start.vacuum {β u : Fin 3 → ℝ} {b : Fin 3 → ℝ → ℝ} (h : Start β u b) : IsVacuum (mixmasterMetric b) (eulerSlab (Iio 0)) :=
  (bianchiNine_gauge_isVacuum_iff isOpen_Iio h.smooth).2 h.mix

/-- A function whose derivative is at most `C` stays within `C |t|` of its limit at `0`. -/
theorem bound_from_zero {f f' : ℝ → ℝ} {a T C : ℝ} (hf : ∀ r < 0, HasDerivAt f (f' r) r) (hl : Tendsto f (𝓝[<] 0) (𝓝 a))
    (hb : ∀ r, -T ≤ r → r < 0 → |f' r| ≤ C) {t : ℝ} (hT : -T ≤ t) (ht : t < 0) : |f t - a| ≤ C * -t := by
  have hlin : Tendsto (fun r : ℝ => C * r) (𝓝[<] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => C * r) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have d : ∀ r < 0, HasDerivAt (fun r : ℝ => C * r) C r := fun r _ => by simpa using (hasDerivAt_id' r).const_mul C
  have h1 : C * t - f t ≤ 0 - a := by
    refine ge_of_tendsto (hlin.sub hl) ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with r hr
    exact mono_of_deriv (f := fun r => C * r - f r) (fun x hx => (d x hx).fun_sub (hf x hx)) hr.1.le hr.2
      fun x hx => by linarith [(abs_le.1 (hb x (hT.trans hx.1.le) (hx.2.trans hr.2))).2]
  have h2 : C * t + f t ≤ 0 + a := by
    refine ge_of_tendsto (hlin.add hl) ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with r hr
    exact mono_of_deriv (f := fun r => C * r + f r) (fun x hx => (d x hx).fun_add (hf x hx)) hr.1.le hr.2
      fun x hx => by linarith [(abs_le.1 (hb x (hT.trans hx.1.le) (hx.2.trans hr.2))).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A bound on the velocities at all earlier times. -/
def speedBound (β u : Fin 3 → ℝ) : ℝ := (∑ i, u i) ^ 2 + 9 / 4 * exp (4 / 3 * ∑ i, β i) + 1

/-- A bound on the drift of the sum of the first two velocities during the time `T`; the third wall is a factor. -/
def wallBound (β : Fin 3 → ℝ) (K T : ℝ) : ℝ :=
  exp (2 * β 2 + 2 * (K * T)) * (exp (2 * β 0 + 2 * (K * T)) + exp (2 * β 1 + 2 * (K * T)) + exp (2 * β 2 + 2 * (K * T)))

theorem speedBound_pos (β u : Fin 3 → ℝ) : 0 < speedBound β u := by unfold speedBound; positivity

section

variable {β u : Fin 3 → ℝ} {b : Fin 3 → ℝ → ℝ} (h : Start β u b)

include h

theorem Start.speed_le {t : ℝ} (ht : t < 0) (i : Fin 3) : |deriv (b i) t| ≤ speedBound β u := by
  have cP : Tendsto (expan fun i => deriv (b i)) (𝓝[<] 0) (𝓝 (∑ i, u i)) := by
    rw [Fin.sum_univ_three]
    exact ((h.speed 0).add (h.speed 1)).add (h.speed 2)
  have cS : Tendsto (sumB b) (𝓝[<] 0) (𝓝 (∑ i, β i)) := by
    rw [Fin.sum_univ_three]
    exact ((h.side 0).add (h.side 1)).add (h.side 2)
  have h1 : expan (fun i => deriv (b i)) t ^ 2 + 9 / 4 * exp (4 / 3 * sumB b t) ≤
      (∑ i, u i) ^ 2 + 9 / 4 * exp (4 / 3 * ∑ i, β i) := by
    refine ge_of_tendsto ((cP.pow 2).add (((Real.continuous_exp.tendsto _).comp (cS.const_mul (4 / 3))).const_mul (9 / 4))) ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with r hr using h.flow.energy_mono hr.1.le hr.2
  have h2 := h.flow.sum_sq ht
  have h3 := pot_ge b t
  have h4 := (Real.exp_pos (4 / 3 * sumB b t)).le
  have hK := speedBound_pos β u
  have hN : speedBound β u - 1 = (∑ i, u i) ^ 2 + 9 / 4 * exp (4 / 3 * ∑ i, β i) := by unfold speedBound; ring
  have hN0 : 0 ≤ speedBound β u - 1 := by rw [hN]; positivity
  have h5 : deriv (b i) t ^ 2 ≤ speedBound β u - 1 := by
    rw [hN]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith [sq_nonneg (deriv (b 0) t), sq_nonneg (deriv (b 1) t), sq_nonneg (deriv (b 2) t)]
  exact abs_le_of_sq_le_sq (by nlinarith) hK.le

/-- **The rate of light is nearly the exponential of a straight line** while the third wall is far. -/
theorem Start.rate_near {T a t : ℝ} (hT : -T ≤ t) (ht : t < 0) :
    |sumB b t - b 2 t - a * t - (β 0 + β 1)| ≤ (wallBound β (speedBound β u) T * T + |u 0 + u 1 - a|) * T := by
  have hT0 : 0 < T := by linarith
  set K := speedBound β u with hK
  have hK0 : 0 < K := speedBound_pos β u
  have he : ∀ r, -T ≤ r → r < 0 → ∀ i, exp (2 * b i r) ≤ exp (2 * β i + 2 * (K * T)) := fun r h1 h2 i => by
    have h3 := (abs_le.1 (bound_from_zero (T := T) (h.flow.d1 · · i) (h.side i) (fun x _ hx => h.speed_le hx i) h1 h2)).2
    have h4 : K * -r ≤ K * T := mul_le_mul_of_nonneg_left (by linarith) hK0.le
    exact Real.exp_le_exp.2 (by linarith)
  have hW0 : 0 ≤ wallBound β K T := by unfold wallBound; positivity
  have hlim : Tendsto (fun r => expan (fun i => deriv (b i)) r - deriv (b 2) r) (𝓝[<] 0) (𝓝 (u 0 + u 1)) := by
    have := (((h.speed 0).add (h.speed 1)).add (h.speed 2)).sub (h.speed 2)
    rwa [show u 0 + u 1 + u 2 - u 2 = u 0 + u 1 by ring] at this
  have hA : ∀ r, -T ≤ r → r < 0 → |expan (fun i => deriv (b i)) r - deriv (b 2) r - (u 0 + u 1)| ≤ wallBound β K T * T := fun r h1 h2 => by
    refine (bound_from_zero (T := T) (fun x hx => h.flow.pair_accel hx 2) hlim (fun x g1 g2 => ?_) h1 h2).trans
      (mul_le_mul_of_nonneg_left (by linarith) hW0)
    have e0 := he x g1 g2 0
    have e1 := he x g1 g2 1
    have e2 := he x g1 g2 2
    have p0 := Real.exp_pos (2 * b 0 x)
    have p1 := Real.exp_pos (2 * b 1 x)
    have p2 := Real.exp_pos (2 * b 2 x)
    rw [abs_mul, abs_of_pos p2]
    exact mul_le_mul e2 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (Real.exp_pos _).le
  have hlim2 : Tendsto (fun r => sumB b r - b 2 r - a * r) (𝓝[<] 0) (𝓝 (β 0 + β 1)) := by
    have hl : Tendsto (fun r : ℝ => a * r) (𝓝[<] 0) (𝓝 (a * 0)) := (tendsto_id.const_mul a).mono_left nhdsWithin_le_nhds
    have := ((((h.side 0).add (h.side 1)).add (h.side 2)).sub (h.side 2)).sub hl
    rwa [show β 0 + β 1 + β 2 - β 2 - a * 0 = β 0 + β 1 by ring] at this
  refine (bound_from_zero (T := T) (fun x hx => ((h.flow.hasDerivAt_sumB hx).fun_sub (h.flow.d1 x hx 2)).fun_sub
    (by simpa using (hasDerivAt_id' x).const_mul a)) hlim2 (fun x g1 g2 => ?_) hT ht).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have := hA x g1 g2
  calc |expan (fun i => deriv (b i)) x - deriv (b 2) x - a|
      = |(expan (fun i => deriv (b i)) x - deriv (b 2) x - (u 0 + u 1)) + (u 0 + u 1 - a)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- The angle light covers in the time `T`, between two multiples of that of the straight line. -/
theorem Start.travel_near {T : ℝ} (hT : 0 ≤ T) (a : ℝ) :
    exp (-((wallBound β (speedBound β u) T * T + |u 0 + u 1 - a|) * T)) * (∫ t in (-T)..0, exp (β 0 + β 1 + a * t)) ≤ travel b 2 (-T) 0 ∧
      travel b 2 (-T) 0 ≤ exp ((wallBound β (speedBound β u) T * T + |u 0 + u 1 - a|) * T) * ∫ t in (-T)..0, exp (β 0 + β 1 + a * t) := by
  set H := (wallBound β (speedBound β u) T * T + |u 0 + u 1 - a|) * T with hH
  have hle : -T ≤ 0 := by linarith
  have hb : ∀ t ∈ Ioo (-T) 0, exp (-H) * exp (β 0 + β 1 + a * t) ≤ lightRate b 2 t ∧ lightRate b 2 t ≤ exp H * exp (β 0 + β 1 + a * t) :=
    fun t ht => by
      have h1 := abs_le.1 (h.rate_near (a := a) ht.1.le ht.2)
      rw [← Real.exp_add, ← Real.exp_add]
      exact ⟨Real.exp_le_exp.2 (by linarith [h1.1]), Real.exp_le_exp.2 (by linarith [h1.2])⟩
  have ig : ∀ k : ℝ, IntervalIntegrable (fun t : ℝ => k * exp (β 0 + β 1 + a * t)) volume (-T) 0 := fun k =>
    (by fun_prop : Continuous fun t : ℝ => k * exp (β 0 + β 1 + a * t)).intervalIntegrable _ _
  have il : IntervalIntegrable (lightRate b 2) volume (-T) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
    refine Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).1 (ig (exp H)))
      (((continuousOn_lightRate h.flow 2).mono fun t ht => ht.2).aestronglyMeasurable measurableSet_Ioo) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (lightRate_pos b 2 t)]
    exact (hb t ht).2
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on_of_le_Ioo hle (ig _) il fun t ht => (hb t ht).1,
    intervalIntegral.integral_mono_on_of_le_Ioo hle il (ig _) fun t ht => (hb t ht).2⟩

end

/-! ## 2. The third wall goes away -/

/-- **As the third wall goes away the light is that of a straight line.** -/
theorem travel_tendsto {p q A S : ℝ} {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) {u : ℕ → Fin 3 → ℝ}
    (hS : Tendsto (fun n => ∑ i, u n i) atTop (𝓝 S)) (hA : Tendsto (fun n => u n 0 + u n 1) atTop (𝓝 A))
    {b : ℕ → Fin 3 → ℝ → ℝ} (h : ∀ n, Start ![p, q, -m n] (u n) (b n)) {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n => travel (b n) 2 (-T) 0) atTop (𝓝 (∫ t in (-T)..0, exp (p + q + A * t))) := by
  have hneg : Tendsto (fun n => -m n) atTop atBot := tendsto_neg_atTop_atBot.comp hm
  have hK : Tendsto (fun n => speedBound ![p, q, -m n] (u n)) atTop (𝓝 (S ^ 2 + 9 / 4 * 0 + 1)) := by
    have e : ∀ n, speedBound ![p, q, -m n] (u n) = (∑ i, u n i) ^ 2 + 9 / 4 * exp (4 / 3 * (p + q + -m n)) + 1 := fun n => by
      rw [speedBound, Fin.sum_univ_three (f := (![p, q, -m n] : Fin 3 → ℝ))]; rfl
    simp only [e]
    have h1 : Tendsto (fun n => 4 / 3 * (p + q + -m n)) atTop atBot :=
      (tendsto_atBot_add_const_left _ (p + q) hneg).const_mul_atBot (by norm_num)
    exact ((hS.pow 2).add ((Real.tendsto_exp_atBot.comp h1).const_mul (9 / 4))).add_const 1
  set κ := S ^ 2 + 9 / 4 * 0 + 1 with hκ
  have hKT := (hK.mul_const T).const_mul 2
  have hW : Tendsto (fun n => wallBound ![p, q, -m n] (speedBound ![p, q, -m n] (u n)) T) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => exp (2 * -m n + 2 * (speedBound ![p, q, -m n] (u n) * T))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((hneg.const_mul_atBot (by norm_num : (0 : ℝ) < 2)).atBot_add hKT)
    have h0 : ∀ r : ℝ, Tendsto (fun n => exp (2 * r + 2 * (speedBound ![p, q, -m n] (u n) * T))) atTop (𝓝 (exp (2 * r + 2 * (κ * T)))) :=
      fun r => (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.add hKT)
    have := h2.mul (((h0 p).add (h0 q)).add h2)
    rw [zero_mul] at this
    exact this
  have hH : Tendsto (fun n => (wallBound ![p, q, -m n] (speedBound ![p, q, -m n] (u n)) T * T + |u n 0 + u n 1 - A|) * T) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => |u n 0 + u n 1 - A|) atTop (𝓝 0) := by
      have := (hA.sub_const A).abs
      rwa [sub_self, abs_zero] at this
    have := ((hW.mul_const T).add h3).mul_const T
    rwa [zero_mul, zero_add, zero_mul] at this
  have hlo := (((Real.continuous_exp.tendsto _).comp hH.neg).mul_const (∫ t in (-T)..0, exp (p + q + A * t)))
  have hhi := (((Real.continuous_exp.tendsto _).comp hH).mul_const (∫ t in (-T)..0, exp (p + q + A * t)))
  rw [neg_zero, Real.exp_zero, one_mul] at hlo
  rw [Real.exp_zero, one_mul] at hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ((h n).travel_near hT A).1) fun n => ((h n).travel_near hT A).2

/-! ## 3. The light of an era -/

/-- The angle light covers in an era during the time `T`, with the third wall absent. -/
def eraPart (p q c w T : ℝ) : ℝ :=
  exp (p + q) * (1 - exp (-(eraSum (exp (2 * p) - exp (2 * q)) c w * T))) / eraSum (exp (2 * p) - exp (2 * q)) c w

theorem integral_line {r a : ℝ} (ha : a ≠ 0) (T : ℝ) : ∫ t in (-T)..0, exp (r + a * t) = exp r * (1 - exp (-(a * T))) / a := by
  have hd : ∀ t ∈ uIcc (-T) 0, HasDerivAt (fun t => exp (r + a * t) / a) (exp (r + a * t)) t := fun t _ => by
    have h1 := ((((hasDerivAt_id' t).const_mul a).const_add r).exp).div_const a
    refine h1.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun t : ℝ => exp (r + a * t)).intervalIntegrable _ _),
    mul_zero, add_zero, show r + a * -T = r + -(a * T) by ring, Real.exp_add]
  ring

theorem eraPart_tendsto {p q c : ℝ} (hpq : p ≠ q) (hc : 0 ≤ c) (w : ℝ) :
    Tendsto (eraPart p q c w) atTop (𝓝 (eraLight p q c w)) := by
  have hD : exp (2 * p) - exp (2 * q) ≠ 0 := fun h0 => hpq (by have := Real.exp_injective (sub_eq_zero.1 h0); linarith)
  have hA := eraSum_pos (w := w) hc hD
  have h1 : Tendsto (fun T => exp (-(eraSum (exp (2 * p) - exp (2 * q)) c w * T))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hA))
  have := ((h1.const_sub 1).const_mul (exp (p + q))).div_const (eraSum (exp (2 * p) - exp (2 * q)) c w)
  rw [sub_zero, mul_one] at this
  exact this

/-- **The light of an era is the light of vacuum universes.** For two different sides `e^p, e^q`, a rate `c > 0` of the third and a difference `w`
of the first two velocities there are vacuum Bianchi IX universes `b n` with these data at `t = 0` and the third side `e^(−m n) → 0`; the angle
their light covers during the time `T` tends to `eraPart p q c w T`; and that tends to `eraLight p q c w` as `T → ∞`. -/
theorem era_light {p q c : ℝ} (hpq : p ≠ q) (hc : 0 < c) (w : ℝ) :
    ∃ (b : ℕ → Fin 3 → ℝ → ℝ) (m : ℕ → ℝ), Tendsto m atTop atTop ∧
      (∀ n, (∀ i, ContDiffOn ℝ 2 (b n i) (Iio 0)) ∧ IsVacuum (mixmasterMetric (b n)) (eulerSlab (Iio 0))) ∧
      (∀ n, Tendsto (b n 0) (𝓝[<] 0) (𝓝 p) ∧ Tendsto (b n 1) (𝓝[<] 0) (𝓝 q) ∧ Tendsto (b n 2) (𝓝[<] 0) (𝓝 (-m n)) ∧
        Tendsto (fun t => deriv (b n 0) t - deriv (b n 1) t) (𝓝[<] 0) (𝓝 w) ∧ Tendsto (deriv (b n 2)) (𝓝[<] 0) (𝓝 c)) ∧
      (∀ T ≥ 0, Tendsto (fun n => travel (b n) 2 (-T) 0) atTop (𝓝 (eraPart p q c w T))) ∧
      Tendsto (eraPart p q c w) atTop (𝓝 (eraLight p q c w)) := by
  have hD : exp (2 * p) - exp (2 * q) ≠ 0 := fun h0 => hpq (by have := Real.exp_injective (sub_eq_zero.1 h0); linarith)
  set D := exp (2 * p) - exp (2 * q) with hDdef
  have hA0 := eraSum_pos (w := w) hc.le hD
  -- the sum of the first two velocities when the third wall is `z`
  set F : ℝ → ℝ := fun z => √(4 * c ^ 2 + w ^ 2 + D ^ 2 + z ^ 2 - 2 * z * (exp (2 * p) + exp (2 * q))) - 2 * c with hF
  have hF0 : F 0 = eraSum D c w := by rw [hF, eraSum]; beta_reduce; congr 2; ring
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hz : Tendsto (fun x : ℝ => exp (2 * -x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.const_mul_atBot (by norm_num : (0 : ℝ) < 2))
  have hFz : Tendsto (fun x : ℝ => F (exp (2 * -x))) atTop (𝓝 (eraSum D c w)) := by
    rw [← hF0]; exact (hFc.tendsto 0).comp hz
  obtain ⟨X, hX⟩ := (hFz.eventually_const_lt hA0).exists_forall_of_atTop
  set m : ℕ → ℝ := fun n => X + n with hmdef
  have hm : Tendsto m atTop atTop := tendsto_atTop_add_const_left _ X tendsto_natCast_atTop_atTop
  have hpos : ∀ n, 0 < F (exp (2 * -m n)) := fun n => hX _ (by rw [hmdef]; beta_reduce; linarith [Nat.cast_nonneg (α := ℝ) n])
  set u : ℕ → Fin 3 → ℝ := fun n => ![(F (exp (2 * -m n)) + w) / 2, (F (exp (2 * -m n)) - w) / 2, c] with hu
  have hsum : ∀ n, ∑ i, u n i = F (exp (2 * -m n)) + c := fun n => by
    rw [Fin.sum_univ_three]
    show (F (exp (2 * -m n)) + w) / 2 + (F (exp (2 * -m n)) - w) / 2 + c = _
    ring
  have hex : ∀ n, ∃ b, Start ![p, q, -m n] (u n) b := fun n => by
    refine exists_start ?_ (by rw [hsum]; linarith [hpos n])
    rw [dewitt_eq, wallPot_eq]
    show -2 * ((F (exp (2 * -m n)) + w) / 2 * ((F (exp (2 * -m n)) - w) / 2) + (F (exp (2 * -m n)) - w) / 2 * c +
      c * ((F (exp (2 * -m n)) + w) / 2)) + (1 / 2 * (exp (2 * p) ^ 2 + exp (2 * q) ^ 2 + exp (2 * -m n) ^ 2) -
        (exp (2 * p) * exp (2 * q) + exp (2 * q) * exp (2 * -m n) + exp (2 * -m n) * exp (2 * p))) = 0
    have h1 := hpos n
    set z := exp (2 * -m n) with hzdef
    set s := √(4 * c ^ 2 + w ^ 2 + D ^ 2 + z ^ 2 - 2 * z * (exp (2 * p) + exp (2 * q))) with hs
    have hFs : F z = s - 2 * c := rfl
    rw [hFs] at h1 ⊢
    have hs2 : s ^ 2 = 4 * c ^ 2 + w ^ 2 + D ^ 2 + z ^ 2 - 2 * z * (exp (2 * p) + exp (2 * q)) :=
      Real.sq_sqrt (Real.sqrt_pos.1 (by linarith : 0 < s)).le
    rw [hDdef] at hs2
    linear_combination (-1 / 2) * hs2
  choose b hb using hex
  have hAlim : Tendsto (fun n => u n 0 + u n 1) atTop (𝓝 (eraSum D c w)) := by
    refine (hFz.comp hm).congr fun n => ?_
    show F (exp (2 * -m n)) = (F (exp (2 * -m n)) + w) / 2 + (F (exp (2 * -m n)) - w) / 2
    ring
  have hSlim : Tendsto (fun n => ∑ i, u n i) atTop (𝓝 (eraSum D c w + c)) := by
    simp only [hsum]; exact (hFz.comp hm).add_const c
  refine ⟨b, m, hm, fun n => ⟨(hb n).smooth, (hb n).vacuum⟩, fun n => ⟨(hb n).side 0, (hb n).side 1, (hb n).side 2, ?_, (hb n).speed 2⟩,
    fun T hT => ?_, eraPart_tendsto hpq hc.le w⟩
  · have := ((hb n).speed 0).sub ((hb n).speed 1)
    rwa [show u n 0 - u n 1 = w by
      show (F (exp (2 * -m n)) + w) / 2 - (F (exp (2 * -m n)) - w) / 2 = w
      ring] at this
  · have := travel_tendsto hm hSlim hAlim hb hT
    rwa [integral_line hA0.ne'] at this

end RH.LightTravel

end
