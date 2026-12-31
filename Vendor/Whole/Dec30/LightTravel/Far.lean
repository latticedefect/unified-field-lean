import Vendor.Whole.Dec30.LightTravel.LightTravel
import Vendor.Whole.Dec25.ColeyProblems.Gravity

/-!
# Universes with three different sides in which light goes as far as one likes

Tom, 2026-12-30: "we should try and solve with all the peices we have".

`LightTravel.lean`: in Taub's universes, two sides equal, light goes round the axis without bound toward the singularity. Brehm's Question 7.1
(arXiv:1606.08058) asks for a universe with three different sides in which it does.

* `datum s`: a line of initial data on the constraint surface, all sides `1`, with the velocities `−¼ + s, −¼ − s, 13/8 − 2s²`. At `s = 0` it
  is a Taub universe; for `0 < s ≤ ½` the three sides differ.
* `Sol s b`: the solution from it (`BianchiNine.exists_mixmaster`), with `|bᵢ'| ≤ 2` and `|bᵢ(t)| ≤ 2|t|` for every `s`.
* `close`: two such solutions stay within `|data| · e^(K L)` of each other for the time `L`, with one `K` for all `s`.
* **`exists_generic_far`**: for every `C` there is a vacuum Bianchi IX universe with no two sides equal (`RH.ColeyProblems.IsGenericIX`) in
  which light covers an angle of at least `C` along the third axis. So no bound on the angle holds for all of them.

**Triviality check.** The angle does not change when the metric is multiplied by a constant, so a large one is not a choice of units. What was
put in: the line of data through a Taub universe.

What is not here: one universe with three different sides in which the angle is infinite, which is the question. For each `C` the universe is
another one, and its light may still cover only a finite angle.
-/

set_option autoImplicit false

-- as in `WallCrossing.lean`: a port in the import chain makes these global instances.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.LightTravel

open RH.GravityLaw RH.GravityLaw.BianchiNine
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (exp log)
open Filter Set MeasureTheory Metric
open scoped BigOperators Topology NNReal

/-! ## 1. A line of data through a Taub universe -/

/-- The velocities `−¼ + s, −¼ − s, 13/8 − 2s²`. -/
def datum (s : ℝ) : Fin 3 → ℝ := ![-(1 / 4) + s, -(1 / 4) - s, 13 / 8 - 2 * s ^ 2]

theorem datum_zero (s : ℝ) : datum s 0 = -(1 / 4) + s := rfl

theorem datum_one (s : ℝ) : datum s 1 = -(1 / 4) - s := rfl

theorem datum_two (s : ℝ) : datum s 2 = 13 / 8 - 2 * s ^ 2 := rfl

theorem datum_constraint (s : ℝ) : dewitt (datum s) + wallPot (0 : Fin 3 → ℝ) = 0 := by
  rw [dewitt_eq, wallPot_eq]
  simp [datum]
  ring

theorem datum_sum (s : ℝ) : ∑ i, datum s i = 9 / 8 - 2 * s ^ 2 := by
  rw [Fin.sum_univ_three]; simp [datum]; ring

/-- A solution on `t < 0` that starts, at `t = 0`, from three sides `1` with the velocities `datum s`. -/
structure Sol (s : ℝ) (b : Fin 3 → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ 2 (b i) (Iio 0)
  mix : IsMixmaster b (Iio 0)
  flow : Flow b (fun i => deriv (b i)) 0
  side : ∀ i, Tendsto (b i) (𝓝[<] 0) (𝓝 0)
  speed : ∀ i, Tendsto (deriv (b i)) (𝓝[<] 0) (𝓝 (datum s i))

theorem exists_sol {s : ℝ} (hs : s ^ 2 ≤ 1 / 4) : ∃ b, Sol s b := by
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := exists_mixmaster (b₀ := 0) (datum_constraint s) (by rw [datum_sum]; linarith)
  exact ⟨b, h1, h2, IsMixmaster.flow h1 h2 h3, h4, h5⟩

/-- Exchanging the first two sides of a solution from the datum at `s = 0` gives one from the same datum. -/
theorem Sol.swap {b : Fin 3 → ℝ → ℝ} (h : Sol 0 b) : Sol 0 fun i => b (Equiv.swap 0 1 i) where
  smooth i := h.smooth _
  mix := mixmaster_relabel _ h.mix
  flow := h.flow.relabel _
  side i := h.side _
  speed i := by
    have e : datum 0 i = datum 0 (Equiv.swap 0 1 i) := by
      fin_cases i
      · show datum 0 0 = datum 0 (Equiv.swap 0 1 0)
        rw [Equiv.swap_apply_left, datum_zero, datum_one]; ring
      · show datum 0 1 = datum 0 (Equiv.swap 0 1 1)
        rw [Equiv.swap_apply_right, datum_zero, datum_one]; ring
      · show datum 0 2 = datum 0 (Equiv.swap 0 1 2)
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    rw [e]; exact h.speed _

section

variable {s : ℝ} {b : Fin 3 → ℝ → ℝ} (h : Sol s b)

include h

/-- **One bound on the velocities for the whole line of data.** -/
theorem Sol.speed_le (hs : s ^ 2 ≤ 1 / 4) {t : ℝ} (ht : t < 0) (i : Fin 3) : |deriv (b i) t| ≤ 2 := by
  have cP : Tendsto (expan fun i => deriv (b i)) (𝓝[<] 0) (𝓝 (9 / 8 - 2 * s ^ 2)) := by
    have := ((h.speed 0).add (h.speed 1)).add (h.speed 2)
    rwa [show datum s 0 + datum s 1 + datum s 2 = 9 / 8 - 2 * s ^ 2 by
      rw [← datum_sum s, Fin.sum_univ_three]] at this
  have cS : Tendsto (sumB b) (𝓝[<] 0) (𝓝 0) := by
    have := ((h.side 0).add (h.side 1)).add (h.side 2)
    rw [add_zero, add_zero] at this
    exact this
  have hlim := (cP.pow 2).add (((Real.continuous_exp.tendsto _).comp (cS.const_mul (4 / 3))).const_mul (9 / 4))
  have h1 : expan (fun i => deriv (b i)) t ^ 2 + 9 / 4 * exp (4 / 3 * sumB b t) ≤
      (9 / 8 - 2 * s ^ 2) ^ 2 + 9 / 4 * exp (4 / 3 * 0) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with r hr using h.flow.energy_mono hr.1.le hr.2
  rw [mul_zero, Real.exp_zero] at h1
  have h2 := h.flow.sum_sq ht
  have h3 := pot_ge b t
  have h4 := (Real.exp_pos (4 / 3 * sumB b t)).le
  have h5 : (9 / 8 - 2 * s ^ 2) ^ 2 ≤ (9 / 8) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [sq_nonneg s]) 2
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    linarith [sq_nonneg (deriv (b 0) t), sq_nonneg (deriv (b 1) t), sq_nonneg (deriv (b 2) t)]

theorem Sol.side_le (hs : s ^ 2 ≤ 1 / 4) {t : ℝ} (ht : t < 0) (i : Fin 3) : |b i t| ≤ 2 * -t := by
  have hlin : Tendsto (fun r : ℝ => 2 * r) (𝓝[<] 0) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have d : ∀ r < 0, HasDerivAt (fun r : ℝ => 2 * r) 2 r := fun r _ => by simpa using (hasDerivAt_id' r).const_mul 2
  have h1 : 2 * t - b i t ≤ 0 - 0 := by
    refine ge_of_tendsto (hlin.sub (h.side i)) ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with r hr
    exact mono_of_deriv (f := fun r => 2 * r - b i r) (fun x hx => (d x hx).fun_sub (h.flow.d1 x hx i)) hr.1.le hr.2
      fun x hx => by linarith [(abs_le.1 (h.speed_le hs (hx.2.trans hr.2) i)).2]
  have h2 : 2 * t + b i t ≤ 0 + 0 := by
    refine ge_of_tendsto (hlin.add (h.side i)) ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with r hr
    exact mono_of_deriv (f := fun r => 2 * r + b i r) (fun x hx => (d x hx).fun_add (h.flow.d1 x hx i)) hr.1.le hr.2
      fun x hx => by linarith [(abs_le.1 (h.speed_le hs (hx.2.trans hr.2) i)).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

/-! ## 2. Solutions from near data stay near -/

/-- The sides and their velocities. -/
def state (b : Fin 3 → ℝ → ℝ) (t : ℝ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) := (fun i => b i t, fun i => deriv (b i) t)

theorem Sol.state_deriv {s : ℝ} {b : Fin 3 → ℝ → ℝ} (h : Sol s b) {t : ℝ} (ht : t < 0) :
    HasDerivAt (state b) (mixField (state b t)) t :=
  (hasDerivAt_pi.2 fun i => h.flow.d1 t ht i).prodMk (hasDerivAt_pi.2 fun i => h.flow.d2 t ht i)

theorem Sol.state_norm {s L : ℝ} {b : Fin 3 → ℝ → ℝ} (h : Sol s b) (hs : s ^ 2 ≤ 1 / 4) {t : ℝ} (ht : t < 0) (hL : -L ≤ t) :
    ‖state b t‖ ≤ 2 * L + 2 := by
  have hL0 : 0 < L := by linarith
  refine max_le ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_) ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_)
  · exact (h.side_le hs ht i).trans (by linarith)
  · exact (h.speed_le hs ht i).trans (by linarith)

theorem Sol.state_tendsto {s : ℝ} {b : Fin 3 → ℝ → ℝ} (h : Sol s b) :
    Tendsto (state b) (𝓝[<] 0) (𝓝 (0, datum s)) :=
  (tendsto_pi_nhds.2 fun i => h.side i).prodMk_nhds (tendsto_pi_nhds.2 fun i => h.speed i)

/-- **Solutions from near data stay near**, with one constant `K` for the whole line of data. -/
theorem close (L : ℝ) : ∃ K : ℝ≥0, ∀ {s r : ℝ} {b c : Fin 3 → ℝ → ℝ}, Sol s b → Sol r c → s ^ 2 ≤ 1 / 4 → r ^ 2 ≤ 1 / 4 →
    ∀ t < 0, -L ≤ t → dist (state b t) (state c t) ≤ dist (datum s) (datum r) * exp (K * L) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, LipschitzOnWith K mixField (closedBall 0 (2 * L + 2)) := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (2 * L + 2)).exists_bound_of_continuousOn
      (contDiff_mixField.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨Real.toNNReal C, (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (contDiff_mixField.differentiable one_ne_zero) x) fun x hx => ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hC x hx).trans (Real.le_coe_toNNReal C)
  refine ⟨K, fun {s r b c} hb hc hs hr t ht hL => ?_⟩
  -- the reversed curves
  have rev : ∀ {s : ℝ} {b : Fin 3 → ℝ → ℝ}, Sol s b → ∀ u : ℝ, 0 < u →
      HasDerivAt (fun u => state b (-u)) (-mixField (state b (-u))) u := fun h u hu => by
    have := (h.state_deriv (t := -u) (by linarith)).scomp u (hasDerivAt_neg u)
    rw [neg_one_smul] at this
    exact this
  have key : ∀ d ∈ Ioo t 0, dist (state b t) (state c t) ≤ dist (state b d) (state c d) * exp (K * L) := fun d hd => by
    have h1 := dist_le_of_trajectories_ODE_of_mem (v := fun _ y => -mixField y) (s := fun _ => closedBall 0 (2 * L + 2))
      (f := fun u => state b (-u)) (g := fun u => state c (-u)) (K := K) (a := -d) (b := -t)
      (δ := dist (state b d) (state c d)) (fun _ _ => hK.neg)
      (fun u hu => (rev hb u (by linarith [hu.1, hd.2])).continuousAt.continuousWithinAt)
      (fun u hu => (rev hb u (by linarith [hu.1, hd.2])).hasDerivWithinAt)
      (fun u hu => by simpa using hb.state_norm hs (t := -u) (by linarith [hu.1, hd.2]) (by linarith [hu.2]))
      (fun u hu => (rev hc u (by linarith [hu.1, hd.2])).continuousAt.continuousWithinAt)
      (fun u hu => (rev hc u (by linarith [hu.1, hd.2])).hasDerivWithinAt)
      (fun u hu => by simpa using hc.state_norm hr (t := -u) (by linarith [hu.1, hd.2]) (by linarith [hu.2]))
      (by simp) (-t) ⟨by linarith [hd.1], le_rfl⟩
    simp only [neg_neg] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) dist_nonneg)
    exact mul_le_mul_of_nonneg_left (by linarith [hd.2]) K.2
  have hlim : Tendsto (fun d => dist (state b d) (state c d) * exp (K * L)) (𝓝[<] 0)
      (𝓝 (dist ((0 : Fin 3 → ℝ), datum s) (0, datum r) * exp (K * L))) :=
    (hb.state_tendsto.dist hc.state_tendsto).mul_const _
  have h2 : dist ((0 : Fin 3 → ℝ), datum s) (0, datum r) = dist (datum s) (datum r) := by
    rw [Prod.dist_eq, dist_self]; exact max_eq_right dist_nonneg
  rw [← h2]
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with d hd using key d hd

theorem dist_datum {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ 1 / 2) : dist (datum s) (datum 0) ≤ s := by
  refine (dist_pi_le_iff h0).2 fun i => ?_
  rw [Real.dist_eq]
  fin_cases i
  · show |datum s 0 - datum 0 0| ≤ s
    rw [datum_zero, datum_zero, show -(1 / 4) + s - (-(1 / 4) + 0) = s by ring, abs_of_nonneg h0]
  · show |datum s 1 - datum 0 1| ≤ s
    rw [datum_one, datum_one, show -(1 / 4) - s - (-(1 / 4) - 0) = -s by ring, abs_neg, abs_of_nonneg h0]
  · show |datum s 2 - datum 0 2| ≤ s
    rw [datum_two, datum_two, show 13 / 8 - 2 * s ^ 2 - (13 / 8 - 2 * 0 ^ 2) = -(2 * s ^ 2) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    nlinarith

/-- The two sides that start alike stay alike. -/
theorem Sol.taub {b : Fin 3 → ℝ → ℝ} (h : Sol 0 b) : ∀ t < 0, b 0 t = b 1 t := fun t ht => by
  obtain ⟨K, hK⟩ := close (-t)
  have h1 := hK h h.swap (by norm_num) (by norm_num) t ht (by linarith)
  rw [dist_self, zero_mul] at h1
  have h2 := dist_le_zero.1 h1
  have h3 := congrFun (congrArg Prod.fst h2) 0
  simpa [state] using h3

/-! ## 3. Three different sides, and light that goes as far as one likes -/

/-- For `0 < s ≤ ½` no two sides are equal at all times. -/
theorem Sol.generic {s : ℝ} {b : Fin 3 → ℝ → ℝ} (h : Sol s b) (h0 : 0 < s) (hs : s ≤ 1 / 2) :
    RH.ColeyProblems.IsGenericIX b := by
  refine ⟨0, h.smooth, (bianchiNine_gauge_isVacuum_iff isOpen_Iio h.smooth).2 h.mix, fun i j hij => ?_⟩
  by_contra hc
  push Not at hc
  have hd : ∀ t < 0, deriv (b i) t = deriv (b j) t := fun t ht =>
    Filter.EventuallyEq.deriv_eq (by filter_upwards [Iio_mem_nhds ht] with r hr using hc r hr)
  have h1 : Tendsto (deriv (b i)) (𝓝[<] 0) (𝓝 (datum s j)) :=
    (h.speed j).congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hd t ht).symm)
  have h2 := tendsto_nhds_unique (h.speed i) h1
  have h3 : s ^ 2 ≤ 1 / 4 := by nlinarith
  fin_cases i <;> fin_cases j <;> simp [datum] at hij h2 <;> nlinarith

/-- **For every `C` there is a vacuum universe with three different sides in which light covers an angle of at least `C`** along the third
axis, between some time and `t = −1`. -/
theorem exists_generic_far (C : ℝ) : ∃ b, RH.ColeyProblems.IsGenericIX b ∧ ∃ T < -1, C ≤ travel b 2 T (-1) := by
  obtain ⟨a, ha⟩ := exists_sol (s := 0) (by norm_num)
  have hdiv := taub_no_horizon ha.flow ha.taub (E := -1) (by norm_num)
  obtain ⟨T, hT, hT1⟩ := ((hdiv.eventually_ge_atTop (2 * max C 0)).and (eventually_lt_atBot (-1))).exists
  obtain ⟨K, hK⟩ := close (-T)
  set M := exp (K * -T) with hM
  have hM0 : 0 < M := Real.exp_pos _
  set s := min (1 / 2) (1 / (4 * M)) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith
  have hsM : s * M ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (1 / (4 * M))) hM0.le
    rw [← hs] at this
    refine this.trans (le_of_eq ?_)
    field_simp
  obtain ⟨b, hb⟩ := exists_sol hs2
  refine ⟨b, hb.generic hs0 hs1, T, hT1, ?_⟩
  -- on `[T, −1]` the rate is at least half of Taub's
  have hrate : ∀ t ∈ Icc T (-1), 1 / 2 * lightRate a 2 t ≤ lightRate b 2 t := fun t ht => by
    have ht0 : t < 0 := by linarith [ht.2]
    have h1 := hK hb ha hs2 (by norm_num) t ht0 (by linarith [ht.1])
    have h2 : dist (state b t) (state a t) ≤ 1 / 4 :=
      h1.trans ((mul_le_mul_of_nonneg_right (dist_datum hs0.le hs1) hM0.le).trans hsM)
    have h3 : ∀ i, |b i t - a i t| ≤ 1 / 4 := fun i => by
      rw [← Real.dist_eq]
      exact ((dist_le_pi_dist (state b t).1 (state a t).1 i).trans (le_max_left _ _)).trans h2
    have h4 := (abs_le.1 (h3 0)).1
    have h5 := (abs_le.1 (h3 1)).1
    have h6 : lightRate a 2 t * exp (-(1 / 2)) ≤ lightRate b 2 t := by
      rw [lightRate, lightRate, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      unfold sumB; linarith
    have h7 : 1 / 2 ≤ exp (-(1 / 2)) := by have := Real.add_one_le_exp (-(1 / 2)); linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (lightRate_pos a 2 t).le
    linarith
  have i1 := intervalIntegrable_lightRate ha.flow hT1.le (by norm_num) 2
  have i2 := intervalIntegrable_lightRate hb.flow hT1.le (by norm_num) 2
  have h9 := intervalIntegral.integral_mono_on hT1.le (i1.const_mul (1 / 2)) i2 hrate
  rw [intervalIntegral.integral_const_mul] at h9
  have h10 : 2 * max C 0 ≤ ∫ t in T..(-1), lightRate a 2 t := hT
  exact (le_max_left C 0).trans (by rw [travel]; linarith)

end RH.LightTravel

end
