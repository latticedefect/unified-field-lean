import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Principal

/-!
# The last light of a Kerr hole: how late it is, and how far round

Mined from OpenAI's release of 31 December 2026, *Vacuum gravitational collapse VI*: near the threshold of their second transition the last signal is late by `(1/κ) log(1/(C − b))`, `κ` the surface gravity of the final Kerr hole, and a falling clock seen from far away gives the mass and the spin of the hole. Theirs is about a collapse that forms the hole. Here it is exact Kerr and the principal light rays, every `0 ≤ a < M`, and no hypothesis.

Light that leaves the event `(v, r, θ, φ̃)` (ingoing coordinates, which are good at the horizon) outward along the principal direction keeps `t − r*` and `φ − r♯` (`tortoise_is_time`, `turn_is_constant`). Those are its time of arrival far away, `arrival`, and the angle at which it arrives, `bearing`.

* **`late`**: for a body that falls through the horizon, light from the distance `ε` outside arrives at `(1/κ) log(1/ε)` plus a constant.
* `late_static`: from a body that is at `ε` at a fixed time `t` it is `1/(2κ)`. Both constants occur: the first body has already taken `(1/2κ) log(1/ε)` to get there.
* **`turns_with_horizon`**: its bearing is `Ω` times its arrival time, plus a constant. The last light goes round with the horizon.
* **`last_light`**: the two together. `ε e^(−iφ)` falls as `e^(−(κ + iΩ)u)`: what is seen last is the tree's complex surface gravity (`RH.KerrComplexTime.complex_surface_gravity`).
* **`seen`**: `κ` and `Ω` give `r₊`, `M` and `a`. `r₊ = 1/(2|κ + iΩ|)`. So two numbers read from the last light are the whole hole (`hole_from_light`).
* **`even_ticks`**: light from distances `ε, εx, εx², …` arrives at even intervals in the limit, `(1/κ) log(1/x)`. A scaling at the horizon is a translation in time far away.
* `prime_ticks`: the hole with horizons `p` and `1`, scaled by `p` each time: the tick is `2p · log p / tanh(½ log p)`.

Not here: their collapse, in which the hole is formed and only settles to Kerr, and that the distance outside the horizon is in proportion to `C − b`; rays off the principal directions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LateHorizon

open Real Filter Topology RH.KerrComplexTime RH.QueensKerr
open RH.GravityLaw.Horizon (rstar rsharp hasDerivAt_rsharp rm_lt_rp Del Del_eq toIngoing fromIngoing)
open RH.GravityLaw.KerrGeodesic (const_of_hasDerivAt)

variable {M a : ℝ}

/-- **The bearing of an outgoing ray is constant**, as its `t − r*` is. -/
theorem turn_is_constant (ha : 0 ≤ a) (h : a < M) {ε : ℝ} (hε : ε ^ 2 = 1) {γ : ℝ → RH.GravityLaw.Coord 4} {c : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hc : IsPreconnected S) (hr : ∀ s ∈ S, rp M a < γ s 1)
    (hγ : ∀ s ∈ S, ∀ i, HasDerivAt (fun u => γ u i) (c s * RH.GravityLaw.KerrGeodesic.principal M a (γ s 1) ε i) s) {s s' : ℝ} (hs : s ∈ S) (hs' : s' ∈ S) :
    γ s 3 - ε * rsharp M a (γ s 1) = γ s' 3 - ε * rsharp M a (γ s' 1) := by
  refine const_of_hasDerivAt (f := fun u => γ u 3 - ε * rsharp M a (γ u 1)) hS hc (fun u hu => ?_) hs hs'
  have h1 := hr u hu
  have h2 := rm_lt_rp ha h
  have d := (hγ u hu 3).sub (((hasDerivAt_rsharp ha h h1.ne' (h2.trans h1).ne').comp u (hγ u hu 1)).const_mul ε)
  refine d.congr_deriv ?_
  simp only [RH.GravityLaw.KerrGeodesic.principal]; simp
  linear_combination -(c u * (a / Del M a (γ u 1))) * hε

/-- The time far away at which light from the event with ingoing time `v` and radius `r` arrives: `t − r* = v − 2r*`. -/
def arrival (M a v r : ℝ) : ℝ := v - 2 * rstar M a r

/-- The angle at which it arrives: `φ − r♯ = φ̃ − 2r♯`. -/
def bearing (M a φ r : ℝ) : ℝ := φ - 2 * rsharp M a r

/-- They are what the ray keeps. -/
theorem arrival_eq (M a : ℝ) (p : RH.GravityLaw.Coord 4) : arrival M a (p 0) (p 1) = fromIngoing M a p 0 - rstar M a (fromIngoing M a p 1) ∧ bearing M a (p 3) (p 1) = fromIngoing M a p 3 - rsharp M a (fromIngoing M a p 1) := by
  constructor <;> simp [arrival, bearing, fromIngoing] <;> ring

theorem kp_pos (ha : 0 ≤ a) (h : a < M) : 0 < kp M a := by
  have h1 := rm_lt_rp ha h
  have h2 : 0 < rp M a := by unfold rp; linarith [D_pos h ha]
  unfold kp
  exact div_pos (by linarith) (by positivity)

section law
variable {ι : Type*} {l : Filter ι} {r v φ : ι → ℝ} {v₀ φ₀ : ℝ}

/-- The part of `r*` that is finite at the horizon. -/
theorem rest_tendsto (ha : 0 ≤ a) (h : a < M) (hr : Tendsto r l (𝓝 (rp M a))) (k : ℝ) : Tendsto (fun i => k * log (r i - rm M a)) l (𝓝 (k * log (rp M a - rm M a))) :=
  ((hr.sub_const _).log (sub_pos.2 (rm_lt_rp ha h)).ne').const_mul k

/-- **The last light is late by `(1/κ) log(1/ε)`**: along anything that falls through the horizon, `ε` the distance outside it. -/
theorem late (ha : 0 ≤ a) (h : a < M) (hr : Tendsto r l (𝓝 (rp M a))) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => arrival M a (v i) (r i) - 1 / kp M a * log (1 / (r i - rp M a))) l (𝓝 (v₀ - 2 * rp M a + 1 / km M a * log (rp M a - rm M a))) := by
  refine ((hv.sub (hr.const_mul 2)).add (rest_tendsto ha h hr (1 / km M a))).congr fun i => ?_
  rw [arrival, rstar, one_div (r i - rp M a), log_inv]
  have e : ∀ k : ℝ, 1 / (2 * k) = 1 / k / 2 := fun k => by rw [mul_comm, div_mul_eq_div_div]
  rw [e, e]; ring

/-- **From a fixed time it is `(1/2κ) log(1/ε)`.** -/
theorem late_static (ha : 0 ≤ a) (h : a < M) (hr : Tendsto r l (𝓝 (rp M a))) (t₀ : ℝ) :
    Tendsto (fun i => t₀ - rstar M a (r i) - 1 / (2 * kp M a) * log (1 / (r i - rp M a))) l (𝓝 (t₀ - rp M a + 1 / (2 * km M a) * log (rp M a - rm M a))) := by
  refine ((hr.const_sub t₀).add (rest_tendsto ha h hr (1 / (2 * km M a)))).congr fun i => ?_
  rw [rstar, one_div (r i - rp M a), log_inv]; ring

/-- `Ω/κ`, the turn for each unit of `log(1/ε)`. -/
theorem omp_div_kp (ha : 0 ≤ a) (h : a < M) : omp M a / kp M a = 2 * (a / (rp M a - rm M a)) := by
  have h1 := sub_pos.2 (rm_lt_rp ha h)
  have h2 : 0 < rp M a := by unfold rp; linarith [D_pos h ha]
  have h3 : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h4 := h1.ne'
  rw [omp, kp]
  generalize rp M a - rm M a = d at *
  generalize rp M a ^ 2 + a ^ 2 = s at *
  field_simp

/-- **The last light goes round with the horizon**: bearing less `Ω` times arrival has a limit. -/
theorem turns_with_horizon (ha : 0 ≤ a) (h : a < M) (hr : Tendsto r l (𝓝 (rp M a))) (hv : Tendsto v l (𝓝 v₀)) (hφ : Tendsto φ l (𝓝 φ₀)) :
    ∃ c, Tendsto (fun i => bearing M a (φ i) (r i) - omp M a * arrival M a (v i) (r i)) l (𝓝 c) := by
  refine ⟨_, ((hφ.add (rest_tendsto ha h hr (omp M a / kp M a))).sub ((late ha h hr hv).const_mul (omp M a))).congr fun i => ?_⟩
  rw [bearing, rsharp, one_div (r i - rp M a), log_inv]
  have e := omp_div_kp ha h
  have e' : omp M a * (1 / kp M a) = omp M a / kp M a := by ring
  have e'' : 2 * (a / (rp M a - rm M a) * (log (r i - rp M a) - log (r i - rm M a))) = omp M a / kp M a * (log (r i - rp M a) - log (r i - rm M a)) := by rw [e]; ring
  rw [e'']
  linear_combination (-log (r i - rp M a)) * e'

/-- **What is seen last is the complex surface gravity**: `ε e^(−iφ) e^((κ + iΩ)u)` has a limit that is not `0`. -/
theorem last_light (ha : 0 ≤ a) (h : a < M) (hr : Tendsto r l (𝓝 (rp M a))) (hr' : ∀ᶠ i in l, rp M a < r i) (hv : Tendsto v l (𝓝 v₀)) (hφ : Tendsto φ l (𝓝 φ₀)) :
    ∃ C : ℂ, C ≠ 0 ∧ Tendsto (fun i => ((r i - rp M a : ℝ) : ℂ) * Complex.exp (-(Complex.I * bearing M a (φ i) (r i))) * Complex.exp (((kp M a : ℂ) + Complex.I * omp M a) * arrival M a (v i) (r i))) l (𝓝 C) := by
  obtain ⟨c, hc⟩ := turns_with_horizon ha h hr hv hφ
  have hk := (kp_pos ha h).ne'
  have h1 := (late ha h hr hv).const_mul (kp M a)
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp h1).sub (((Complex.continuous_ofReal.tendsto _).comp hc).const_mul Complex.I)
  refine ⟨_, Complex.exp_ne_zero _, ((Complex.continuous_exp.tendsto _).comp h2).congr' ?_⟩
  filter_upwards [hr'] with i hi
  have hp : 0 < r i - rp M a := sub_pos.2 hi
  have e : ((r i - rp M a : ℝ) : ℂ) = Complex.exp ((log (r i - rp M a) : ℝ) : ℂ) := by rw [← Complex.ofReal_exp, exp_log hp]
  simp only [Function.comp_apply]
  rw [e, ← Complex.exp_add, ← Complex.exp_add, one_div (r i - rp M a), log_inv]
  congr 1
  have e2 : kp M a * (arrival M a (v i) (r i) - 1 / kp M a * -log (r i - rp M a)) = kp M a * arrival M a (v i) (r i) + log (r i - rp M a) := by field_simp; ring
  rw [e2]; push_cast; ring

/-- **Even ticks.** Light from the distances `ε xⁿ` arrives at intervals that tend to `(1/κ) log(1/x)`. -/
theorem even_ticks (ha : 0 ≤ a) (h : a < M) {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) (hx1 : x < 1) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => arrival M a (v (n + 1)) (rp M a + ε * x ^ (n + 1)) - arrival M a (v n) (rp M a + ε * x ^ n)) atTop (𝓝 (1 / kp M a * log (1 / x))) := by
  have hr : Tendsto (fun n : ℕ => rp M a + ε * x ^ n) atTop (𝓝 (rp M a)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hx.le hx1).const_mul ε).const_add (rp M a)
  have h1 := late ha h hr hv
  have h2 := (h1.comp (tendsto_add_atTop_nat 1)).sub h1
  rw [sub_self] at h2
  have h3 := h2.add_const (1 / kp M a * log (1 / x))
  rw [zero_add] at h3
  refine h3.congr fun n => ?_
  have e : ∀ m : ℕ, log (1 / (rp M a + ε * x ^ m - rp M a)) = -(log ε + m * log x) := fun m => by
    rw [add_sub_cancel_left, one_div, log_inv, log_mul hε.ne' (pow_pos hx m).ne', log_pow]
  simp only [Function.comp_apply]
  rw [e, e, one_div x, log_inv]; push_cast; ring
end law

/-! ## The hole from its last light -/

/-- **`κ` and `Ω` give the hole**: `4r₊²(κ² + Ω²) = 1`, `M(1 + 2r₊κ) = r₊`, `a = 2Mr₊Ω`. -/
theorem seen (ha : 0 ≤ a) (h : a < M) : 4 * rp M a ^ 2 * (kp M a ^ 2 + omp M a ^ 2) = 1 ∧ M * (1 + 2 * rp M a * kp M a) = rp M a ∧ a = 2 * M * rp M a * omp M a := by
  have hM : 0 < M := ha.trans_lt h
  have hD := D_sq h.le ha
  have hp : 0 < rp M a := by unfold rp; linarith [D_pos h ha]
  have hs := rp_sq_add h.le ha
  have hk : kp M a = D M a / (2 * M * rp M a) := by
    rw [kp, hs]; unfold rp rm
    have : M + D M a ≠ 0 := hp.ne'
    field_simp; ring
  have hO : omp M a = a / (2 * M * rp M a) := by rw [omp, hs]
  have e : rp M a = M + D M a := rfl
  rw [hk, hO]
  refine ⟨?_, ?_, ?_⟩
  · have hp' := hp.ne'
    have e1 : 4 * rp M a ^ 2 * ((D M a / (2 * M * rp M a)) ^ 2 + (a / (2 * M * rp M a)) ^ 2) = (D M a ^ 2 + a ^ 2) / M ^ 2 := by
      generalize rp M a = R at *
      field_simp
      try ring
    rw [e1, hD, sub_add_cancel, div_self (by positivity)]
  · have hp' := hp.ne'
    have e2 : M * (1 + 2 * rp M a * (D M a / (2 * M * rp M a))) = M + D M a := by
      generalize rp M a = R at *
      field_simp
    rw [e2, ← e]
  · have hp' := hp.ne'
    generalize rp M a = R at *
    field_simp

/-- **Two holes whose last light is the same are the same hole.** -/
theorem hole_from_light {M' a' : ℝ} (ha : 0 ≤ a) (h : a < M) (ha' : 0 ≤ a') (h' : a' < M') (hk : kp M a = kp M' a') (hO : omp M a = omp M' a') : M = M' ∧ a = a' := by
  obtain ⟨s1, s2, s3⟩ := seen ha h
  obtain ⟨t1, t2, t3⟩ := seen ha' h'
  have hp : 0 < rp M a := by unfold rp; linarith [D_pos h ha]
  have hp' : 0 < rp M' a' := by unfold rp; linarith [D_pos h' ha']
  have hkp := kp_pos ha h
  have hr : rp M a = rp M' a' := by
    rw [← hk, ← hO] at t1
    have hq : 0 < kp M a ^ 2 + omp M a ^ 2 := by positivity
    have : rp M a ^ 2 = rp M' a' ^ 2 := by
      refine mul_right_cancel₀ hq.ne' ?_
      linarith
    exact (pow_left_inj₀ hp.le hp'.le two_ne_zero).1 this
  have hM : M = M' := by
    rw [← hk, ← hr] at t2
    exact mul_right_cancel₀ (by positivity : (1 + 2 * rp M a * kp M a) ≠ 0) (s2.trans t2.symm)
  have e : 2 * M * rp M a * omp M a = 2 * M' * rp M' a' * omp M' a' := by rw [hr, hO, hM]
  exact ⟨hM, s3.trans (e.trans t3.symm)⟩

/-! ## The hole of a prime -/

/-- The hole with horizons `p` and `1`. -/
theorem prime_hole {p : ℝ} (hp : 1 < p) : √p < (p + 1) / 2 ∧ rp ((p + 1) / 2) √p = p ∧ rm ((p + 1) / 2) √p = 1 := by
  have h0 : 0 ≤ p := by linarith
  have h1 := Real.sq_sqrt h0
  have hD : D ((p + 1) / 2) √p = (p - 1) / 2 := by
    rw [D, h1, show ((p + 1) / 2) ^ 2 - p = ((p - 1) / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  refine ⟨?_, by rw [rp, hD]; ring, by rw [rm, hD]; ring⟩
  have h2 : 1 < √p := by rw [Real.lt_sqrt zero_le_one]; simpa using hp
  nlinarith [sq_nonneg (√p - 1), mul_pos (sub_pos.2 h2) (sub_pos.2 h2)]

/-- Its surface gravity: `2p κ = tanh(½ log p)`. -/
theorem prime_kappa {p : ℝ} (hp : 1 < p) : 2 * p * kp ((p + 1) / 2) √p = tanh (log p / 2) := by
  obtain ⟨-, h1, h2⟩ := prime_hole hp
  have h0 : 0 < p := by linarith
  rw [kp, h1, h2, Real.sq_sqrt h0.le, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have e1 : exp (log p / 2) = √p := by rw [Real.exp_half, exp_log h0]
  have e2 : exp (-(log p / 2)) = (√p)⁻¹ := by rw [exp_neg, e1]
  rw [e1, e2]
  have hs : √p ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have hq := Real.sq_sqrt h0.le
  have e3 : (√p - (√p)⁻¹) / 2 / ((√p + (√p)⁻¹) / 2) = (p - 1) / (p + 1) := by
    have h3 : √p + (√p)⁻¹ ≠ 0 := by have := Real.sqrt_pos.2 h0; positivity
    have h4 : p + 1 ≠ 0 := by linarith
    rw [div_div_div_cancel_right₀ two_ne_zero, div_eq_div_iff h3 h4]
    field_simp
    rw [hq]
  rw [e3]
  have h4 : p + 1 ≠ 0 := by linarith
  field_simp

/-- **The ticks of the prime's hole**: distances that fall by `p` each time are seen every `2p · log p / tanh(½ log p)`. -/
theorem prime_ticks {p : ℝ} (hp : 1 < p) {ε v₀ : ℝ} (hε : 0 < ε) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => arrival ((p + 1) / 2) √p (v (n + 1)) (p + ε * (1 / p) ^ (n + 1)) - arrival ((p + 1) / 2) √p (v n) (p + ε * (1 / p) ^ n)) atTop (𝓝 (2 * p * log p / tanh (log p / 2))) := by
  have h0 : 0 < p := by linarith
  obtain ⟨h1, h2, -⟩ := prime_hole hp
  have h3 := even_ticks (Real.sqrt_nonneg p) h1 hε (one_div_pos.2 h0) ((div_lt_one h0).2 hp) hv
  rw [h2, one_div_one_div] at h3
  convert h3 using 2
  have hk := (kp_pos (Real.sqrt_nonneg p) h1).ne'
  rw [← prime_kappa hp]
  field_simp

end RH.LateHorizon

#print axioms RH.LateHorizon.turn_is_constant
#print axioms RH.LateHorizon.late
#print axioms RH.LateHorizon.late_static
#print axioms RH.LateHorizon.turns_with_horizon
#print axioms RH.LateHorizon.last_light
#print axioms RH.LateHorizon.even_ticks
#print axioms RH.LateHorizon.hole_from_light
#print axioms RH.LateHorizon.prime_ticks
