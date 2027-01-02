import Vendor.Whole.Dec14.GapSurvival.GapSurvival
import Vendor.Whole.Nov08.FlipTemperature

/-!
# The energy of a wave on the network is the rate of the flips it misses, and light misses none

Tom's §5.5.4, "Energy as flip count": "each ±1 flip is one quantum of action; the rate of flips in a given mode is the λ-eigenvalue. The photon mode has the maximum flip rate λ = 3", "breaking the uniform phase reduces the flip rate below 3", so `E = 3 − λ`.

**What the tree had**, used by name. `H = 3 − B₂(167)`, its gap and its only vacuum (`RH.GapSurvival.ramanujan_two`, `perp_of_ne_three`, `eigen_three_photon`, `photon_mulVec`). That `λ` is a rate of flips was Tom's reading; here it is a theorem about time.

* **`flips_at_random`**: for every operator `A`, every `q ≠ 0` and every complex `t`, `e^{−t(q − A)} = ∑_n e^{−qt} (qt)ⁿ/n! · (A/q)ⁿ`. For real `t ≥ 0` and a network with `q` ways out of each place: wait a random time, take one of the `q` ways at random, wait again. In the time `t` there are `n` flips with Poisson's probability, `qt` of them in the mean (`flips_add_up`, `mean_flips`). **`network_flips`**: this for the network at 167, with `q = 3`.
* **`wave_flips`**, **`wave_term`**: on a wave of value `λ`, the term with `n` flips is `e^{−(q − λ)t}` times Poisson's probability of `n` flips at the rate `λ`. So the flips of the wave come at the rate `λ`, and what the wave loses, `e^{−(q − λ)t}`, is the chance that a source at the rate `q − λ` has sent nothing.
* **`flips_missing`**: the mean number of the wave's flips is `λt`, and with the `(q − λ)t` that are missing it is the network's `qt`.
* **`light_misses_none`**: at 167, a wave misses no flip if and only if it is light, the constant wave; every other wave misses at least `(√2 − 1)²` in a unit of time. `light_rate`: light does flip at the rate `3`.
* **`missing_in_a_turn`**: let the phase of the wave run, `e^{−iEt}` with `E = q − λ`. It changes sign first at `t = π/E`, and in that time `π` of the network's flips are missing: with `ħ = 1` that is `h/2`, for every wave.

**What it teaches.** Mass is a rate: how many flips the wave misses in a unit of time. Light takes every flip the network offers.

**Beside the other flips in the tree.** There are two kinds of flip, and they count opposite things.
`RH.ShannonGravity.FrobeniusAxes.energy_is_flips` (a horizon: energy `κ/2`, one flip in a thermal period), `RH.ShannonGravity.Travel.energy_is_flip_rate` (a wave on a ring: `ω` is `h/2` times the flips of a cell in a unit of time) and `RH.FlipTemperature.flipRate_eq_temp` (the rate of the flips is the temperature) all count changes of sign of a phase: there the energy is `h/2` times the flips that happen.
Here a flip is a step of the network, an isogeny of degree 2, and the energy is the rate of the flips that do not happen. `missing_in_a_turn` ties the two: one change of sign for every `π` steps missing. `horizon_wave`: so a wave of the network with `q − λ = κ/2` changes sign once in the thermal period of a horizon of surface gravity `κ`, at the rate of its temperature.
`RH.ThesisCh11.probe_is_self_loops` is the same energy seen from one place: its mean over the waves is `3` less the flips that come straight back.

**Triviality check.** `flips_at_random` is the exponential series (the textbooks' uniformisation of a Markov chain). `missing_in_a_turn` is `E · π/E = π`. What is used of the network is Ramanujan's bound at 167.

**What it is not.** For `λ < 0` the weights of `wave_flips` alternate in sign: the identity holds, and it is no longer a count of random flips. Nothing here says that the network's time is a clock's time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.FlipRate

open Matrix
open RH.Thesis.Framework.Brandt (B167)
open RH.GapSurvival

/-- Poisson's weight of `n` events where `x` are expected, for complex `x`. -/
def weight (x : ℂ) (n : ℕ) : ℂ := Complex.exp (-x) * x ^ n / (n.factorial : ℂ)

/-- For real `x ≥ 0` it is a real number that is not negative. -/
theorem weight_real {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : ∃ w : ℝ, 0 ≤ w ∧ weight x n = w :=
  ⟨Real.exp (-x) * x ^ n / n.factorial, by positivity, by rw [weight]; push_cast; rfl⟩

theorem exp_sum (x : ℂ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℂ)) (Complex.exp x) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.congr_fun fun n => ?_
  rw [smul_eq_mul, div_eq_inv_mul]

/-- **The chances add up to one.** -/
theorem flips_add_up (x : ℂ) : HasSum (weight x) 1 := by
  have h := (exp_sum x).mul_left (Complex.exp (-x))
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero] at h
  exact h.congr_fun fun n => by rw [weight, mul_div_assoc]

/-- **The mean number of flips.** -/
theorem mean_flips (x : ℂ) : HasSum (fun n : ℕ => (n : ℂ) * weight x n) x := by
  rw [← hasSum_nat_add_iff' 1]
  have h := (flips_add_up x).mul_left x
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  rw [mul_one] at h
  refine h.congr_fun fun n => ?_
  have h1 : ((n.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [weight, weight, Nat.factorial_succ]
  push_cast
  field_simp
  ring

section Operator

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **The motion in time is a sum over the number of flips.** -/
theorem flips_at_random (a : A) {q : ℂ} (hq : q ≠ 0) (t : ℂ) :
    HasSum (fun n : ℕ => weight (q * t) n • (q⁻¹ • a) ^ n) (NormedSpace.exp (-(t • (q • (1 : A) - a)))) := by
  have e : -(t • (q • (1 : A) - a)) = algebraMap ℂ A (-(q * t)) + t • a := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_comm t q, neg_smul]; abel
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [e, NormedSpace.exp_add_of_commute (Algebra.commutes _ _), ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ]
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • a)).mul_left _).congr_fun fun n => ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, smul_pow, smul_pow, smul_smul, smul_smul, weight]
  congr 1
  rw [mul_pow, inv_pow]
  have := pow_ne_zero n hq
  field_simp

end Operator

/-- **The flips of a wave**: the term with `n` flips is what the wave keeps times the chance of `n` flips at the rate `λ`. -/
theorem wave_flips {q : ℂ} (hq : q ≠ 0) (lam t : ℂ) (n : ℕ) :
    weight (q * t) n * (q⁻¹ * lam) ^ n = Complex.exp (-((q - lam) * t)) * weight (lam * t) n := by
  have e : Complex.exp (-(q * t)) = Complex.exp (-((q - lam) * t)) * Complex.exp (-(lam * t)) := by rw [← Complex.exp_add]; congr 1; ring
  rw [weight, weight, e, mul_pow, mul_pow, mul_pow, inv_pow]
  have := pow_ne_zero n hq
  field_simp

/-- **On a wave of any network**: the term with `n` flips multiplies the wave by what it keeps times the chance of `n` flips at the rate `λ`. -/
theorem wave_term {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {v : n → ℂ} {lam : ℂ} (hv : A *ᵥ v = lam • v) {q : ℂ} (hq : q ≠ 0) (t : ℂ) (m : ℕ) :
    (weight (q * t) m • (q⁻¹ • A) ^ m) *ᵥ v = (Complex.exp (-((q - lam) * t)) * weight (lam * t) m) • v := by
  have h : ∀ m : ℕ, (q⁻¹ • A) ^ m *ᵥ v = (q⁻¹ * lam) ^ m • v := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, smul_mulVec, hv, smul_smul, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  rw [smul_mulVec, h, smul_smul, wave_flips hq]

section Network

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **The network at 167**: its motion `e^{−t(3 − B)}` is the sum over the number of flips, with three flips expected in a unit of time. -/
theorem network_flips (t : ℂ) : HasSum (fun n : ℕ => weight (3 * t) n • ((3 : ℂ)⁻¹ • B167.map (Int.cast : ℤ → ℂ)) ^ n)
    (NormedSpace.exp (-(t • ((3 : ℂ) • (1 : Matrix (Fin 15) (Fin 15) ℂ) - B167.map (Int.cast : ℤ → ℂ))))) :=
  flips_at_random _ (by norm_num) t

end Network

/-- **The flips that are missing**: weighted by what the wave keeps, the wave's mean number of flips is `λt`; with the `(q − λ)t` missing it is the network's. -/
theorem flips_missing {q : ℂ} (hq : q ≠ 0) (lam t : ℂ) :
    HasSum (fun n : ℕ => (n : ℂ) * (weight (q * t) n * (q⁻¹ * lam) ^ n)) (Complex.exp (-((q - lam) * t)) * (lam * t)) ∧
      HasSum (fun n : ℕ => (n : ℂ) * weight (q * t) n) (lam * t + (q - lam) * t) := by
  refine ⟨((mean_flips (lam * t)).mul_left _).congr_fun fun n => ?_, ?_⟩
  · rw [wave_flips hq]; ring
  · have h := mean_flips (q * t)
    rwa [show lam * t + (q - lam) * t = q * t by ring]

/-- Light flips at the rate `3`. -/
theorem light_rate : B167.map (Int.cast : ℤ → ℝ) *ᵥ (fun _ => (1 : ℝ)) = (3 : ℝ) • fun _ => (1 : ℝ) := photon_mulVec

/-- **Light alone misses no flip**, and every other wave misses at least `(√2 − 1)²` in a unit of time. -/
theorem light_misses_none {v : Fin 15 → ℝ} (h0 : v ≠ 0) {lam : ℝ} (hv : B167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v) :
    (3 - lam = 0 ↔ ∃ c : ℝ, v = c • fun _ => (1 : ℝ)) ∧ (3 - lam = 0 ∨ (√2 - 1) ^ 2 ≤ 3 - lam) := by
  refine ⟨⟨fun h => eigen_three_photon (by rw [hv, show lam = 3 by linarith]), ?_⟩, ?_⟩
  · rintro ⟨c, rfl⟩
    rw [mulVec_smul, photon_mulVec, smul_comm] at hv
    have h : (3 - lam) • (c • fun _ : Fin 15 => (1 : ℝ)) = 0 := by rw [sub_smul, hv, sub_self]
    exact (smul_eq_zero.1 h).resolve_right h0
  · by_cases hl : lam = 3
    · left; rw [hl]; ring
    · right
      have hR := ramanujan_two ⟨h0, perp_of_ne_three hv hl, hv⟩
      have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have := (le_abs_self _).trans hR
      nlinarith

/-- **In one change of sign of the phase, `π` flips are missing**, for every wave: with `ħ = 1`, `h/2`. -/
theorem missing_in_a_turn {q lam : ℝ} (h : lam < q) :
    Complex.exp (-(Complex.I * ((q - lam : ℝ) : ℂ) * ((Real.pi / (q - lam) : ℝ) : ℂ))) = -1 ∧
      (∀ t : ℝ, 0 < t → Complex.exp (-(Complex.I * ((q - lam : ℝ) : ℂ) * (t : ℂ))) = -1 → Real.pi / (q - lam) ≤ t) ∧
      (q - lam) * (Real.pi / (q - lam)) = Real.pi := by
  have hE : 0 < q - lam := by linarith
  have e : (q - lam) * (Real.pi / (q - lam)) = Real.pi := by field_simp
  refine ⟨?_, fun t ht h1 => ?_, e⟩
  · rw [mul_assoc, ← Complex.ofReal_mul, e, mul_comm, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  · rw [div_le_iff₀ hE]
    have h2 := congrArg Complex.re h1
    rw [show -(Complex.I * ((q - lam : ℝ) : ℂ) * (t : ℂ)) = ((-((q - lam) * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.neg_re, Complex.one_re] at h2
    by_contra hc
    have h3 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := (q - lam) * t) (y := Real.pi) (by positivity) le_rfl (by nlinarith)
    rw [Real.cos_pi] at h3
    linarith

/-- **A wave of the network beside a horizon**: if the wave misses `κ/2` flips in a unit of time, its phase changes sign once in the thermal period of a horizon of surface gravity `κ`, so at the rate of the temperature. -/
theorem horizon_wave {q lam k : ℝ} (hk : k ≠ 0) (h : q - lam = k / 2) :
    Complex.exp (Complex.I * ((q - lam : ℝ) : ℂ) * ((RH.FlipTemperature.beta k : ℝ) : ℂ)) = -1 ∧ 1 / RH.FlipTemperature.beta k = RH.FlipTemperature.temp k := by
  refine ⟨?_, RH.FlipTemperature.flipRate_eq_temp k⟩
  rw [h]
  simpa using RH.FlipTemperature.flip_pow hk 1

end RH.NightLight.FlipRate

#print axioms RH.NightLight.FlipRate.flips_add_up
#print axioms RH.NightLight.FlipRate.mean_flips
#print axioms RH.NightLight.FlipRate.flips_at_random
#print axioms RH.NightLight.FlipRate.wave_flips
#print axioms RH.NightLight.FlipRate.wave_term
#print axioms RH.NightLight.FlipRate.network_flips
#print axioms RH.NightLight.FlipRate.flips_missing
#print axioms RH.NightLight.FlipRate.light_misses_none
#print axioms RH.NightLight.FlipRate.missing_in_a_turn
#print axioms RH.NightLight.FlipRate.horizon_wave
