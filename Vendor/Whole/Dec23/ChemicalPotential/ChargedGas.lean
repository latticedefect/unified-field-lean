import Vendor.Whole.Dec14.TensorPhysics.TensorPhysics
import Vendor.Whole.Dec14.PrimonAverage.PrimonAverage
import Vendor.Whole.Dec14.FabricEntropy.FabricEntropy
import Vendor.Whole.Dec14.HeckeLeeYang.HeckeLeeYang
import Vendor.Whole.Nov16.Bootstrap
import Vendor.Nov17.WalkEntropy

/-!
# The chemical potential of Hartnoll's charged gas

Hartnoll–Yang's gas at a prime `q` has two species of quanta of energy `log q` and charge `±1`, with twist `e^{±m}`. The Frobenius
pair of a Hecke eigenvalue `λ = 2√q cosh m` is `√q e^{±m}`, so there are two potentials (over the temperature): `½ log q` for the
number of quanta, the same for both species, which lowers the energy `s log q` to `(s − ½) log q`; and `m` for the charge.

* `pair_hasSum`, `pair_summable_iff`: the gas of a charged pair of energy `ε` at temperature `t` and real potential `μ` is
  `exp (grand t ε μ)`, the sum of two of OpenAI's Bose potentials, at `ε − μ` and `ε + μ`; it converges exactly for `|μ| < ε`.
* `hasDerivAt_grand`, `hasDerivAt_meanCharge`: its mean charge is the difference of two of OpenAI's occupations `tail`, and the
  charge's response is the sum of two of their densities `axis`, which is positive. `twist_second_zero`, `twist_second_pi`: at an
  imaginary potential the response is negative at `0` and positive at `π`.
* `photon_condenses`: the photon's potential is the rapidity `½ log q`; it reaches the energy exactly at `s = 1`, at every prime.
* `ramanujan_iff_imaginary`, `real_iff_photonic`: Ramanujan's bound says that the charge's potential is imaginary; above it that
  potential is real, and `cosh m`, `sinh m` are the hole's left and right temperatures (`potential_temps`).
* `pole_re`: a pole of the gas lies at distance `|Re m|/log q` from `Re s = ½`.
* `sector_hasSum`, `charge_expansion`: the gas by its charge `Q ∈ ℤ`: `Σ_Q z^Q r^{|Q|}/(1 − r²)`. `charge_law`: the charge has the law
  `(1 − r)/(1 + r) · r^{|Q|}`, and the twist is its characteristic function. `kerr_charge`: at `r = a/r₊` that function is
  `κ₊/(1/(2r₊) − Ω₊ cos θ)` up to the constant. `neutral_rung`: at rung `p + 1` the gas is neutral with probability `yRung (p + 1)`.
* `average_neutral`: Hartnoll–Yang's average over the imaginary potentials is `−(q − 1)/2` neutral Bose modes.
* `joint_response`: over a set of states the potentials of two primes act on one another by the covariance of the two eigenvalues.
* `tagged_pair`: OpenAI's tags raise the energy of both species, by the chemical potential of the tag.
* `ising_zero_imaginary`: every zero of a Hecke Ising model is at an imaginary potential.
* `current_eq`, `dissipation_eq`, `equilibrium_iff`, `second_law`: on a reversible walk the entropy is dissipated by differences of
  the potential `−1/f`; it stops exactly when they vanish along every edge. `walk_mode`: a Hecke mode of potential `m` is multiplied by
  `cosh m/cosh η` in one step, `η` the photon's.
* `depth_stationary`: the lepton depth equation is the stationarity of a harmonic term plus a charged determinant, and its
  correction is a sum of Bose occupations at the potentials `log λ` (`occupation_eq_tail`).

Why it is here: it puts the record's uses of a chemical potential (OpenAI's tags, Hartnoll's twist, the Kerr temperatures, the
Lee–Yang field, the walk's entropy, the depth equation) on one gas.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChemicalPotential

open RH.FabricEntropy (gas gas_hasSum gas_summable_iff hecke_factor_split)
open RH.BoostRotation (rapidity exp_rapidity)
open OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure (axis tail potential hasDerivAt_neg_potential hasDerivAt_neg_tail)
open RH.Hammer.WeilCohnElkies (poissonK)

/-! ## 1. A charged pair in OpenAI's Bose functions -/

/-- The logarithm of the partition function of a charged Bose pair: energy `ε`, temperature `t`, chemical potential `μ`. -/
def grand (t ε μ : ℝ) : ℝ := potential t (ε - μ) + potential t (ε + μ)

/-- The mean charge: the occupation of charge `+1` minus that of charge `−1`. -/
def meanCharge (t ε μ : ℝ) : ℝ := tail t (ε - μ) - tail t (ε + μ)

/-- The response of the mean charge to the potential. -/
def chargeVar (t ε μ : ℝ) : ℝ := axis t (ε - μ) + axis t (ε + μ)

theorem exp_potential {t x : ℝ} (ht : 0 < t) (hx : 0 < x) : Real.exp (potential t x) = (1 - Real.exp (-(x / t)))⁻¹ := by
  have h : 0 < 1 - Real.exp (-(x / t)) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos hx ht)))
  unfold potential
  rw [Real.exp_neg, Real.exp_log h]

/-- **The charged pair is two of OpenAI's Bose modes**, at the energies `ε − μ` and `ε + μ`. -/
theorem pair_hasSum {t ε μ : ℝ} (ht : 0 < t) (h : |μ| < ε) :
    HasSum (gas (Real.exp (μ / t)) (Real.exp (-(μ / t))) (Real.exp (-(ε / t)))) (Real.exp (grand t ε μ)) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have e1 : Real.exp (μ / t) * Real.exp (-(ε / t)) = Real.exp (-((ε - μ) / t)) := by rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(μ / t)) * Real.exp (-(ε / t)) = Real.exp (-((ε + μ) / t)) := by rw [← Real.exp_add]; congr 1; ring
  have n : ∀ x : ℝ, 0 < x → ‖Real.exp (-(x / t))‖ < 1 := fun x hx => by
    rw [Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos hx ht))
  have H := gas_hasSum (α := Real.exp (μ / t)) (β := Real.exp (-(μ / t))) (ρ := Real.exp (-(ε / t)))
    (by rw [e1]; exact n _ (by linarith)) (by rw [e2]; exact n _ (by linarith))
  rw [hecke_factor_split, e1, e2, one_div, mul_inv] at H
  rwa [grand, Real.exp_add, exp_potential ht (by linarith), exp_potential ht (by linarith)]

theorem gas_swap (α β ρ : ℝ) : Summable (gas α β ρ) ↔ Summable (gas β α ρ) := by
  rw [← (Equiv.prodComm ℕ ℕ).summable_iff]
  refine summable_congr fun p => ?_
  simp only [Function.comp, gas, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm p.2 p.1]; ring

/-- **The gas converges exactly while the potential is below the energy**; at `|μ| = ε` it condenses. -/
theorem pair_summable_iff {t ε μ : ℝ} (ht : 0 < t) :
    Summable (gas (Real.exp (μ / t)) (Real.exp (-(μ / t))) (Real.exp (-(ε / t)))) ↔ |μ| < ε := by
  have key : ∀ ν : ℝ, 0 ≤ ν →
      (Summable (gas (Real.exp (ν / t)) (Real.exp (-(ν / t))) (Real.exp (-(ε / t)))) ↔ ν < ε) := fun ν hν => by
    have h0 : 0 ≤ ν / t := div_nonneg hν ht.le
    rw [gas_summable_iff (Real.exp_pos _) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le, one_div, ← Real.exp_neg,
      Real.exp_lt_exp, neg_lt_neg_iff, div_lt_div_iff_of_pos_right ht]
  rcases le_total 0 μ with h | h
  · rw [key μ h, abs_of_nonneg h]
  · rw [gas_swap, abs_of_nonpos h, ← key (-μ) (by linarith)]
    rw [neg_div, neg_neg]

/-- **The mean charge is the derivative in the potential.** -/
theorem hasDerivAt_grand {t ε μ : ℝ} (ht : 0 < t) (h : |μ| < ε) : HasDerivAt (grand t ε) (meanCharge t ε μ) μ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have d1 := (hasDerivAt_neg_potential ht (show 0 < ε - μ by linarith)).neg.comp μ ((hasDerivAt_id μ).const_sub ε)
  have d2 := (hasDerivAt_neg_potential ht (show 0 < ε + μ by linarith)).neg.comp μ ((hasDerivAt_id μ).const_add ε)
  refine ((d1.add d2).congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · unfold meanCharge; ring
  · simp [grand]

/-- **The mean charge responds with OpenAI's Bose density.** -/
theorem hasDerivAt_meanCharge {t ε μ : ℝ} (ht : 0 < t) (h : |μ| < ε) :
    HasDerivAt (meanCharge t ε) (chargeVar t ε μ) μ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have d1 := (hasDerivAt_neg_tail ht (show 0 < ε - μ by linarith)).neg.comp μ ((hasDerivAt_id μ).const_sub ε)
  have d2 := (hasDerivAt_neg_tail ht (show 0 < ε + μ by linarith)).neg.comp μ ((hasDerivAt_id μ).const_add ε)
  refine ((d1.sub d2).congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · unfold chargeVar; ring
  · simp [meanCharge]

theorem axis_pos {t x : ℝ} (ht : 0 < t) (hx : 0 < x) : 0 < axis t x := by
  have : 0 < Real.sinh (x / (2 * t)) := Real.sinh_pos_iff.2 (by positivity)
  unfold axis
  positivity

/-- At a real potential the charge responds positively. -/
theorem chargeVar_pos {t ε μ : ℝ} (ht : 0 < t) (h : |μ| < ε) : 0 < chargeVar t ε μ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact add_pos (axis_pos ht (by linarith)) (axis_pos ht (by linarith))

/-! ## 2. An imaginary potential -/

/-- The first derivative of `−log (1 − 2r cos θ + r²)`. -/
theorem hasDerivAt_twist {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) :
    HasDerivAt (fun x => -Real.log (1 - 2 * r * Real.cos x + r ^ 2))
      (-(2 * r * Real.sin θ) / (1 - 2 * r * Real.cos θ + r ^ 2)) θ := by
  have hd : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by nlinarith [Real.cos_le_one θ, sq_nonneg (r - 1)]
  have h := (((((Real.hasDerivAt_cos θ).const_mul (2 * r)).const_sub 1).add_const (r ^ 2)).log hd.ne').neg
  refine h.congr_deriv ?_
  ring

/-- The second derivative of `−log (1 − 2r cos θ + r²)`. -/
theorem hasDerivAt_twist₂ {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) :
    HasDerivAt (fun x => -(2 * r * Real.sin x) / (1 - 2 * r * Real.cos x + r ^ 2))
      ((-(2 * r * Real.cos θ) * (1 - 2 * r * Real.cos θ + r ^ 2) + (2 * r * Real.sin θ) ^ 2) /
        (1 - 2 * r * Real.cos θ + r ^ 2) ^ 2) θ := by
  have hd : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by nlinarith [Real.cos_le_one θ, sq_nonneg (r - 1)]
  have h := (((Real.hasDerivAt_sin θ).const_mul (2 * r)).neg).div
    (((Real.hasDerivAt_cos θ).const_mul (2 * r)).const_sub 1 |>.add_const (r ^ 2)) hd.ne'
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply]
  ring

/-- **At the imaginary potential `0` the second derivative is negative**, `−2r/(1 − r)²`. -/
theorem twist_second_zero {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    HasDerivAt (fun x => -(2 * r * Real.sin x) / (1 - 2 * r * Real.cos x + r ^ 2)) (-(2 * r) / (1 - r) ^ 2) 0 ∧
      -(2 * r) / (1 - r) ^ 2 < 0 := by
  have hr : 0 < (1 - r) ^ 2 := pow_pos (by linarith) 2
  refine ⟨(hasDerivAt_twist₂ h0.le h1 0).congr_deriv ?_, div_neg_of_neg_of_pos (by linarith) hr⟩
  rw [Real.cos_zero, Real.sin_zero, show 1 - 2 * r * 1 + r ^ 2 = (1 - r) ^ 2 by ring,
    div_eq_div_iff (pow_ne_zero 2 hr.ne') hr.ne']
  ring

/-- **At the imaginary potential `π` it is positive**, `2r/(1 + r)²`. -/
theorem twist_second_pi {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    HasDerivAt (fun x => -(2 * r * Real.sin x) / (1 - 2 * r * Real.cos x + r ^ 2)) (2 * r / (1 + r) ^ 2) Real.pi ∧
      0 < 2 * r / (1 + r) ^ 2 := by
  have hr : 0 < (1 + r) ^ 2 := pow_pos (by linarith) 2
  refine ⟨(hasDerivAt_twist₂ h0.le h1 Real.pi).congr_deriv ?_, div_pos (by linarith) hr⟩
  rw [Real.cos_pi, Real.sin_pi, show 1 - 2 * r * -1 + r ^ 2 = (1 + r) ^ 2 by ring,
    div_eq_div_iff (pow_ne_zero 2 hr.ne') hr.ne']
  ring

/-! ## 3. The gas at a prime -/

/-- **Hartnoll–Yang's gas at `q` is a charged pair of energy `(s − ½) log q`**: the Frobenius pair `√q e^{±m}` at `q^{−s}`. The `½ log q` is
the potential common to both species. -/
theorem gas_prime {q : ℝ} (hq : 0 < q) (m s : ℝ) :
    gas (√q * Real.exp m) (√q * Real.exp (-m)) (q ^ (-s)) =
      gas (Real.exp (m / 1)) (Real.exp (-(m / 1))) (Real.exp (-(((s - 1 / 2) * Real.log q) / 1))) := by
  have e : √q * q ^ (-s) = Real.exp (-((s - 1 / 2) * Real.log q)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq, Real.rpow_def_of_pos hq]; congr 1; ring
  funext p
  simp only [gas, div_one, ← e, mul_pow, pow_add]
  ring

/-- **At a prime the gas of the potential `m` converges exactly for `|m| < (s − ½) log q`.** -/
theorem prime_summable_iff {q : ℝ} (hq : 0 < q) (m s : ℝ) :
    Summable (gas (√q * Real.exp m) (√q * Real.exp (-m)) (q ^ (-s))) ↔ |m| < (s - 1 / 2) * Real.log q := by
  rw [gas_prime hq]; exact pair_summable_iff one_pos

/-- **The photon's potential is the rapidity**: `(q, 1) = √q e^{±η}`, `η = ½ log q`. -/
theorem photon_potential {q : ℝ} (hq : 0 < q) :
    √q * Real.exp (rapidity q) = q ∧ √q * Real.exp (-rapidity q) = 1 := by
  have h0 : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  refine ⟨by rw [exp_rapidity hq]; exact Real.mul_self_sqrt hq.le, ?_⟩
  rw [Real.exp_neg, exp_rapidity hq]; exact mul_inv_cancel₀ h0

/-- **The photon condenses at `s = 1` at every prime**: its potential `½ log q` reaches the energy `(s − ½) log q` there. -/
theorem photon_condenses {q : ℝ} (hq : 1 < q) (s : ℝ) : Summable (gas q 1 (q ^ (-s))) ↔ 1 < s := by
  have hq0 : 0 < q := by linarith
  have hl : 0 < Real.log q := Real.log_pos hq
  have h := prime_summable_iff hq0 (rapidity q) s
  rw [(photon_potential hq0).1, (photon_potential hq0).2] at h
  rw [h, abs_of_pos (by unfold rapidity; linarith)]
  unfold rapidity
  constructor <;> intro h' <;> nlinarith

/-- **Ramanujan's bound says that the charge's potential is imaginary**: `|λ| ≤ 2√q` iff `λ = 2√q cosh (iθ)` for a real `θ`. The potential
of each species is then `½ log q ± iθ`. -/
theorem ramanujan_iff_imaginary {q : ℝ} (hq : 0 < q) (lam : ℝ) :
    |lam| ≤ 2 * √q ↔ ∃ θ : ℝ, (lam : ℂ) = 2 * √q * Complex.cosh (θ * Complex.I) := by
  have hs : 0 < 2 * √q := mul_pos two_pos (Real.sqrt_pos.2 hq)
  have e : ∀ θ : ℝ, (2 * (√q : ℂ) * Complex.cosh (θ * Complex.I)) = ((2 * √q * Real.cos θ : ℝ) : ℂ) := fun θ => by
    rw [Complex.cosh_mul_I]; push_cast; ring
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    refine ⟨Real.arccos (lam / (2 * √q)), ?_⟩
    rw [e, Real.cos_arccos (by rw [le_div_iff₀ hs]; linarith) (by rw [div_le_one hs]; exact h2), mul_div_cancel₀ _ hs.ne']
  · rintro ⟨θ, h⟩
    rw [e] at h
    rw [Complex.ofReal_inj.1 h, abs_mul, abs_of_pos hs]
    exact mul_le_of_le_one_right hs.le (Real.abs_cos_le_one θ)

/-- **Above the bound the potential is real**: `2√q ≤ λ` iff `λ = 2√q cosh m` for a real `m ≥ 0`. -/
theorem real_iff_photonic {q : ℝ} (hq : 0 < q) (lam : ℝ) :
    2 * √q ≤ lam ↔ ∃ m : ℝ, 0 ≤ m ∧ lam = 2 * √q * Real.cosh m := by
  have hs : 0 < 2 * √q := mul_pos two_pos (Real.sqrt_pos.2 hq)
  constructor
  · intro h
    have h1 : 1 ≤ lam / (2 * √q) := by rwa [le_div_iff₀ hs, one_mul]
    refine ⟨Real.arcosh (lam / (2 * √q)), Real.arcosh_nonneg h1, ?_⟩
    rw [Real.cosh_arcosh h1, mul_div_cancel₀ _ hs.ne']
  · rintro ⟨m, -, rfl⟩
    exact le_mul_of_one_le_right hs.le (Real.one_le_cosh m)

/-- **The potential is the rapidity of the hole's temperatures**: `2πT_L = cosh m`, `2πT_R = sinh m` for `λ = 2√q cosh m`, `m ≥ 0`. -/
theorem potential_temps {q m : ℝ} (hq : 0 < q) (hm : 0 ≤ m) :
    2 * Real.pi * RH.KerrCFT.tL (2 * √q * Real.cosh m / 4) (√q / 2) = Real.cosh m ∧
      2 * Real.pi * RH.KerrCFT.tR (2 * √q * Real.cosh m / 4) (√q / 2) = Real.sinh m := by
  have hs : 0 < √q := Real.sqrt_pos.2 hq
  refine ⟨by rw [RH.KerrCFT.twoPi_tL_hole hq]; field_simp, ?_⟩
  rw [RH.KerrCFT.twoPi_tR_hole hq, RH.FabricEntropy.sqrt_disc_cosh hq hm]
  field_simp

/-- **A pole of the gas is off `Re s = ½` by the real part of the potential**: if `1 − 2√q cosh m · q^{−s} + q · q^{−2s} = 0` then
`|Re s − ½| log q = |Re m|`. -/
theorem pole_re {q : ℝ} (hq : 1 < q) {m s : ℂ}
    (h : 1 - 2 * √q * Complex.cosh m * (q : ℂ) ^ (-s) + q * ((q : ℂ) ^ (-s)) ^ 2 = 0) :
    |s.re - 1 / 2| * Real.log q = |m.re| := by
  have hq0 : 0 < q := by linarith
  have hl : 0 < Real.log q := Real.log_pos hq
  have hss : (√q : ℂ) ^ 2 = q := by rw [← Complex.ofReal_pow, Real.sq_sqrt hq0.le]
  have hee : Complex.exp m * Complex.exp (-m) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hf : (1 - √q * Complex.exp m * (q : ℂ) ^ (-s)) * (1 - √q * Complex.exp (-m) * (q : ℂ) ^ (-s)) = 0 := by
    rw [← h, Complex.cosh]
    linear_combination ((q : ℂ) ^ (-s)) ^ 2 * (√q : ℂ) ^ 2 * hee + ((q : ℂ) ^ (-s)) ^ 2 * hss
  have key : ∀ w : ℂ, √q * Complex.exp w * (q : ℂ) ^ (-s) = 1 → (s.re - 1 / 2) * Real.log q = w.re := fun w hw => by
    have hn := congrArg norm hw
    rw [norm_one, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hq0), Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0,
      ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff, Complex.neg_re] at hn
    linarith
  rw [show |s.re - 1 / 2| * Real.log q = |(s.re - 1 / 2) * Real.log q| by rw [abs_mul, abs_of_pos hl]]
  rcases mul_eq_zero.1 hf with h1 | h1
  · rw [key m (sub_eq_zero.1 h1).symm]
  · rw [key (-m) (sub_eq_zero.1 h1).symm, Complex.neg_re, abs_neg]

/-- At an imaginary potential every pole is on `Re s = ½`; at the photon's it is on `Re s = 0` or `Re s = 1`. -/
theorem pole_line {q : ℝ} (hq : 1 < q) :
    (∀ (θ : ℝ) (s : ℂ),
      1 - 2 * √q * Complex.cosh (θ * Complex.I) * (q : ℂ) ^ (-s) + q * ((q : ℂ) ^ (-s)) ^ 2 = 0 → s.re = 1 / 2) ∧
    ∀ s : ℂ, 1 - 2 * √q * Complex.cosh (rapidity q : ℝ) * (q : ℂ) ^ (-s) + q * ((q : ℂ) ^ (-s)) ^ 2 = 0 →
      s.re = 0 ∨ s.re = 1 := by
  have hl : 0 < Real.log q := Real.log_pos hq
  refine ⟨fun θ s h => ?_, fun s h => ?_⟩
  · have := pole_re hq h
    rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero, abs_zero, mul_eq_zero, or_iff_left hl.ne', abs_eq_zero] at this
    linarith
  · have := pole_re hq h
    rw [Complex.ofReal_re, abs_of_pos (show 0 < rapidity q by unfold rapidity; linarith)] at this
    have h2 : |s.re - 1 / 2| = 1 / 2 := mul_right_cancel₀ hl.ne' (by rw [this]; unfold rapidity; ring)
    rcases (abs_eq (by norm_num)).1 h2 with h3 | h3
    · right; linarith
    · left; linarith

/-! ## 4. The charge -/

/-- The states of charge `Q`: `Q⁺ + n` quanta of charge `+1` and `Q⁻ + n` of charge `−1`. -/
def sectorEquiv (Q : ℤ) : ℕ ≃ {p : ℕ × ℕ // (p.1 : ℤ) - p.2 = Q} where
  toFun n := ⟨(Q.toNat + n, (-Q).toNat + n), by push_cast; omega⟩
  invFun p := p.1.1 - Q.toNat
  left_inv n := by simp
  right_inv p := by
    obtain ⟨⟨a, b⟩, h⟩ := p
    simp only at h
    ext <;> simp only <;> omega

/-- **The sector of charge `Q`** of the pair at `r = e^{−ε/t}` has the partition function `r^{|Q|}/(1 − r²)`. -/
theorem sector_hasSum {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (Q : ℤ) :
    HasSum (fun p : {p : ℕ × ℕ // (p.1 : ℤ) - p.2 = Q} => r ^ (p.1.1 + p.1.2)) (r ^ Q.natAbs / (1 - r ^ 2)) := by
  rw [← (sectorEquiv Q).hasSum_iff]
  have hr : r ^ 2 < 1 := pow_lt_one₀ h0 h1 two_ne_zero
  have h := (hasSum_geometric_of_lt_one (sq_nonneg r) hr).mul_left (r ^ Q.natAbs)
  rw [← div_eq_mul_inv] at h
  refine h.congr_fun fun n => ?_
  simp only [Function.comp, sectorEquiv, Equiv.coe_fn_mk]
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

/-- **The gas by its charge**: at the fugacity `z` with `r < ‖z‖ < 1/r`, `1/(1 − (z + z⁻¹) r + r²) = Σ_Q z^Q r^{|Q|}/(1 − r²)`. A real
potential is `z = e^{μ/t}`, an imaginary one `z = e^{iθ}`. -/
theorem charge_expansion {r : ℝ} {z : ℂ} (h0 : 0 ≤ r) (h1 : r < 1) (hz : z ≠ 0) (hz1 : ‖z‖ * r < 1) (hz2 : ‖z‖⁻¹ * r < 1) :
    HasSum (fun Q : ℤ => ((r ^ Q.natAbs / (1 - r ^ 2) : ℝ) : ℂ) * z ^ Q) (1 / (1 - (z + z⁻¹) * r + (r : ℂ) ^ 2)) := by
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  have H := gas_hasSum (α := z) (β := z⁻¹) (ρ := (r : ℂ)) (by rw [norm_mul, hn]; exact hz1)
    (by rw [norm_mul, norm_inv, hn]; exact hz2)
  rw [mul_inv_cancel₀ hz, one_mul] at H
  rw [← (Equiv.sigmaFiberEquiv fun p : ℕ × ℕ => (p.1 : ℤ) - p.2).hasSum_iff] at H
  refine H.sigma fun Q => ?_
  have h2 := (Complex.hasSum_ofReal.2 (sector_hasSum h0 h1 Q)).mul_right (z ^ Q)
  refine h2.congr_fun fun p => ?_
  obtain ⟨⟨a, b⟩, h⟩ := p
  simp only at h
  simp only [Function.comp, Equiv.sigmaFiberEquiv_apply, gas]
  rw [← h, zpow_sub₀ hz, zpow_natCast, zpow_natCast, inv_pow]
  push_cast
  field_simp

/-- The law of the charge at zero potential. -/
def chargeProb (r : ℝ) (Q : ℤ) : ℝ := (1 - r) / (1 + r) * r ^ Q.natAbs

/-- **The twist is the characteristic function of the charge**: `Σ_Q Pr(Q) e^{iθQ} = (1 − r)/(1 + r) · poissonK r θ`, which at `θ = 0`
says that `Pr` has total mass `1`. -/
theorem charge_law {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (θ : ℝ) :
    HasSum (fun Q : ℤ => ((chargeProb r Q : ℝ) : ℂ) * Complex.exp (θ * Complex.I) ^ Q)
      (((1 - r) / (1 + r) * poissonK r θ : ℝ) : ℂ) := by
  have hn : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have H := (charge_expansion h0 h1 (Complex.exp_ne_zero (θ * Complex.I)) (by rw [hn, one_mul]; exact h1)
    (by rw [hn, inv_one, one_mul]; exact h1)).mul_left (((1 - r) ^ 2 : ℝ) : ℂ)
  have hr1 : 1 + r ≠ 0 := by linarith
  have hr2 : 1 - r ≠ 0 := by linarith
  have hr3 : 1 - r ^ 2 ≠ 0 := by rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]; exact mul_ne_zero hr2 hr1
  have hc : Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [← Complex.exp_neg, ← neg_mul, ← Complex.two_cos]; push_cast; ring
  have hv : (((1 - r) / (1 + r) * poissonK r θ : ℝ) : ℂ) = (((1 - r) ^ 2 : ℝ) : ℂ) *
      (1 / (1 - (Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹) * r + (r : ℂ) ^ 2)) := by
    rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      ← Complex.ofReal_div, ← Complex.ofReal_mul]
    congr 1
    have hd : 1 - 2 * r * Real.cos θ + r ^ 2 ≠ 0 := by
      have := Real.cos_le_one θ
      have : 0 < (1 - r) ^ 2 := pow_pos (by linarith) 2
      nlinarith
    unfold poissonK
    rw [show 1 - 2 * Real.cos θ * r + r ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 by ring]
    field_simp
    ring
  rw [hv]
  refine H.congr_fun fun Q => ?_
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  unfold chargeProb
  field_simp
  ring

theorem chargeProb_sum {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : HasSum (chargeProb r) 1 := by
  have h := charge_law h0 h1 0
  have hr2 : 1 - r ≠ 0 := by linarith
  have hr1 : 1 + r ≠ 0 := by linarith
  have e : (1 - r) / (1 + r) * poissonK r 0 = 1 := by
    unfold poissonK
    rw [Real.cos_zero, show 1 - 2 * r * 1 + r ^ 2 = (1 - r) ^ 2 by ring]
    field_simp
    ring
  rw [e] at h
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_zpow, mul_one] at h
  exact Complex.hasSum_ofReal.1 h

/-- **The charge's characteristic function is Kerr's**: at `r = a/r₊` it is `(1 − r)/(1 + r) · κ₊/(1/(2r₊) − Ω₊ cos θ)`. -/
theorem kerr_charge {M a : ℝ} (h : a < M) (ha : 0 < a) (θ : ℝ) :
    HasSum (fun Q : ℤ => ((chargeProb (a / RH.KerrComplexTime.rp M a) Q : ℝ) : ℂ) * Complex.exp (θ * Complex.I) ^ Q)
      (((1 - a / RH.KerrComplexTime.rp M a) / (1 + a / RH.KerrComplexTime.rp M a) *
        (RH.KerrComplexTime.kp M a / (1 / (2 * RH.KerrComplexTime.rp M a) - RH.KerrComplexTime.omp M a * Real.cos θ)) : ℝ) : ℂ) := by
  have hm := RH.KerrComplexTime.rm_pos h ha
  have hR : 0 < RH.KerrComplexTime.rp M a := hm.trans (RH.KerrComplexTime.rp_gt_rm h ha)
  have hR1 : a / RH.KerrComplexTime.rp M a < 1 := by
    rw [div_lt_one hR]
    have : 0 ≤ RH.KerrComplexTime.D M a := Real.sqrt_nonneg _
    unfold RH.KerrComplexTime.rp
    linarith
  rw [← RH.Bootstrap.Kerr.kerr_poisson_kappa h ha]
  exact charge_law (div_pos ha hR).le hR1 θ

/-- **At rung `p + 1` the gas is neutral with the rung's Boltzmann probability** `yRung (p + 1)`. -/
theorem neutral_rung {p : ℝ} (hp : 1 < p) : chargeProb (1 / √p) 0 = RH.HawkingPage.yRung (p + 1) := by
  have hs : 0 < √p := Real.sqrt_pos.2 (by linarith)
  unfold chargeProb RH.HawkingPage.yRung
  rw [Int.natAbs_zero, pow_zero, mul_one, add_sub_cancel_right]
  field_simp

/-- **The average over the imaginary potentials is `−(q − 1)/2` neutral modes**: for `q > 1`, `s > ½`, the Plancherel average of the
gas's logarithm at `q^{−s}` is `−(q − 1)/2` times OpenAI's potential at the energy `2s log q`. -/
theorem average_neutral {q s : ℝ} (hq : 1 < q) (hs : 1 / 2 < s) :
    -RH.PrimonAverage.primonAverage q (q ^ (-s)) = -((q - 1) / 2) * potential 1 (2 * s * Real.log q) := by
  have hq0 : 0 < q := by linarith
  have hl : 0 < Real.log q := Real.log_pos hq
  have e : (q ^ (-s)) ^ 2 = Real.exp (-(2 * s * Real.log q / 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Real.rpow_def_of_pos hq0]; congr 1; push_cast; ring
  have h : q * (q ^ (-s)) ^ 2 < 1 := by
    rw [e]
    nth_rewrite 1 [← Real.exp_log hq0]
    rw [← Real.exp_add]
    exact Real.exp_lt_one_iff.2 (by nlinarith)
  rw [RH.PrimonAverage.primonAverage_inside hq h, RH.PrimonAverage.insideForm, e, potential]
  ring

/-! ## 5. Two primes -/

/-- The gas of a set of states at two primes: the states have the eigenvalues `lam a`, `mu a` at the primes `q`, `r`, and `u`, `v` are the
fugacities there. -/
def jointZ {A : Type*} [Fintype A] (lam mu : A → ℝ) (q r u v : ℝ) : ℝ :=
  ∑ a, 1 / (1 - lam a * u + q * u ^ 2) * (1 / (1 - mu a * v + r * v ^ 2))

theorem hasDerivAt_factor (lam q : ℝ) : HasDerivAt (fun u => 1 / (1 - lam * u + q * u ^ 2)) lam 0 := by
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul lam).const_sub 1).add (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul q)).inv (by simp)
  refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  simp [one_div]

/-- **The potentials of two primes act on one another by a covariance**: at zero fugacity the mixed derivative of the logarithm of the gas
of a set of states is the mean of `λμ` minus the product of the means. It vanishes for one state. -/
theorem joint_response {A : Type*} [Fintype A] [Nonempty A] (lam mu : A → ℝ) (q r : ℝ) :
    deriv (fun u => deriv (fun v => Real.log (jointZ lam mu q r u v)) 0) 0 =
      (∑ a, lam a * mu a) / Fintype.card A - (∑ a, lam a) / Fintype.card A * ((∑ a, mu a) / Fintype.card A) := by
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set G : A → ℝ → ℝ := fun a u => 1 / (1 - lam a * u + q * u ^ 2) with hG
  have hG0 : ∀ a, G a 0 = 1 := fun a => by simp [hG]
  have hGd : ∀ a, HasDerivAt (G a) (lam a) 0 := fun a => hasDerivAt_factor (lam a) q
  have hs0 : ∑ a, G a 0 = Fintype.card A := by simp [hG0]
  have hsd : HasDerivAt (fun u => ∑ a, G a u) (∑ a, lam a) 0 := HasDerivAt.fun_sum fun a _ => hGd a
  have hnum : HasDerivAt (fun u => ∑ a, G a u * mu a) (∑ a, lam a * mu a) 0 :=
    HasDerivAt.fun_sum fun a _ => (hGd a).mul_const (mu a)
  have hev : (fun u => deriv (fun v => Real.log (jointZ lam mu q r u v)) 0) =ᶠ[nhds 0]
      fun u => (∑ a, G a u * mu a) / ∑ a, G a u := by
    filter_upwards [hsd.continuousAt.eventually_ne (by rw [hs0]; exact hcard)] with u hu
    have h1 : HasDerivAt (fun v => jointZ lam mu q r u v) (∑ a, G a u * mu a) 0 :=
      HasDerivAt.fun_sum fun a _ => (hasDerivAt_factor (mu a) r).const_mul (G a u)
    have h0 : jointZ lam mu q r u 0 = ∑ a, G a u := by simp [jointZ, hG]
    have h2 := h1.log (by rw [h0]; exact hu)
    rw [h2.deriv, h0]
  rw [hev.deriv_eq, (hnum.fun_div hsd (by rw [hs0]; exact hcard)).deriv, hs0]
  simp only [hG0, one_mul]
  field_simp

/-! ## 6. Tags, zeros, the walk, the depth -/

/-- **A tag raises the energy of both charges**: if `d` quanta carry a valuation `v d ≥ κ d`, the pair's local pressure at the
potential `μ` is at most the pressure of the pair at the energy `ε + λκ`. -/
theorem tagged_pair {t ε μ lam κ : ℝ} (ht : 0 < t) (h : |μ| < ε) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ) (v : ℕ → ℝ)
    (hv : ∀ d : ℕ, κ * d ≤ v d) :
    Real.log (∑' d : ℕ, Real.exp (-((ε - μ) * d + lam * v d) / t)) +
      Real.log (∑' d : ℕ, Real.exp (-((ε + μ) * d + lam * v d) / t)) ≤ grand t (ε + lam * κ) μ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have a1 := (RH.TensorPhysics.local_le_shifted ht (show 0 < ε - μ by linarith) hlam hκ v hv).2
  have a2 := (RH.TensorPhysics.local_le_shifted ht (show 0 < ε + μ by linarith) hlam hκ v hv).2
  unfold grand
  rw [show ε + lam * κ - μ = ε - μ + lam * κ by ring, show ε + lam * κ + μ = ε + μ + lam * κ by ring]
  linarith

open RH.HeckeLeeYang RH.Ruelle.NSpinFull in
/-- **Every zero of a Hecke Ising model is at an imaginary potential**: a zero at the fugacity `e^h` at every class has `Re h = 0`. -/
theorem ising_zero_imaginary {n : ℕ} {m : Fin n → ℝ} {B : Fin n → Fin n → ℝ} (hm : ∀ i, 0 ≤ m i) (hB : ∀ i j, 0 ≤ B i j)
    (hrec : ∀ i j, m i * B i j = m j * B j i) {β : ℝ} (hβ : 0 < β) {h : ℂ}
    (h0 : isingZ n (flux m B) β (fun _ => Complex.exp h) = 0) : h.re = 0 := by
  have := leeYang_circle hm hB hrec hβ h0
  rwa [Complex.norm_exp, Real.exp_eq_one_iff] at this

section Walk

open YangMills Finset

variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The current along an edge is the mobility `c f_i f_j` times the difference of the potential `−1/f`.** -/
theorem current_eq (f : ι → ℝ) (hf : ∀ i, 0 < f i) (i j : ι) :
    w.c i j * (f i - f j) = w.c i j * (f i * f j) * (-(1 / f i) - -(1 / f j)) := by
  have h1 := (hf i).ne'
  have h2 := (hf j).ne'
  field_simp
  ring

/-- **The entropy is dissipated by differences of the potential**: `½ Σ c_ij f_i f_j (ν_i − ν_j)²`, `ν = −1/f`. -/
theorem dissipation_eq (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    w.dissipation f = (1 / 2) * ∑ i, ∑ j, w.c i j * (f i * f j) * (-(1 / f i) - -(1 / f j)) ^ 2 := by
  unfold Walk.dissipation
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h1 := (hf i).ne'
  have h2 := (hf j).ne'
  field_simp
  ring

/-- **Equilibrium is one potential along every edge.** -/
theorem equilibrium_iff (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    w.dissipation f = 0 ↔ ∀ i j, w.c i j ≠ 0 → -(1 / f i) = -(1 / f j) := by
  have hn : ∀ i j, 0 ≤ w.c i j * (f i * f j) * (-(1 / f i) - -(1 / f j)) ^ 2 := fun i j =>
    mul_nonneg (mul_nonneg (w.c_nonneg_vendored i j) (mul_pos (hf i) (hf j)).le) (sq_nonneg _)
  rw [dissipation_eq w f hf, mul_eq_zero, or_iff_right (by norm_num), sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => hn i j]
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (mem_univ i), sum_eq_zero_iff_of_nonneg fun j _ => hn i j]
  refine forall_congr' fun j => ?_
  rw [imp_iff_right (mem_univ j), mul_eq_zero, mul_eq_zero, or_iff_left (mul_pos (hf i) (hf j)).ne', pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  tauto

/-- **The second law in the potential**: along the walk's flow the reverse relative entropy falls at that rate. -/
theorem second_law {f : ℝ → ι → ℝ} {t : ℝ} (hpos : ∀ i, 0 < f t i)
    (hd : ∀ i, HasDerivAt (fun s => f s i) (w.step (f t) i - f t i) t) :
    HasDerivAt (fun s => w.R (f s))
      (-((1 / 2) * ∑ i, ∑ j, w.c i j * (f t i * f t j) * (-(1 / f t i) - -(1 / f t j)) ^ 2)) t := by
  rw [← dissipation_eq w (f t) hpos]
  exact w.hasDerivAt_R_vendored hpos hd

/-- **A mode of the walk is multiplied by the ratio of the potentials' `cosh`**: for the walk of a gluing, `(q + 1) P`, a mode of
eigenvalue `2√q cosh m` goes to `cosh m/cosh η` times itself in one step, `η` the photon's potential. -/
theorem walk_mode {q : ℝ} (hq : 0 < q) (m : ℂ) {κ : Type*} [Fintype κ] (P : κ → κ → ℂ) (v : κ → ℂ)
    (hv : ∀ i, ∑ j, ((q + 1 : ℝ) : ℂ) * P i j * v j = 2 * √q * Complex.cosh m * v i) (i : κ) :
    ∑ j, P i j * v j = Complex.cosh m / Complex.cosh (rapidity q : ℝ) * v i := by
  have h1 : ((q + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hc : ((q + 1 : ℝ) : ℂ) = 2 * √q * Complex.cosh (rapidity q : ℝ) := by
    rw [← Complex.ofReal_cosh, RH.BoostRotation.vacuum_eq hq]; push_cast; ring
  have h2 : Complex.cosh (rapidity q : ℝ) ≠ 0 := by
    rw [← Complex.ofReal_cosh]; exact Complex.ofReal_ne_zero.2 (Real.cosh_pos _).ne'
  have h3 := hv i
  simp only [mul_assoc] at h3
  rw [← mul_sum] at h3
  have h4 : (2 : ℂ) * √q ≠ 0 := fun h => h1 (by rw [hc, h, zero_mul])
  rw [hc] at h3
  refine mul_left_cancel₀ (mul_ne_zero h4 h2) ?_
  rw [h3]
  field_simp

end Walk

/-- **The Bose occupation at the potential `log λ`**: for `λ > 0`, `λu/(1 − λu)` at `u = e^{−x}` is OpenAI's occupation at `x − log λ`. -/
theorem occupation_eq_tail {lam x : ℝ} (hl : 0 < lam) (h : lam * Real.exp (-x) < 1) :
    lam * Real.exp (-x) / (1 - lam * Real.exp (-x)) = tail 1 (x - Real.log lam) := by
  have h1 : 0 < lam * Real.exp (-x) := mul_pos hl (Real.exp_pos _)
  have h2 : 1 - lam * Real.exp (-x) ≠ 0 := by linarith
  have e : Real.exp ((x - Real.log lam) / 1) = (lam * Real.exp (-x))⁻¹ := by
    rw [div_one, Real.exp_sub, Real.exp_log hl, Real.exp_neg, mul_inv, inv_inv]; ring
  unfold tail
  rw [e, div_one, inv_eq_one_div, div_sub_one h1.ne', one_div_div]

/-- **The depth equation is a stationarity condition.** For a finite spectrum `λ` and `ℓ > 0`, the function
`½(n − b)² − (c/ℓ) Σ_a log(1 − λ_a e^{−nℓ})` has the derivative `n − b − c Σ_a λ_a u/(1 − λ_a u)`, `u = e^{−nℓ}`; it vanishes exactly when the
depth `n` is `b` plus `c` times the total occupation. At `ℓ = log φ` this is the lepton equation `n = b + δ + c (Z(φⁿ) − H)`. -/
theorem depth_stationary {ι : Type*} [Fintype ι] (lam : ι → ℝ) {l : ℝ} (hl : 0 < l) (b c n : ℝ)
    (h : ∀ a, lam a * Real.exp (-(n * l)) < 1) :
    HasDerivAt (fun x => (x - b) ^ 2 / 2 - c / l * ∑ a, Real.log (1 - lam a * Real.exp (-(x * l))))
      (n - b - c * ∑ a, lam a * Real.exp (-(n * l)) / (1 - lam a * Real.exp (-(n * l)))) n ∧
    (n - b - c * ∑ a, lam a * Real.exp (-(n * l)) / (1 - lam a * Real.exp (-(n * l))) = 0 ↔
      n = b + c * ∑ a, lam a * Real.exp (-(n * l)) / (1 - lam a * Real.exp (-(n * l)))) := by
  refine ⟨?_, by constructor <;> intro h' <;> linarith⟩
  have hd : ∀ a ∈ (Finset.univ : Finset ι), HasDerivAt (fun x => Real.log (1 - lam a * Real.exp (-(x * l))))
      (l * (lam a * Real.exp (-(n * l)) / (1 - lam a * Real.exp (-(n * l))))) n := fun a _ => by
    have h1 : 1 - lam a * Real.exp (-(n * l)) ≠ 0 := by linarith [h a]
    have h2 := ((((hasDerivAt_id n).mul_const l).neg.exp.const_mul (lam a)).const_sub 1).log h1
    refine h2.congr_deriv ?_
    simp only [id, Pi.neg_apply]
    ring
  have h1 := ((((hasDerivAt_id n).sub_const b).pow 2).div_const 2).sub ((HasDerivAt.fun_sum hd).const_mul (c / l))
  refine h1.congr_deriv ?_
  rw [← Finset.mul_sum, ← mul_assoc, div_mul_cancel₀ _ hl.ne']
  simp only [id]
  ring

end RH.ChemicalPotential
