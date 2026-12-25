import Vendor.Whole.Dec25.RootIILimit.HeatMode

/-!
# One mode at a temperature: Planck's number, its heat and its entropy, and the first law

An oscillator with the levels `k ω` (`k = 0, 1, 2, …`, counted from the lowest one) at the period `t`, the temperature `1/t`.

* `bose x = 1/(e^x − 1)`: Planck's number at `x = ω t`.
* `partition_hasSum`: the partition function is `1/(1 − e^{−ωt})`. `weight_eq_geo`: the Boltzmann weights over it are `(1 − x) x^k` with `x = e^{−ωt}`, and they are the law `geo` of `HeatMode.lean` at the
  mean `bose (ω t)`.
* **`mode_thermal`**: the weights sum to `1`, the mean number is `N = bose (ω t)`, the mean energy is `ω N`, the entropy is `entr N = (1 + N) log (1 + N) − N log N`.
* **`entr_bose`**: `S = t Q + log Z`. `hasDerivAt_entr_bose`: `dS/dN = ω t`. `temp_bose`: the temperature by detailed balance of `HeatMode.lean` is `1/t`.
* **`thermal_first_law`**: along any differentiable change of the frequency and of the period, `dQ = T dS + N dω`, `T = 1/t`.

**Triviality.** `dQ = T dS + N dω` for `Q = ω N` holds for every number `N > 0` if `T` is the temperature that belongs to `N` (`mode_first_law` in `HeatMode.lean`). What is Planck's here is that this
temperature is the `1/t` of the Boltzmann weights. Textbook statements about one oscillator; the oscillator is the list of its levels, no operator is built.

Used by name: `entr`, `geo`, `geo_sum`, `geo_mean`, `geo_entropy`, `hasDerivAt_entr`, `temp` (`Vendor/Whole/Dec25/RootIILimit/HeatMode.lean`). New: the statements above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Planck

open Set Filter Topology RH.GravityLaw.RootIILimit.Heat

/-- Planck's number, `1/(e^x − 1)`. -/
def bose (x : ℝ) : ℝ := 1 / (Real.exp x - 1)

/-- The logarithm of the partition function, `−log (1 − e^{−x})`. -/
def logZ (x : ℝ) : ℝ := -Real.log (1 - Real.exp (-x))

theorem exp_sub_pos {x : ℝ} (hx : 0 < x) : 0 < Real.exp x - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hx)

theorem one_sub_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx))

theorem bose_pos {x : ℝ} (hx : 0 < x) : 0 < bose x := one_div_pos.2 (exp_sub_pos hx)

theorem one_add_bose {x : ℝ} (hx : 0 < x) : 1 + bose x = (1 - Real.exp (-x))⁻¹ := by
  have h1 := (exp_sub_pos hx).ne'
  have h2 := (one_sub_pos hx).ne'
  refine eq_inv_of_mul_eq_one_left ?_
  have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  rw [bose]
  field_simp
  linear_combination -e

/-- `N/(1 + N) = e^{−x}`. -/
theorem bose_ratio {x : ℝ} (hx : 0 < x) : bose x / (1 + bose x) = Real.exp (-x) := by
  have h1 := (exp_sub_pos hx).ne'
  have h2 : 1 + bose x ≠ 0 := by have := bose_pos hx; positivity
  rw [div_eq_iff h2, bose, Real.exp_neg]
  have := (Real.exp_pos x).ne'
  field_simp
  ring

theorem log_bose_ratio {x : ℝ} (hx : 0 < x) : Real.log ((1 + bose x) / bose x) = x := by
  rw [← inv_div, bose_ratio hx, Real.exp_neg, inv_inv, Real.log_exp]

/-- **The partition function of one mode.** -/
theorem partition_hasSum {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) :
    HasSum (fun k : ℕ => Real.exp (-(k * ω * t))) (1 / (1 - Real.exp (-(ω * t)))) := by
  have h := hasSum_geometric_of_lt_one (Real.exp_pos (-(ω * t))).le (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hω ht)))
  rw [one_div]
  refine h.congr_fun fun k => ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- The Boltzmann weight of the level `k ω` at the period `t`, over the partition function. -/
def weight (ω t : ℝ) (k : ℕ) : ℝ := Real.exp (-(k * ω * t)) / (1 / (1 - Real.exp (-(ω * t))))

/-- **The thermal weights are geometric**, `(1 − x) x^k` with `x = e^{−ωt}`. -/
theorem weight_eq (ω t : ℝ) (k : ℕ) : weight ω t k = (1 - Real.exp (-(ω * t))) * Real.exp (-(ω * t)) ^ k := by
  rw [weight, ← Real.exp_nat_mul, one_div, div_inv_eq_mul, mul_comm]; congr 2; ring

/-- They are the law of the number of quanta of `HeatMode.lean`, at the mean `1/(e^{ωt} − 1)`. -/
theorem weight_eq_geo {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) (k : ℕ) : weight ω t k = geo (bose (ω * t)) k := by
  have h := mul_pos hω ht
  rw [weight_eq, geo, bose_ratio h, one_add_bose h, div_inv_eq_mul, mul_comm]

/-- **One mode at the temperature `1/t`**: the weights sum to one, the mean number of quanta is `N = 1/(e^{ωt} − 1)`, the mean energy above the lowest level is `ω N`, and the entropy is
`(1 + N) log (1 + N) − N log N`. -/
theorem mode_thermal {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) :
    HasSum (weight ω t) 1 ∧ HasSum (fun k : ℕ => k * weight ω t k) (bose (ω * t)) ∧
    HasSum (fun k : ℕ => k * ω * weight ω t k) (ω * bose (ω * t)) ∧
    HasSum (fun k => Real.negMulLog (weight ω t k)) ((1 + bose (ω * t)) * Real.log (1 + bose (ω * t)) - bose (ω * t) * Real.log (bose (ω * t))) := by
  have hN := (bose_pos (mul_pos hω ht)).le
  have e : weight ω t = geo (bose (ω * t)) := funext (weight_eq_geo hω ht)
  rw [e]
  refine ⟨geo_sum hN, geo_mean hN, ?_, geo_entropy hN⟩
  exact ((geo_mean hN).mul_left ω).congr_fun fun k => by ring

/-- The entropy at Planck's number is `x N + log Z`. -/
theorem entr_bose' {x : ℝ} (hx : 0 < x) : entr (bose x) = x * bose x + logZ x := by
  have hN := bose_pos hx
  have h1 : 0 < 1 + bose x := by positivity
  have k := log_bose_ratio hx
  rw [Real.log_div h1.ne' hN.ne'] at k
  have k2 : Real.log (1 + bose x) = logZ x := by rw [one_add_bose hx, Real.log_inv, logZ]
  rw [entr]
  linear_combination bose x * k + k2

/-- **`S = t Q + log Z`.** -/
theorem entr_bose {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) :
    entr (bose (ω * t)) = t * (ω * bose (ω * t)) + Real.log (1 / (1 - Real.exp (-(ω * t)))) := by
  rw [entr_bose' (mul_pos hω ht), logZ, one_div, Real.log_inv]; ring

/-- **`dS/dN = ω t`.** -/
theorem hasDerivAt_entr_bose {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) : HasDerivAt entr (ω * t) (bose (ω * t)) := by
  have h := hasDerivAt_entr (bose_pos (mul_pos hω ht))
  rwa [log_bose_ratio (mul_pos hω ht)] at h

/-- The temperature by detailed balance is `1/t`. -/
theorem temp_bose {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) : temp ω (bose (ω * t)) = 1 / t := by
  rw [temp, log_bose_ratio (mul_pos hω ht)]
  field_simp

theorem hasDerivAt_bose {x : ℝ} (hx : 0 < x) : HasDerivAt bose (-(bose x * (1 + bose x))) x := by
  have h1 := (exp_sub_pos hx).ne'
  have h := ((Real.hasDerivAt_exp x).sub_const 1).inv h1
  have e : bose = fun y => (Real.exp y - 1)⁻¹ := funext fun y => one_div _
  rw [e]
  refine h.congr_deriv ?_
  field_simp
  ring

/-- **The first law of one thermal mode**: when the frequency and the period change, the heat `Q = ω N` changes by `T dS` and by the work `N dω` on the quanta that are there, `T = 1/t`. -/
theorem thermal_first_law {ω t : ℝ → ℝ} {ω' t' r : ℝ} (hω : HasDerivAt ω ω' r) (ht : HasDerivAt t t' r) (h0 : 0 < ω r) (h1 : 0 < t r) :
    ∃ dS : ℝ, HasDerivAt (fun s => entr (bose (ω s * t s))) dS r ∧
      HasDerivAt (fun s => ω s * bose (ω s * t s)) (1 / t r * dS + bose (ω r * t r) * ω') r := by
  have dN := (hasDerivAt_bose (mul_pos h0 h1)).comp r (hω.mul ht)
  have dS := (hasDerivAt_entr_bose h0 h1).comp r dN
  refine ⟨_, dS, (hω.mul dN).congr_deriv ?_⟩
  simp only [Function.comp, Pi.mul_apply]
  field_simp
  ring

end RH.GravityLaw.RootIILimit.Planck

#print axioms RH.GravityLaw.RootIILimit.Planck.partition_hasSum
#print axioms RH.GravityLaw.RootIILimit.Planck.mode_thermal
#print axioms RH.GravityLaw.RootIILimit.Planck.entr_bose
#print axioms RH.GravityLaw.RootIILimit.Planck.hasDerivAt_entr_bose
#print axioms RH.GravityLaw.RootIILimit.Planck.temp_bose
#print axioms RH.GravityLaw.RootIILimit.Planck.thermal_first_law
