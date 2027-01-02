import Vendor.Whole.Jan02.NightLight.PrimeSteps
import Vendor.Whole.Jan02.NightLight.FlipRate
import Vendor.Whole.Dec29.LightMass.LightMass

/-!
# The prime number theorem of the network at 167, with the root law for its error; and its thermal sum

Tom: the count of the network's prime walks behaves as the primes do.

**What the tree had**, used by name. The number of closed walks of `n` steps is `tr Bⁿ`, the sum of the `n`-th powers of the fifteen values (`RH.NightLight.PrimeWalkCount.closed_walks`, `RH.AlphaDigits.sum_pow_spec167`), and `d π_d` is its Möbius inversion (`weight_counts`). One of the values is 3, light's, and the other fourteen are at most `2√2` (`RH.LightMass.photon_value`, `mass_modes`).

* **`walks_law`**: `|tr Bⁿ − 3ⁿ| ≤ 14 (2√2)ⁿ`. **`primes_law`**: for `d ≥ 1`, with `π_d` the number of prime walks of length `d`, `|d π_d − 3^d| ≤ (14 + 15d)(2√2)^d`.
* **`primes_limit`**: so `d π_d/3^d → 1`.
* **`thermal_sum`**: `∑ᵢ e^{−t(3 − λᵢ)} = ∑ₙ e^{−3t}(3t)ⁿ/n! · tr Bⁿ/3ⁿ`: the thermal sum of the network's waves at the time `t` counts its closed walks, with flips at random times, three in a unit of time in the mean (`RH.NightLight.FlipRate`). **`thermal_limit`**: it goes to 1 as `t → ∞`, within `14 e^{−(3 − 2√2)t}`.

**What it teaches.** Light makes the main term, and the other waves the error. There are about `3^d/d` prime walks of length `d`, as there are about `x/log x` primes: for `x = 3^d` the two differ by the factor `log 3`. How far off the count can be is set by Ramanujan's bound, as for the primes it is set by where the zeros are. When it is cold only light is left.

**Which Ramanujan.** The bound used is that at 167 and the prime 2, `RH.GapSurvival.ramanujan_two`, from the tree's certificate for this one matrix. The theorem for every level, `RH.FltInputs.ramanujan_every_level`, would do the same at each of them; its imports are too many for this file, and it is not used.

**Triviality check.** A power sum with one term larger than the others, and Möbius inversion, whose other terms have at most half the length. The constants are not the best.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.WalkLaw

open Finset Matrix Filter Topology ArithmeticFunction RH.NightLight.PrimeWalkCount RH.ThesisCh5.FlipOrbits RH.NightLight.PrimeSteps
open RH.Thesis.Framework.Brandt (B167)
open RH.GapSurvival RH.LightMass

theorem root_sq : (2 * √2) ^ 2 = 8 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem root_one : 1 ≤ 2 * √2 := by nlinarith [root_sq, Real.sqrt_nonneg 2]

theorem root_lt : 2 * √2 < 3 := by nlinarith [root_sq, Real.sqrt_nonneg 2]

/-- The closed walks: light's and the others'. -/
theorem walks_split (n : ℕ) : ((walks B167 n : ℤ) : ℝ) = 3 ^ n + ∑ i ∈ univ.erase i₀, spec167 i ^ n := by
  rw [walks_spec, ← add_sum_erase _ _ (mem_univ i₀), photon_value]

/-- **The closed walks are light's, up to the root of the size.** -/
theorem walks_law (n : ℕ) : |((walks B167 n : ℤ) : ℝ) - 3 ^ n| ≤ 14 * (2 * √2) ^ n := by
  rw [walks_split, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi => ?_ : _ ≤ ∑ _i ∈ univ.erase i₀, (2 * √2) ^ n).trans ?_)
  · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (mass_modes i (ne_of_mem_erase hi)).2 n
  · rw [sum_const, erase_card, nsmul_eq_mul]; norm_num

theorem short_walks {b d : ℕ} (h : 2 * b ≤ d) : |((walks B167 b : ℤ) : ℝ)| ≤ 15 * (2 * √2) ^ d := by
  have h1 := walks_law b
  have h2 : (2 * √2) ^ b ≤ 3 ^ b := pow_le_pow_left₀ (by positivity) root_lt.le b
  have h3 : (3 : ℝ) ^ b ≤ (2 * √2) ^ d := by
    calc (3 : ℝ) ^ b ≤ 8 ^ b := pow_le_pow_left₀ (by norm_num) (by norm_num) b
      _ = (2 * √2) ^ (2 * b) := by rw [pow_mul, root_sq]
      _ ≤ _ := pow_le_pow_right₀ root_one h
  have h4 := abs_le.1 h1
  have h5 : (0 : ℝ) < 3 ^ b := by positivity
  rw [abs_le]; constructor <;> nlinarith

/-- **The prime number theorem of the network**, with its error. -/
theorem primes_law {d : ℕ} (hd : 0 < d) : |(d : ℝ) * ((primes (ways B167) d).ncard : ℝ) - 3 ^ d| ≤ (14 + 15 * d) * (2 * √2) ^ d := by
  have e : (d : ℝ) * ((primes (ways B167) d).ncard : ℝ) = ∑ x ∈ d.divisorsAntidiagonal, ((moebius x.1 : ℤ) : ℝ) * ((walks B167 x.2 : ℤ) : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (weight_counts nonneg167 d hd)
    simp only [orbitWeight] at h
    push_cast at h
    exact h.symm
  have hm : (1, d) ∈ d.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.2 ⟨one_mul d, hd.ne'⟩
  rw [e, ← add_sum_erase _ _ hm]
  have r : |∑ x ∈ d.divisorsAntidiagonal.erase (1, d), ((moebius x.1 : ℤ) : ℝ) * ((walks B167 x.2 : ℤ) : ℝ)| ≤ 15 * d * (2 * √2) ^ d := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => ?_ : _ ≤ ∑ _x ∈ d.divisorsAntidiagonal.erase (1, d), 15 * (2 * √2) ^ d).trans ?_)
    · obtain ⟨h1, h2⟩ := mem_erase.1 hx
      obtain ⟨h3, -⟩ := Nat.mem_divisorsAntidiagonal.1 h2
      have h4 : 2 ≤ x.1 := by
        by_contra hc
        have h5 : x.1 = 0 ∨ x.1 = 1 := by omega
        rcases h5 with h5 | h5
        · rw [h5, zero_mul] at h3; omega
        · exact h1 (Prod.ext h5 (by rw [h5, one_mul] at h3; exact h3))
      have h6 : 2 * x.2 ≤ d := by rw [← h3]; exact Nat.mul_le_mul_right _ h4
      have h7 : |((moebius x.1 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      rw [abs_mul]
      calc _ ≤ 1 * (15 * (2 * √2) ^ d) := mul_le_mul h7 (short_walks h6) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [sum_const, nsmul_eq_mul]
      have hc : ((d.divisorsAntidiagonal.erase (1, d)).card : ℝ) ≤ d := by
        have h1 : (d.divisorsAntidiagonal.erase (1, d)).card ≤ d := by
          refine (card_erase_le).trans ?_
          rw [← Nat.map_div_right_divisors, card_map]; exact Nat.card_divisors_le_self d
        exact_mod_cast h1
      have : (0 : ℝ) ≤ 15 * (2 * √2) ^ d := by positivity
      nlinarith
  have w := walks_law d
  simp only [moebius_apply_one, Int.cast_one, one_mul]
  have := (abs_add_le (((walks B167 d : ℤ) : ℝ) - 3 ^ d) (∑ x ∈ d.divisorsAntidiagonal.erase (1, d), ((moebius x.1 : ℤ) : ℝ) * ((walks B167 x.2 : ℤ) : ℝ))).trans (add_le_add w r)
  rw [show ∀ a b c : ℝ, a + b - c = a - c + b from fun _ _ _ => by ring]
  refine this.trans (le_of_eq ?_)
  ring

/-- **There are about `3^d/d` prime walks of length `d`.** -/
theorem primes_limit : Tendsto (fun d : ℕ => (d : ℝ) * ((primes (ways B167) d).ncard : ℝ) / 3 ^ d) atTop (𝓝 1) := by
  set r : ℝ := 2 * √2 / 3 with hr
  have r0 : 0 ≤ r := by positivity
  have r1 : r < 1 := by rw [hr, div_lt_one (by norm_num)]; exact root_lt
  have t : Tendsto (fun d : ℕ => 14 * r ^ d + 15 * ((d : ℝ) * r ^ d)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul 14).add ((tendsto_self_mul_const_pow_of_lt_one r0 r1).const_mul 15)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
  filter_upwards [eventually_gt_atTop 0] with d hd
  have h3 : (0 : ℝ) < 3 ^ d := by positivity
  have e : (d : ℝ) * ((primes (ways B167) d).ncard : ℝ) / 3 ^ d - 1 = ((d : ℝ) * ((primes (ways B167) d).ncard : ℝ) - 3 ^ d) / 3 ^ d := by rw [sub_div, div_self h3.ne']
  rw [e, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg h3.le, div_le_iff₀ h3]
  refine (primes_law hd).trans (le_of_eq ?_)
  rw [hr, div_pow]; field_simp

/-! ## The thermal sum -/

theorem exp_series (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h.congr_fun fun n => by rw [smul_eq_mul, div_eq_inv_mul]

/-- **The thermal sum counts the closed walks at random times.** -/
theorem thermal_sum (t : ℝ) : HasSum (fun n : ℕ => Real.exp (-(3 * t)) * (3 * t) ^ n / (n.factorial : ℝ) * (((walks B167 n : ℤ) : ℝ) / 3 ^ n)) (∑ i, Real.exp (-(t * (3 - spec167 i)))) := by
  have h : ∀ i, HasSum (fun n : ℕ => Real.exp (-(3 * t)) * ((t * spec167 i) ^ n / (n.factorial : ℝ))) (Real.exp (-(t * (3 - spec167 i)))) := fun i => by
    have g := (exp_series (t * spec167 i)).mul_left (Real.exp (-(3 * t)))
    rwa [← Real.exp_add, show -(3 * t) + t * spec167 i = -(t * (3 - spec167 i)) by ring] at g
  refine (hasSum_sum fun i _ => h i).congr_fun fun n => ?_
  rw [walks_spec, sum_div, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow, mul_pow]; field_simp

/-- **When it is cold only light is left.** -/
theorem thermal_limit {t : ℝ} (ht : 0 ≤ t) : |∑ i, Real.exp (-(t * (3 - spec167 i))) - 1| ≤ 14 * Real.exp (-((3 - 2 * √2) * t)) := by
  rw [← add_sum_erase _ _ (mem_univ i₀), photon_value, sub_self, mul_zero, neg_zero, Real.exp_zero, add_sub_cancel_left,
    abs_of_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le)]
  refine (sum_le_sum fun i hi => ?_ : _ ≤ ∑ _i ∈ univ.erase i₀, Real.exp (-((3 - 2 * √2) * t))).trans ?_
  · rw [Real.exp_le_exp]
    have := (le_abs_self _).trans (mass_modes i (ne_of_mem_erase hi)).2
    nlinarith
  · rw [sum_const, erase_card, nsmul_eq_mul]; norm_num

end RH.NightLight.WalkLaw

#print axioms RH.NightLight.WalkLaw.walks_law
#print axioms RH.NightLight.WalkLaw.primes_law
#print axioms RH.NightLight.WalkLaw.primes_limit
#print axioms RH.NightLight.WalkLaw.thermal_sum
#print axioms RH.NightLight.WalkLaw.thermal_limit
