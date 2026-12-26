import Vendor.Whole.Dec26.RunningElectron.Wobble
import Vendor.Whole.Dec22.YangMillsTheta.AreaTransform

/-!
# The electron is the Wilson torus summed over every area, and its first term is `ζ(2)`

Tom, 2026-12-26: "I'm assuming the that the zeta function is a partiion function here, like feynmann diagram"; "you're missing something the math is giving us"; "look at our wilson loops and lean".

`Wobble.lean` has the electron's partition function in a magnetic field, `x coth x`, and used only its first number, `1/3`. The tree's two-dimensional SU(2) gauge theory has the partition function of the torus of area `A`,
`heatTrace A = Σ e^{−n²A}`, whose transform over the areas is `Γ(s) ζ(2s)` (`RH.YangMillsTheta.mellin_ymTorus`, `mellin_flux`).

* **`electron_is_torus`**: `x coth x = 1 + 2(x/π)² ∫ e^{−(x/π)²A} heatTrace(A) dA`: the electron in a field is the Wilson torus summed over every area, each with the weight of an area law whose tension is the field, `(x/π)²`.
* **`zetas`**: with `y = x/π < 1` it is `1 + 2(ζ(2)y² − ζ(4)y⁴ + ζ(6)y⁶ − …)`. `modes`: as a sum over modes, `1 + 2y² Σ 1/(n² + y²)`.
* **`rate_is_zeta`**, **`rate_is_torus`**, **`rate_is_primes`**: so the rate at which `α` runs, `1/(3π)`, is `2ζ(2)/π³`: the total of the Wilson torus over every area, and a product over the primes.

**The bent line.** An electron that is kicked by `η` has a path with a bend. A Wilson loop along it gives off light at the bend, to first order in `α`, by `η coth η − 1` (`bend`).
* **`across`**: the light between the two arms of the bend is `η/sinh η`. **`wobble_is_across`**: that is the electron's `g − 2` at that kick, times `α/2π`.
* **`bend_is_torus`**: the bend is `cosh η` times it, less the straight line's `1`; and it is the Wilson torus over every area again, with the tension `(η/π)²`. **`loop_is_bend`**: the loop that makes `α` run is a function of the bend at half the kick.

**What it teaches.** The three things found for the electron, how `α` runs, how the spin wobbles and how much light a kick gives off, are one function, and that function is the gauge theory's own torus read over all areas. Zeta comes in because both sides count the
same modes `n²`: the electron's levels in imaginary time, and the squares `(2j + 1)²` of the spins `j` that go round the torus. The primes are in the rate of `α` by Euler's product.

**Triviality check.** `electron_is_torus` is the expansion of the hyperbolic cotangent (Euler; `cot_series_rep'`) and the transform of an exponential; what is new is that the two sides are objects the tree already had for other reasons. The torus is in two dimensions and its
group is SU(2), not light's U(1); the match is of the modes `n²`, not of a common action. `zetas` is Euler's. `bend` as the light given off is the standard one-loop result for a Wilson line with a corner (Polyakov; Korchemsky and Radyushkin), put in;
`across` is its integral. `rate_is_primes` is Euler's product at `s = 2`.

What is not here: a reason in the gauge theory for the sum over areas; the same for the four-dimensional lattice; the zeros of `ζ`, which do not enter, since only its values at even whole numbers do; the value of `α`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RunningElectron

open Real Set Filter Topology MeasureTheory RH.YangMillsTheta

/-! ## The electron's partition function, mode by mode -/

theorem summable_modes (y : ℝ) : Summable fun k : ℕ => 1 / (((k : ℝ) + 1) ^ 2 + y ^ 2) := by
  have h : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    exact this.congr fun k => by push_cast; ring
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg y])

/-- **Mode by mode**: `πy coth πy = 1 + 2y² Σ 1/(n² + y²)`. -/
theorem modes {y : ℝ} (hy : 0 < y) : π * y * coth (π * y) = 1 + 2 * y ^ 2 * ∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ 2 + y ^ 2) := by
  have hyI : ((y : ℂ) * Complex.I) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  have h := cot_series_rep' hyI
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hs : sinh (π * y) ≠ 0 := (sinh_pos_iff.2 (by positivity)).ne'
  have hs' : ((sinh (π * y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  have e1 : Complex.cot (π * ((y : ℂ) * Complex.I)) = -Complex.I * ((coth (π * y) : ℝ) : ℂ) := by
    have a : (π : ℂ) * ((y : ℂ) * Complex.I) = ((π * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [Complex.cot, a, Complex.cos_mul_I, Complex.sin_mul_I, coth, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast at hs' ⊢
    field_simp
    rw [Complex.I_sq]; ring
  have e2 : ∀ k : ℕ, 1 / ((y : ℂ) * Complex.I - (k + 1)) + 1 / ((y : ℂ) * Complex.I + (k + 1)) = -2 * y * Complex.I * ((1 / (((k : ℝ) + 1) ^ 2 + y ^ 2) : ℝ) : ℂ) := fun k => by
    have hp : ((k : ℝ) + 1) ^ 2 + y ^ 2 ≠ 0 := by positivity
    have hp' : ((k : ℂ) + 1) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hp
    have hpr : ((y : ℂ) * Complex.I - (k + 1)) * ((y : ℂ) * Complex.I + (k + 1)) = -(((k : ℂ) + 1) ^ 2 + (y : ℂ) ^ 2) := by linear_combination (y : ℂ) ^ 2 * Complex.I_sq
    have hne : ((y : ℂ) * Complex.I - (k + 1)) * ((y : ℂ) * Complex.I + (k + 1)) ≠ 0 := by rw [hpr]; exact neg_ne_zero.2 hp'
    rw [div_add_div _ _ (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), hpr]
    push_cast
    field_simp
    ring
  rw [e1, tsum_congr e2, tsum_mul_left, ← Complex.ofReal_tsum] at h
  have h2 : (π : ℂ) * y * ((coth (π * y) : ℝ) : ℂ) = 1 + 2 * (y : ℂ) ^ 2 * ((∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    have h3 := congrArg (fun z => z * (Complex.I * y)) h
    have h4 : 1 / ((y : ℂ) * Complex.I) * (Complex.I * y) = 1 := by field_simp
    linear_combination h3 + h4 + ((π : ℂ) * y * ((coth (π * y) : ℝ) : ℂ) - 2 * (y : ℂ) ^ 2 * ((∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ 2 + y ^ 2) : ℝ) : ℂ)) * Complex.I_sq
  exact_mod_cast h2

/-- **The electron's partition function is made of the values of `ζ`**: for `y < 1`, `πy coth πy = 1 + 2 (ζ(2) y² − ζ(4) y⁴ + ζ(6) y⁶ − …)`. -/
theorem zetas {y : ℝ} (hy : 0 < y) (h1 : y < 1) : HasSum (fun k : ℕ => (-1 : ℂ) ^ k * riemannZeta (2 * k + 2 : ℕ) * (y : ℂ) ^ (2 * k + 2)) (((π * y * coth (π * y) - 1) / 2 : ℝ) : ℂ) := by
  let f : ℕ × ℕ → ℝ := fun p => (-1) ^ p.2 * (y ^ 2 / ((p.1 : ℝ) + 1) ^ 2) ^ (p.2 + 1)
  have hy2 : y ^ 2 < 1 := pow_lt_one₀ hy.le h1 two_ne_zero
  have hm : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by simpa using summable_modes 0
  have hn1 : ∀ n : ℕ, (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := fun n => one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hf : Summable f := by
    have hg : Summable fun p : ℕ × ℕ => 1 / ((p.1 : ℝ) + 1) ^ 2 * (y ^ 2) ^ p.2 :=
      hm.mul_of_nonneg (summable_geometric_of_lt_one (by positivity) hy2) (fun n => by positivity) (fun k => by positivity)
    refine Summable.of_norm_bounded hg fun p => ?_
    have h2 : y ^ 2 / ((p.1 : ℝ) + 1) ^ 2 ≤ y ^ 2 := div_le_self (by positivity) (hn1 _)
    have h3 : y ^ 2 / ((p.1 : ℝ) + 1) ^ 2 ≤ 1 / ((p.1 : ℝ) + 1) ^ 2 := by gcongr
    show ‖(-1 : ℝ) ^ p.2 * (y ^ 2 / ((p.1 : ℝ) + 1) ^ 2) ^ (p.2 + 1)‖ ≤ _
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_of_nonneg (by positivity), pow_succ, mul_comm]
    exact mul_le_mul h3 (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)
  have hrow : ∀ n : ℕ, HasSum (fun k => f (n, k)) (y ^ 2 * (1 / (((n : ℝ) + 1) ^ 2 + y ^ 2))) := fun n => by
    have h2 : |-(y ^ 2 / ((n : ℝ) + 1) ^ 2)| < 1 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact (div_le_self (by positivity) (hn1 n)).trans_lt hy2
    have h3 := (hasSum_geometric_of_abs_lt_one h2).mul_left (y ^ 2 / ((n : ℝ) + 1) ^ 2)
    have hp : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have hq : ((n : ℝ) + 1) ^ 2 + y ^ 2 ≠ 0 := by positivity
    have e : y ^ 2 / ((n : ℝ) + 1) ^ 2 * (1 - -(y ^ 2 / ((n : ℝ) + 1) ^ 2))⁻¹ = y ^ 2 * (1 / (((n : ℝ) + 1) ^ 2 + y ^ 2)) := by
      rw [sub_neg_eq_add, show 1 + y ^ 2 / ((n : ℝ) + 1) ^ 2 = (((n : ℝ) + 1) ^ 2 + y ^ 2) / ((n : ℝ) + 1) ^ 2 by field_simp, inv_div]
      field_simp
    rw [e] at h3
    refine h3.congr_fun fun k => ?_
    show (-1 : ℝ) ^ k * (y ^ 2 / ((n : ℝ) + 1) ^ 2) ^ (k + 1) = _
    rw [neg_pow (y ^ 2 / ((n : ℝ) + 1) ^ 2) k]; ring
  have htot : ∑' p, f p = (π * y * coth (π * y) - 1) / 2 := by
    rw [hf.tsum_prod, tsum_congr fun n => (hrow n).tsum_eq, tsum_mul_left, modes hy]; ring
  have hcol : HasSum (fun k => ∑' n, f (n, k)) (∑' p, f p) := by
    have h2 := hf.prod_symm
    have h3 := h2.hasSum.prod_fiberwise fun k => (h2.prod_factor k).hasSum
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq f]
    exact h3
  rw [htot] at hcol
  have h4 := Complex.hasSum_ofReal.2 hcol
  refine h4.congr_fun fun k => ?_
  rw [zeta_nat_eq_tsum_of_gt_one (by omega), Summable.tsum_eq_zero_add (by simpa using (Complex.summable_ofReal.2 (Real.summable_one_div_nat_pow.2 (show 1 < 2 * k + 2 by omega))))]
  simp only [CharP.cast_eq_zero, ne_eq, Nat.add_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, and_false, not_false_eq_true, zero_pow, div_zero, zero_add]
  rw [Complex.ofReal_tsum, mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  show (-1 : ℂ) ^ k * (1 / ((n + 1 : ℕ) : ℂ) ^ (2 * k + 2) * (y : ℂ) ^ (2 * k + 2)) = (((-1 : ℝ) ^ k * (y ^ 2 / ((n : ℝ) + 1) ^ 2) ^ (k + 1) : ℝ) : ℂ)
  push_cast
  rw [div_pow, ← pow_mul, ← pow_mul, show 2 * (k + 1) = 2 * k + 2 by ring]
  ring

/-! ## The Wilson torus, over every area -/

/-- **The Wilson torus summed over every area `A`, each weighed by the area law `e^{−y²A}`**, is the electron's sum over modes. -/
theorem areas (y : ℝ) : ∫ A in Ioi (0 : ℝ), exp (-y ^ 2 * A) * heatTrace A = ∑' k : ℕ, 1 / (((k : ℝ) + 1) ^ 2 + y ^ 2) := by
  have hc : ∀ k : ℕ, -(((k : ℝ) + 1) ^ 2 + y ^ 2) < 0 := fun k => by
    have : 0 < ((k : ℝ) + 1) ^ 2 + y ^ 2 := by positivity
    linarith
  have hi : ∀ k : ℕ, ∫ A in Ioi (0 : ℝ), exp (-(((k : ℝ) + 1) ^ 2 + y ^ 2) * A) = 1 / (((k : ℝ) + 1) ^ 2 + y ^ 2) := fun k => by
    rw [integral_exp_mul_Ioi (hc k), mul_zero, exp_zero, neg_div_neg_eq]
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun (k : ℕ) A => exp (-(((k : ℝ) + 1) ^ 2 + y ^ 2) * A))
    (fun k => integrableOn_exp_mul_Ioi (hc k) 0) (by simpa only [norm_eq_abs, abs_exp, hi] using summable_modes y)
  rw [← tsum_congr hi, h.tsum_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun A hA => ?_
  have hA : 0 < A := hA
  have h1 := (hasSum_heatTrace hA).mul_left (exp (-y ^ 2 * A))
  rw [← h1.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [← exp_add]; congr 1; ring

/-- **The electron in a field is the Wilson torus over every area**: `x coth x = 1 + 2(x/π)² ∫ e^{−(x/π)²A} Z(A) dA`, `Z(A) = Σ e^{−n²A}` the tree's torus of area `A`. The field is the tension of the area law. -/
theorem electron_is_torus {x : ℝ} (hx : 0 < x) : x * (cosh (2 * x / 2) / sinh x) = 1 + 2 * (x / π) ^ 2 * ∫ A in Ioi (0 : ℝ), exp (-(x / π) ^ 2 * A) * heatTrace A := by
  have h := modes (div_pos hx pi_pos)
  rw [mul_div_cancel₀ x pi_pos.ne'] at h
  rw [areas, ← h, coth, mul_div_cancel_left₀ x two_ne_zero]

/-- Over every area with no weight the torus gives `ζ(2)`. -/
theorem areas_total : ((∫ A in Ioi (0 : ℝ), heatTrace A : ℝ) : ℂ) = riemannZeta 2 := by
  have h := areas 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_mul, exp_zero, one_mul, add_zero] at h
  rw [h, zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)]
  push_cast
  refine tsum_congr fun k => ?_
  norm_cast

/-! ## The rate of `α` -/

/-- **The rate at which `α` runs is `2ζ(2)/π³`.** -/
theorem rate_is_zeta : ((answer 2 / π : ℝ) : ℂ) = 2 * riemannZeta 2 / π ^ 3 := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  rw [riemannZeta_two, answer]; push_cast; field_simp; norm_num

/-- **And so it is the total of the Wilson torus over every area.** -/
theorem rate_is_torus (a : ℝ) : Tendsto (fun η => invAlpha a η + 2 / π ^ 3 * (∫ A in Ioi (0 : ℝ), heatTrace A) * η) atTop (𝓝 (a + 5 / (9 * π))) := by
  have h : (∫ A in Ioi (0 : ℝ), heatTrace A) = π ^ 2 / 6 := by
    have := areas_total
    rw [riemannZeta_two] at this
    exact_mod_cast this
  refine (rate_is_answer a).congr fun η => ?_
  rw [h, answer]; field_simp; ring

/-- **And a product over the primes.** -/
theorem rate_is_primes : HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-2 : ℂ))⁻¹) (((answer 2 / π : ℝ) : ℂ) * π ^ 3 / 2) := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have h := riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)
  convert h using 1
  rw [rate_is_zeta]; field_simp

/-! ## The bent line -/

/-- **The light between the two arms of a bent line**: at the bend `η`, summed over how much further out one end is than the other, it is `η/sinh η`. -/
theorem across {η : ℝ} (hη : 0 < η) : ∫ r in Ioi (0 : ℝ), 1 / (1 + 2 * r * cosh η + r ^ 2) = η / sinh η := by
  have hs := sinh_pos_iff.2 hη
  have hf : ∀ r : ℝ, 1 + 2 * r * cosh η + r ^ 2 = (r + exp (-η)) * (r + exp η) := fun r => by
    have h1 : exp (-η) * exp η = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    rw [cosh_eq]; linear_combination -h1
  let P : ℝ → ℝ := fun r => (log (r + exp (-η)) - log (r + exp η)) / (2 * sinh η)
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt P (1 / (1 + 2 * r * cosh η + r ^ 2)) r := fun r hr => by
    have hr : 0 ≤ r := hr
    have h1 : 0 < r + exp (-η) := by positivity
    have h2 : 0 < r + exp η := by positivity
    refine (((((hasDerivAt_id' r).add_const _).log h1.ne').fun_sub (((hasDerivAt_id' r).add_const _).log h2.ne')).div_const _).congr_deriv ?_
    have e : 2 * sinh η = (r + exp η) - (r + exp (-η)) := by rw [sinh_eq]; ring
    have e0 : (r + exp η) - (r + exp (-η)) ≠ 0 := by rw [← e]; positivity
    rw [hf, e]
    generalize r + exp (-η) = u at *
    generalize r + exp η = v at *
    have h1' := h1.ne'
    have h2' := h2.ne'
    field_simp
  have hl : Tendsto P atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => log ((r + exp (-η)) / (r + exp η))) atTop (𝓝 0) := by
      rw [← log_one]
      refine (continuousAt_log one_ne_zero).tendsto.comp ?_
      have h1 : Tendsto (fun r : ℝ => 1 - (exp η - exp (-η)) / (r + exp η)) atTop (𝓝 (1 - 0)) := (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_id)).const_sub 1
      rw [sub_zero] at h1
      refine h1.congr' ((eventually_ge_atTop 0).mono fun r hr => ?_)
      have : r + exp η ≠ 0 := by positivity
      field_simp; ring
    have h2 := h.div_const (2 * sinh η)
    rw [zero_div] at h2
    refine h2.congr' ((eventually_ge_atTop 0).mono fun r hr => ?_)
    show log ((r + exp (-η)) / (r + exp η)) / (2 * sinh η) = (log (r + exp (-η)) - log (r + exp η)) / (2 * sinh η)
    rw [log_div (by positivity) (by positivity)]
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ 1 / (1 + 2 * r * cosh η + r ^ 2) := fun r hr => by
    have hr : 0 < r := hr
    have := cosh_pos η
    positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hl]
  show 0 - (log (0 + exp (-η)) - log (0 + exp η)) / (2 * sinh η) = _
  rw [zero_add, zero_add, log_exp, log_exp]
  field_simp
  ring

/-- **The wobble is the light between the two arms of the electron's bent path.** -/
theorem wobble_is_across (α : ℝ) {η : ℝ} (hη : 0 < η) : anomaly α η = α / (2 * π) * ∫ r in Ioi (0 : ℝ), 1 / (1 + 2 * r * cosh η + r ^ 2) := by
  rw [wobble α hη, across hη]

/-- What a bent line gives off: the light between its arms, less that of a straight line. -/
def bend (η : ℝ) : ℝ := η * coth η - 1

/-- **A bent line is the Wilson torus over every area too.** -/
theorem bend_is_torus {η : ℝ} (hη : 0 < η) : bend η = cosh η * (∫ r in Ioi (0 : ℝ), 1 / (1 + 2 * r * cosh η + r ^ 2)) - 1 ∧
    bend η = 2 * (η / π) ^ 2 * ∫ A in Ioi (0 : ℝ), exp (-(η / π) ^ 2 * A) * heatTrace A := by
  constructor
  · rw [across hη, bend, coth]; ring
  · have h := electron_is_torus hη
    rw [mul_div_cancel_left₀ η two_ne_zero] at h
    rw [bend, coth, h]; ring

/-- **The running, in bends**: the loop is the bend at half the kick. -/
theorem loop_is_bend {φ : ℝ} (hφ : 0 < φ) : loop φ = (bend φ * (1 - coth φ ^ 2 / 3) + 1 / 9) / 2 := by rw [loop_eq hφ, bend]

end RH.RunningElectron
