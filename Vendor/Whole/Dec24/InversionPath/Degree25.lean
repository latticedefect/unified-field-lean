import Vendor.Whole.Dec19.SelbergCounterexample.SelbergZerosFull
import Vendor.Nov01.BrandtGolden
import Vendor.Nov01.E8Arithmetic
import Vendor.Nov03.HornWick
import Vendor.Whole.Dec14.CMCorners.CMCorners

/-!
# The degree-25 local factor, the fifth roots of unity and the golden plane at 167

Henriksson's degree-25 function in the Selberg class has, at every prime it does not prescribe, the local denominator
`P 0 X = 1 − X²⁵` (`SelbergZeros.P_zero`), and every local denominator satisfies `X²⁵ P t (1/X) = −P t X`
(`SelbergZeros.P_reciprocal`): its roots are closed under the inversion.

* `phi5_golden`: `X⁴ + X³ + X² + X + 1 = (X² + φX + 1)(X² − φ⁻¹X + 1)`, two quadratics `X² − λX + 1` with `λ = −φ` and
  `λ = φ⁻¹`.
* `golden_trace_poly`: both `λ` are roots of `λ² + λ − 1`, the polynomial the Brandt matrix `brandt167` satisfies on
  the golden plane (`RH.Connect.BrandtGolden.brandt_golden_poly_gold1_vendored`).
* `selberg_generic_factor`: `P 0 X = (1 − X)(X² + φX + 1)(X² − φ⁻¹X + 1)(X²⁰ + X¹⁵ + X¹⁰ + X⁵ + 1)`.
* `golden_root_pow`, `golden_divides_iff`: a root of the two golden quadratics is a root of `1 − X^d` exactly when
  `5 ∣ d`; so they divide the generic local factor of degree `d` at `d = 25` and at every multiple of `5`, and at no
  other degree.
* `golden_frobenius_family`: `(X² + φX + q)(X² − φ⁻¹X + q) = X⁴ + X³ + (2q − 1)X² + qX + q²`, the fifth cyclotomic
  polynomial at `q = 1` and the golden plane's Hecke quadratics at `q = 2`.
* `first_exponent`, `weight_window`, `weight_integral_dvd`, `root_of_unity_in_factor`,
  `integral_weight_carries_roots`, `degree25_least`, `degree25_unique`: the arithmetic the degree reduces to. An integer
  weight `d(k + 1)/(2k)` forces `k ∣ d`, which is when the primitive `k`-th roots of unity are roots of `1 − X^d`; `25` is
  the least odd degree with an integer weight in the window at `k = 5`.
* `turokX_exp`, `turokX_root_of_unity`, `turokX_fifth`: Turok's `x` at the modulus `e^{2iθ}` is `4cos²θ`; at
  `e^{2πi/n}` it is the ladder value `ladderS n`; at a fifth root of unity it is `φ²`.
* `fold_of_golden_root`, `e8_fold_in_local_factor`: the fold of the E8 Coxeter element `C`. Its order-5 part `C⁶`
  satisfies the fifth cyclotomic polynomial, and `C⁶ + C²⁴` satisfies `λ² + λ − 1`
  (`RH.Connect.E8Arithmetic`); by the same lemma every root `X` of the golden part of the degree-25 local factor has
  `λ = X + X⁴` with `λ² + λ − 1 = 0`; `C⁶` is itself a root of that local factor, `1 − (C⁶)²⁵ = 0`, and `C = C²⁵ · C⁶`.
* `degree25_golden`: these together.

On the proof path: it puts the local factor of the degree-25 function on the modulus of the sheet swap, where its
fifth roots of unity are the golden rung, and names the one quadratic `λ² + λ − 1` that both that factor's traces and
the Hecke operator on the golden plane at 167 satisfy. It derives neither from the other.
-/

set_option autoImplicit false

namespace RH.InversionPath

open RH.CMCorners RH.Connect.BrandtGolden RH.HornWick.Cusp Matrix
open Complex

/-- `φ⁻¹ = φ − 1`. -/
theorem inv_goldenRatio_eq : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by
  have h := Real.goldenRatio_add_goldenConj
  rw [Real.inv_goldenRatio]
  linarith

/-- **The two golden traces are the roots of `λ² + λ − 1`**: `(−φ)² + (−φ) − 1 = 0` and `(φ⁻¹)² + φ⁻¹ − 1 = 0`. It
is the quadratic of the golden plane at 167. -/
theorem golden_trace_poly :
    (-Real.goldenRatio) ^ 2 + -Real.goldenRatio - 1 = 0 ∧ Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹ - 1 = 0 := by
  have h := Real.goldenRatio_sq
  rw [inv_goldenRatio_eq]
  constructor <;> nlinarith

/-- **The fifth cyclotomic polynomial is two golden Hecke quadratics at `q = 1`**:
`X⁴ + X³ + X² + X + 1 = (X² + φX + 1)(X² − φ⁻¹X + 1)`. -/
theorem phi5_golden (X : ℂ) :
    X ^ 4 + X ^ 3 + X ^ 2 + X + 1 =
      (X ^ 2 + (Real.goldenRatio : ℂ) * X + 1) * (X ^ 2 - ((Real.goldenRatio⁻¹ : ℝ) : ℂ) * X + 1) := by
  have h : ((Real.goldenRatio : ℝ) : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by exact_mod_cast Real.goldenRatio_sq
  have hinv : ((Real.goldenRatio⁻¹ : ℝ) : ℂ) = (Real.goldenRatio : ℂ) - 1 := by
    rw [inv_goldenRatio_eq, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hinv]
  linear_combination X ^ 2 * h

/-- **The generic local factor of the degree-25 function contains the golden quadratics.**
`SelbergZeros.P 0 X = (1 − X)(X² + φX + 1)(X² − φ⁻¹X + 1)(X²⁰ + X¹⁵ + X¹⁰ + X⁵ + 1)`. -/
theorem selberg_generic_factor (X : ℂ) :
    SelbergZeros.P 0 X = (1 - X) *
      ((X ^ 2 + (Real.goldenRatio : ℂ) * X + 1) * (X ^ 2 - ((Real.goldenRatio⁻¹ : ℝ) : ℂ) * X + 1)) *
      (X ^ 20 + X ^ 15 + X ^ 10 + X ^ 5 + 1) := by
  rw [SelbergZeros.P_zero, ← phi5_golden]
  ring

/-- A root of `X⁴ + X³ + X² + X + 1` has `X^d = 1` exactly when `5 ∣ d`. -/
theorem golden_root_pow {X : ℂ} (h : X ^ 4 + X ^ 3 + X ^ 2 + X + 1 = 0) (d : ℕ) : X ^ d = 1 ↔ 5 ∣ d := by
  have h5 : X ^ 5 = 1 := by linear_combination (X - 1) * h
  have hne : X ≠ 1 := by
    rintro rfl
    norm_num at h
  have hord : orderOf X = 5 := by
    rcases (Nat.dvd_prime Nat.prime_five).1 (orderOf_dvd_of_pow_eq_one h5) with h1 | h1
    · exact absurd (orderOf_eq_one_iff.1 h1) hne
    · exact h1
  rw [← orderOf_dvd_iff_pow_eq_one, hord]

/-- `X⁴ + X³ + X² + X + 1` has a complex root. -/
theorem exists_golden_root : ∃ ζ : ℂ, ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
  have hζ := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  refine ⟨Complex.exp (2 * Real.pi * I / (5 : ℕ)), ?_⟩
  have h5 := hζ.pow_eq_one
  have hne := hζ.ne_one (by norm_num)
  have hmul : (Complex.exp (2 * Real.pi * I / (5 : ℕ)) - 1) *
      (Complex.exp (2 * Real.pi * I / (5 : ℕ)) ^ 4 + Complex.exp (2 * Real.pi * I / (5 : ℕ)) ^ 3 +
        Complex.exp (2 * Real.pi * I / (5 : ℕ)) ^ 2 + Complex.exp (2 * Real.pi * I / (5 : ℕ)) + 1) = 0 := by
    linear_combination h5
  exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hne)

/-- **The golden quadratics divide `1 − X^d` exactly at the multiples of five.** Every root of
`(X² + φX + 1)(X² − φ⁻¹X + 1)` is a root of `1 − X^d` if and only if `5 ∣ d`. At `d = 25` it is the degree-25 function's
generic local factor. -/
theorem golden_divides_iff (d : ℕ) :
    (∀ X : ℂ, (X ^ 2 + (Real.goldenRatio : ℂ) * X + 1) * (X ^ 2 - ((Real.goldenRatio⁻¹ : ℝ) : ℂ) * X + 1) = 0 →
      1 - X ^ d = 0) ↔ 5 ∣ d := by
  constructor
  · intro h
    obtain ⟨ζ, hζ⟩ := exists_golden_root
    have h1 := h ζ (by rw [← phi5_golden]; exact hζ)
    exact (golden_root_pow hζ d).1 (sub_eq_zero.1 h1).symm
  · intro hd X hX
    rw [← phi5_golden] at hX
    rw [(golden_root_pow hX d).2 hd, sub_self]

/-- **One family of quartics**: `(X² + φX + q)(X² − φ⁻¹X + q) = X⁴ + X³ + (2q − 1)X² + qX + q²`. At `q = 1` it is the
fifth cyclotomic polynomial; at `q = 2` it is the product of the two Hecke quadratics `X² − λX + 2` of the golden plane
at 167, whose `λ` are the roots of `λ² + λ − 1`. -/
theorem golden_frobenius_family (q X : ℂ) :
    (X ^ 2 + (Real.goldenRatio : ℂ) * X + q) * (X ^ 2 - ((Real.goldenRatio⁻¹ : ℝ) : ℂ) * X + q) =
      X ^ 4 + X ^ 3 + (2 * q - 1) * X ^ 2 + q * X + q ^ 2 := by
  have h : ((Real.goldenRatio : ℝ) : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by exact_mod_cast Real.goldenRatio_sq
  have hinv : ((Real.goldenRatio⁻¹ : ℝ) : ℂ) = (Real.goldenRatio : ℂ) - 1 := by
    rw [inv_goldenRatio_eq, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hinv]
  linear_combination (-(X ^ 2)) * h

/-! ## The fives of the degree

The numbers below are the ones the degree-25 construction's inequalities reduce to, with `d` the degree, `1 − 1/k` the
exponent of the short interval of primes and `w` the exponent of the weight. -/

/-- The first exponent `1 − 1/k` above `3/4` is `4/5`: `3/4 < 1 − 1/k` exactly when `5 ≤ k`. It is why the interval
of primes has length `x^{4/5}`. -/
theorem first_exponent (k : ℕ) (hk : 0 < k) : (3 : ℚ) / 4 < 1 - 1 / k ↔ 5 ≤ k := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    interval_cases k <;> norm_num at h
  · intro h
    have h5 : (5 : ℚ) ≤ k := by exact_mod_cast h
    have h1 : 1 / (k : ℚ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) h5
    linarith

/-- The uniform weight `w = d(k + 1)/(2k)` exceeds `(d + 3)/2` exactly when `d > 3k`. It is the lower bound on the
degree: `15` at `k = 5`. -/
theorem weight_window {k d : ℝ} (hk : 0 < k) : (d + 3) / 2 < d * (k + 1) / (2 * k) ↔ 3 * k < d := by
  have key : d * (k + 1) / (2 * k) - (d + 3) / 2 = (d - 3 * k) / (2 * k) := by
    field_simp
    ring
  rw [← sub_pos, key, div_pos_iff_of_pos_right (by positivity), sub_pos]

/-- **An integer weight forces `k ∣ d`**: if `2k` divides `(k + 1)d`, so that `d(k + 1)/(2k)` is an integer, then
`k ∣ d`. -/
theorem weight_integral_dvd {k d : ℕ} (h : 2 * k ∣ (k + 1) * d) : k ∣ d := by
  have h1 : k ∣ d * (k + 1) := by
    rw [mul_comm]
    exact dvd_trans (dvd_mul_left k 2) h
  exact (Nat.Coprime.dvd_of_dvd_mul_right (by simp : Nat.Coprime k (k + 1))) h1

/-- A primitive `k`-th root of unity is a root of `1 − X^d` exactly when `k ∣ d`. -/
theorem root_of_unity_in_factor {k d : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) : 1 - ζ ^ d = 0 ↔ k ∣ d := by
  rw [sub_eq_zero, eq_comm, hζ.pow_eq_one_iff_dvd]

/-- **The two fives are one divisibility.** If the weight `d(k + 1)/(2k)` is an integer, every primitive `k`-th root of
unity is a root of the generic local factor `1 − X^d`. At `k = 5` the roots are those of the two golden quadratics. -/
theorem integral_weight_carries_roots {k d : ℕ} (h : 2 * k ∣ (k + 1) * d) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) :
    1 - ζ ^ d = 0 :=
  (root_of_unity_in_factor hζ).2 (weight_integral_dvd h)

/-- **Twenty-five is the least odd degree with an integer weight in the window at `k = 5`**: an odd `d` with an integer
`w`, `(d + 3)/2 < w ≤ 3d/5`, has `d ≥ 25`, and `d = 25`, `w = 15` is one. -/
theorem degree25_least :
    (∀ d w : ℕ, Odd d → d + 3 < 2 * w → 5 * w ≤ 3 * d → 25 ≤ d) ∧ (25 + 3 < 2 * 15 ∧ 5 * 15 ≤ 3 * 25) := by
  refine ⟨fun d w hd h1 h2 => ?_, by norm_num⟩
  obtain ⟨e, rfl⟩ := hd
  omega

/-- **With the uniform weight an odd degree below `32` is `25`**: if `3d/5` is an integer, `d > 15`, `d` is odd and
`d < 2 · 16`, then `d = 25`. -/
theorem degree25_unique {d : ℕ} (h1 : 2 * 5 ∣ (5 + 1) * d) (h2 : 3 * 5 < d) (h3 : Odd d) (h4 : d < 2 * 16) : d = 25 := by
  obtain ⟨c, hc⟩ := h1
  obtain ⟨e, he⟩ := h3
  omega

/-- **Turok's `x` at a modulus on the unit circle is `4cos²θ`**: `turokX (e^{2iθ}) = 4cos²θ`. -/
theorem turokX_exp (θ : ℝ) : turokX (Complex.exp (2 * θ * I)) = ((4 * Real.cos θ ^ 2 : ℝ) : ℂ) := by
  have hE : Complex.exp (2 * θ * I) = Complex.exp (θ * I) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hEE : Complex.exp (θ * I) * Complex.exp (-θ * I) = 1 := by
    rw [← Complex.exp_add]
    simp
  unfold turokX
  rw [div_eq_iff (Complex.exp_ne_zero _), hE]
  push_cast
  rw [Complex.cos]
  linear_combination (-(2 * Complex.exp (θ * I) ^ 2 + Complex.exp (θ * I) * Complex.exp (-θ * I) + 1)) * hEE

/-- **A root of unity as modulus sits on the ladder**: Turok's `x` at the modulus `e^{2πi/n}` is `ladderS n`. -/
theorem turokX_root_of_unity (n : ℕ) :
    turokX (Complex.exp (2 * ((Real.pi / n : ℝ) : ℂ) * I)) = ((ladderS n : ℝ) : ℂ) := by
  rw [turokX_exp]
  rfl

/-- At a fifth root of unity Turok's `x` is `φ²`, the golden rung. -/
theorem turokX_fifth :
    turokX (Complex.exp (2 * ((Real.pi / (5 : ℕ) : ℝ) : ℂ) * I)) = ((Real.goldenRatio ^ 2 : ℝ) : ℂ) := by
  rw [turokX_root_of_unity, ladderS_five_vendored]

/-! ## The fold of `E8` in the local factor -/

/-- **The fold of a fifth root of unity.** A root `X` of `X⁴ + X³ + X² + X + 1` is a root of the degree-25 function's
generic local factor, and `λ = X + X⁴` satisfies `λ² + λ − 1 = 0` and `X² − λX + 1 = 0`. The middle statement is the
lemma that folds the `E8` Coxeter element, applied to `X`: the golden part of the local factor is folded by the same
rule as the lattice. -/
theorem fold_of_golden_root {X : ℂ} (h : X ^ 4 + X ^ 3 + X ^ 2 + X + 1 = 0) :
    SelbergZeros.P 0 X = 0 ∧ (X + X ^ 4) * (X + X ^ 4) + (X + X ^ 4) - 1 = 0 ∧ X ^ 2 - (X + X ^ 4) * X + 1 = 0 := by
  have h5 : X ^ 5 = 1 := by linear_combination (X - 1) * h
  have h25 : X ^ 25 = 1 := by rw [show (25 : ℕ) = 5 * 5 from rfl, pow_mul, h5, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [SelbergZeros.P_zero, h25, sub_self]
  · exact RH.Connect.E8Arithmetic.golden_of_cyclotomic_five_vendored X h5 (by linear_combination h)
  · linear_combination (-1 : ℂ) * h5

open RH.Connect.E8Arithmetic in
/-- **The order-5 part of the `E8` Coxeter element is a root of the degree-25 local factor.** With `C` the Coxeter
element: `1 − (C⁶)²⁵ = 0`; `C = C²⁵ · C⁶`, so the 25th power keeps the order-6 part and the 6th power the order-5 part;
`C⁶` satisfies the fifth cyclotomic polynomial; and `C⁶ + C²⁴` satisfies `λ² + λ − 1`. It is the fold of the
Elser–Sloane quasicrystal, stated beside the local factor it is a root of. -/
theorem e8_fold_in_local_factor :
    1 - (coxE8 ^ 6) ^ 25 = 0 ∧ coxE8 = coxE8 ^ 25 * coxE8 ^ 6 ∧
      1 + coxE8 ^ 6 + (coxE8 ^ 6) ^ 2 + (coxE8 ^ 6) ^ 3 + (coxE8 ^ 6) ^ 4 = 0 ∧
      goldE8 = coxE8 ^ 6 + coxE8 ^ 24 ∧ goldE8 * goldE8 + goldE8 - 1 = 0 := by
  refine ⟨?_, by decide +kernel, coxE8_pow_six_cyclotomic5_vendored, goldE8_eq_vendored,
    goldE8_golden_conceptual_vendored⟩
  rw [show (25 : ℕ) = 5 * 5 from rfl, pow_mul, coxE8_pow_six_order_five_vendored, one_pow, sub_self]

/-- **The degree-25 local factor and the golden plane at 167.** In order: every local denominator of the degree-25
function is fixed up to sign by `X ↦ 1/X`; its generic one is `(1 − X)` times the two golden quadratics times
`X²⁰ + X¹⁵ + X¹⁰ + X⁵ + 1`; the two golden traces are roots of `λ² + λ − 1`; the Brandt matrix at 167 satisfies that
quadratic on both golden vectors; the golden quadratics divide `1 − X^d` exactly when `5 ∣ d`; Turok's `x` at a
fifth root of unity is `φ²`; a root of the golden part folds to a root of `λ² + λ − 1`; and the order-5 part of the
`E8` Coxeter element is a root of the local factor and folds to the same quadratic. The statement is a conjunction on one quadratic; it does not derive the degree-25 factor
from level 167 or the reverse. -/
theorem degree25_golden :
    type_of% (@SelbergZeros.P_reciprocal) ∧ type_of% (selberg_generic_factor) ∧ type_of% (golden_trace_poly) ∧
    ((brandt167 * brandt167 + brandt167 - 1) *ᵥ gold1 = 0 ∧ (brandt167 * brandt167 + brandt167 - 1) *ᵥ gold2 = 0) ∧
    type_of% (golden_divides_iff) ∧ type_of% (turokX_fifth) ∧ type_of% (@fold_of_golden_root) ∧
    type_of% (e8_fold_in_local_factor) :=
  ⟨@SelbergZeros.P_reciprocal, selberg_generic_factor, golden_trace_poly,
    ⟨brandt_golden_poly_gold1_vendored, brandt_golden_poly_gold2_vendored⟩, golden_divides_iff, turokX_fifth,
    @fold_of_golden_root, e8_fold_in_local_factor⟩

end RH.InversionPath
