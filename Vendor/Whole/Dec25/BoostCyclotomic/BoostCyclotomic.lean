import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The boost and the rotation factor into cyclotomic polynomials

`boostChar k η = ∑_j cosh((k - 2j)η)` and `su2Char k θ = ∑_j cos((k - 2j)θ)` (`RH.BoostRotation`) are one function `cChar k z = ∑_j cosh((k - 2j)z)` at
`z = η` and at `z = iθ`.

* **`cChar_cyclotomic`**: `e^{kz} cChar k z = ∏_{d ∣ k+1, d ≠ 1} Φ_d(e^{2z})` for every complex `z`.
* **`boostChar_cyclotomic`**: `e^{kη} boostChar k η = ∏ Φ_d(e^{2η})`; `boostChar_rapidity_cyclotomic`: at a step of degree `q + 1`,
  `√q^k boostChar k (rapidity q) = ∏ Φ_d(q)`. For `η > 0` every factor is positive (`boost_factor_pos`).
* **`su2Char_cyclotomic`**: `e^{ikθ} su2Char k θ = ∏ Φ_d(e^{2iθ})`; **`su2Char_eq_zero_iff`**: the rotation character vanishes exactly when `e^{2iθ}` is a
  primitive `d`-th root of unity for a divisor `d ≠ 1` of `k + 1`.
* `boostChar_prime`: for `k + 1 = p` prime there is one factor, `Φ_p`.

By name: Mathlib's `Polynomial.prod_cyclotomic_eq_geom_sum`, `Polynomial.isRoot_cyclotomic_iff_charZero`, `Polynomial.cyclotomic_pos'`;
`RH.BoostRotation.exp_rapidity`. No statement here is about the lattice.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BoostCyclotomic

open Finset Polynomial RH.BoostRotation

/-- The divisors `d ≠ 1` of `k + 1`. -/
def divs (k : ℕ) : Finset ℕ := (k + 1).divisors.erase 1

theorem mem_divs {k d : ℕ} : d ∈ divs k ↔ d ∣ k + 1 ∧ d ≠ 1 := by
  unfold divs; rw [mem_erase, Nat.mem_divisors]; exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, Nat.succ_ne_zero k⟩⟩

/-- The value of the cyclotomic product is the geometric sum. -/
theorem prod_eval {R : Type*} [CommRing R] (k : ℕ) (x : R) : ∏ d ∈ divs k, (cyclotomic d R).eval x = ∑ j ∈ range (k + 1), x ^ j := by
  have h := congrArg (eval x) (prod_cyclotomic_eq_geom_sum (Nat.succ_pos k) R)
  rw [eval_prod, eval_finsetSum] at h
  simp only [eval_pow, eval_X] at h
  exact h

/-! ## One function of a complex argument -/

/-- The character at a complex argument. -/
def cChar (k : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range (k + 1), Complex.cosh (((k : ℂ) - 2 * j) * z)

theorem cChar_real (k : ℕ) (η : ℝ) : cChar k η = (boostChar k η : ℂ) := by
  unfold cChar boostChar; push_cast; rfl

theorem cChar_imag (k : ℕ) (θ : ℝ) : cChar k (θ * Complex.I) = (su2Char k θ : ℂ) := by
  unfold cChar su2Char
  push_cast
  exact sum_congr rfl fun j _ => by rw [← mul_assoc, Complex.cosh_mul_I]

/-- The character is a geometric sum. -/
theorem cChar_geom (k : ℕ) (z : ℂ) : Complex.exp (k * z) * cChar k z = ∑ j ∈ range (k + 1), Complex.exp (2 * z) ^ j := by
  have e1 : ∀ j ∈ range (k + 1), Complex.exp (k * z) * Complex.cosh (((k : ℂ) - 2 * j) * z) =
      (Complex.exp (2 * z) ^ (k + 1 - 1 - j) + Complex.exp (2 * z) ^ j) / 2 := fun j hj => by
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [Nat.add_sub_cancel, Complex.cosh, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add,
      Nat.cast_sub hj']
    congr 3 <;> ring
  unfold cChar
  rw [mul_sum, sum_congr rfl e1, ← sum_div, sum_add_distrib, sum_range_reflect (fun j => Complex.exp (2 * z) ^ j) (k + 1)]
  ring

/-- **The boost and the rotation in one identity.** -/
theorem cChar_cyclotomic (k : ℕ) (z : ℂ) :
    Complex.exp (k * z) * cChar k z = ∏ d ∈ divs k, (cyclotomic d ℂ).eval (Complex.exp (2 * z)) := by
  rw [cChar_geom, prod_eval]

/-! ## The boost -/

/-- **The boost character is a product of cyclotomic polynomials**: `e^{kη} boostChar k η = ∏ Φ_d(e^{2η})`, over the divisors `d ≠ 1` of `k + 1`. -/
theorem boostChar_cyclotomic (k : ℕ) (η : ℝ) :
    Real.exp (k * η) * boostChar k η = ∏ d ∈ divs k, (cyclotomic d ℝ).eval (Real.exp (2 * η)) := by
  have h := cChar_geom k η
  rw [cChar_real] at h
  rw [prod_eval]
  exact_mod_cast h

/-- **At a step of degree `q + 1`**: `√q^k boostChar k (rapidity q) = ∏ Φ_d(q)`. -/
theorem boostChar_rapidity_cyclotomic {q : ℝ} (hq : 0 < q) (k : ℕ) :
    √q ^ k * boostChar k (rapidity q) = ∏ d ∈ divs k, (cyclotomic d ℝ).eval q := by
  rw [prod_eval, vacuum_eq_boostChar hq]

/-- Every factor of the boost is positive. -/
theorem boost_factor_pos {η : ℝ} (hη : 0 < η) (d : ℕ) : 0 < (cyclotomic d ℝ).eval (Real.exp (2 * η)) :=
  cyclotomic_pos' d (Real.one_lt_exp_iff.2 (by linarith))

/-- For `k + 1` prime the boost is one cyclotomic polynomial. -/
theorem boostChar_prime {p : ℕ} (hp : p.Prime) (η : ℝ) :
    Real.exp ((p - 1 : ℕ) * η) * boostChar (p - 1) η = (cyclotomic p ℝ).eval (Real.exp (2 * η)) := by
  have h : divs (p - 1) = {p} := by
    unfold divs
    rw [Nat.sub_add_cancel hp.one_le, hp.divisors, erase_insert (by simpa using hp.one_lt.ne)]
  rw [boostChar_cyclotomic, h, prod_singleton]

/-! ## The rotation -/

/-- **The rotation character is the same product on the unit circle**: `e^{ikθ} su2Char k θ = ∏ Φ_d(e^{2iθ})`. -/
theorem su2Char_cyclotomic (k : ℕ) (θ : ℝ) :
    Complex.exp (k * (θ * Complex.I)) * (su2Char k θ : ℂ) = ∏ d ∈ divs k, (cyclotomic d ℂ).eval (Complex.exp (2 * (θ * Complex.I))) := by
  rw [← cChar_imag, cChar_cyclotomic]

/-- **The rotation character vanishes exactly at the roots of unity** whose order divides `k + 1` and is not `1`. -/
theorem su2Char_eq_zero_iff (k : ℕ) (θ : ℝ) :
    su2Char k θ = 0 ↔ ∃ d, d ∣ k + 1 ∧ d ≠ 1 ∧ IsPrimitiveRoot (Complex.exp (2 * (θ * Complex.I))) d := by
  have h := su2Char_cyclotomic k θ
  have h1 : su2Char k θ = 0 ↔ ∏ d ∈ divs k, (cyclotomic d ℂ).eval (Complex.exp (2 * (θ * Complex.I))) = 0 := by
    rw [← h, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _), Complex.ofReal_eq_zero]
  rw [h1, prod_eq_zero_iff]
  constructor
  · rintro ⟨d, hd, h0⟩
    obtain ⟨h2, h3⟩ := mem_divs.1 hd
    exact ⟨d, h2, h3, (isRoot_cyclotomic_iff_charZero (Nat.pos_of_dvd_of_pos h2 (Nat.succ_pos k))).1 h0⟩
  · rintro ⟨d, h2, h3, h0⟩
    exact ⟨d, mem_divs.2 ⟨h2, h3⟩, (isRoot_cyclotomic_iff_charZero (Nat.pos_of_dvd_of_pos h2 (Nat.succ_pos k))).2 h0⟩

/-- **The boost character has no zero.** -/
theorem boostChar_ne_zero {η : ℝ} (hη : 0 < η) (k : ℕ) : boostChar k η ≠ 0 := fun h => by
  have h1 := boostChar_cyclotomic k η
  rw [h, mul_zero] at h1
  exact (prod_pos fun d _ => boost_factor_pos hη d).ne h1

end RH.BoostCyclotomic

#print axioms RH.BoostCyclotomic.cChar_cyclotomic
#print axioms RH.BoostCyclotomic.boostChar_cyclotomic
#print axioms RH.BoostCyclotomic.boostChar_rapidity_cyclotomic
#print axioms RH.BoostCyclotomic.su2Char_eq_zero_iff
#print axioms RH.BoostCyclotomic.boostChar_prime
