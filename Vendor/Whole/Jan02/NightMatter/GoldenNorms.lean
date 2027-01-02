import Vendor.Whole.Jan02.NightMatter.GoldenFrobenius
import Vendor.Whole.Dec30.IcosianPrimes.InertCount

/-!
# Which primes a golden number can have

**Tom's text** (thesis, chapter 6, §6.3.2): each sector of the network at 167 adds its own share to the resolvent of light, and the golden pair's share at 137 is `(2 − 137)/(137² + 137 − 1) = −135/18905`. The port has `137² + 137 − 1 = 18905`, `18905 = 5 · 19 · 199`, `199 = 197 + 2`
(`RH.Thesis.Framework` names `orbita_denominator`, `golden_denom_framework`, `golden_denom_lucas_twin`, in `Dec31/ThesisCh6/FrameworkAlpha.lean`). Here the number gets its object.

* **`golden_denominator`**: `18905` is the determinant of `137 − B₂` on the golden plane, and that is the norm of the golden number `137 + φ`. At any `β` it is `β² + β − 1`.
* **`inert_divides`**: a prime that leaves `2` or `3` modulo 5 divides the norm of a golden number only if it divides the number.
* **`primes_of_norm`**: so if `x` and `y` have no common factor, the norm of `x + yφ` has only the prime 5 and primes that leave `1` or `4` modulo 5. **`why_these`**: 5, 19 and 199 are such, and so are the 11, 19, 109, 271 that `RH.NightMatter.GoldenFrobenius.numbers` counts at 2, 3, 7, 13. At 5 and 11 the
  golden number is whole, `7` and `12`, and the norm is its square, `49` and `144`.

**What it teaches.** The factors of these numbers are not signs of other levels of the theory. They are the primes that split in `ℤ[φ]`, as every factor of every such number must be. **`199 = 197 + 2` is a coincidence**: nothing joins 199 to the electron's level.

**What it is not.** Anything about the value of `α`, or about why the resolvent is read at 137.

**Triviality check.** Quadratic reciprocity at 5, used by name (`RH.IcosianPrimes`' `no_root_mod`).
-/

set_option autoImplicit false

namespace RH.NightMatter.GoldenNorms

open Matrix RH.NightMatter.GoldenFrobenius RH.ThesisCh5.GoldenSurface RH.Connect.BrandtGolden
open RH.ThesisCh7.GoldenPID (Zφ norm_apply)

/-- **The golden share's denominator is a determinant and a norm.** -/
theorem golden_denominator (β : ℤ) : (β • (1 : Matrix (Fin 2) (Fin 2) ℤ) - goldBlock).det = (β • (1 : Zφ) - -QuadraticAlgebra.omega).norm ∧
    (β • (1 : Zφ) - -QuadraticAlgebra.omega).norm = β ^ 2 + β - 1 := by
  constructor
  · rw [← det_goldenRep, map_sub, map_zsmul, map_one, step_two]
  · have t : tr (-QuadraticAlgebra.omega) = -1 := by simp [tr]
    have n : (-QuadraticAlgebra.omega : Zφ).norm = -1 := by rw [norm_apply]; simp
    rw [norm_line_one, t, n]; ring

/-- At 137. -/
theorem at_137 : ((137 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) - goldBlock).det = 18905 ∧ (18905 : ℤ) = 5 * 19 * 199 := by
  rw [(golden_denominator 137).1, (golden_denominator 137).2]; norm_num

/-- **A prime `≡ ±2 (mod 5)` divides a golden norm only by dividing the number.** -/
theorem inert_divides {p : ℕ} (hp : p.Prime) (h5 : p % 5 = 2 ∨ p % 5 = 3) {z : Zφ} (h : (p : ℤ) ∣ z.norm) : (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
  have : Fact p.Prime := ⟨hp⟩
  rw [norm_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at h
  generalize (z.re : ZMod p) = x at h ⊢
  generalize (z.im : ZMod p) = y at h ⊢
  by_cases h2 : p = 2
  · subst h2; revert x y; decide
  · have y0 : y = 0 := by
      by_contra hy
      refine RH.IcosianPrimes.no_root_mod p h2 h5 (-(x / y)) ?_
      field_simp
      linear_combination h
    subst y0
    have : x * x = 0 := by linear_combination h
    exact ⟨mul_self_eq_zero.1 this, rfl⟩

/-- **The primes of a golden norm** without a common factor: 5, and those that leave 1 or 4 modulo 5. -/
theorem primes_of_norm {p : ℕ} (hp : p.Prime) {z : Zφ} (hz : IsCoprime z.re z.im) (h : (p : ℤ) ∣ z.norm) : p = 5 ∨ p % 5 = 1 ∨ p % 5 = 4 := by
  by_contra hn
  push Not at hn
  have h0 : p % 5 ≠ 0 := fun h0 => hn.1 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.dvd_of_mod_eq_zero h0)).symm
  have h5 : p % 5 = 2 ∨ p % 5 = 3 := by omega
  obtain ⟨a, b⟩ := inert_divides hp h5 h
  have u := hz.isUnit_of_dvd' a b
  exact (Nat.prime_iff_prime_int.1 hp).not_isUnit u

/-- **Why these primes**: every prime factor of `18905` leaves `1` or `4` modulo 5 or is 5, because `18905` is the norm of `137 + φ`. -/
theorem why_these {p : ℕ} (hp : p.Prime) (h : p ∣ 18905) : p = 5 ∨ p % 5 = 1 ∨ p % 5 = 4 := by
  refine primes_of_norm (z := (137 : ℤ) • (1 : Zφ) - -QuadraticAlgebra.omega) hp ?_ ?_
  · have r : ((137 : ℤ) • (1 : Zφ) - -QuadraticAlgebra.omega).im = 1 := by
      have h := (parts 137 1 (-QuadraticAlgebra.omega)).2
      rw [one_smul] at h
      rw [h]; simp
    rw [r]; exact isCoprime_one_right
  · rw [(golden_denominator 137).2]
    have : ((18905 : ℕ) : ℤ) = 137 ^ 2 + 137 - 1 := by norm_num
    rw [← this]; exact_mod_cast h

end RH.NightMatter.GoldenNorms

#print axioms RH.NightMatter.GoldenNorms.golden_denominator
#print axioms RH.NightMatter.GoldenNorms.at_137
#print axioms RH.NightMatter.GoldenNorms.inert_divides
#print axioms RH.NightMatter.GoldenNorms.primes_of_norm
#print axioms RH.NightMatter.GoldenNorms.why_these
