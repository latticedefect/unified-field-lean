import Vendor.Whole.Dec29.LehmerMahler.Family
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Zagier's dimensions, words in odd generators, and the tail of the `E_n` family: one cubic `1 − x² − x³`

Mined from OpenAI's release of 31 December 2026: their `DeligneDrinfeld.lean` (the free Lie algebra on generators of
weights `3, 5, 7, …`, `oddWeight k = 2k + 3`; named in `DeligneDrinfeld.lean` here). The generating series of those
weights is `x³/(1 − x²)`. Words in them are therefore counted by `1/(1 − x³/(1 − x²)) = (1 − x²)/(1 − x² − x³)`.
Zagier's conjectured dimensions of multiple zeta values of weight `n` are `d_n`, with `Σ d_n xⁿ = 1/(1 − x² − x³)`.

**What is proved here** (no hypothesis):
* **`dz_series`**: with `d₀ = 1`, `d₁ = 0`, `d₂ = 1`, `d_{n+3} = d_{n+1} + d_n`, `(1 − X² − X³) · Σ d_n Xⁿ = 1` in
  `ℤ⟦X⟧`. `dz_values`: `1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12`.
* **`gOdd_mul`**: the series `G = Σ_{n odd, n ≥ 3} Xⁿ` of the generators satisfies `G (1 − X²) = X³`.
* **`words_series`**: `(1 − G) · ((1 − X²) Σ d_n Xⁿ) = 1`. So the series of words in the odd generators,
  `(1 − G)⁻¹ = Σ_k Gᵏ`, is `(1 − X²)/(1 − X² − X³)`.
* **`En_tail`**: the tree's `E_n` family (`RH.LehmerMahler.En_mul`, `Vendor/Whole/Dec29/LehmerMahler/Family.lean`) has
  `(X − 1) E_n = X^{m+4}(X³ − X − 1) − (1 − X² − X³)`. **`reciprocal`**: `x³(1 − x⁻² − x⁻³) = x³ − x − 1`. The head
  cubic is the reciprocal of the tail.

**A comparison, not a theorem.** The denominator of Zagier's series and of the words in odd generators, `1 − x² − x³`, is
the tail of `(x − 1)E_n`. Its reciprocal `x³ − x − 1` is the head, and its real root is the plastic number. That the two
share this cubic is recorded here as a coincidence of formulas. No map between multiple zeta values and the `E_n`
Coxeter elements is claimed.

**What is not proved here.** That the dimensions of multiple zeta values are `d_n` (Zagier's conjecture; Brown's theorem
gives the upper bound by motivic MZVs, not in Lean here). Also not proved: Deligne–Drinfeld itself, and that the
enveloping algebra of the free Lie algebra is the word algebra counted here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SmallOpen

open PowerSeries

/-- Zagier's dimensions: `d₀ = 1`, `d₁ = 0`, `d₂ = 1`, `d_{n+3} = d_{n+1} + d_n`. -/
def dz : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | n + 3 => dz (n + 1) + dz n

theorem dz_values : (List.range 13).map dz = [1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12] := by decide

/-- **`(1 − X² − X³) Σ d_n Xⁿ = 1`.** -/
theorem dz_series : (1 - X ^ 2 - X ^ 3 : PowerSeries ℤ) * mk dz = 1 := by
  ext n
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_X_pow_mul', coeff_X_pow_mul', coeff_mk, coeff_one]
  rcases n with _ | _ | _ | n
  · simp [dz]
  · simp [dz]
  · simp [dz]
  · rw [if_pos (by omega), if_pos (by omega), coeff_mk, coeff_mk, if_neg (by omega),
      show n + 1 + 1 + 1 - 2 = n + 1 by omega, show n + 1 + 1 + 1 - 3 = n by omega]
    show dz (n + 3) - dz (n + 1) - dz n = 0
    simp only [dz]; ring

/-- The generators' weights `3, 5, 7, …` as a series. -/
def gOdd : PowerSeries ℤ := mk fun n => if Odd n ∧ 3 ≤ n then 1 else 0

/-- **`G (1 − X²) = X³`.** -/
theorem gOdd_mul : gOdd * (1 - X ^ 2) = X ^ 3 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', gOdd, coeff_mk, coeff_mk, coeff_X_pow]
  simp only [Nat.odd_iff]
  split_ifs <;> omega

/-- **Words in the odd generators**: `(1 − G) · ((1 − X²) Σ d_n Xⁿ) = 1`. -/
theorem words_series : (1 - gOdd) * ((1 - X ^ 2) * mk dz) = 1 := by
  calc (1 - gOdd) * ((1 - X ^ 2) * mk dz) = ((1 - X ^ 2) - gOdd * (1 - X ^ 2)) * mk dz := by ring
    _ = (1 - X ^ 2 - X ^ 3) * mk dz := by rw [gOdd_mul]
    _ = 1 := dz_series

/-- **The tail of the `E_n` family is `−(1 − X² − X³)`.** -/
theorem En_tail (m : ℕ) : (Polynomial.X - 1) * RH.LehmerMahler.En m =
    Polynomial.X ^ (m + 4) * (Polynomial.X ^ 3 - Polynomial.X - 1) - (1 - Polynomial.X ^ 2 - Polynomial.X ^ 3) := by
  rw [RH.LehmerMahler.En_mul]; ring

/-- **The head cubic is the reciprocal of the tail**: `x³(1 − x⁻² − x⁻³) = x³ − x − 1`. -/
theorem reciprocal {K : Type*} [Field K] {x : K} (hx : x ≠ 0) : x ^ 3 * (1 - x⁻¹ ^ 2 - x⁻¹ ^ 3) = x ^ 3 - x - 1 := by
  field_simp

end RH.SmallOpen

#print axioms RH.SmallOpen.dz_values
#print axioms RH.SmallOpen.dz_series
#print axioms RH.SmallOpen.gOdd_mul
#print axioms RH.SmallOpen.words_series
#print axioms RH.SmallOpen.En_tail
#print axioms RH.SmallOpen.reciprocal
