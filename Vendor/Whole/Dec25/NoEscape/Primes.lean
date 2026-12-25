import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Many primes in `(z/32, z]`

`many_primes`: for `z ≥ 2⁶⁰` the interval `(z/32, z]` holds at least `√z` primes. From Mathlib's Chebyshev bounds
`Chebyshev.pi_ge'` (`π(z) ≥ ((z − 1) log 2 − log(z + 2))/log z`) and `Chebyshev.pi_le_log4_mul_div`
(`π(z) ≤ log 4 · z / log √z + √z`). This is the supply of primes for Soundararajan's argument (the primes `p ∈ [√y/2, √y]` of
§3 of his paper; here `(√y/32, √y]`, which Mathlib's constants reach).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.NoEscapeProof

open Real Finset

/-- The primes in `(a, b]`. -/
def primesIoc (a b : ℕ) : Finset ℕ := (Ioc a b).filter Nat.Prime

theorem mem_primesIoc {a b p : ℕ} : p ∈ primesIoc a b ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  rw [primesIoc, mem_filter, mem_Ioc, and_assoc]

theorem primeCounting_eq_add {a b : ℕ} (h : a ≤ b) :
    Nat.primeCounting b = Nat.primeCounting a + (primesIoc a b).card := by
  have hI : Ico (a + 1) (b + 1) = Ioc a b := Finset.ext fun p => by
    rw [Finset.mem_Ico, Finset.mem_Ioc]; omega
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range,
    Nat.primesLE_eq_filter_range, range_eq_Ico, range_eq_Ico,
    ← Ico_union_Ico_eq_Ico (Nat.zero_le (a + 1)) (by omega : a + 1 ≤ b + 1), filter_union,
    card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), primesIoc, hI]

/-- **At least `√z` primes in `(z/32, z]`** for `z ≥ 2⁶⁰`. -/
theorem many_primes {z : ℝ} (hz : 2 ^ 60 ≤ z) : z ≤ ((primesIoc ⌊z / 32⌋₊ ⌊z⌋₊).card : ℝ) ^ 2 := by
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hz1 : 1 < z := lt_of_lt_of_le (by norm_num) hz
  have hz32 : 1 < z / 32 := by rw [lt_div_iff₀ (by norm_num)]; linarith
  set l := Real.log 2 with hl
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  set L := Real.log z with hLdef
  -- `v = z^{1/4}`
  set u := √z with hu
  set v := √u with hv
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = z := Real.sq_sqrt hz0.le
  have hv2 : v ^ 2 = u := Real.sq_sqrt hu0
  have hv4 : v ^ 4 = z := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hv2, hu2]
  have hv15 : 2 ^ 15 ≤ v := by
    by_contra h
    push_neg at h
    have : v ^ 4 < (2 ^ 15) ^ 4 := pow_lt_pow_left₀ h hv0 (by norm_num)
    rw [hv4] at this
    norm_num at this hz
    linarith
  have hvpos : 0 < v := lt_of_lt_of_le (by norm_num) hv15
  -- `41 ≤ L ≤ 4 v`
  have hL41 : 41 ≤ L := by
    have h1 : Real.log (2 ^ 60) ≤ L := Real.log_le_log (by positivity) hz
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hLv : L ≤ 4 * v := by
    have e : L = 4 * Real.log v := by rw [hLdef, ← hv4, Real.log_pow]; push_cast; ring
    have := Real.log_le_sub_one_of_pos hvpos
    linarith
  have hL0 : 0 < L := by linarith
  -- the lower bound at `z`
  have hlow := Chebyshev.pi_ge' hz1
  have hlog2 : Real.log (z + 2) ≤ l + L := by
    have : Real.log (z + 2) ≤ Real.log (2 * z) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hz0.ne'] at this
    exact this
  have hT1 : z * l / L - 2 * l / L - 1 ≤ ((z - 1) * l - Real.log (z + 2)) / L := by
    rw [show z * l / L - 2 * l / L - 1 = (z * l - 2 * l - L) / L by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hL0.le
  have h2l : 2 * l / L ≤ 1 / 20 := by
    rw [div_le_iff₀ hL0]; linarith
  -- the upper bound at `z/32`
  have hup := Chebyshev.pi_le_log4_mul_div hz32
  have hlog4 : Real.log 4 = 2 * l := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog32 : Real.log (z / 32) = L - 5 * l := by
    rw [Real.log_div hz0.ne' (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; push_cast; ring
  have hsq : Real.log √(z / 32) = (L - 5 * l) / 2 := by
    rw [Real.log_sqrt (by positivity), hlog32]
  have hL5 : 0 < L - 5 * l := by linarith
  have hT2 : Real.log 4 * (z / 32) / Real.log √(z / 32) ≤ z * l / L / 7 := by
    rw [hlog4, hsq, div_le_iff₀ (by positivity)]
    rw [show z * l / L / 7 * ((L - 5 * l) / 2) = z * l * (L - 5 * l) / (14 * L) by field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    have hzl : 0 ≤ z * l := by positivity
    nlinarith
  have hT3 : √(z / 32) ≤ u / 5 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 32), div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (5 : ℝ) ≤ √32 := by
      rw [show (5 : ℝ) = √25 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  -- `z / L ≥ v³/4`
  have hQ : v ^ 3 / 4 ≤ z / L := by
    rw [div_le_div_iff₀ (by norm_num) hL0, ← hv4]
    nlinarith [pow_pos hvpos 3]
  -- combine
  have hab : ⌊z / 32⌋₊ ≤ ⌊z⌋₊ := Nat.floor_le_floor (by linarith)
  have hcount := primeCounting_eq_add hab
  have hcard : (Nat.primeCounting ⌊z⌋₊ : ℝ) - Nat.primeCounting ⌊z / 32⌋₊ = (primesIoc ⌊z / 32⌋₊ ⌊z⌋₊).card := by
    rw [hcount]; push_cast; ring
  have hmain : u ≤ ((primesIoc ⌊z / 32⌋₊ ⌊z⌋₊).card : ℝ) := by
    rw [← hcard]
    have hzlL : z * l / L = l * (z / L) := by ring
    have h6 : 0.69 * (v ^ 3 / 4) ≤ l * (z / L) := mul_le_mul (by linarith) hQ (by positivity) (by linarith)
    have hfinal : u ≤ 6 / 7 * (l * (z / L)) - 1 / 20 - 1 - u / 5 := by
      rw [← hv2]
      nlinarith [pow_pos hvpos 2, pow_pos hvpos 3]
    linarith
  calc z = u ^ 2 := hu2.symm
    _ ≤ _ := pow_le_pow_left₀ hu0 hmain 2

end RH.GravityLaw.NoEscapeProof

#print axioms RH.GravityLaw.NoEscapeProof.many_primes
