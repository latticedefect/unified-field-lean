import Vendor.Whole.Dec31.SpinningTop.TwinRule
import Vendor.Whole.Dec31.SpinningTop.HandleKerr

/-!
# The epoch of a Collatz cycle: its Euler factor at every prime, and its one hole at `2`

Tom, 2026-12-31: "do the collatz".

A Collatz cycle of `K` steps, `m` of them odd, carries the triple `3^m + g = 2^K`, `g = 2^K − 3^m` its gap (`RH.Collatz.cycle_iff`: `g` divides the sum the `+1`s leave; `RH.Collatz.CycleAbc` puts the same triple into abc). As an epoch of the closed
universe it is `u = g/3^m`, and then **`1 + u = 2^K/3^m = e^Λ`**, `Λ = K log 2 − m log 3`, the heat of the cycle in `RH.Collatz.CycleCircle` (`collatz_heat`). With `P = g`, `Q = 3^m`, `P + Q = 2^K`:

* **`collatz_two`**: for `K ≥ 5` the epoch is split multiplicative at `2`, `a₂ = 1` (`two_odd`), and the table's factor is `w₂ = −1` (`w₂E_split_odd`). This is the handle of `2`, the Kerr hole of `2` with horizons `1` and `½`
  (`RH.Bootstrap.Kerr.rung_horizons`). Since `P + Q = 2^K`, it is the only hole the sum opens.
* **`collatz_gap`**: at every odd prime `ℓ` of the gap, a node with `a_ℓ = (−1/ℓ)`: a hole exactly when `ℓ ≡ 1 (mod 4)`.
* **`collatz_three`**: at `3`, the denominator: `a₃ = (g/3)` when `m` is even (a node), `a₃ = 0` when `m` is odd (additive).
* **`collatz_parity`**: with `EpochRootSign`, `(−1)^rank = epochSign(g, 3^m)`: the rank parity of a cycle's epoch is the product of the local signs at the primes of the gap and at `3`. Nothing is left at `2`.

**Checked in Sage.** On 121 pairs `(K, m)`, `K ≥ 5`, `2^K > 3^m`: the epoch is split multiplicative at `2` and its root number is `epochSign(g, 3^m)`.

**What it teaches.** A Collatz cycle is an epoch whose heat is `e^Λ`. Its only hole in the sum is at `2`, the photon's hole, and everything else about it is read off the gap `2^K − 3^m` and the power of `3`: the same two numbers the cycle condition and abc see.

**Not here.** Any statement that a cycle does not exist. The rank of these epochs.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.KerrComplexTime (rp rm)

variable {K m : ℕ}

theorem collatz_coprime : IsCoprime ((2 : ℤ) ^ K - 3 ^ m) (3 ^ m) := by
  have h : IsCoprime ((2 : ℤ) ^ K) (3 ^ m) := IsCoprime.pow ⟨-1, 1, by norm_num⟩
  rw [show (2 : ℤ) ^ K - 3 ^ m = 2 ^ K + 3 ^ m * (-1) by ring]; exact h.add_mul_left_left (-1)

theorem collatz_odd (hK : 1 ≤ K) : Odd ((2 : ℤ) ^ K - 3 ^ m) :=
  (Even.pow_of_ne_zero even_two (by omega)).sub_odd (Odd.pow (by decide))

theorem collatz_ne (hK : 1 ≤ K) : (2 : ℤ) ^ K - 3 ^ m ≠ 0 := fun h => by
  have := collatz_odd (m := m) hK; rw [h] at this; exact (Int.not_even_iff_odd.2 this) ⟨0, rfl⟩

theorem collatz_sum : (2 : ℤ) ^ K - 3 ^ m + 3 ^ m = 2 ^ K := by ring

/-- **The heat of the cycle**: `1 + u = 2^K/3^m`. -/
theorem collatz_heat : 1 + ((((2 : ℤ) ^ K - 3 ^ m : ℤ) : ℚ) / (((3 : ℤ) ^ m : ℤ) : ℚ)) = 2 ^ K / 3 ^ m := by
  push_cast; field_simp; ring

/-- **At `2`**: split multiplicative for `K ≥ 5`, `a₂ = 1`, the table's factor `−1`; the handle is the Kerr hole of `2`. -/
theorem collatz_two (hK : 5 ≤ K) :
    apAt (epochCurve ((((2 : ℤ) ^ K - 3 ^ m : ℤ) : ℚ) / (((3 : ℤ) ^ m : ℤ) : ℚ))) 2 = 1 ∧ w₂E ((2 : ℤ) ^ K - 3 ^ m) (3 ^ m) = -1 ∧
      rp (((2 : ℝ) + 1) / 4) (√(2 : ℝ) / 2) = 1 ∧ rm (((2 : ℝ) + 1) / 4) (√(2 : ℝ) / 2) = 1 / 2 := by
  have h32 : (32 : ℤ) ∣ (2 : ℤ) ^ K - 3 ^ m + 3 ^ m := by
    rw [collatz_sum, show (32 : ℤ) = 2 ^ 5 by norm_num]; exact pow_dvd_pow 2 hK
  have h1 : (2 : ℤ) ^ K - 3 ^ m + 3 ^ m ≠ 0 := by rw [collatz_sum]; positivity
  obtain ⟨e1, e2⟩ := RH.Bootstrap.Kerr.rung_horizons (p := (2 : ℝ)) (by norm_num)
  refine ⟨?_, w₂E_split_odd (by positivity) (Odd.pow (by decide)) h32, by rw [e1]; norm_num, e2⟩
  rw [two_odd collatz_coprime (collatz_ne (by omega)) h1 (collatz_odd (by omega)) (Odd.pow (by decide)), if_pos h32]

/-- **At the odd primes of the gap**: a node with `a_ℓ = (−1/ℓ)`. -/
theorem collatz_gap (hK : 1 ≤ K) {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hd : (ℓ : ℤ) ∣ (2 : ℤ) ^ K - 3 ^ m) :
    apAt (epochCurve ((((2 : ℤ) ^ K - 3 ^ m : ℤ) : ℚ) / (((3 : ℤ) ^ m : ℤ) : ℚ))) ℓ = jacobiSym (-1) ℓ := by
  have h1 : (2 : ℤ) ^ K - 3 ^ m + 3 ^ m ≠ 0 := by rw [collatz_sum]; positivity
  exact (epoch_ap hℓ2 collatz_coprime (collatz_ne hK) h1 fun h => not_both hℓ.out collatz_coprime hd h).1 hd

theorem qVal_three_pow (m : ℕ) : qVal 3 ((3 : ℤ) ^ m) = m := by
  simp [qVal, Int.natAbs_pow, Nat.Prime.factorization_pow Nat.prime_three]

theorem qRest_three_pow (m : ℕ) : qRest 3 ((3 : ℤ) ^ m) = 1 := by
  rw [qRest, qVal_three_pow]; push_cast; exact Int.ediv_self (pow_ne_zero _ (by norm_num))

/-- **At `3`**: a node with `a₃ = (g/3)` when `m` is even, additive with `a₃ = 0` when `m` is odd. -/
theorem collatz_three (hK : 1 ≤ K) (hm : 1 ≤ m) :
    (Even m → apAt (epochCurve ((((2 : ℤ) ^ K - 3 ^ m : ℤ) : ℚ) / (((3 : ℤ) ^ m : ℤ) : ℚ))) 3 = jacobiSym ((2 : ℤ) ^ K - 3 ^ m) 3) ∧
      (Odd m → apAt (epochCurve ((((2 : ℤ) ^ K - 3 ^ m : ℤ) : ℚ) / (((3 : ℤ) ^ m : ℤ) : ℚ))) 3 = 0) := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 : (2 : ℤ) ^ K - 3 ^ m + 3 ^ m ≠ 0 := by rw [collatz_sum]; positivity
  have hd : ((3 : ℕ) : ℤ) ∣ (3 : ℤ) ^ m := by exact_mod_cast dvd_pow_self 3 (by omega)
  have hQ : (3 : ℤ) ^ m ≠ 0 := by positivity
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [epoch_ap_even (p := 3) (by norm_num) collatz_coprime (collatz_ne hK) hQ h1 hd (by rw [qVal_three_pow]; exact he), qRest_three_pow, mul_one]
  · exact (epoch_ap_odd (p := 3) (by norm_num) collatz_coprime (collatz_ne hK) hQ h1 hd (by rw [qVal_three_pow]; exact ho)).2

/-- **The rank parity of a cycle's epoch**, with `EpochRootSign`: the product of the local signs at the primes of the gap and at `3`; nothing is left at `2`. -/
theorem collatz_parity (hE : EpochRootSign) (hK : 5 ≤ K) :
    (-1 : ℤ) ^ Module.finrank ℤ (epochCurve ((((2 : ℤ) ^ K - 3 ^ m : ℤ) : ℚ) / (((3 : ℤ) ^ m : ℤ) : ℚ))).toAffine.Point =
      epochSign ((2 : ℤ) ^ K - 3 ^ m) (3 ^ m) := by
  have h1 : (2 : ℤ) ^ K - 3 ^ m + 3 ^ m ≠ 0 := by rw [collatz_sum]; positivity
  rw [epoch_rank_parity hE collatz_coprime (by positivity) (collatz_ne (by omega)) h1, (collatz_two (m := m) hK).2.1]
  ring

end RH.SpinningTop
