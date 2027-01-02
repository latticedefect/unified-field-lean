import Vendor.Whole.Dec30.OpenEnd.FractalInvariance
import Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine
import Vendor.Whole.Dec30.OneRule.Rule

/-!
# Why 151 comes back, and five golden numbers stated exactly

`docs/DERIVATION_CHAIN_CLEAN.md` §0.2.3 writes `144ⁿ − 7ⁿ = 137 cₙ` and remarks that `151 = c₂` comes back in the later cofactors. Plan: `dag/plans/2027-01-01_derivation_chain_work_list.md`, E 20 and E 22.

* **`cof_is_lucas`**: the cofactors are the Lucas sequence of the two numbers 144 and 7: sum `151`, product `1008`. So they obey the rule of Frobenius, `cₙ₊₂ = 151 cₙ₊₁ − 1008 cₙ`.
* **`cof_dvd`**: so `cₘ` divides `cₙ` whenever `m` divides `n`. **`returns_151`**: 151 divides every second one. That is the whole reason.
* `never_closes`: 137 divides no power of 144. So the chain's table in which some rungs are `0` modulo 137 is wrong.
* `phi_twelve`, `phi_twenty_seven`, `best_miss`, `three_steps`, `chain_remainder`: five golden numbers as equalities.

**What the tree had**, used by name: `RH.OpenEnd.Fractal.cof`, `cof_spec`; `RH.LucasDiophantine.lucasU`, `lucasU_add_two`, `lucasU_dvd_mul`; `RH.OneRule.phi_pow`.

**What it is not.** A reason for 144, 7 or 137. The same holds for any two numbers in their place.

**Triviality check.** `xᵐ − yᵐ` divides `xⁿ − yⁿ` when `m` divides `n`. The golden lines are `φ² = φ + 1`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightMatter.GoldenNumbers

open Real RH.OpenEnd.Fractal RH.LucasDiophantine

/-! ## The cofactors -/

/-- **The cofactors are the Lucas sequence with the sum 151 and the product 1008.** -/
theorem cof_is_lucas : ∀ n : ℕ, (cof n : ℤ) = lucasU (151 : ℤ) 1008 n
  | 0 => rfl
  | 1 => by decide
  | n + 2 => by
    have h0 : (137 : ℤ) * cof n + 7 ^ n = 144 ^ n := by exact_mod_cast cof_spec n
    have h1 : (137 : ℤ) * cof (n + 1) + 7 ^ (n + 1) = 144 ^ (n + 1) := by exact_mod_cast cof_spec (n + 1)
    have h2 : (137 : ℤ) * cof (n + 2) + 7 ^ (n + 2) = 144 ^ (n + 2) := by exact_mod_cast cof_spec (n + 2)
    rw [lucasU_add_two, ← cof_is_lucas n, ← cof_is_lucas (n + 1)]
    have e : (137 : ℤ) * (cof (n + 2) - (151 * cof (n + 1) - 1008 * cof n)) = 0 := by
      rw [pow_succ] at h1
      rw [pow_add] at h2
      rw [pow_succ] at h1
      rw [pow_add] at h2
      linear_combination h2 - 151 * h1 + 1008 * h0
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (by norm_num))

/-- **A cofactor divides every later one whose number it divides.** -/
theorem cof_dvd {m n : ℕ} (h : m ∣ n) : cof m ∣ cof n := by
  obtain ⟨k, rfl⟩ := h
  have := lucasU_dvd_mul (151 : ℤ) 1008 m k
  rw [← cof_is_lucas, ← cof_is_lucas] at this
  exact_mod_cast this

/-- **Why 151 comes back**: it divides every second cofactor. -/
theorem returns_151 (k : ℕ) : 151 ∣ cof (2 * k) := cof_dvd (m := 2) (Dvd.intro k rfl)

/-- No power of 144 is a multiple of 137. -/
theorem never_closes (n : ℕ) : ¬137 ∣ 144 ^ n := fun h => by
  have p : Nat.Prime 137 := by norm_num
  exact absurd (p.dvd_of_dvd_pow h) (by norm_num)

/-! ## Golden numbers -/

/-- `φ = (1 + √5)/2`, in the form used below. -/
theorem phi_half : goldenRatio = (1 + √5) / 2 := rfl

/-- **`φ¹² = 161 + 72√5`.** -/
theorem phi_twelve : goldenRatio ^ 12 = 161 + 72 * √5 := by
  have h := RH.OneRule.phi_pow 11
  have a : Nat.fib 12 = 144 := by decide
  have b : Nat.fib 11 = 89 := by decide
  rw [h, a, b, phi_half]; push_cast; ring

/-- **`φ²⁷ = (439204 + 196418√5)/2`.** -/
theorem phi_twenty_seven : goldenRatio ^ 27 = (439204 + 196418 * √5) / 2 := by
  have h := RH.OneRule.phi_pow 26
  have a : Nat.fib 27 = 196418 := by rfl
  have b : Nat.fib 26 = 121393 := by rfl
  rw [h, a, b, phi_half]; push_cast; ring

/-- **`144 − 89φ = −φ⁻¹¹`**: how far `144/89` misses `φ`. -/
theorem best_miss : 144 - 89 * goldenRatio = -(goldenRatio ^ 11)⁻¹ := by
  have h := RH.OneRule.phi_pow 10
  have a : Nat.fib 11 = 89 := by decide
  have b : Nat.fib 10 = 55 := by decide
  rw [a, b] at h
  push_cast at h
  have k : (89 * goldenRatio - 144) * goldenRatio ^ 11 = 1 := by
    rw [h]; linear_combination (7921 : ℝ) * RH.OneRule.phi_sq
  rw [inv_eq_of_mul_eq_one_left k]; ring

/-- **`φ³ + φ⁻³ = 2√5`.** -/
theorem three_steps : goldenRatio ^ 3 + (goldenRatio ^ 3)⁻¹ = 2 * √5 := by
  have s : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h : goldenRatio ^ 3 = √5 + 2 := by
    rw [RH.OneRule.phi_pow 2, phi_half, show Nat.fib 3 = 2 by decide, show Nat.fib 2 = 1 by decide]; push_cast; ring
  have i : (goldenRatio ^ 3)⁻¹ = √5 - 2 := by
    rw [h]; exact inv_eq_of_mul_eq_one_right (by linear_combination s)
  rw [i, h]; ring

/-- **`29/8 − (2 + φ) = φ⁻⁶/8`**: how far `29/8 = L₇/F₆` (the chain, line 2142) misses `2 + φ`. -/
theorem chain_remainder : 29 / 8 - (2 + goldenRatio) = (goldenRatio ^ 6)⁻¹ / 8 := by
  have h := RH.OneRule.phi_pow 5
  have a : Nat.fib 6 = 8 := by decide
  have b : Nat.fib 5 = 5 := by decide
  rw [a, b] at h
  push_cast at h
  have i : (goldenRatio ^ 6)⁻¹ = 13 - 8 * goldenRatio := by
    rw [h]; exact inv_eq_of_mul_eq_one_right (by linear_combination (-64 : ℝ) * RH.OneRule.phi_sq)
  rw [i]; ring

end RH.NightMatter.GoldenNumbers

end

#print axioms RH.NightMatter.GoldenNumbers.cof_is_lucas
#print axioms RH.NightMatter.GoldenNumbers.cof_dvd
#print axioms RH.NightMatter.GoldenNumbers.returns_151
#print axioms RH.NightMatter.GoldenNumbers.never_closes
#print axioms RH.NightMatter.GoldenNumbers.phi_twelve
#print axioms RH.NightMatter.GoldenNumbers.phi_twenty_seven
#print axioms RH.NightMatter.GoldenNumbers.best_miss
#print axioms RH.NightMatter.GoldenNumbers.three_steps
#print axioms RH.NightMatter.GoldenNumbers.chain_remainder
