import Vendor.Whole.Dec29.CollatzWindow.Thermal
import Vendor.Whole.Dec27.Collatz.CycleFiveEvery

/-!
# Interference at the prime 5: the charge sets the 5-adic depth, the test is a sum of fourth roots of unity, and 5 alone does not decide

Tom, 2026-12-29: "Interference at primes. Attack the phase sum Στⱼ ≡ 0 at the primes of D, starting from the tree's 5-adic tests".

**What was there.** `5 ∣ 2^K − 3^m ↔ K ≡ 3m mod 4` (`RH.Collatz.five_dvd_gap_iff`); for `5^e ∣ 2^a − 3`, `5^e ∣ 2^K − 3^m ↔ 4·5^{e−1} ∣ K − am`
(`five_pow_dvd_gap_iff`, §119); `5 ∣ S` exactly when `N₀ + 2N₁ + 4N₂ + 3N₃ ≡ 0 mod 5`, `N_r` the odd steps `j` with `j + c(j) ≡ r mod 4`
(`five_count`, §117); the test at every power of 5 (`five_pow_dvd_patGap_iff`, §127); a cycle is the test at every prime power of the gap
(`pattern_cycle_iff_primes`, §115); gap `5` closes no pattern (`gap_five_no_cycle`, §191); the charge `c = 2m − K` (§270, §294).

**1. The charge sets the depth.**
* **`five_dvd_gap_charge`**: for `K ≤ 2m`, `5 ∣ D` exactly when `m + c ≡ 0 mod 4`.
* **`five_pow_dvd_gap_charge`**: for `5^e ∣ 2^a − 3`, `5^e ∣ D` exactly when `c ≡ (2 − a) m mod 4·5^{e−1}`: how deep a pattern's gap goes into
  the 5-adic tower is a congruence on its charge, the 5-adic twin of the heat.

**2. The test is interference of fourth roots of unity.**
* `two_is_i`: `2² = −1` and `2⁴ = 1` in `𝔽₅`: `2` is `i`.
* **`five_interference`**: `5 ∣ S` exactly when `(N₀ − N₂) + 2(N₁ − N₃) = 0` in `𝔽₅`: the odd steps carry the phases `i^{j + c(j)}`, and the
  pattern passes when they cancel. The phase `j + c(j)` advances by 1 at an even step and by 2 at an odd one, and it returns to
  `0 mod 4` after the whole pattern exactly when `5 ∣ D`.

**3. Five alone does not decide.** At stdout, for every charged `(K, m)` with `K ≤ 18` and `5 ∣ D`: `(5, 3)` passes none of its 10
patterns (gap 5 itself); `(10, 6)`, `(13, 7)`, `(15, 9)`, `(18, 10)` pass 60 of 210, 273 of 1716, 840 of 5005, 9414 of 43758, about one in
five, and none closes.
* **`witness_thirteen`**: the charged three-run pattern `1111101000100` (`K = 13`, `m = 7`, charge 1) has `S = 3115`, divisible by the
  5-part of `D = 6005 = 5·1201` and not by `1201`.
* **`witness_fifteen`**: `111111101000100` (`K = 15`, `m = 9`, charge 3, three runs) has `S = 23395`, divisible by 5 and not by
  `D = 13085 = 5·2617`.

**What it teaches.** At the prime 5 the charge decides how deep the gap reaches into the icosian tower, and at each layer the cycle
test is a sum of roots of unity along the phase walk of the pattern. About one charged pattern in five cancels at 5, and charged
three-run patterns cancel there and fail at another prime. So no single prime excludes the charged patterns: the obstruction, where
there is one, is the gap as a whole, the simultaneous cancellation at every one of its prime powers, which is the cycle test itself.

**Triviality check.** `five_dvd_gap_charge` and `five_pow_dvd_gap_charge` are the tree's tests with `K = 2m − c`; `five_interference` is
`five_count` with `4 = −1` and `3 = −2`; the witnesses are evaluated. **Not here:** a prime, or a finite set of primes, at which no
charged pattern cancels.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzWindow

open Finset RH.Collatz

/-! ## 1. The charge sets the depth -/

/-- **`5 ∣ D` exactly when `m + c ≡ 0 mod 4`**, `c = 2m − K`. -/
theorem five_dvd_gap_charge {K m : ℕ} (hK : K ≤ 2 * m) : (5 : ℤ) ∣ 2 ^ K - 3 ^ m ↔ (m + (2 * m - K)) % 4 = 0 := by
  rw [five_dvd_gap_iff]
  omega

/-- **The depth in the tower is a congruence on the charge**: `5^e ∣ D ↔ c ≡ (2 − a) m mod 4·5^{e−1}`. -/
theorem five_pow_dvd_gap_charge {e a K m : ℕ} (he : 1 ≤ e) (ha : (5 : ℤ) ^ e ∣ 2 ^ a - 3) (hK : K ≤ 2 * m) :
    (5 : ℤ) ^ e ∣ 2 ^ K - 3 ^ m ↔ (4 * 5 ^ (e - 1) : ℤ) ∣ ((2 * m - K : ℕ) : ℤ) - (2 - a) * m := by
  rw [five_pow_dvd_gap_iff he ha]
  have e1 : ((2 * m - K : ℕ) : ℤ) - (2 - a) * m = -((K : ℤ) - a * m) := by
    rw [Nat.cast_sub hK]; push_cast; ring
  rw [e1, dvd_neg]

/-! ## 2. The test is interference of fourth roots of unity -/

/-- **`2` is `i` in `𝔽₅`.** -/
theorem two_is_i : (2 : ZMod 5) ^ 2 = -1 ∧ (2 : ZMod 5) ^ 4 = 1 := ⟨rfl, rfl⟩

/-- **The test at 5 as interference**: `5 ∣ S ↔ (N₀ − N₂) + 2(N₁ − N₃) = 0` in `𝔽₅`. -/
theorem five_interference (ε : ℕ → Bool) (K : ℕ) :
    5 ∣ patGap ε K ↔
      (((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 0)).card : ZMod 5) -
          ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 2)).card +
        2 * ((((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 1)).card : ZMod 5) -
          ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 3)).card) = 0 := by
  rw [five_count]
  set N₀ := ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 0)).card
  set N₁ := ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 1)).card
  set N₂ := ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 2)).card
  set N₃ := ((range K).filter (fun j => ε j = true ∧ (j + patOdd ε j) % 4 = 3)).card
  rw [← ZMod.natCast_eq_zero_iff]
  have h5 : (5 : ZMod 5) = 0 := rfl
  have e : ((N₀ + 2 * N₁ + 4 * N₂ + 3 * N₃ : ℕ) : ZMod 5) = ((N₀ : ZMod 5) - N₂) + 2 * ((N₁ : ZMod 5) - N₃) := by
    push_cast; linear_combination ((N₂ : ZMod 5) + N₃) * h5
  rw [e]

/-! ## 3. Five alone does not decide -/

/-- `1111101000100`. -/
def pat13 (i : ℕ) : Bool := decide (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 6 ∨ i = 10)
/-- `111111101000100`. -/
def pat15 (i : ℕ) : Bool := decide (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 8 ∨ i = 12)

/-- **A charged three-run pattern that cancels at 5 and fails at 1201.** -/
theorem witness_thirteen :
    patOdd pat13 13 = 7 ∧ 13 < 2 * 7 ∧ (2 : ℤ) ^ 13 - 3 ^ 7 = 5 * 1201 ∧ patGap pat13 13 = 3115 ∧
      5 ∣ patGap pat13 13 ∧ ¬ 1201 ∣ patGap pat13 13 ∧ ¬ TwistTrivial pat13 13 := by
  have h1 : patOdd pat13 13 = 7 := by decide
  have h2 : patGap pat13 13 = 3115 := by decide
  refine ⟨h1, by norm_num, by norm_num, h2, by rw [h2]; norm_num, by rw [h2]; norm_num, ?_⟩
  unfold TwistTrivial
  rw [h1, h2]
  norm_num

/-- **Another, of charge 3, that cancels at 5 and fails at 2617.** -/
theorem witness_fifteen :
    patOdd pat15 15 = 9 ∧ 15 < 2 * 9 ∧ (2 : ℤ) ^ 15 - 3 ^ 9 = 5 * 2617 ∧ patGap pat15 15 = 23395 ∧
      5 ∣ patGap pat15 15 ∧ ¬ 2617 ∣ patGap pat15 15 ∧ ¬ TwistTrivial pat15 15 := by
  have h1 : patOdd pat15 15 = 9 := by decide
  have h2 : patGap pat15 15 = 23395 := by decide
  refine ⟨h1, by norm_num, by norm_num, h2, by rw [h2]; norm_num, by rw [h2]; norm_num, ?_⟩
  unfold TwistTrivial
  rw [h1, h2]
  norm_num

end RH.CollatzWindow
