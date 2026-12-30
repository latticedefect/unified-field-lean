import Mathlib
import Vendor.Whole.Dec30.FibSquares.FibSquares

/-!
# The fractal invariance theorem of the derivation chain, with its cofactors

Tom, 2026-12-30: "The quick three", among them "fractal invariance with its recurrence".

`docs/DERIVATION_CHAIN_CLEAN.md` §0.2.3 and §17.9D state, for every `n ≥ 1`, `144ⁿ − 7ⁿ ≡ 0 (mod 137)`, with the cofactors
`cₙ = (144ⁿ − 7ⁿ)/137` obeying `cₙ = 144 cₙ₋₁ + 7ⁿ⁻¹`, `c₁ = 1`, `c₂ = 151` ("twin prime!"), `c₃ = 21793 = 19 × 31 × 37`. Tom's own
Lean has the congruence (`intake/raw/thesis_rh/lean_rh_final/ClassicalRH/Confluence/StabilityPillars.lean`,
`fractal_invariance`), outside the build. Here, in the build:

* `cof`: `c₀ = 0`, `cₙ₊₁ = 144 cₙ + 7ⁿ`, the chain's recurrence taken as the definition. **`cof_spec`**: `137 cₙ + 7ⁿ = 144ⁿ`.
* **`fractal_invariance`**: `144ⁿ ≡ 7ⁿ (mod 137)` for every `n`; `fractal_dvd`: `137 ∣ 144ⁿ − 7ⁿ`; `cof_eq`: `cₙ = (144ⁿ − 7ⁿ)/137`.
* **`cof_sum`**: `cₙ = Σ_{k<n} 144ᵏ 7ⁿ⁻¹⁻ᵏ`, the complete homogeneous sum in the two numbers.
* `cof_values`: `c₁, …, c₄ = 1, 151, 21793, 3138535`, `21793 = 19 · 31 · 37`; `twin_151`: `149` and `151` are twin primes.
* **`orbit`**: `144³⁴ ≡ −1` and `144⁶⁸ ≡ 1 (mod 137)`, and `order_68`: `144` has order `68` in `(ℤ/137)ˣ`.
* **`modulus`**: `144 = F(12)`, the one Fibonacci number past `1` that is a square (`RH.FibSquares.square_closure`), and `137 = F(12) − 7`.

**What it teaches.** The whole theorem is `144 − 7 = 137`: multiplying by `144` modulo `137` is multiplying by `7`, so every power of
`144` is the same power of `7`. The cofactor is the sum of all words of length `n − 1` in the letters `144` and `7`. Read modulo `137`,
the "scale" `144` has order `68` and reaches `−1` at `34`: the orbit comes back reversed after half its period, the arithmetic form of a
closure that needs two turns. That `137` is `α⁻¹` is a reading (all α work is speculative).

**Triviality check.** `fractal_invariance` is `x − y ∣ xⁿ − yⁿ` at `x = 144`, `y = 7`; `cof_spec` is one induction; the values and the
order are computations. New in the build: the statement, the recurrence and sum, the order, and the join to Cohn's theorem.
-/

set_option autoImplicit false

namespace RH.OpenEnd.Fractal

/-- The cofactors of §0.2.3: `c₀ = 0`, `cₙ₊₁ = 144 cₙ + 7ⁿ`. -/
def cof : ℕ → ℕ
  | 0 => 0
  | n + 1 => 144 * cof n + 7 ^ n

/-- The chain's recurrence. -/
theorem cof_succ (n : ℕ) : cof (n + 1) = 144 * cof n + 7 ^ n := rfl

/-- **`137 cₙ + 7ⁿ = 144ⁿ`.** -/
theorem cof_spec : ∀ n : ℕ, 137 * cof n + 7 ^ n = 144 ^ n
  | 0 => by simp [cof]
  | n + 1 => by
    rw [cof_succ, pow_succ, pow_succ, ← cof_spec n]
    ring

/-- **The fractal invariance theorem**: `144ⁿ ≡ 7ⁿ (mod 137)` for every `n`. -/
theorem fractal_invariance (n : ℕ) : 144 ^ n ≡ 7 ^ n [MOD 137] := by
  rw [← cof_spec n]
  unfold Nat.ModEq
  omega

/-- `137 ∣ 144ⁿ − 7ⁿ`. -/
theorem fractal_dvd (n : ℕ) : 137 ∣ 144 ^ n - 7 ^ n :=
  ⟨cof n, by have := cof_spec n; omega⟩

/-- `cₙ = (144ⁿ − 7ⁿ)/137`. -/
theorem cof_eq (n : ℕ) : cof n = (144 ^ n - 7 ^ n) / 137 := by
  have := cof_spec n
  omega

/-- **The cofactor is the complete homogeneous sum**: `cₙ = Σ_{k<n} 144ᵏ 7ⁿ⁻¹⁻ᵏ`. -/
theorem cof_sum : ∀ n : ℕ, cof n = ∑ k ∈ Finset.range n, 144 ^ k * 7 ^ (n - 1 - k)
  | 0 => by simp [cof]
  | n + 1 => by
    rw [cof_succ, cof_sum n, Finset.mul_sum, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show n - (k + 1) = n - 1 - k by omega, pow_succ]
    ring

/-- The chain's cofactors: `1, 151, 21793, 3138535`, and `21793 = 19 · 31 · 37`. -/
theorem cof_values : cof 1 = 1 ∧ cof 2 = 151 ∧ cof 3 = 21793 ∧ cof 4 = 3138535 ∧ 21793 = 19 * 31 * 37 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `c₂ = 151` and `149` are twin primes. -/
theorem twin_151 : Nat.Prime 149 ∧ Nat.Prime 151 ∧ cof 2 = 149 + 2 := by
  refine ⟨by norm_num, by norm_num, rfl⟩

/-- **The orbit of `144` modulo `137` reaches `−1` at `34` and closes at `68`.** -/
theorem orbit : 144 ^ 34 ≡ 136 [MOD 137] ∧ 144 ^ 68 ≡ 1 [MOD 137] := by
  constructor <;> decide

/-- `144` has order `68` modulo `137`. -/
theorem order_68 : orderOf (144 : ZMod 137) = 68 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩

/-- **The modulus is the square Fibonacci number less 7**: `144 = F(12)`, the only square past `1` among the Fibonacci numbers, and
`137 = F(12) − 7`. -/
theorem modulus : Nat.fib 12 = 144 ∧ (∃ n, Nat.fib n = 12 ^ 2) ∧ 137 = Nat.fib 12 - 7 ∧
    ∀ k : ℕ, 2 ≤ k → (∃ n, Nat.fib n = k ^ 2) → k = 12 :=
  ⟨by decide, (RH.FibSquares.square_closure (by norm_num)).2 rfl, by decide,
    fun _ hk h => (RH.FibSquares.square_closure hk).1 h⟩

end RH.OpenEnd.Fractal
