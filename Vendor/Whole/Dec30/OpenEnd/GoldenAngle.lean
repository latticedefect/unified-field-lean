import Vendor.Whole.Dec30.OpenEnd.FractalInvariance

/-!
# The golden angle is `(5/2)(F₁₀ + φ⁻¹²)`: its 137.5 is a Fibonacci ratio

Tom, 2026-12-30: "Golden-angle identity", "Prove F_n/φ² = F_{n−2} + φ⁻ⁿ and the golden angle's exact form in Lean".

`docs/DERIVATION_CHAIN_CLEAN.md` §0.2.2 and §17.9C read the golden angle `360°/φ² = 137.5077…°` as `α⁻¹ + σ = 137 + ½`, with the
remainder `0.00776° ≈ 1.06α`, and Tom's `PUBLICATION/07_derive_alpha.md` (line 1262) takes `137 = ⌊137.507…⌋`. Here is what the
golden angle is, exactly:

* **`fib_add_two_phi`**: `F(n + 2) = φ² F(n) + ψⁿ`, `ψ = 1 − φ = −1/φ`, from Mathlib's `F(n + 1) − φ F(n) = ψⁿ`
  (`Real.fib_succ_sub_goldenRatio_mul_fib`) and `φ + ψ = 1`.
* **`fib_div_phi_sq`**: `F(n + 2)/φ² = F(n) + ψⁿ⁺²`; `fib_div_phi_sq_even`: for an even index `F(2k + 2)/φ² = F(2k) + φ⁻⁽²ᵏ⁺²⁾`, and
  `fib_div_phi_sq_odd`: for an odd index `F(2k + 3)/φ² = F(2k + 1) − φ⁻⁽²ᵏ⁺³⁾`. The ratio of Fibonacci numbers two apart misses `φ²` by
  exactly a power of `ψ`.
* **`golden_angle`**: `360/φ² = (5/2)(F₁₀ + φ⁻¹²) = (5/2)(55 + φ⁻¹²)`, since `360 = (5/2) F₁₂`; `golden_angle_sqrt`: `= 540 − 180√5`.
* **`golden_angle_sub`**: `360/φ² − 275/2 = (5/2) φ⁻¹²`, the chain's remainder, and `golden_angle_bounds`: `0 < (5/2)φ⁻¹² < 1/100`.
* **`golden_angle_floor`**: `⌊360/φ²⌋ = 137 = F₁₂ − 7`, the modulus of the fractal invariance (`RH.OpenEnd.Fractal.modulus`).
* `pell`: `161² − 5 · 72² = 1`; `72 = F₁₂/2` and `161` is half the twelfth Lucas number `322` (`φ¹² = 161 + 72√5`).

**What it teaches.** The golden angle sits half a degree above 137 because `360 = (5/2) · 144` and `144/φ²` is within `φ⁻¹²` of
`55`: the 137.5 is `360 · F₁₀/F₁₂`, and the remainder `(5/2)φ⁻¹² = 0.0077640…` is the error of the Fibonacci convergent, not a
coupling. Against the measured `α⁻¹ = 137.035999177`, the golden angle misses `α⁻¹ + ½` by `0.028`, and its remainder is `1.064 α`.
So the chain's identity "golden angle = α⁻¹ + σ" is the integer 137 and the convergent `55/144`; its `α` reading is speculative
and does not hold to precision (checked numerically, not proved).

**Triviality check.** `fib_add_two_phi` is Binet's formula in the form Mathlib states it; `golden_angle` is that at `n = 10`; the
bounds are numerics. The content is the exact form of the golden angle, which says where its 137.5 comes from.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.GoldenAngle

open Real

/-- **`F(n + 2) = φ² F(n) + ψⁿ`.** -/
theorem fib_add_two_phi (n : ℕ) : (Nat.fib (n + 2) : ℝ) = goldenRatio ^ 2 * Nat.fib n + goldenConj ^ n := by
  have h1 : (Nat.fib (n + 2) : ℝ) - goldenRatio * Nat.fib (n + 1) = goldenConj ^ (n + 1) :=
    Real.fib_succ_sub_goldenRatio_mul_fib (n + 1)
  have h0 := Real.fib_succ_sub_goldenRatio_mul_fib n
  have hs := Real.goldenRatio_add_goldenConj
  linear_combination h1 + goldenRatio * h0 + goldenConj ^ n * hs

theorem goldenConj_sq_mul : goldenConj ^ 2 * goldenRatio ^ 2 = 1 := by
  rw [← mul_pow, Real.goldenConj_mul_goldenRatio]
  norm_num

/-- **`F(n + 2)/φ² = F(n) + ψⁿ⁺²`.** -/
theorem fib_div_phi_sq (n : ℕ) : (Nat.fib (n + 2) : ℝ) / goldenRatio ^ 2 = Nat.fib n + goldenConj ^ (n + 2) := by
  have hφ : goldenRatio ^ 2 ≠ 0 := pow_ne_zero 2 Real.goldenRatio_ne_zero
  rw [div_eq_iff hφ, fib_add_two_phi]
  linear_combination (-goldenConj ^ n) * goldenConj_sq_mul

theorem goldenConj_eq : goldenConj = -goldenRatio⁻¹ := by
  rw [Real.inv_goldenRatio, neg_neg]

/-- **Even index: `F(2k + 2)/φ² = F(2k) + φ⁻⁽²ᵏ⁺²⁾`.** -/
theorem fib_div_phi_sq_even (k : ℕ) :
    (Nat.fib (2 * k + 2) : ℝ) / goldenRatio ^ 2 = Nat.fib (2 * k) + goldenRatio⁻¹ ^ (2 * k + 2) := by
  rw [fib_div_phi_sq, goldenConj_eq, show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, pow_mul, neg_sq]

/-- **Odd index: `F(2k + 3)/φ² = F(2k + 1) − φ⁻⁽²ᵏ⁺³⁾`.** -/
theorem fib_div_phi_sq_odd (k : ℕ) :
    (Nat.fib (2 * k + 3) : ℝ) / goldenRatio ^ 2 = Nat.fib (2 * k + 1) - goldenRatio⁻¹ ^ (2 * k + 3) := by
  have h := fib_div_phi_sq (2 * k + 1)
  have e : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
  rw [goldenConj_eq, e, Odd.neg_pow ⟨k + 1, rfl⟩, ← e] at h
  rw [show 2 * k + 3 = 2 * k + 1 + 2 by ring, h]
  ring

/-- **The golden angle is `(5/2)(F₁₀ + φ⁻¹²)`.** -/
theorem golden_angle : 360 / goldenRatio ^ 2 = 5 / 2 * ((Nat.fib 10 : ℝ) + goldenRatio⁻¹ ^ 12) ∧ Nat.fib 10 = 55 := by
  have h := fib_div_phi_sq_even 5
  have h12 : (Nat.fib 12 : ℝ) = 144 := by exact_mod_cast RH.OpenEnd.Fractal.modulus.1
  simp only [show 2 * 5 + 2 = 12 from rfl, show 2 * 5 = 10 from rfl] at h
  rw [h12] at h
  refine ⟨?_, by decide⟩
  rw [show (360 : ℝ) / goldenRatio ^ 2 = 5 / 2 * (144 / goldenRatio ^ 2) by ring, h]

/-- `360/φ² = 540 − 180√5`. -/
theorem golden_angle_sqrt : 360 / goldenRatio ^ 2 = 540 - 180 * √5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ : goldenRatio ^ 2 ≠ 0 := pow_ne_zero 2 Real.goldenRatio_ne_zero
  rw [div_eq_iff hφ, Real.goldenRatio_sq, goldenRatio]
  linear_combination 90 * h5

/-- **The chain's remainder**: `360/φ² − 275/2 = (5/2) φ⁻¹²`. -/
theorem golden_angle_sub : 360 / goldenRatio ^ 2 - 275 / 2 = 5 / 2 * goldenRatio⁻¹ ^ 12 := by
  rw [golden_angle.1, golden_angle.2]
  push_cast
  ring

theorem inv_goldenRatio_lt : goldenRatio⁻¹ < 31 / 50 := by
  rw [Real.inv_goldenRatio, goldenConj]
  have h : √5 < 56 / 25 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- `0 < (5/2) φ⁻¹² < 1/100`. -/
theorem golden_angle_bounds : 0 < 5 / 2 * goldenRatio⁻¹ ^ 12 ∧ 5 / 2 * goldenRatio⁻¹ ^ 12 < 1 / 100 := by
  have hpos : 0 < goldenRatio⁻¹ := inv_pos.2 Real.goldenRatio_pos
  refine ⟨by positivity, ?_⟩
  have h := pow_lt_pow_left₀ inv_goldenRatio_lt hpos.le (by norm_num : (12 : ℕ) ≠ 0)
  have : (31 / 50 : ℝ) ^ 12 < 1 / 250 := by norm_num
  linarith

/-- **`⌊360/φ²⌋ = 137 = F₁₂ − 7`**, the modulus of the fractal invariance. -/
theorem golden_angle_floor : ⌊(360 / goldenRatio ^ 2 : ℝ)⌋ = 137 ∧ 137 = Nat.fib 12 - 7 := by
  refine ⟨?_, RH.OpenEnd.Fractal.modulus.2.2.1⟩
  have h := golden_angle_sub
  obtain ⟨h0, h1⟩ := golden_angle_bounds
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- `161² − 5 · 72² = 1`, with `72 = F₁₂/2`. -/
theorem pell : 161 ^ 2 - 5 * 72 ^ 2 = (1 : ℤ) ∧ 2 * 72 = Nat.fib 12 := by
  refine ⟨by norm_num, by decide⟩

end RH.OpenEnd.GoldenAngle
