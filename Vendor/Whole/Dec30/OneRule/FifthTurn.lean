import Vendor.Whole.Dec30.OneRule.Rule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The fifth of a turn: `φ` is its shadow, the imaginary part is its direction

Tom, 2026-12-30: "and the imaginary". `ζ = e^{2πi/5}`, proved in place from Mathlib's `cos(π/5) = (1 + √5)/4`. The tree has the factorisation `X⁴ + X³ + X² + X + 1 = (X² + φX + 1)(X² − φ⁻¹X + 1)` as `RH.InversionPath.phi5_golden`, not used here.

* **`zeta_parts`**: `ζ = ½(φ⁻¹ + i√(φ + 2))`. `zeta_rule`: `ζ² = φ⁻¹ ζ − 1`, the rule of `Rule.lean` with `P = φ⁻¹`, `Q = 1`, below the line (`turn`).
* **`shadows`**: `ζ + ζ⁴ = φ⁻¹` and `ζ² + ζ³ = −φ`: the two shadows of the fifth-turn are the two roots of `λ² + λ − 1`.
* **`frobenius_table`**: Frobenius at `p` sends `ζ` to `ζᵖ = ζ^{p mod 5}`; its shadow `ζᵖ + ζ⁻ᵖ` is `φ⁻¹` when `p ≡ ±1` and `−φ` when `p ≡ ±2`; and `ζᵖ` is `ζ` when `p ≡ 1` and `ζ̄` when `p ≡ 4`.
* **`shadow_cannot_tell`**: at `11` and `19` the shadows are equal and the turns are not, `ζ¹¹ = ζ ≠ ζ̄ = ζ¹⁹`; and `φ` itself is fixed by Frobenius at both (`Rule.phi_frobenius`).

**What it teaches.** The real part of the fifth-turn carries the adding and multiplying through `φ`; the imaginary part carries the direction, which the shadow loses.

**Triviality check.** All of it is the arithmetic of `cos 72°`. The content is that the golden ratio's Frobenius is the shadow of a root of unity's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneRule

open Real Complex

/-- `ζ = e^{2πi/5}`. -/
def zeta : ℂ := Complex.exp (2 * π * I / 5)

theorem zeta_pow_five : zeta ^ 5 = 1 := by
  rw [zeta, ← Complex.exp_nat_mul, show ((5 : ℕ) : ℂ) * (2 * π * I / 5) = 2 * π * I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

/-- `cos 72° = (φ − 1)/2`. -/
theorem cos_fifth : Real.cos (2 * π / 5) = (goldenRatio - 1) / 2 := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five, goldenRatio]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith

/-- `φ⁻¹ = φ − 1`. -/
theorem inv_phi : goldenRatio⁻¹ = goldenRatio - 1 :=
  inv_eq_of_mul_eq_one_right (by linear_combination phi_sq)

/-- `sin 72° = √(φ + 2)/2`. -/
theorem sin_fifth : Real.sin (2 * π / 5) = √(goldenRatio + 2) / 2 := by
  have hpos : 0 < Real.sin (2 * π / 5) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq : Real.sin (2 * π / 5) ^ 2 = (goldenRatio + 2) / 4 := by
    rw [Real.sin_sq, cos_fifth]; nlinarith [phi_sq]
  have h2 : 0 ≤ goldenRatio + 2 := by linarith [Real.goldenRatio_pos]
  rw [← Real.sqrt_sq hpos.le, hsq, Real.sqrt_div h2, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **`ζ = ½(φ⁻¹ + i√(φ + 2))`**: the shadow is `φ⁻¹`, and the imaginary part is the direction. -/
theorem zeta_parts : zeta = ((goldenRatio⁻¹ / 2 : ℝ) : ℂ) + ((√(goldenRatio + 2) / 2 : ℝ) : ℂ) * I := by
  rw [zeta, show 2 * (π : ℂ) * I / 5 = ((2 * π / 5 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, cos_fifth, sin_fifth, inv_phi]

theorem zeta_re : zeta.re = goldenRatio⁻¹ / 2 := by
  rw [zeta_parts]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

theorem zeta_im : zeta.im = √(goldenRatio + 2) / 2 := by
  rw [zeta_parts]; simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

theorem zeta_im_pos : 0 < zeta.im := by
  rw [zeta_im]; exact div_pos (Real.sqrt_pos.2 (by linarith [Real.goldenRatio_pos])) two_pos

theorem zeta_ne_zero : zeta ≠ 0 := Complex.exp_ne_zero _

/-- `ζ⁴ = ζ̄`. -/
theorem zeta_four : zeta ^ 4 = (starRingEnd ℂ) zeta := by
  have h5 := zeta_pow_five
  have hn : Complex.normSq zeta = 1 := by
    rw [zeta, Complex.normSq_eq_norm_sq, Complex.norm_exp]
    simp
  have hc : zeta * (starRingEnd ℂ) zeta = 1 := by rw [Complex.mul_conj, hn]; simp
  have : zeta * zeta ^ 4 = zeta * (starRingEnd ℂ) zeta := by rw [hc, ← pow_succ', h5]
  exact mul_left_cancel₀ zeta_ne_zero this

/-- **The first shadow**: `ζ + ζ⁴ = φ⁻¹`. -/
theorem shadow_one : zeta + zeta ^ 4 = (goldenRatio⁻¹ : ℝ) := by
  rw [zeta_four, Complex.add_conj, zeta_re]; push_cast; ring

/-- **`ζ² = φ⁻¹ ζ − 1`**: the rule with `P = φ⁻¹`, `Q = 1`. -/
theorem zeta_rule : zeta ^ 2 = (goldenRatio⁻¹ : ℝ) * zeta - 1 := by
  rw [← shadow_one]
  linear_combination (-1 : ℂ) * zeta_pow_five

/-- It is below the line `P² = 4Q`: a turn, not a boost. -/
theorem zeta_is_turn : (goldenRatio⁻¹) ^ 2 < 4 * 1 := by
  rw [inv_phi]; nlinarith [Real.one_lt_goldenRatio, phi_sq]

/-- **The second shadow**: `ζ² + ζ³ = −φ`. -/
theorem shadow_two : zeta ^ 2 + zeta ^ 3 = (-goldenRatio : ℝ) := by
  have hsum : zeta + zeta ^ 2 + zeta ^ 3 + zeta ^ 4 = -1 := by
    have h : (zeta - 1) * (zeta ^ 4 + zeta ^ 3 + zeta ^ 2 + zeta + 1) = 0 := by linear_combination zeta_pow_five
    have hne : zeta - 1 ≠ 0 := by
      intro h1
      have : zeta.im = 0 := by rw [sub_eq_zero.1 h1]; simp
      exact zeta_im_pos.ne' this
    linear_combination (mul_eq_zero.1 h).resolve_left hne
  have h1 := shadow_one
  rw [inv_phi] at h1
  push_cast at h1 ⊢
  linear_combination hsum - h1

/-- **The two shadows are the roots of `λ² + λ − 1`.** -/
theorem shadows : (goldenRatio⁻¹) ^ 2 + goldenRatio⁻¹ - 1 = 0 ∧ (-goldenRatio) ^ 2 + -goldenRatio - 1 = 0 := by
  rw [inv_phi]; constructor <;> nlinarith [phi_sq]

/-- `ζⁿ = ζ^{n mod 5}`. -/
theorem zeta_pow_mod (n : ℕ) : zeta ^ n = zeta ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, zeta_pow_five, one_pow, one_mul]

/-- **Frobenius on the fifth-turn.** For every `n` prime to `5`: the shadow `ζⁿ + ζ̄ⁿ` is `φ⁻¹` when `n ≡ ±1 (mod 5)` and
`−φ` when `n ≡ ±2`; and `ζⁿ = ζ` when `n ≡ 1`, `ζⁿ = ζ̄` when `n ≡ 4`. -/
theorem frobenius_table (n : ℕ) :
    ((n % 5 = 1 ∨ n % 5 = 4) → zeta ^ n + (starRingEnd ℂ) (zeta ^ n) = (goldenRatio⁻¹ : ℝ)) ∧
      ((n % 5 = 2 ∨ n % 5 = 3) → zeta ^ n + (starRingEnd ℂ) (zeta ^ n) = (-goldenRatio : ℝ)) ∧
      (n % 5 = 1 → zeta ^ n = zeta) ∧ (n % 5 = 4 → zeta ^ n = (starRingEnd ℂ) zeta) := by
  have hc : (starRingEnd ℂ) zeta = zeta ^ 4 := zeta_four.symm
  have c2 : (starRingEnd ℂ) (zeta ^ 2) = zeta ^ 3 := by
    rw [map_pow, hc, ← pow_mul, zeta_pow_mod]
  have c3 : (starRingEnd ℂ) (zeta ^ 3) = zeta ^ 2 := by
    rw [map_pow, hc, ← pow_mul, zeta_pow_mod]
  have c4 : (starRingEnd ℂ) (zeta ^ 4) = zeta := by
    rw [map_pow, hc, ← pow_mul, zeta_pow_mod]; norm_num
  rw [zeta_pow_mod n]
  refine ⟨fun h => ?_, fun h => ?_, fun h => by rw [h, pow_one], fun h => by rw [h, zeta_four]⟩
  · rcases h with h | h <;> rw [h]
    · rw [pow_one, hc, shadow_one]
    · rw [c4, add_comm, shadow_one]
  · rcases h with h | h <;> rw [h]
    · rw [c2, shadow_two]
    · rw [c3, add_comm, shadow_two]

/-- **The shadow cannot tell `11` from `19`.** Their shadows are equal, their turns are opposite, and `φ` is fixed by
Frobenius at both. -/
theorem shadow_cannot_tell :
    zeta ^ 11 + (starRingEnd ℂ) (zeta ^ 11) = zeta ^ 19 + (starRingEnd ℂ) (zeta ^ 19) ∧ zeta ^ 11 = zeta ∧
      zeta ^ 19 = (starRingEnd ℂ) zeta ∧ zeta ≠ (starRingEnd ℂ) zeta ∧
      ∀ {K : Type*} [Field K] [CharP K 11] {x : K}, x ^ 2 = x + 1 → x ^ 11 = x := by
  obtain ⟨a1, -, b1, -⟩ := frobenius_table 11
  obtain ⟨a2, -, -, b2⟩ := frobenius_table 19
  refine ⟨by rw [a1 (by norm_num), a2 (by norm_num)], b1 (by norm_num), b2 (by norm_num), fun h => ?_, ?_⟩
  · have : zeta.im = -zeta.im := by conv_rhs => rw [h]; simp
    linarith [zeta_im_pos]
  · intro K _ _ x hx
    have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    exact (phi_frobenius 11 (by norm_num) (by norm_num) hx).1 (by norm_num)

end RH.OneRule
