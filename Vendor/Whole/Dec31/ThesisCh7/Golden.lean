import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 7 §7.3.1–7.3.1c, §7.5.5, §7.7.1c–h3: the golden heights, the automorphy factor, the change of variables, the
g-2 polynomial, and the chapter's analytic corrections

Thesis chapter 7 (September text, `new-physics@df9e46f0c`); work list `dag/plans/2026-12-31_thesis_ch7_lean_todo.md`,
items 22, 101–105, 110–111, 119–120, 123–124 (the identities), 127–132, 139–140, 142–144, 154, 169, 171–172, 175–176,
179, 194, 209–211, 216–217, 229, 231, 233, 236–237, 241, 247, 249, 270, 279.

**Speculative.** The chapter reads the golden heights as lepton masses squared and the Banach roots as masses; those readings
are speculative. The identities are exact.

## Why things are

* **The height of the golden ladder is a hyperbolic cosine** (items 101, 110, 119, 144). A form on `ℤ[φ]` for which
  multiplication by `φ` is self-adjoint has the shape `(a, b, a + b)` (`gram_shape`: `φ² = φ + 1` forces the third entry);
  the trace form `Tr(w x²)` has Gram determinant `5N(w)` (`trace_form_gram`); and `h₁e^ℓ + h₂e^{−ℓ} = 2√(h₁h₂) cosh(ℓ − ℓ₀)`
  with `ℓ₀ = ½ log(h₂/h₁)` (`height_cosh`), so the two place-ladders cross at their minimum `2√(h₁h₂)`.
* **`u = φ^{−n}` is an automorphy factor** (item 143): the golden branch `x ↦ 1/(1 + x)` of the era map is the Möbius action
  of `M = [[0, 1], [1, 1]]`, and `j(Mⁿ, 1/φ) = F_n/φ + F_{n+1} = φⁿ`, `j(Mⁿ, −φ) = F_{n+1} − φF_n = ψⁿ = (−1/φ)ⁿ` (Mathlib's
  Binet lemmas). `1/φ` is the fixed point of the Gauss map with derivative `φ²` in absolute value (`gauss_fixed`).
* **The Banach variable is a change of variables** (items 127, 131, 216): with `u = t/(1 + qt²)`, `1 − uλ = (1 − λt + qt²)/
  (1 + qt²)`; with `t = q^{−s}`, `x = q^s + q^{1−s} ≥ 2√q`, equality at `s = ½`, `x = q + 1` at `s = 1`, and on the critical
  line `x = 2√q cos(τ log q)`.
* **The g-2 fixed point is a polynomial root** (items 171–172, 175–176): `Z_p(q) − H = −qP′/P` turns the Banach equation into
  `qP′ + μqP − (144 + δ)P = 0`, and `μ·α/2π = 144`.
* **Four corrections to the chapter** (items 211, 237, 241, 279): the baryon ratio `(7 + √13)/6` is not `√π`
  (`baryon_ratio_not_sqrt_pi`); `2cos(π/7)` is not a square root of an integer either (`seven_not_sqrt_int`); `e^{−tμ} = 1`
  does happen at `t = 2πi/μ` (`phase_closes_somewhere`); a finite rational digit sum is never `φ³` (`golden_power_irrational`).
-/

namespace RH.ThesisCh7.Golden

open Real Complex

local notation "φ" => Real.goldenRatio
local notation "ψ" => Real.goldenConj

/-! ## §7.3.1: the golden pair and its traces -/

/-- **The orbit-a roots are units of norm `−1`, swapped by `√5 ↦ −√5`** (item 96, 102): `φψ = −1`, `φ + ψ = 1`;
`1/φ = −ψ`. -/
theorem golden_units : φ * ψ = -1 ∧ φ + ψ = 1 ∧ φ⁻¹ = -ψ ∧ ψ⁻¹ = -φ :=
  ⟨goldenRatio_mul_goldenConj, goldenRatio_add_goldenConj, inv_goldenRatio, inv_goldenConj⟩

/-- `φⁿ + ψⁿ` satisfies the Lucas recursion. -/
theorem lucas_rec (n : ℕ) : φ ^ (n + 2) + ψ ^ (n + 2) = (φ ^ (n + 1) + ψ ^ (n + 1)) + (φ ^ n + ψ ^ n) := by
  have h1 := goldenRatio_sq; have h2 := goldenConj_sq
  have e1 : φ ^ (n + 2) = φ ^ (n + 1) + φ ^ n := by
    calc φ ^ (n + 2) = φ ^ n * φ ^ 2 := by ring
      _ = φ ^ n * (φ + 1) := by rw [h1]
      _ = φ ^ (n + 1) + φ ^ n := by ring
  have e2 : ψ ^ (n + 2) = ψ ^ (n + 1) + ψ ^ n := by
    calc ψ ^ (n + 2) = ψ ^ n * ψ ^ 2 := by ring
      _ = ψ ^ n * (ψ + 1) := by rw [h2]
      _ = ψ ^ (n + 1) + ψ ^ n := by ring
  rw [e1, e2]; ring

/-- **The golden-plane traces are the Lucas numbers** (items 22, 104): `(1/φ)^{2n} + (−φ)^{2n} = φ^{2n} + ψ^{2n} = L_{2n}`,
and `L₂, L₄, L₆, L₈, L₁₀, L₁₂ = 3, 7, 18, 47, 123, 322`. -/
theorem golden_traces :
    (∀ n : ℕ, (φ⁻¹) ^ (2 * n) + (-φ) ^ (2 * n) = φ ^ (2 * n) + ψ ^ (2 * n)) ∧
      φ ^ 2 + ψ ^ 2 = 3 ∧ φ ^ 4 + ψ ^ 4 = 7 ∧ φ ^ 6 + ψ ^ 6 = 18 ∧ φ ^ 8 + ψ ^ 8 = 47 ∧ φ ^ 10 + ψ ^ 10 = 123 ∧
      φ ^ 12 + ψ ^ 12 = 322 := by
  have l0 : φ ^ 0 + ψ ^ 0 = 2 := by norm_num
  have l1 : φ ^ 1 + ψ ^ 1 = 1 := by simpa using goldenRatio_add_goldenConj
  have l2 : φ ^ 2 + ψ ^ 2 = (φ ^ 1 + ψ ^ 1) + (φ ^ 0 + ψ ^ 0) := lucas_rec 0
  have l3 : φ ^ 3 + ψ ^ 3 = (φ ^ 2 + ψ ^ 2) + (φ ^ 1 + ψ ^ 1) := lucas_rec 1
  have l4 : φ ^ 4 + ψ ^ 4 = (φ ^ 3 + ψ ^ 3) + (φ ^ 2 + ψ ^ 2) := lucas_rec 2
  have l5 : φ ^ 5 + ψ ^ 5 = (φ ^ 4 + ψ ^ 4) + (φ ^ 3 + ψ ^ 3) := lucas_rec 3
  have l6 : φ ^ 6 + ψ ^ 6 = (φ ^ 5 + ψ ^ 5) + (φ ^ 4 + ψ ^ 4) := lucas_rec 4
  have l7 : φ ^ 7 + ψ ^ 7 = (φ ^ 6 + ψ ^ 6) + (φ ^ 5 + ψ ^ 5) := lucas_rec 5
  have l8 : φ ^ 8 + ψ ^ 8 = (φ ^ 7 + ψ ^ 7) + (φ ^ 6 + ψ ^ 6) := lucas_rec 6
  have l9 : φ ^ 9 + ψ ^ 9 = (φ ^ 8 + ψ ^ 8) + (φ ^ 7 + ψ ^ 7) := lucas_rec 7
  have l10 : φ ^ 10 + ψ ^ 10 = (φ ^ 9 + ψ ^ 9) + (φ ^ 8 + ψ ^ 8) := lucas_rec 8
  have l11 : φ ^ 11 + ψ ^ 11 = (φ ^ 10 + ψ ^ 10) + (φ ^ 9 + ψ ^ 9) := lucas_rec 9
  have l12 : φ ^ 12 + ψ ^ 12 = (φ ^ 11 + ψ ^ 11) + (φ ^ 10 + ψ ^ 10) := lucas_rec 10
  refine ⟨fun n => ?_, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rw [inv_goldenRatio, Even.neg_pow ⟨n, by ring⟩, Even.neg_pow ⟨n, by ring⟩]; ring

/-! ## §7.3.1–7.3.1b: the height on the golden line -/

/-- **The shape of a self-adjoint form** (items 101, 109): if `u² = u + 1` and `β(ux, y) = β(x, uy)`, the Gram matrix in
`(1, u)` is `(a, b, a + b)`: `β(u, 1) = β(1, u)` and `β(u, u) = β(1, 1) + β(u, 1)`. -/
theorem gram_shape {K : Type*} [CommRing K] [Algebra ℚ K] (β : LinearMap.BilinForm ℚ K) (u : K) (hu : u ^ 2 = u + 1)
    (hs : ∀ x y, β (u * x) y = β x (u * y)) : β u 1 = β 1 u ∧ β u u = β 1 1 + β u 1 := by
  have h1 : β u 1 = β 1 u := by simpa using hs 1 1
  refine ⟨h1, ?_⟩
  have h2 : β u u = β 1 (u * u) := by simpa using hs 1 u
  rw [h2, show u * u = u + 1 by rw [← sq, hu], map_add, h1]; ring

/-- **The trace form's Gram determinant** (item 110): for `w = x₀ + y₀√5` the values `Tr(w), Tr(wφ), Tr(wφ²)` are
`2x₀, x₀ + 5y₀, 3x₀ + 5y₀` (each place squaring its own embedding), and `2x₀(3x₀ + 5y₀) − (x₀ + 5y₀)² = 5(x₀² − 5y₀²)
= 5σ₁(w)σ₂(w)`. -/
theorem trace_form_gram (x₀ y₀ : ℝ) :
    let w₁ := x₀ + y₀ * √5
    let w₂ := x₀ - y₀ * √5
    w₁ + w₂ = 2 * x₀ ∧ w₁ * φ + w₂ * ψ = x₀ + 5 * y₀ ∧ w₁ * φ ^ 2 + w₂ * ψ ^ 2 = 3 * x₀ + 5 * y₀ ∧
      2 * x₀ * (3 * x₀ + 5 * y₀) - (x₀ + 5 * y₀) ^ 2 = 5 * (w₁ * w₂) := by
  intro w₁ w₂
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨by ring, ?_, ?_, ?_⟩
  · simp only [w₁, w₂, goldenRatio, goldenConj]; linear_combination y₀ * h5
  · simp only [w₁, w₂, goldenRatio, goldenConj]; linear_combination (x₀ / 2 + y₀) * h5
  · simp only [w₁, w₂]; linear_combination 5 * y₀ ^ 2 * h5

/-- **The full height is below the ladder** (item 103): for `r > 0` and `n ≥ 1`,
`φⁿ √((1 + rφ^{−4n})/(1 + r)) < φⁿ`. -/
theorem full_height_below (r : ℝ) (hr : 0 < r) (n : ℕ) (hn : 1 ≤ n) :
    φ ^ n * √((1 + r * (φ ^ (4 * n))⁻¹) / (1 + r)) < φ ^ n := by
  have hφ : 1 < φ := one_lt_goldenRatio
  have hp : 1 < φ ^ (4 * n) := one_lt_pow₀ hφ (by omega)
  have hlt : (1 + r * (φ ^ (4 * n))⁻¹) / (1 + r) < 1 := by
    rw [div_lt_one (by linarith)]
    have : (φ ^ (4 * n))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
    nlinarith
  have hs : √((1 + r * (φ ^ (4 * n))⁻¹) / (1 + r)) < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hlt
  have hpos : 0 < φ ^ n := pow_pos goldenRatio_pos n
  nlinarith

/-- **The height is a hyperbolic cosine** (items 119, 144): `h₁e^ℓ + h₂e^{−ℓ} = 2√(h₁h₂) cosh(ℓ − ℓ₀)` with
`ℓ₀ = ½ log(h₂/h₁)`; so it is at least `2√(h₁h₂)`, with equality at `ℓ = ℓ₀`. -/
theorem height_cosh (h₁ h₂ ℓ : ℝ) (h₁p : 0 < h₁) (h₂p : 0 < h₂) :
    h₁ * Real.exp ℓ + h₂ * Real.exp (-ℓ) = 2 * √(h₁ * h₂) * Real.cosh (ℓ - Real.log (h₂ / h₁) / 2) ∧
      2 * √(h₁ * h₂) ≤ h₁ * Real.exp ℓ + h₂ * Real.exp (-ℓ) := by
  set ℓ₀ := Real.log (h₂ / h₁) / 2
  set a := √h₁ with ha_def
  set b := √h₂ with hb_def
  have ha : 0 < a := Real.sqrt_pos.2 h₁p
  have hb : 0 < b := Real.sqrt_pos.2 h₂p
  have h1e : h₁ = a ^ 2 := (Real.sq_sqrt h₁p.le).symm
  have h2e : h₂ = b ^ 2 := (Real.sq_sqrt h₂p.le).symm
  have hE : Real.exp ℓ₀ = b / a := by
    have hsq : Real.exp ℓ₀ ^ 2 = (b / a) ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ℓ₀ = Real.log (h₂ / h₁) by push_cast; ring,
        Real.exp_log (div_pos h₂p h₁p), h1e, h2e, div_pow]
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq (div_pos hb ha).le] at this
  have hab : √(h₁ * h₂) = a * b := Real.sqrt_mul h₁p.le h₂
  have key : h₁ * Real.exp ℓ + h₂ * Real.exp (-ℓ) = 2 * √(h₁ * h₂) * Real.cosh (ℓ - ℓ₀) := by
    rw [Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub, hE, hab, Real.exp_neg, h1e, h2e]
    have he : 0 < Real.exp ℓ := Real.exp_pos ℓ
    field_simp
  refine ⟨key, ?_⟩
  rw [key]
  have := Real.one_le_cosh (ℓ - ℓ₀)
  have : 0 ≤ √(h₁ * h₂) := Real.sqrt_nonneg _
  nlinarith

/-- **The Heegner multipliers** (items 105, 115): a real number with `|x| = 1` is `±1`; so two rational points with equal
heights at a place differ by a sign. -/
theorem abs_one (x : ℝ) (h : |x| = 1) : x = 1 ∨ x = -1 := by
  rcases abs_eq (zero_le_one) |>.1 h with h | h <;> simp [h]

/-- **`L^{(2)}/2! = L′L′` at a double zero** (item 111): the second derivative of a product at a common simple zero. -/
theorem product_second_derivative (f f' f'' g g' g'' : ℝ) (hf : f = 0) (hg : g = 0) :
    (f'' * g + 2 * f' * g' + f * g'') / 2 = f' * g' := by subst hf hg; ring

/-! ## §7.3.1c: the Banach variable -/

/-- **The resolvent is the log-derivative** (items 123, 171): per mode `x/(x − λ) − 1 = λ/(x − λ)`, and with `u = 1/x`,
`uλ/(1 − uλ) = λ/(x − λ)` (this is `−u ∂_u log(1 − uλ)`), and `1/(1 − qλ) = 1 − q·(−λ)/(1 − qλ)`. -/
theorem resolvent_mode (x lam : ℝ) (hx : x ≠ 0) (h : x - lam ≠ 0) :
    x / (x - lam) - 1 = lam / (x - lam) ∧ (1 / x) * lam / (1 - (1 / x) * lam) = lam / (x - lam) := by
  constructor
  · field_simp; ring
  · have h' : 1 - 1 / x * lam ≠ 0 := by
      rw [show 1 - 1 / x * lam = (x - lam) / x by field_simp]; exact div_ne_zero h hx
    field_simp

/-- **`Z_p(q) = H − qP′/P` per mode** (item 171): `1/(1 − qλ) = 1 − q·(−λ)/(1 − qλ)`. -/
theorem partition_mode (q lam : ℝ) (h : 1 - q * lam ≠ 0) : 1 / (1 - q * lam) = 1 - q * (-lam) / (1 - q * lam) := by
  field_simp; ring

/-- **The change of variables** (items 127, 139, 140, 216): with `u = t/(1 + qt²)`,
`1 − uλ = (1 − λt + qt²)/(1 + qt²)`; the Eisenstein factor at `q = 2` is `1 − 3t + 2t² = (1 − t)(1 − 2t)`, so
`1 − 3u = (1 − t)(1 − 2t)/(1 + 2t²)`; and `1 − uB = (1 − 3u) + u(3 − B)` (the Wilson form). -/
theorem change_of_variables (q t lam u B : ℝ) (hq : 0 ≤ q) :
    1 - t / (1 + q * t ^ 2) * lam = (1 - lam * t + q * t ^ 2) / (1 + q * t ^ 2) ∧
      1 - 3 * t + 2 * t ^ 2 = (1 - t) * (1 - 2 * t) ∧
      1 - 3 * (t / (1 + 2 * t ^ 2)) = (1 - t) * (1 - 2 * t) / (1 + 2 * t ^ 2) ∧
      1 - u * B = (1 - 3 * u) + u * (3 - B) := by
  have h1 : 1 + q * t ^ 2 ≠ 0 := by positivity
  have h2 : 1 + 2 * t ^ 2 ≠ 0 := by positivity
  refine ⟨by field_simp; ring, by ring, by field_simp; ring, by ring⟩

/-- **The temperature coordinate** (items 131, 216): for `q > 1` and real `s`, `x(s) = q^s + q^{1−s}` is symmetric under
`s ↦ 1 − s`, equals `q + 1` at `s = 1`, and is at least `2√q`. -/
theorem temperature (q s : ℝ) (hq : 1 < q) :
    q ^ s + q ^ (1 - s) = q ^ (1 - s) + q ^ (1 - (1 - s)) ∧ q ^ (1 : ℝ) + q ^ (1 - 1 : ℝ) = q + 1 ∧
      2 * √q ≤ q ^ s + q ^ (1 - s) := by
  have hq0 : 0 < q := by linarith
  refine ⟨by ring_nf, by simp, ?_⟩
  have hmul : q ^ s * q ^ (1 - s) = q := by rw [← Real.rpow_add hq0]; simp
  have ha : 0 < q ^ s := Real.rpow_pos_of_pos hq0 s
  have hb : 0 < q ^ (1 - s) := Real.rpow_pos_of_pos hq0 _
  have hsq : √q ^ 2 = q := Real.sq_sqrt hq0.le
  nlinarith [sq_nonneg (q ^ s - q ^ (1 - s)), Real.sqrt_nonneg q, sq_nonneg (q ^ s + q ^ (1 - s) - 2 * √q)]

/-- **On the critical line** (items 131, 132): `e^{(½ + iτ)L} + e^{(½ − iτ)L} = 2e^{L/2} cos(τL)`; at `q = 2` the
electron anchor `x = 1` has `cos²(τ log 2) = 1/8`. -/
theorem critical_line (L τ : ℝ) :
    Complex.exp ((1 / 2 + τ * I) * L) + Complex.exp ((1 / 2 - τ * I) * L) =
      2 * Complex.exp (L / 2) * Complex.cos (τ * L) := by
  rw [Complex.cos, show (1 / 2 + τ * I) * L = L / 2 + τ * L * I by ring,
    show (1 / 2 - τ * I) * L = L / 2 + -(τ * L * I) by ring, Complex.exp_add, Complex.exp_add]
  ring_nf

theorem electron_anchor_cos (c : ℝ) (h : 2 * √2 * c = 1) : c ^ 2 = 1 / 8 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have : (2 * √2 * c) ^ 2 = 1 := by rw [h]; norm_num
  nlinarith

/-- **Hartnoll–Yang's occupation number** (item 129): with `zw = 1` and `z + w = 2c` (`z = e^{iθ}`),
`rz/(1 − rz) + rw/(1 − rw) = (2rc − 2r²)/(1 − 2rc + r²)`. -/
theorem occupation {K : Type*} [Field K] (r z w c : K) (hzw : z * w = 1) (hs : z + w = 2 * c) (h1 : 1 - r * z ≠ 0)
    (h2 : 1 - r * w ≠ 0) : r * z / (1 - r * z) + r * w / (1 - r * w) = (2 * r * c - 2 * r ^ 2) / (1 - 2 * r * c + r ^ 2) := by
  have hden : (1 - r * z) * (1 - r * w) = 1 - 2 * r * c + r ^ 2 := by linear_combination r ^ 2 * hzw - r * hs
  rw [div_add_div _ _ h1 h2, ← hden]
  congr 1; linear_combination -(2 * r ^ 2) * hzw + r * hs

/-- **The occupation form of the resolvent, per mode** (item 128): with `x = (1 + 2t²)/t`, `D = 1 − λt + 2t²`,
`N = (λt − 4t²)/D`: `(N + 4t²/(1 + 2t²))·(1 + 2t²)/(1 − 2t²) = λ/(x − λ)`. -/
theorem occupation_form (t lam : ℝ) (ht : t ≠ 0) (hD : 1 - lam * t + 2 * t ^ 2 ≠ 0) (h2 : 1 - 2 * t ^ 2 ≠ 0) :
    ((lam * t - 4 * t ^ 2) / (1 - lam * t + 2 * t ^ 2) + 4 * t ^ 2 / (1 + 2 * t ^ 2)) *
        ((1 + 2 * t ^ 2) / (1 - 2 * t ^ 2)) = lam / ((1 + 2 * t ^ 2) / t - lam) := by
  have h1 : 1 + 2 * t ^ 2 ≠ 0 := by positivity
  have hD' : 1 - lam * t + t ^ 2 * 2 ≠ 0 := by convert hD using 1; ring
  have h2' : 1 - t ^ 2 * 2 ≠ 0 := by convert h2 using 1; ring
  rw [show (1 + 2 * t ^ 2) / t - lam = (1 - lam * t + 2 * t ^ 2) / t by field_simp; ring]
  rw [div_add_div _ _ hD h1, div_mul_div_comm, div_div_eq_mul_div, div_eq_div_iff (mul_ne_zero (mul_ne_zero hD h1) h2) hD]
  ring

/-- **The twist by an inert prime** (item 120): `a_p = 2√p cos θ ↦ −a_p = 2√p cos(π − θ)`. -/
theorem twist (p θ : ℝ) : -(2 * √p * Real.cos θ) = 2 * √p * Real.cos (Real.pi - θ) := by rw [Real.cos_pi_sub]; ring

/-! ## §7.3.1c: the era map and the automorphy factor -/

/-- **The Gauss map fixes `1/φ`** (item 142): `1/(1/φ) − ⌊1/(1/φ)⌋ = 1/φ`, and `|d/dx (1/x)| = 1/x² = φ²` there. -/
theorem gauss_fixed : 1 / φ⁻¹ - ⌊1 / φ⁻¹⌋ = φ⁻¹ ∧ 1 / (φ⁻¹) ^ 2 = φ ^ 2 := by
  have hfl : ⌊φ⌋ = 1 := by
    rw [Int.floor_eq_iff]; constructor
    · exact_mod_cast one_lt_goldenRatio.le
    · have := goldenRatio_lt_two; push_cast; linarith
  refine ⟨?_, by rw [inv_pow, one_div, inv_inv]⟩
  rw [one_div, inv_inv, hfl, inv_goldenRatio]; push_cast
  linarith [goldenRatio_add_goldenConj]

/-- **The Fibonacci matrix** (item 143): `M^{n+1} = [[F_n, F_{n+1}], [F_{n+1}, F_{n+2}]]` for `M = [[0, 1], [1, 1]]`. -/
theorem fib_matrix (n : ℕ) :
    (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℕ) ^ (n + 1) = !![Nat.fib n, Nat.fib (n + 1); Nat.fib (n + 1), Nat.fib (n + 2)] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> rfl
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ring

/-- **The automorphy factor at the golden points** (item 143): `j(Mⁿ, z) = F_n z + F_{n+1}` is `φⁿ` at `z = 1/φ` and
`ψⁿ = (−1/φ)ⁿ` at `z = −φ`. -/
theorem automorphy (n : ℕ) :
    (Nat.fib n : ℝ) * φ⁻¹ + Nat.fib (n + 1) = φ ^ n ∧ (Nat.fib n : ℝ) * (-φ) + Nat.fib (n + 1) = ψ ^ n ∧
      ψ ^ n = (-φ⁻¹) ^ n := by
  refine ⟨?_, ?_, by rw [inv_goldenRatio, neg_neg]⟩
  · rw [inv_goldenRatio, ← fib_succ_sub_goldenConj_mul_fib n]; ring
  · rw [← fib_succ_sub_goldenRatio_mul_fib n]; ring

/-- The weight-two factor is the Jacobian: `d/dz ((az + b)/(cz + d)) = (ad − bc)/(cz + d)²`. -/
theorem mobius_jacobian (a b c d z : ℝ) (h : c * z + d ≠ 0) :
    HasDerivAt (fun z => (a * z + b) / (c * z + d)) ((a * d - b * c) / (c * z + d) ^ 2) z := by
  have := ((hasDerivAt_id z).const_mul a |>.add_const b).div ((hasDerivAt_id z).const_mul c |>.add_const d) h
  exact this.congr_deriv (by simp only [id]; ring)

/-! ## §7.5.5: the g-2 polynomial -/

/-- **The Banach equation is a polynomial root** (items 169, 172, 175, 176): with `μ = 288π/α`, for `q ≠ 0`, `P ≠ 0`,
`q = (α/2π)(1 + (−qP′/P + δ)/144)` iff `qP′ + μqP − (144 + δ)P = 0`; and `μ·(α/2π) = 144`. -/
theorem g2_polynomial (α q P dP δ : ℝ) (hα : α ≠ 0) (hP : P ≠ 0) :
    (q = α / (2 * π) * (1 + (-(q * dP / P) + δ) / 144) ↔ q * dP + 288 * π / α * q * P - (144 + δ) * P = 0) ∧
      288 * π / α * (α / (2 * π)) = 144 := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have e : α * (q * dP + 288 * π / α * q * P - (144 + δ) * P) = α * q * dP + 288 * π * q * P - α * (144 + δ) * P := by
    have h0 : α * (288 * π / α * q * P) = 288 * π * q * P := by field_simp
    linear_combination h0
  constructor
  · constructor
    · intro h
      have h' := h
      field_simp at h'
      have : α * (q * dP + 288 * π / α * q * P - (144 + δ) * P) = 0 := by rw [e]; linear_combination h'
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hα
      · exact h0
    · intro h
      have h2 : α * q * dP + 288 * π * q * P - α * (144 + δ) * P = 0 := by rw [← e, h, mul_zero]
      field_simp
      linear_combination h2
  · field_simp; ring

/-! ## §7.7.1c, §7.7.1h2, §7.7.1h3: the quark-sector corrections -/

/-- **The baryon eigenvalues** (item 210): `(1 ± √13)/2` are the roots of `T² − T − 3`; their ratio is `(7 + √13)/6`. -/
theorem baryon_roots :
    ((1 + √13) / 2) ^ 2 - (1 + √13) / 2 - 3 = 0 ∧ ((1 - √13) / 2) ^ 2 - (1 - √13) / 2 - 3 = 0 ∧
      (1 + √13) / (√13 - 1) = (7 + √13) / 6 := by
  have h : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h1 : (3 : ℝ) < √13 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  refine ⟨by linear_combination h / 4, by linear_combination h / 4, ?_⟩
  rw [div_eq_div_iff (by linarith) (by norm_num)]; linear_combination -h

/-- **The correction of §7.7.1c** (item 211): the ratio `(7 + √13)/6 = 1.7676…` is not `√π = 1.7725…`, since its square
`(31 + 7√13)/18 < 3.13 < π`. -/
theorem baryon_ratio_not_sqrt_pi : (7 + √13) / 6 < √π := by
  have h : √13 < 3.6056 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi : (3.13 : ℝ) < π := by linarith [Real.pi_gt_d2]
  rw [Real.lt_sqrt (by positivity)]
  have h0 : 0 ≤ √13 := Real.sqrt_nonneg _
  nlinarith

/-- **The Chebyshev values** (items 194, 236): `2cos(π/n)` at `n = 3, 4, 5, 6` is `1, √2, φ, √3`. -/
theorem chebyshev :
    2 * Real.cos (π / 3) = 1 ∧ 2 * Real.cos (π / 4) = √2 ∧ 2 * Real.cos (π / 5) = φ ∧ 2 * Real.cos (π / 6) = √3 := by
  refine ⟨by rw [Real.cos_pi_div_three]; norm_num, by rw [Real.cos_pi_div_four]; ring, ?_, by rw [Real.cos_pi_div_six]; ring⟩
  rw [Real.cos_pi_div_five, goldenRatio]; ring

/-- **The correction of §7.7.1h2** (item 237): `2cos(π/7)` is not the square root of an integer: `3 < (2cos(π/7))² < 4`. -/
theorem seven_not_sqrt_int : ∀ n : ℤ, (2 * Real.cos (π / 7)) ^ 2 ≠ n := by
  intro n hn
  have hlo : Real.cos (π / 6) < Real.cos (π / 7) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hhi : Real.cos (π / 7) < 1 := by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (by linarith [Real.pi_pos])
      (by positivity)
  rw [Real.cos_pi_div_six] at hlo
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ √3 := Real.sqrt_nonneg _
  have a : (3 : ℝ) < (2 * Real.cos (π / 7)) ^ 2 := by nlinarith
  have b : (2 * Real.cos (π / 7)) ^ 2 < 4 := by nlinarith
  rw [hn] at a b
  have a' : (3 : ℤ) < n := by exact_mod_cast a
  have b' : n < 4 := by exact_mod_cast b
  omega

/-- **The correction of §7.7.1h3** (item 241): for every `μ ≠ 0` the phase closes at the nonzero time `t = 2πi/μ`; in
general `e^{−tμ} = 1` iff `tμ ∈ 2πiℤ`. -/
theorem phase_closes_somewhere (μ : ℂ) (hμ : μ ≠ 0) :
    2 * π * I / μ ≠ 0 ∧ Complex.exp (-(2 * π * I / μ) * μ) = 1 := by
  refine ⟨div_ne_zero (by simp [Real.pi_ne_zero, I_ne_zero]) hμ, ?_⟩
  rw [show -(2 * ↑π * I / μ) * μ = -(2 * π * I) by field_simp, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

theorem phase_closes_iff (t μ : ℂ) : Complex.exp (-t * μ) = 1 ↔ ∃ n : ℤ, -t * μ = n * (2 * π * I) :=
  Complex.exp_eq_one_iff

/-- **The correction of §7.7.2** (item 279): no rational is `φ³` (`= 2φ + 1`) or `(4/3)φ⁴`, so no finite base-240 digit
sum added to `50/13` or to `9` can equal them. -/
theorem golden_power_irrational : Irrational (φ ^ 3) ∧ Irrational (4 / 3 * φ ^ 4) := by
  have h3 : φ ^ 3 = 2 * φ + 1 := by have := goldenRatio_sq; nlinarith
  have h4 : 4 / 3 * φ ^ 4 = 4 * φ + 8 / 3 := by have := goldenRatio_sq; nlinarith
  rw [h3, h4]
  refine ⟨?_, ?_⟩
  · simpa using (goldenRatio_irrational.ratCast_mul (q := 2) (by norm_num)).add_ratCast 1
  · simpa using (goldenRatio_irrational.ratCast_mul (q := 4) (by norm_num)).add_ratCast (8 / 3)

/-! ## Small identities -/

/-- **Miscellany** (items 154, 179, 217, 231, 233, 247, 249, 270): Brannen's `√(6·2/3 − 2) = √2`; the Deligne floor
`(q + 1) − 2√q = (√q − 1)²`, `(√2 − 1)² = 3 − 2√2`; `3 < 2√3`, `4 > 2√2`; `1/φ² = 2 − φ` (the golden angle
`360°/φ² = 360(2 − φ)°`); `|(−1 + i√7)/2|² = 2`; `e^{2 log φ} = φ² = φ + 1`; `φ⁸ = 21φ + 13`. -/
theorem misc :
    √(6 * (2 / 3) - 2) = √2 ∧ (∀ q : ℝ, 0 ≤ q → (q + 1) - 2 * √q = (√q - 1) ^ 2) ∧ (3 : ℝ) < 2 * √3 ∧
      2 * √2 < (4 : ℝ) ∧ (φ ^ 2)⁻¹ = 2 - φ ∧ Complex.normSq ((-1 + √7 * I) / 2) = 2 ∧
      Real.exp (2 * Real.log φ) = φ + 1 ∧ φ ^ 8 = 21 * φ + 13 := by
  have hφ := goldenRatio_sq
  refine ⟨by norm_num, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Real.sq_sqrt hq; nlinarith
  · have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 3]
  · have h : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
  · exact inv_eq_of_mul_eq_one_right (by linear_combination (1 - φ) * hφ)
  · have h : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    simp [Complex.normSq_apply, Complex.div_re, Complex.div_im]; nlinarith
  · rw [show 2 * Real.log φ = Real.log (φ ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity), hφ]
  · have h4 : φ ^ 4 = 3 * φ + 2 := by nlinarith
    nlinarith

/-- **`ζ(−1) = −1/12`** (item 229), Mathlib's Bernoulli value; and `1/12 + 1/24 + 1/48 + 1/96 = 5/32`. -/
theorem zeta_neg_one : riemannZeta (-1) = -1 / 12 ∧ (1 / 12 + 1 / 24 + 1 / 48 + 1 / 96 : ℚ) = 5 / 32 := by
  refine ⟨?_, by norm_num⟩
  have := riemannZeta_neg_nat_eq_bernoulli 1
  simp only [Nat.cast_one] at this
  rw [this, bernoulli_two]; norm_num

end RH.ThesisCh7.Golden
