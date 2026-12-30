import Vendor.Whole.Dec24.PlaneJoins.TriangleStar

/-!
# Lehmer's number is the Mahler measure of the Coxeter element of `E₁₀`

Tom, 2026-12-29: "Mahler measure: Lehmer's 1933 question, smallest Salem number; start from TriangleStar's E10 Coxeter element".

`RH.PlaneJoins.coxStar_charpoly` (Dec24): the Coxeter element of the `(2, 3, 7)` star, the lattice `E₈ ⊕ U` of `E₁₀`, has Lehmer's
polynomial `L = x¹⁰ + x⁹ − x⁷ − x⁶ − x⁵ − x⁴ − x³ + x + 1` as characteristic polynomial. Here its roots are found and its Mahler measure
(Mathlib's `Polynomial.mahlerMeasure`, `M(p) = |lead| ∏ max(1, |α|)`) is computed.

* `L(x) = x⁵ T(x + 1/x)` with `T(y) = y⁵ + y⁴ − 5y³ − 5y² + 4y + 3` (`eval_lehmer`). `T` has five real roots (`y0 … y4`, by the
  intermediate value theorem): one in `(2.0264179, 2.026418)`, four in `(−2, 2)`; so `T = ∏ (y − yᵢ)` (`T_factor`) and
  **`lehmer_factor`**: `L = ∏ᵢ (x² − yᵢ x + 1)`.
* For `|yᵢ| < 2` the two roots of `x² − yᵢ x + 1` lie on the unit circle (`mahler_quad_in`, Mahler measure `1`); for `y₀ > 2` they are
  `λ` and `1/λ` with `λ = (y₀ + √(y₀² − 4))/2` (`mahler_quad_out`).
* **`mahler_lehmer`**: `M(L) = λ`, Lehmer's number, and **`lehmerNumber_bounds`**: `1.17628 < λ < 1.17629`.
* **`lehmer_roots`**: every root `μ` of `L` has `|μ| = 1`, or is `λ` or `1/λ`: `L` has exactly one root outside the unit circle, the
  definition of a Salem polynomial. `lehmer_root_norm_le`: `|μ| ≤ λ`, with equality only at `μ = λ`.
* **`coxStar_mahler`**, **`coxStar_spectral`**: the Mahler measure of the characteristic polynomial of `E₁₀`'s Coxeter element is
  `λ`, and `λ` is its spectral radius, attained at the eigenvalue `λ` alone.
* **`lehmer_sharp`**: any constant `c` with `c ≤ M(p)` for every integer polynomial with `M(p) > 1` has `c ≤ λ`. Lehmer's question is
  whether `c = λ` works (`LehmerConjecture`).

Used by name: `RH.PlaneJoins.coxStar`, `lehmerPoly`, `coxStar_charpoly` (`PlaneJoins/TriangleStar.lean`); Mathlib's `mahlerMeasure_mul`,
`mahlerMeasure_X_sub_C`, `mahlerMeasure_eq_leadingCoeff_mul_prod_roots`, `eq_of_degree_sub_lt_of_eval_finset_eq`, `eq_of_infinite_eval_eq`,
`intermediate_value_Ioo`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LehmerMahler

open Polynomial Complex RH.PlaneJoins

/-! ## 1. The trace polynomial and its five real roots -/

/-- Lehmer's trace polynomial: `L(x) = x⁵ T(x + 1/x)`. -/
def T (y : ℝ) : ℝ := y ^ 5 + y ^ 4 - 5 * y ^ 3 - 5 * y ^ 2 + 4 * y + 3

theorem T_continuous : Continuous T := by unfold T; fun_prop

theorem root_up {a b : ℝ} (hab : a ≤ b) (ha : T a < 0) (hb : 0 < T b) : ∃ y ∈ Set.Ioo a b, T y = 0 := by
  have h := intermediate_value_Ioo hab T_continuous.continuousOn
  obtain ⟨y, hy, hy0⟩ := h ⟨ha, hb⟩
  exact ⟨y, hy, hy0⟩

theorem root_down {a b : ℝ} (hab : a ≤ b) (ha : 0 < T a) (hb : T b < 0) : ∃ y ∈ Set.Ioo a b, T y = 0 := by
  have h := intermediate_value_Ioo' hab T_continuous.continuousOn
  obtain ⟨y, hy, hy0⟩ := h ⟨hb, ha⟩
  exact ⟨y, hy, hy0⟩

theorem ex0 : ∃ y ∈ Set.Ioo (2.0264179 : ℝ) 2.026418, T y = 0 := root_up (by norm_num) (by norm_num [T]) (by norm_num [T])
theorem ex1 : ∃ y ∈ Set.Ioo (0.91 : ℝ) 0.92, T y = 0 := root_down (by norm_num) (by norm_num [T]) (by norm_num [T])
theorem ex2 : ∃ y ∈ Set.Ioo (-0.59 : ℝ) (-0.58), T y = 0 := root_up (by norm_num) (by norm_num [T]) (by norm_num [T])
theorem ex3 : ∃ y ∈ Set.Ioo (-1.47 : ℝ) (-1.46), T y = 0 := root_down (by norm_num) (by norm_num [T]) (by norm_num [T])
theorem ex4 : ∃ y ∈ Set.Ioo (-1.89 : ℝ) (-1.88), T y = 0 := root_up (by norm_num) (by norm_num [T]) (by norm_num [T])

/-- The root of `T` above `2`: `λ + 1/λ`. -/
def y0 : ℝ := Classical.choose ex0
def y1 : ℝ := Classical.choose ex1
def y2 : ℝ := Classical.choose ex2
def y3 : ℝ := Classical.choose ex3
def y4 : ℝ := Classical.choose ex4

theorem y0_spec : y0 ∈ Set.Ioo (2.0264179 : ℝ) 2.026418 ∧ T y0 = 0 := Classical.choose_spec ex0
theorem y1_spec : y1 ∈ Set.Ioo (0.91 : ℝ) 0.92 ∧ T y1 = 0 := Classical.choose_spec ex1
theorem y2_spec : y2 ∈ Set.Ioo (-0.59 : ℝ) (-0.58) ∧ T y2 = 0 := Classical.choose_spec ex2
theorem y3_spec : y3 ∈ Set.Ioo (-1.47 : ℝ) (-1.46) ∧ T y3 = 0 := Classical.choose_spec ex3
theorem y4_spec : y4 ∈ Set.Ioo (-1.89 : ℝ) (-1.88) ∧ T y4 = 0 := Classical.choose_spec ex4

/-! ## 2. `T = ∏ (y − yᵢ)` and `L = ∏ (x² − yᵢ x + 1)` -/

/-- `T` over `ℂ`, as a polynomial. -/
def TP : ℂ[X] := X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3

/-- The product of the five linear factors. -/
def PP : ℂ[X] := (X - C (y0 : ℂ)) * (X - C (y1 : ℂ)) * (X - C (y2 : ℂ)) * (X - C (y3 : ℂ)) * (X - C (y4 : ℂ))

theorem TP_monic : TP.Monic := by unfold TP; monicity!
theorem TP_natDegree : TP.natDegree = 5 := by unfold TP; compute_degree!

theorem PP_monic : PP.Monic := by
  unfold PP
  exact ((((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)

theorem PP_natDegree : PP.natDegree = 5 := by
  unfold PP
  rw [Monic.natDegree_mul (((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _) |>.mul (monic_X_sub_C _))
    (monic_X_sub_C _), Monic.natDegree_mul (((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _))
    (monic_X_sub_C _), Monic.natDegree_mul ((monic_X_sub_C _).mul (monic_X_sub_C _)) (monic_X_sub_C _),
    Monic.natDegree_mul (monic_X_sub_C _) (monic_X_sub_C _)]
  simp

theorem eval_TP (z : ℂ) : TP.eval z = z ^ 5 + z ^ 4 - 5 * z ^ 3 - 5 * z ^ 2 + 4 * z + 3 := by
  simp [TP]

theorem eval_TP_real (y : ℝ) : TP.eval (y : ℂ) = (T y : ℂ) := by
  rw [eval_TP, T]
  push_cast
  ring

theorem T_factor : TP = PP := by
  have h01 : (y0 : ℂ) ≠ y1 := by
    exact_mod_cast (show y0 ≠ y1 by have := y0_spec.1; have := y1_spec.1; simp only [Set.mem_Ioo] at *; linarith)
  have h02 : (y0 : ℂ) ≠ y2 := by
    exact_mod_cast (show y0 ≠ y2 by have := y0_spec.1; have := y2_spec.1; simp only [Set.mem_Ioo] at *; linarith)
  have h03 : (y0 : ℂ) ≠ y3 := by
    exact_mod_cast (show y0 ≠ y3 by have := y0_spec.1; have := y3_spec.1; simp only [Set.mem_Ioo] at *; linarith)
  have h04 : (y0 : ℂ) ≠ y4 := by
    exact_mod_cast (show y0 ≠ y4 by have := y0_spec.1; have := y4_spec.1; simp only [Set.mem_Ioo] at *; linarith)
  have h12 : (y1 : ℂ) ≠ y2 := by
    exact_mod_cast (show y1 ≠ y2 by have := y1_spec.1; have := y2_spec.1; simp only [Set.mem_Ioo] at *; linarith)
  have h13 : (y1 : ℂ) ≠ y3 := by
    exact_mod_cast (show y1 ≠ y3 by have := y1_spec.1; have := y3_spec.1; simp only [Set.mem_Ioo] at *; linarith)
  have h14 : (y1 : ℂ) ≠ y4 := by
    exact_mod_cast (show y1 ≠ y4 by have := y1_spec.1; have := y4_spec.1; simp only [Set.mem_Ioo] at *; linarith)
  have h23 : (y2 : ℂ) ≠ y3 := by
    exact_mod_cast (show y2 ≠ y3 by have := y2_spec.1; have := y3_spec.1; simp only [Set.mem_Ioo] at *; linarith)
  have h24 : (y2 : ℂ) ≠ y4 := by
    exact_mod_cast (show y2 ≠ y4 by have := y2_spec.1; have := y4_spec.1; simp only [Set.mem_Ioo] at *; linarith)
  have h34 : (y3 : ℂ) ≠ y4 := by
    exact_mod_cast (show y3 ≠ y4 by have := y3_spec.1; have := y4_spec.1; simp only [Set.mem_Ioo] at *; linarith)
  have hcard : ({(y0 : ℂ), (y1 : ℂ), (y2 : ℂ), (y3 : ℂ), (y4 : ℂ)} : Finset ℂ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h04]), Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
  have hdeg : (TP - PP).degree < ({(y0 : ℂ), (y1 : ℂ), (y2 : ℂ), (y3 : ℂ), (y4 : ℂ)} : Finset ℂ).card := by
    rw [hcard]
    have h := degree_sub_lt (p := TP) (q := PP) (by rw [degree_eq_natDegree TP_monic.ne_zero, degree_eq_natDegree PP_monic.ne_zero,
      TP_natDegree, PP_natDegree]) TP_monic.ne_zero (by rw [TP_monic.leadingCoeff, PP_monic.leadingCoeff])
    rw [degree_eq_natDegree TP_monic.ne_zero, TP_natDegree] at h
    exact_mod_cast h
  refine eq_of_degree_sub_lt_of_eval_finset_eq _ hdeg fun x hx => ?_
  have hPP : PP.eval x = (x - y0) * (x - y1) * (x - y2) * (x - y3) * (x - y4) := by simp [PP]
  rw [hPP]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · rw [eval_TP_real, y0_spec.2]; simp
  · rw [eval_TP_real, y1_spec.2]; simp
  · rw [eval_TP_real, y2_spec.2]; simp
  · rw [eval_TP_real, y3_spec.2]; simp
  · rw [eval_TP_real, y4_spec.2]; simp

/-- Lehmer's polynomial over `ℂ`. -/
def Lc : ℂ[X] := lehmerPoly.map (Int.castRingHom ℂ)

theorem eval_Lc (x : ℂ) : Lc.eval x = x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1 := by
  simp [Lc, lehmerPoly]

/-- **`L(x) = x⁵ T(x + 1/x)`.** -/
theorem eval_lehmer {x : ℂ} (hx : x ≠ 0) : Lc.eval x = x ^ 5 * TP.eval (x + x⁻¹) := by
  rw [eval_Lc, eval_TP]
  field_simp
  ring

/-- `x² − y x + 1`. -/
def Q (y : ℝ) : ℂ[X] := X ^ 2 - C (y : ℂ) * X + 1

theorem eval_Q (y : ℝ) (x : ℂ) : (Q y).eval x = x ^ 2 - y * x + 1 := by simp [Q]

/-- **Lehmer's polynomial is the product of the five quadratics `x² − yᵢ x + 1`.** -/
theorem lehmer_factor : Lc = Q y0 * Q y1 * Q y2 * Q y3 * Q y4 := by
  apply eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
  intro x hx
  have hx' : x ≠ 0 := hx
  simp only [Set.mem_setOf_eq]
  rw [eval_lehmer hx', T_factor]
  simp only [PP, eval_mul, eval_sub, eval_X, eval_C, eval_Q]
  field_simp
  ring

/-! ## 3. The quadratics: on the circle, or `λ` and `1/λ` -/

/-- For `|y| < 2` the two roots of `x² − y x + 1` lie on the unit circle. -/
theorem quad_in_factor (y : ℝ) (hy : y ^ 2 < 4) :
    ∃ α β : ℂ, Q y = (X - C α) * (X - C β) ∧ ‖α‖ = 1 ∧ ‖β‖ = 1 := by
  set s := √(4 - y ^ 2) with hsdef
  have hs : s ^ 2 = 4 - y ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨((y : ℂ) + I * s) / 2, ((y : ℂ) - I * s) / 2, ?_, ?_, ?_⟩
  · have hs' : (s : ℂ) ^ 2 = 4 - (y : ℂ) ^ 2 := by exact_mod_cast hs
    have hsum : ((y : ℂ) + I * s) / 2 + ((y : ℂ) - I * s) / 2 = y := by ring
    have hprod : ((y : ℂ) + I * s) / 2 * (((y : ℂ) - I * s) / 2) = 1 := by
      linear_combination (-(s : ℂ) ^ 2 / 4) * I_sq + (1 / 4 : ℂ) * hs'
    rw [show (X - C (((y : ℂ) + I * s) / 2)) * (X - C (((y : ℂ) - I * s) / 2)) =
        X ^ 2 - C (((y : ℂ) + I * s) / 2 + ((y : ℂ) - I * s) / 2) * X +
          C (((y : ℂ) + I * s) / 2 * (((y : ℂ) - I * s) / 2)) by simp only [C_add, C_mul]; ring, hsum, hprod, Q]
    simp
  · rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Complex.add_re, Complex.div_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.div_im, Complex.mul_im]
    rw [Real.sqrt_eq_one]
    norm_num
    nlinarith [hs]
  · rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only [Complex.sub_re, Complex.div_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.sub_im, Complex.div_im, Complex.mul_im]
    rw [Real.sqrt_eq_one]
    norm_num
    nlinarith [hs]

theorem mahler_quad_in (y : ℝ) (hy : y ^ 2 < 4) : (Q y).mahlerMeasure = 1 := by
  obtain ⟨α, β, h, hα, hβ⟩ := quad_in_factor y hy
  rw [h, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C, hα, hβ]
  simp

theorem quad_in_root (y : ℝ) (hy : y ^ 2 < 4) {μ : ℂ} (h : (Q y).eval μ = 0) : ‖μ‖ = 1 := by
  obtain ⟨α, β, hQ, hα, hβ⟩ := quad_in_factor y hy
  rw [hQ, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h
  rcases h with rfl | rfl
  · exact hα
  · exact hβ

/-- The root above `1` of `x² − y x + 1`, for `y > 2`. -/
def big (y : ℝ) : ℝ := (y + √(y ^ 2 - 4)) / 2

theorem big_gt_one {y : ℝ} (hy : 2 < y) : 1 < big y := by
  have : 0 ≤ √(y ^ 2 - 4) := Real.sqrt_nonneg _
  unfold big
  linarith

theorem big_inv {y : ℝ} (hy : 2 < y) : (big y)⁻¹ = (y - √(y ^ 2 - 4)) / 2 := by
  have hr : √(y ^ 2 - 4) ^ 2 = y ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  apply inv_eq_of_mul_eq_one_right
  unfold big
  linear_combination (-1 / 4 : ℝ) * hr

theorem quad_out_factor {y : ℝ} (hy : 2 < y) : Q y = (X - C ((big y : ℝ) : ℂ)) * (X - C (((big y)⁻¹ : ℝ) : ℂ)) := by
  have hr : √(y ^ 2 - 4) ^ 2 = y ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  rw [big_inv hy]
  have hsum : ((big y : ℝ) : ℂ) + (((y - √(y ^ 2 - 4)) / 2 : ℝ) : ℂ) = y := by unfold big; push_cast; ring
  have hprod : ((big y : ℝ) : ℂ) * (((y - √(y ^ 2 - 4)) / 2 : ℝ) : ℂ) = 1 := by
    unfold big
    have : ((√(y ^ 2 - 4) : ℝ) : ℂ) ^ 2 = (y : ℂ) ^ 2 - 4 := by exact_mod_cast hr
    push_cast
    linear_combination (-1 / 4 : ℂ) * this
  rw [show (X - C ((big y : ℝ) : ℂ)) * (X - C (((y - √(y ^ 2 - 4)) / 2 : ℝ) : ℂ)) =
      X ^ 2 - C (((big y : ℝ) : ℂ) + (((y - √(y ^ 2 - 4)) / 2 : ℝ) : ℂ)) * X +
        C (((big y : ℝ) : ℂ) * (((y - √(y ^ 2 - 4)) / 2 : ℝ) : ℂ)) by simp only [C_add, C_mul]; ring, hsum, hprod, Q]
  simp

theorem mahler_quad_out {y : ℝ} (hy : 2 < y) : (Q y).mahlerMeasure = big y := by
  have h1 := big_gt_one hy
  have hpos : 0 < big y := lt_trans one_pos h1
  have hinv : (big y)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  rw [quad_out_factor hy, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), max_eq_right h1.le,
    max_eq_left hinv.le, mul_one]

/-! ## 4. Lehmer's number -/

/-- **Lehmer's number** `λ = 1.17628…`: the root above `1` of `x² − y₀ x + 1`. -/
def lehmerNumber : ℝ := big y0

theorem y0_gt_two : 2 < y0 := by have := y0_spec.1; simp only [Set.mem_Ioo] at this; linarith

theorem sq_lt_four {y : ℝ} (h1 : -2 < y) (h2 : y < 2) : y ^ 2 < 4 := by nlinarith

theorem y1_sq : y1 ^ 2 < 4 := by have := y1_spec.1; simp only [Set.mem_Ioo] at this; exact sq_lt_four (by linarith) (by linarith)
theorem y2_sq : y2 ^ 2 < 4 := by have := y2_spec.1; simp only [Set.mem_Ioo] at this; exact sq_lt_four (by linarith) (by linarith)
theorem y3_sq : y3 ^ 2 < 4 := by have := y3_spec.1; simp only [Set.mem_Ioo] at this; exact sq_lt_four (by linarith) (by linarith)
theorem y4_sq : y4 ^ 2 < 4 := by have := y4_spec.1; simp only [Set.mem_Ioo] at this; exact sq_lt_four (by linarith) (by linarith)

/-- **The Mahler measure of Lehmer's polynomial is Lehmer's number.** -/
theorem mahler_lehmer : Lc.mahlerMeasure = lehmerNumber := by
  rw [lehmer_factor, mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_mul, mahlerMeasure_mul, mahler_quad_out y0_gt_two,
    mahler_quad_in y1 y1_sq, mahler_quad_in y2 y2_sq, mahler_quad_in y3 y3_sq, mahler_quad_in y4 y4_sq, lehmerNumber]
  ring

/-- **`1.17628 < λ < 1.17629`.** -/
theorem lehmerNumber_bounds : (1.17628 : ℝ) < lehmerNumber ∧ lehmerNumber < 1.17629 := by
  have hy := y0_spec.1
  simp only [Set.mem_Ioo] at hy
  have hr : √(y0 ^ 2 - 4) ^ 2 = y0 ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 ≤ √(y0 ^ 2 - 4) := Real.sqrt_nonneg _
  unfold lehmerNumber big
  constructor
  · nlinarith [hr, hr0, hy.1, hy.2]
  · nlinarith [hr, hr0, hy.1, hy.2]

theorem one_lt_lehmerNumber : 1 < lehmerNumber := big_gt_one y0_gt_two

/-- **Every root of Lehmer's polynomial is on the unit circle, or is `λ` or `1/λ`**: a Salem polynomial. -/
theorem lehmer_roots {μ : ℂ} (h : Lc.IsRoot μ) : ‖μ‖ = 1 ∨ μ = lehmerNumber ∨ μ = ((lehmerNumber)⁻¹ : ℝ) := by
  rw [IsRoot, lehmer_factor, eval_mul, eval_mul, eval_mul, eval_mul] at h
  rcases mul_eq_zero.1 h with h | h4
  · rcases mul_eq_zero.1 h with h | h3
    · rcases mul_eq_zero.1 h with h | h2
      · rcases mul_eq_zero.1 h with h0 | h1
        · rw [quad_out_factor y0_gt_two, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_eq_zero, sub_eq_zero,
            sub_eq_zero] at h0
          rcases h0 with h0 | h0
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr h0)
        · exact Or.inl (quad_in_root y1 y1_sq h1)
      · exact Or.inl (quad_in_root y2 y2_sq h2)
    · exact Or.inl (quad_in_root y3 y3_sq h3)
  · exact Or.inl (quad_in_root y4 y4_sq h4)

theorem lehmer_isRoot : Lc.IsRoot (lehmerNumber : ℂ) := by
  rw [IsRoot, lehmer_factor, eval_mul, eval_mul, eval_mul, eval_mul, lehmerNumber, quad_out_factor y0_gt_two]
  simp

/-- **`λ` is the largest root in modulus, and the only one of modulus `λ`.** -/
theorem lehmer_root_norm_le {μ : ℂ} (h : Lc.IsRoot μ) : ‖μ‖ ≤ lehmerNumber ∧ (‖μ‖ = lehmerNumber → μ = lehmerNumber) := by
  have h1 := one_lt_lehmerNumber
  have hpos : 0 < lehmerNumber := lt_trans one_pos h1
  have hinv : (lehmerNumber)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  rcases lehmer_roots h with hμ | rfl | rfl
  · rw [hμ]
    exact ⟨h1.le, fun h' => absurd h' (ne_of_lt h1)⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact ⟨le_rfl, fun _ => rfl⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    refine ⟨by linarith, fun h' => ?_⟩
    linarith

/-! ## 5. The Coxeter element of `E₁₀` -/

/-- **The Mahler measure of the characteristic polynomial of `E₁₀`'s Coxeter element is Lehmer's number.** -/
theorem coxStar_mahler : (coxStar.charpoly.map (Int.castRingHom ℂ)).mahlerMeasure = lehmerNumber := by
  rw [coxStar_charpoly]
  exact mahler_lehmer

/-- **`λ` is the spectral radius of `E₁₀`'s Coxeter element**, attained at the eigenvalue `λ` alone. -/
theorem coxStar_spectral : (coxStar.charpoly.map (Int.castRingHom ℂ)).IsRoot (lehmerNumber : ℂ) ∧
    ∀ μ : ℂ, (coxStar.charpoly.map (Int.castRingHom ℂ)).IsRoot μ →
      ‖μ‖ ≤ lehmerNumber ∧ (‖μ‖ = lehmerNumber → μ = lehmerNumber) := by
  rw [coxStar_charpoly]
  exact ⟨lehmer_isRoot, fun μ h => lehmer_root_norm_le h⟩

/-! ## 6. Lehmer's question -/

/-- The Mahler measure of an integer polynomial. -/
def M (p : ℤ[X]) : ℝ := (p.map (Int.castRingHom ℂ)).mahlerMeasure

/-- **Lehmer's conjecture** in its strong form: an integer polynomial of Mahler measure above `1` has Mahler measure at least `λ`. -/
def LehmerConjecture : Prop := ∀ p : ℤ[X], 1 < M p → lehmerNumber ≤ M p

/-- **No constant above `λ` can work**: Lehmer's polynomial has Mahler measure `λ`. -/
theorem lehmer_sharp (c : ℝ) (hc : ∀ p : ℤ[X], 1 < M p → c ≤ M p) : c ≤ lehmerNumber := by
  have hM : M lehmerPoly = lehmerNumber := mahler_lehmer
  have := hc lehmerPoly (by rw [hM]; exact one_lt_lehmerNumber)
  rwa [hM] at this

end RH.LehmerMahler
