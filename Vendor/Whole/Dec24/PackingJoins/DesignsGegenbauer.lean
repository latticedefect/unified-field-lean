import Vendor.Whole.Dec24.PackingJoins.CodeCertificate
import Vendor.Dec12.Designs

/-!
# Spherical designs: the tree's Delsarte test, proved, through MetricCodes' Gegenbauer kernels

What the Lean states.

1. The same polynomial. `gegPoly lam k : ℚ[X]` is the tree's three-term recursion `RH.GluedGenus.gegenbauer lam k`
   written as a polynomial (`gegPoly_eval`). For `n ≥ 2` and `lam = n/2 − 1` its image in `ℝ[X]` is
   `C (gegenbauer lam k 1) * SpherePacking.Gegenbauer.normalized n k`, MetricCodes' Gegenbauer polynomial of
   dimension `n` normalised by `P_k(1) = 1` (`gegPoly_map_eq_normalized`, and at rational points
   `gegenbauer_eq_normalized`). The constant satisfies `gegenbauer lam (k+1) 1 · (k + 1) = gegenbauer lam k 1 · (k + 2 lam)`
   (`gegenbauer_one_succ`) and is positive for `n ≥ 3` (`gegenbauer_one_pos`).
2. The Gegenbauer differential equation. The tree's polynomials satisfy
   `(1 − s²) C'' − (2 lam + 1) s C' + k (k + 2 lam) C = 0` (`gegPoly_ode`), from the recursion through the two
   derivative identities of `gegPoly_derivative`. The sphere's moment functional `sphereMean n`
   (`s^i ↦ sphereMoment n i`) vanishes on `(1 − s²) p'' − (n − 1) s p'` for every `p` (`sphereMean_gegOp`), so it
   vanishes on every Gegenbauer polynomial of degree `k ≥ 1` (`sphereMean_gegPoly`).
3. The Delsarte–Goethals–Seidel test, both directions. For `n ≥ 3`, `r2 > 0` and `X ⊂ ℚⁿ` with every
   `x ⬝ᵥ x = r2`: `IsDesign t r2 X ↔ IsDesignDelsarte t r2 X` (`isDesign_iff_isDesignDelsarte`). The proof passes
   through the Gram form `IsDesignGram t r2 X`: `Σ_{x,y ∈ X} (x ⬝ᵥ y)^k = sphereMoment n k · |X|² · r2^k` for `k ≤ t`.
   * Moment form to Gram form: sum the moment identity over `u ∈ X` (`isDesignGram_of_isDesign`).
   * Gram form to moment form, in MetricCodes' Fischer inner product: for
     `F = Σ_x ⟨x, ·⟩^k − c |X| r2^{k/2} |·|^k` one has `⟨F, F⟩ = k! (Σ_{x,y} (x·y)^k − c |X|² r2^k)`, from
     `RH.PackingJoins.polynomialInner_axis_pow` (`⟨⟨x, ·⟩^r, P⟩ = r! P(x)`), `Fischer.polynomialInner_radial_laplacian`
     and `sphereMoment n (2m) · ⟨|·|^{2m}, |·|^{2m}⟩ = (2m)!` (`polynomialInner_radial_pow`,
     `sphereMoment_mul_prod`); so the Gram form gives `F = 0`
     (`isDesign_moment_of_gram`, `isDesign_of_isDesignGram`).
   * Gram form to Delsarte and back: the Delsarte sum of degree `k` is `Σ_i coeff_i · Σ_{x,y} (x·y/r2)^i`; item 2 gives
     the forward direction, and the leading coefficient of `gegPoly`, positive for `n ≥ 3`
     (`gegPoly_coeff_self_pos`), inverts the triangular system (`isDesignDelsarte_of_isDesignGram`,
     `isDesignGram_of_isDesignDelsarte`).
   The bound `n ≥ 3` is needed: for `n = 2` the tree's `gegenbauer 0 k` is `0` for every `k ≥ 1`
   (`gegenbauer_zero_param`), so every set passes Delsarte's test (`isDesignDelsarte_dim_two`), while one point is not a
   `1`-design (`not_isDesign_iff_isDesignDelsarte_dim_two`).
4. `E8`. Its 240 roots are a spherical `7`-design in the moment form, `IsDesign 7 2 e8Roots` (`e8_isDesign_seven`),
   from the vendored `e8_isDesignDelsarte_seven_vendored` and item 3; with `e8_not_isDesign_eight_vendored`,
   `IsDesign t 2 e8Roots ↔ t ≤ 7` (`e8_isDesign_iff`).
5. Schoenberg's positivity on the tree's sums. For `n ≥ 3` and `X` on the sphere of radius `√r2`,
   `0 ≤ Σ_{x,y} gegenbauer (n/2 − 1) k (x·y/r2)` (`gegenbauer_double_sum_nonneg`), from item 1 and
   `RH.PackingJoins.gegenbauer_sum_nonneg`.

What it joins, and why it is on the path. The tree's designs (`RH.GluedGenus.IsDesign`, `IsDesignDelsarte`,
`gegenbauer`, `Vendor.Dec12.Designs`) cited the Delsarte–Goethals–Seidel equivalence; it is proved here, with
OpenAI's MetricCodes material (its normalised Gegenbauer polynomials, its Fischer inner product, the reproducing step
`polynomialInner_axis_pow` of `PackingJoins.CodeCertificate`) doing the harmonic work, and the tree's Gegenbauer
polynomial is MetricCodes' one times an explicit constant. The degree-8 failure of the `E8` design
(`e8_not_isDesign_eight_vendored`: `Σ x₁⁸ = 57/2` against the sphere's `30`) is the same harmonic weight `(x·u)⁸`
that `RH.E8Jitterbug.jitter_eq` sums to the Hecke operator on `Δ`, so the design test, MetricCodes' Gegenbauer
kernels and the jitterbug are one object.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators InnerProductSpace
open Polynomial
open RH.GluedGenus
open SpherePacking

namespace RH.PackingJoins

/-! ## 1. The tree's Gegenbauer recursion as polynomials -/

/-- The tree's Gegenbauer recursion `RH.GluedGenus.gegenbauer lam` as polynomials over `ℚ`:
`C₀ = 1`, `C₁ = 2 lam s`, `C_{k+2} = (2 (k + 1 + lam) s C_{k+1} − (k + 2 lam) C_k) / (k + 2)`. -/
def gegPoly (lam : ℚ) : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => C (2 * lam) * X
  | k + 2 => C (((k : ℚ) + 2)⁻¹) *
      (C (2 * ((k : ℚ) + 1 + lam)) * X * gegPoly lam (k + 1) - C ((k : ℚ) + 2 * lam) * gegPoly lam k)

/-- `gegPoly lam 0 = 1`. -/
theorem gegPoly_zero (lam : ℚ) : gegPoly lam 0 = 1 := rfl

/-- `gegPoly lam 1 = 2 lam s`. -/
theorem gegPoly_one (lam : ℚ) : gegPoly lam 1 = C (2 * lam) * X := rfl

/-- The recursion step of `gegPoly`. -/
theorem gegPoly_add_two (lam : ℚ) (k : ℕ) :
    gegPoly lam (k + 2) = C (((k : ℚ) + 2)⁻¹) *
      (C (2 * ((k : ℚ) + 1 + lam)) * X * gegPoly lam (k + 1) - C ((k : ℚ) + 2 * lam) * gegPoly lam k) := rfl

/-- `gegPoly lam k` evaluated at `x` is the tree's `gegenbauer lam k x`. -/
theorem gegPoly_eval (lam : ℚ) (k : ℕ) (x : ℚ) : (gegPoly lam k).eval x = gegenbauer lam k x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [gegPoly_zero, gegenbauer]
  | one => simp [gegPoly_one, gegenbauer]
  | more k ih0 ih1 =>
      rw [gegPoly_add_two]
      simp only [eval_mul, eval_sub, eval_C, eval_X, ih0, ih1]
      simp only [gegenbauer]
      ring

/-- `gegPoly lam k` has degree at most `k`. -/
theorem gegPoly_natDegree_le (lam : ℚ) (k : ℕ) : (gegPoly lam k).natDegree ≤ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [gegPoly_zero]
  | one => rw [gegPoly_one]; exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  | more k ih0 ih1 =>
      rw [gegPoly_add_two]
      refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
      · calc (C (2 * ((k : ℚ) + 1 + lam)) * X * gegPoly lam (k + 1)).natDegree
            ≤ (C (2 * ((k : ℚ) + 1 + lam)) * X).natDegree + (gegPoly lam (k + 1)).natDegree :=
              natDegree_mul_le
          _ ≤ 1 + (k + 1) := add_le_add ((natDegree_C_mul_le _ _).trans natDegree_X_le) ih1
          _ = k + 2 := by ring
      · exact (natDegree_C_mul_le _ _).trans (ih0.trans (by omega))

/-- The coefficient of `s^{k+2}` in `gegPoly lam (k+2)` is `2 (k + 1 + lam) / (k + 2)` times that of `s^{k+1}` in
`gegPoly lam (k+1)`. -/
theorem gegPoly_coeff_add_two (lam : ℚ) (k : ℕ) :
    (gegPoly lam (k + 2)).coeff (k + 2) =
      ((k : ℚ) + 2)⁻¹ * (2 * ((k : ℚ) + 1 + lam)) * (gegPoly lam (k + 1)).coeff (k + 1) := by
  have h0 : (gegPoly lam k).coeff (k + 2) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((gegPoly_natDegree_le lam k).trans_lt (by omega))
  rw [gegPoly_add_two, coeff_C_mul, coeff_sub, mul_assoc (C _) X, coeff_C_mul, coeff_C_mul, h0,
    show k + 2 = (k + 1) + 1 from rfl, coeff_X_mul]
  ring

/-- For `lam > 0` the leading coefficient `(gegPoly lam k).coeff k` is positive. -/
theorem gegPoly_coeff_self_pos {lam : ℚ} (hlam : 0 < lam) (k : ℕ) : 0 < (gegPoly lam k).coeff k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [gegPoly_zero]
  | one => rw [gegPoly_one, coeff_C_mul_X, if_pos rfl]; linarith
  | more k ih0 ih1 =>
      rw [gegPoly_coeff_add_two]
      have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
      have h2 : 0 < ((k : ℚ) + 2)⁻¹ := by positivity
      have h3 : 0 < 2 * ((k : ℚ) + 1 + lam) := by linarith
      exact mul_pos (mul_pos h2 h3) ih1

/-- The recursion of `gegPoly` with the denominator cleared:
`(k + 2) C_{k+2} = 2 (k + 1 + lam) s C_{k+1} − (k + 2 lam) C_k`. -/
theorem gegPoly_rec (lam : ℚ) (k : ℕ) :
    ((k : Polynomial ℚ) + 2) * gegPoly lam (k + 2) =
      2 * ((k : Polynomial ℚ) + 1 + C lam) * X * gegPoly lam (k + 1) -
        ((k : Polynomial ℚ) + 2 * C lam) * gegPoly lam k := by
  have hk : (k : ℚ) + 2 ≠ 0 := by positivity
  have e : ((k : Polynomial ℚ) + 2) = C ((k : ℚ) + 2) := by simp [map_ofNat]
  rw [gegPoly_add_two, e, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hk, C_1, one_mul]
  simp only [map_mul, map_add, map_natCast, map_ofNat, map_one]

/-- Two derivative identities of the tree's Gegenbauer polynomials:
`(1 − s²) C_k' = (k + 2 lam) s C_k − (k + 1) C_{k+1}` and
`(1 − s²) C_{k+1}' = −(k + 1) s C_{k+1} + (k + 2 lam) C_k`. -/
theorem gegPoly_derivative (lam : ℚ) (k : ℕ) :
    (1 - X ^ 2) * derivative (gegPoly lam k) =
        ((k : Polynomial ℚ) + 2 * C lam) * X * gegPoly lam k - ((k : Polynomial ℚ) + 1) * gegPoly lam (k + 1) ∧
      (1 - X ^ 2) * derivative (gegPoly lam (k + 1)) =
        -((k : Polynomial ℚ) + 1) * X * gegPoly lam (k + 1) + ((k : Polynomial ℚ) + 2 * C lam) * gegPoly lam k := by
  induction k with
  | zero =>
      refine ⟨?_, ?_⟩
      · simp only [gegPoly_zero, zero_add, gegPoly_one, derivative_one, Nat.cast_zero, map_mul, map_ofNat]
        ring
      · simp only [gegPoly_zero, zero_add, gegPoly_one, derivative_mul, derivative_C, derivative_X,
          derivative_ofNat, Nat.cast_zero, map_mul, map_ofNat]
        ring
  | succ k ih =>
      obtain ⟨E2, E1⟩ := ih
      have hrec := gegPoly_rec lam k
      have drec := congrArg derivative hrec
      simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast, derivative_ofNat,
        derivative_C, derivative_X, derivative_one, zero_mul, zero_add, add_zero, mul_zero, mul_one] at drec
      have hne : ((k : Polynomial ℚ) + 2) ≠ 0 := by
        rw [show ((k : Polynomial ℚ) + 2) = C ((k : ℚ) + 2) by simp [map_ofNat]]
        exact C_ne_zero.mpr (by positivity)
      rw [show k + 1 + 1 = k + 2 from rfl]
      push_cast
      refine ⟨?_, ?_⟩
      · linear_combination E1 + hrec
      · apply mul_left_cancel₀ hne
        linear_combination (1 - X ^ 2) * drec + 2 * ((k : Polynomial ℚ) + 1 + C lam) * X * E1 -
          ((k : Polynomial ℚ) + 2 * C lam) * E2 + ((k : Polynomial ℚ) + 2) * X * hrec

/-- **The Gegenbauer differential equation** for the tree's polynomials:
`(1 − s²) C_k'' − (2 lam + 1) s C_k' + k (k + 2 lam) C_k = 0`. -/
theorem gegPoly_ode (lam : ℚ) (k : ℕ) :
    (1 - X ^ 2) * derivative (derivative (gegPoly lam k)) - C (2 * lam + 1) * X * derivative (gegPoly lam k) +
      C ((k : ℚ) * ((k : ℚ) + 2 * lam)) * gegPoly lam k = 0 := by
  cases k with
  | zero => simp [gegPoly_zero]
  | succ k =>
      obtain ⟨E2, E1⟩ := gegPoly_derivative lam k
      have dE1 := congrArg derivative E1
      simp only [derivative_mul, derivative_sub, derivative_add, derivative_neg, derivative_natCast,
        derivative_ofNat, derivative_C, derivative_X, derivative_one, derivative_X_sq, map_ofNat, zero_mul,
        zero_add, add_zero, mul_zero, mul_one, zero_sub, neg_zero] at dE1
      have hne : (1 - X ^ 2 : Polynomial ℚ) ≠ 0 := by
        intro h
        simpa using congrArg (eval (0 : ℚ)) h
      apply mul_left_cancel₀ hne
      simp only [map_mul, map_add, map_natCast, map_ofNat, map_one, Nat.cast_add, Nat.cast_one]
      linear_combination (1 - X ^ 2) * dE1 - ((k : Polynomial ℚ) + 2 * C lam) * X * E1 +
        ((k : Polynomial ℚ) + 2 * C lam) * E2

/-! ## 2. The sphere's moment functional kills the Gegenbauer polynomials -/

/-- `sphereMoment n 0 = 1`. -/
theorem sphereMoment_zero' (n : ℕ) : sphereMoment n 0 = 1 := by simp [sphereMoment]

/-- The odd moments of the sphere vanish. -/
theorem sphereMoment_odd (n m : ℕ) : sphereMoment n (2 * m + 1) = 0 := by
  have h : ¬ (2 * m + 1) % 2 = 0 := by omega
  rw [sphereMoment, if_neg h]

/-- `sphereMoment n 1 = 0`. -/
theorem sphereMoment_one (n : ℕ) : sphereMoment n 1 = 0 := by
  have h : ¬ 1 % 2 = 0 := by omega
  rw [sphereMoment, if_neg h]

/-- The moment recursion of the sphere: `sphereMoment n (j + 2) · (j + n) = sphereMoment n j · (j + 1)`. -/
theorem sphereMoment_add_two {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    sphereMoment n (j + 2) * ((j : ℚ) + n) = sphereMoment n j * ((j : ℚ) + 1) := by
  have hpos : ∀ i : ℕ, (0 : ℚ) < (n : ℚ) + 2 * (i : ℚ) := fun i => by
    have h1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have h2 : (0 : ℚ) ≤ i := Nat.cast_nonneg i
    linarith
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · have h1 : (2 * m + 2) % 2 = 0 := by omega
    have h2 : (2 * m) % 2 = 0 := by omega
    have h3 : (2 * m + 2) / 2 = m + 1 := by omega
    have h4 : (2 * m) / 2 = m := by omega
    rw [sphereMoment, sphereMoment, if_pos h1, if_pos h2, h3, h4, Finset.prod_range_succ, Finset.prod_range_succ]
    have hB : (∏ i ∈ Finset.range m, ((n : ℚ) + 2 * (i : ℚ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => (hpos i).ne'
    have hn' : (n : ℚ) + 2 * (m : ℚ) ≠ 0 := (hpos m).ne'
    push_cast
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hB hn') hB]
    ring
  · have h1 : ¬ (2 * m + 1 + 2) % 2 = 0 := by omega
    have h2 : ¬ (2 * m + 1) % 2 = 0 := by omega
    rw [sphereMoment, sphereMoment, if_neg h1, if_neg h2]
    ring

/-- The tree's sphere moments as a linear functional on polynomials in one variable: `s^i ↦ sphereMoment n i`. -/
def sphereMean (n : ℕ) : Polynomial ℚ →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun i => LinearMap.mulRight ℚ (sphereMoment n i)

/-- `sphereMean n p = Σ_{i < N} coeff_i p · sphereMoment n i` for `natDegree p < N`. -/
theorem sphereMean_eq_sum (n : ℕ) {p : Polynomial ℚ} {N : ℕ} (hp : p.natDegree < N) :
    sphereMean n p = ∑ i ∈ Finset.range N, p.coeff i * sphereMoment n i := by
  simp only [sphereMean, Polynomial.lsum_apply, LinearMap.mulRight_apply]
  exact Polynomial.sum_over_range' p (f := fun i a => a * sphereMoment n i) (fun i => zero_mul _) N hp

/-- `sphereMean n (a s^k) = a · sphereMoment n k`. -/
theorem sphereMean_C_mul_X_pow (n : ℕ) (a : ℚ) (k : ℕ) : sphereMean n (C a * X ^ k) = a * sphereMoment n k := by
  rw [sphereMean_eq_sum n ((natDegree_C_mul_X_pow_le a k).trans_lt (Nat.lt_succ_self k))]
  simp

/-- The Gegenbauer operator of dimension `n`: `p ↦ (1 − s²) p'' − (n − 1) s p'`. -/
def gegOp (n : ℕ) (p : Polynomial ℚ) : Polynomial ℚ :=
  (1 - X ^ 2) * derivative (derivative p) - C ((n : ℚ) - 1) * X * derivative p

/-- `gegOp n` is additive. -/
theorem gegOp_add (n : ℕ) (p q : Polynomial ℚ) : gegOp n (p + q) = gegOp n p + gegOp n q := by
  simp only [gegOp, map_add]
  ring

/-- `gegOp n` commutes with constants. -/
theorem gegOp_C_mul (n : ℕ) (a : ℚ) (p : Polynomial ℚ) : gegOp n (C a * p) = C a * gegOp n p := by
  simp only [gegOp, derivative_C_mul]
  ring

/-- `gegOp n (s^{j+2}) = (j + 2)(j + 1) s^j − (j + 2)(j + n) s^{j+2}`. -/
theorem gegOp_X_pow_add_two (n j : ℕ) :
    gegOp n (X ^ (j + 2)) =
      C (((j : ℚ) + 2) * ((j : ℚ) + 1)) * X ^ j - C (((j : ℚ) + 2) * ((j : ℚ) + n)) * X ^ (j + 2) := by
  have d1 : derivative (X ^ (j + 2) : Polynomial ℚ) = C ((j : ℚ) + 2) * X ^ (j + 1) := by
    rw [derivative_X_pow, show j + 2 - 1 = j + 1 from rfl]
    simp
  have d2 : derivative (X ^ (j + 1) : Polynomial ℚ) = C ((j : ℚ) + 1) * X ^ j := by
    rw [derivative_X_pow, show j + 1 - 1 = j from rfl]
    simp
  rw [gegOp, d1, derivative_C_mul, d2]
  simp only [map_mul, map_add, map_natCast, map_ofNat, map_one, map_sub]
  ring

/-- **The sphere's moments kill the Gegenbauer operator**: `sphereMean n ((1 − s²) p'' − (n − 1) s p') = 0` for every
polynomial `p` (`n ≥ 1`). -/
theorem sphereMean_gegOp {n : ℕ} (hn : 1 ≤ n) (p : Polynomial ℚ) : sphereMean n (gegOp n p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [gegOp_add, map_add, hp, hq, add_zero]
  | monomial m a =>
      rw [← C_mul_X_pow_eq_monomial, gegOp_C_mul, C_mul', map_smul, smul_eq_mul]
      suffices h : sphereMean n (gegOp n (X ^ m)) = 0 by rw [h, mul_zero]
      match m with
      | 0 => simp [gegOp]
      | 1 =>
          have e : gegOp n (X ^ 1) = C (-((n : ℚ) - 1)) * X ^ 1 := by
            simp only [gegOp, pow_one, derivative_X, derivative_one, mul_zero, zero_sub, mul_one, map_neg]
            ring
          rw [e, sphereMean_C_mul_X_pow, sphereMoment_one, mul_zero]
      | j + 2 =>
          rw [gegOp_X_pow_add_two, map_sub, sphereMean_C_mul_X_pow, sphereMean_C_mul_X_pow]
          linear_combination (-((j : ℚ) + 2)) * sphereMoment_add_two hn j

/-- **The sphere's moment functional vanishes on the Gegenbauer polynomials of positive degree**: for `n ≥ 2` and
`k ≥ 1`, `sphereMean n (gegPoly (n/2 − 1) k) = 0`. -/
theorem sphereMean_gegPoly {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    sphereMean n (gegPoly ((n : ℚ) / 2 - 1) k) = 0 := by
  have hode := gegPoly_ode ((n : ℚ) / 2 - 1) k
  rw [show 2 * ((n : ℚ) / 2 - 1) + 1 = (n : ℚ) - 1 by ring] at hode
  have hop : gegOp n (gegPoly ((n : ℚ) / 2 - 1) k) =
      -(C ((k : ℚ) * ((k : ℚ) + 2 * ((n : ℚ) / 2 - 1))) * gegPoly ((n : ℚ) / 2 - 1) k) := by
    rw [gegOp]
    linear_combination hode
  have h := sphereMean_gegOp (n := n) (by omega) (gegPoly ((n : ℚ) / 2 - 1) k)
  rw [hop, map_neg, C_mul', map_smul, smul_eq_mul, neg_eq_zero] at h
  have hc : (k : ℚ) * ((k : ℚ) + 2 * ((n : ℚ) / 2 - 1)) ≠ 0 := by
    have h1 : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
    exact (mul_pos (by linarith) (by linarith)).ne'
  exact (mul_eq_zero.mp h).resolve_left hc

/-! ## 3. The same polynomial as MetricCodes' normalised Gegenbauer polynomial -/

/-- The value at `1`: `gegenbauer lam (k + 1) 1 · (k + 1) = gegenbauer lam k 1 · (k + 2 lam)`. -/
theorem gegenbauer_one_succ (lam : ℚ) (k : ℕ) :
    gegenbauer lam (k + 1) 1 * ((k : ℚ) + 1) = gegenbauer lam k 1 * ((k : ℚ) + 2 * lam) := by
  induction k with
  | zero => simp [gegenbauer]
  | succ k ih =>
      have hk : (k : ℚ) + 2 ≠ 0 := by positivity
      rw [show k + 1 + 1 = k + 2 from rfl]
      simp only [gegenbauer]
      push_cast
      rw [div_mul_eq_mul_div, div_eq_iff hk]
      linear_combination ((k : ℚ) + 2) * ih

/-- For `n ≥ 3` the normalising constant `gegenbauer (n/2 − 1) k 1` is positive. -/
theorem gegenbauer_one_pos {n : ℕ} (hn : 3 ≤ n) (k : ℕ) : 0 < gegenbauer ((n : ℚ) / 2 - 1) k 1 := by
  induction k with
  | zero => simp [gegenbauer]
  | succ k ih =>
      have h := gegenbauer_one_succ ((n : ℚ) / 2 - 1) k
      have hn' : (3 : ℚ) ≤ n := by exact_mod_cast hn
      have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
      have h2 : (0 : ℚ) < (k : ℚ) + 2 * ((n : ℚ) / 2 - 1) := by linarith
      have h3 : 0 < gegenbauer ((n : ℚ) / 2 - 1) (k + 1) 1 * ((k : ℚ) + 1) := by
        rw [h]
        exact mul_pos ih h2
      exact (mul_pos_iff_of_pos_right (by positivity)).mp h3

/-- **The tree's Gegenbauer polynomial is MetricCodes' one up to the constant `gegenbauer (n/2 − 1) k 1`**: for
`n ≥ 2` and every real `x`, `gegPoly (n/2 − 1) k` evaluated at `x` is
`gegenbauer (n/2 − 1) k 1 · SpherePacking.Gegenbauer.normalized n k (x)`. -/
theorem gegPoly_eval₂_eq_normalized {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (x : ℝ) :
    (gegPoly ((n : ℚ) / 2 - 1) k).eval₂ (algebraMap ℚ ℝ) x =
      (gegenbauer ((n : ℚ) / 2 - 1) k 1 : ℝ) * (Gegenbauer.normalized n k).eval x := by
  induction k using Nat.twoStepInduction with
  | zero => simp [gegPoly_zero, gegenbauer]
  | one => simp [gegPoly_one, gegenbauer]
  | more k ih0 ih1 =>
      have r1 := congrArg (fun q : ℚ => (q : ℝ)) (gegenbauer_one_succ ((n : ℚ) / 2 - 1) k)
      have r2 := congrArg (fun q : ℚ => (q : ℝ)) (gegenbauer_one_succ ((n : ℚ) / 2 - 1) (k + 1))
      rw [show k + 1 + 1 = k + 2 from rfl] at r2
      push_cast at r1 r2
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hD : (k : ℝ) + 1 + n - 2 ≠ 0 := (by linarith : (0 : ℝ) < (k : ℝ) + 1 + n - 2).ne'
      have hK : (k : ℝ) + 2 ≠ 0 := by positivity
      have hK1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have h1 : (gegenbauer ((n : ℚ) / 2 - 1) (k + 1) 1 : ℝ) =
          (gegenbauer ((n : ℚ) / 2 - 1) k 1 : ℝ) * ((k : ℝ) + n - 2) / ((k : ℝ) + 1) := by
        rw [eq_div_iff hK1]
        linear_combination r1
      have h2 : (gegenbauer ((n : ℚ) / 2 - 1) (k + 2) 1 : ℝ) =
          (gegenbauer ((n : ℚ) / 2 - 1) (k + 1) 1 : ℝ) * ((k : ℝ) + 1 + n - 2) / ((k : ℝ) + 2) := by
        rw [eq_div_iff hK]
        linear_combination r2
      rw [gegPoly_add_two, Gegenbauer.normalized_add_two]
      simp only [eval₂_mul, eval₂_sub, eval₂_C, eval₂_X, eval_mul, eval_sub, eval_C, eval_X, ih0, ih1,
        eq_ratCast]
      unfold Gegenbauer.forwardCoefficient Gegenbauer.backwardCoefficient Gegenbauer.recurrenceDenominator
      rw [h2, h1]
      push_cast
      field_simp
      ring

/-- **Same object, as polynomials**: for `n ≥ 2`, the image of `gegPoly (n/2 − 1) k` in `ℝ[X]` is
`C (gegenbauer (n/2 − 1) k 1) * SpherePacking.Gegenbauer.normalized n k`. -/
theorem gegPoly_map_eq_normalized {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (gegPoly ((n : ℚ) / 2 - 1) k).map (algebraMap ℚ ℝ) =
      C ((gegenbauer ((n : ℚ) / 2 - 1) k 1 : ℚ) : ℝ) * Gegenbauer.normalized n k :=
  Polynomial.funext fun x => by rw [eval_map, gegPoly_eval₂_eq_normalized hn, eval_mul, eval_C]

/-- **Same object, at rational points**: for `n ≥ 2` and `x : ℚ`,
`gegenbauer (n/2 − 1) k x = gegenbauer (n/2 − 1) k 1 · Gegenbauer.normalized n k (x)` in `ℝ`. -/
theorem gegenbauer_eq_normalized {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (x : ℚ) :
    (gegenbauer ((n : ℚ) / 2 - 1) k x : ℝ) =
      (gegenbauer ((n : ℚ) / 2 - 1) k 1 : ℝ) * (Gegenbauer.normalized n k).eval (x : ℝ) := by
  rw [← gegPoly_eval₂_eq_normalized hn k (x : ℝ), ← gegPoly_eval _ k x,
    show (x : ℝ) = algebraMap ℚ ℝ x from (eq_ratCast _ x).symm, eval₂_at_apply, eq_ratCast]

/-! ## 4. The Delsarte–Goethals–Seidel equivalence -/

/-- The Gram form of a spherical `t`-design: for every `k ≤ t`,
`Σ_{x,y ∈ X} (x ⬝ᵥ y)^k = sphereMoment n k · |X|² · r2^k`. -/
def IsDesignGram {n : ℕ} (t : ℕ) (r2 : ℚ) (X : Finset (Fin n → ℚ)) : Prop :=
  ∀ k ≤ t, ∑ x ∈ X, ∑ y ∈ X, (x ⬝ᵥ y) ^ k = sphereMoment n k * (X.card : ℚ) ^ 2 * r2 ^ k

/-- The double sum of a polynomial in `x ⬝ᵥ y / r2` is the combination of the Gram moments by its coefficients. -/
theorem double_sum_eval {n : ℕ} (X : Finset (Fin n → ℚ)) (r2 : ℚ) {p : Polynomial ℚ} {N : ℕ}
    (hp : p.natDegree < N) :
    ∑ x ∈ X, ∑ y ∈ X, p.eval ((x ⬝ᵥ y) / r2) =
      ∑ i ∈ Finset.range N, p.coeff i * ∑ x ∈ X, ∑ y ∈ X, ((x ⬝ᵥ y) / r2) ^ i := by
  simp only [eval_eq_sum_range' hp]
  calc ∑ x ∈ X, ∑ y ∈ X, ∑ i ∈ Finset.range N, p.coeff i * ((x ⬝ᵥ y) / r2) ^ i
      = ∑ x ∈ X, ∑ i ∈ Finset.range N, ∑ y ∈ X, p.coeff i * ((x ⬝ᵥ y) / r2) ^ i :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range N, ∑ x ∈ X, ∑ y ∈ X, p.coeff i * ((x ⬝ᵥ y) / r2) ^ i := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

/-- Dividing the Gram identity of degree `k` by `r2^k`. -/
theorem gram_moment_iff {n : ℕ} (X : Finset (Fin n → ℚ)) {r2 : ℚ} (hr : r2 ≠ 0) (k : ℕ) (c : ℚ) :
    ∑ x ∈ X, ∑ y ∈ X, (x ⬝ᵥ y) ^ k = c * (X.card : ℚ) ^ 2 * r2 ^ k ↔
      ∑ x ∈ X, ∑ y ∈ X, ((x ⬝ᵥ y) / r2) ^ k = c * (X.card : ℚ) ^ 2 := by
  have hG : ∑ x ∈ X, ∑ y ∈ X, ((x ⬝ᵥ y) / r2) ^ k = (∑ x ∈ X, ∑ y ∈ X, (x ⬝ᵥ y) ^ k) / r2 ^ k := by
    simp only [div_pow, Finset.sum_div]
  rw [hG, div_eq_iff (pow_ne_zero k hr)]

/-- **Gram form to Delsarte's test** (`n ≥ 2`, `r2 ≠ 0`). -/
theorem isDesignDelsarte_of_isDesignGram {n t : ℕ} {r2 : ℚ} {X : Finset (Fin n → ℚ)} (hn : 2 ≤ n)
    (hr : r2 ≠ 0) (h : IsDesignGram t r2 X) : IsDesignDelsarte t r2 X := by
  intro k hk1 hkt
  have hP : (gegPoly ((n : ℚ) / 2 - 1) k).natDegree < k + 1 := Nat.lt_succ_of_le (gegPoly_natDegree_le _ k)
  simp only [← gegPoly_eval]
  rw [double_sum_eval X r2 hP]
  have hmean := sphereMean_gegPoly hn hk1
  rw [sphereMean_eq_sum n hP] at hmean
  have e : ∀ i ∈ Finset.range (k + 1), (gegPoly ((n : ℚ) / 2 - 1) k).coeff i *
      (∑ x ∈ X, ∑ y ∈ X, ((x ⬝ᵥ y) / r2) ^ i) =
        ((gegPoly ((n : ℚ) / 2 - 1) k).coeff i * sphereMoment n i) * (X.card : ℚ) ^ 2 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [(gram_moment_iff X hr i _).mp (h i (by omega))]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul, hmean, zero_mul]

/-- **Delsarte's test to the Gram form** (`n ≥ 3`, `r2 ≠ 0`). -/
theorem isDesignGram_of_isDesignDelsarte {n t : ℕ} {r2 : ℚ} {X : Finset (Fin n → ℚ)} (hn : 3 ≤ n)
    (hr : r2 ≠ 0) (h : IsDesignDelsarte t r2 X) : IsDesignGram t r2 X := by
  have hlam : (0 : ℚ) < (n : ℚ) / 2 - 1 := by
    have : (3 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  suffices H : ∀ k ≤ t, ∑ x ∈ X, ∑ y ∈ X, ((x ⬝ᵥ y) / r2) ^ k = sphereMoment n k * (X.card : ℚ) ^ 2 by
    intro k hk
    exact (gram_moment_iff X hr k _).mpr (H k hk)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hkt
    rcases k with _ | k
    · rw [sphereMoment_zero']
      simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      ring
    · have hP : (gegPoly ((n : ℚ) / 2 - 1) (k + 1)).natDegree < k + 1 + 1 :=
        Nat.lt_succ_of_le (gegPoly_natDegree_le _ (k + 1))
      have hD := h (k + 1) (by omega) hkt
      simp only [← gegPoly_eval] at hD
      rw [double_sum_eval X r2 hP, Finset.sum_range_succ] at hD
      have hmean := sphereMean_gegPoly (by omega : 2 ≤ n) (by omega : 1 ≤ k + 1)
      rw [sphereMean_eq_sum n hP, Finset.sum_range_succ] at hmean
      have e : ∀ i ∈ Finset.range (k + 1), (gegPoly ((n : ℚ) / 2 - 1) (k + 1)).coeff i *
          (∑ x ∈ X, ∑ y ∈ X, ((x ⬝ᵥ y) / r2) ^ i) =
            ((gegPoly ((n : ℚ) / 2 - 1) (k + 1)).coeff i * sphereMoment n i) * (X.card : ℚ) ^ 2 := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [ih i hi (by omega)]
        ring
      rw [Finset.sum_congr rfl e, ← Finset.sum_mul] at hD
      have hlc : (gegPoly ((n : ℚ) / 2 - 1) (k + 1)).coeff (k + 1) ≠ 0 :=
        (gegPoly_coeff_self_pos hlam (k + 1)).ne'
      have hfin : (gegPoly ((n : ℚ) / 2 - 1) (k + 1)).coeff (k + 1) *
          (∑ x ∈ X, ∑ y ∈ X, ((x ⬝ᵥ y) / r2) ^ (k + 1) - sphereMoment n (k + 1) * (X.card : ℚ) ^ 2) = 0 := by
        linear_combination hD - (X.card : ℚ) ^ 2 * hmean
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfin).resolve_left hlc)

/-- **Moment form to Gram form**: sum the moment identity over `u ∈ X` (every `x ⬝ᵥ x = r2`). -/
theorem isDesignGram_of_isDesign {n t : ℕ} {r2 : ℚ} {X : Finset (Fin n → ℚ)}
    (hX : ∀ x ∈ X, x ⬝ᵥ x = r2) (h : IsDesign t r2 X) : IsDesignGram t r2 X := by
  intro k hk
  have hrow : ∀ y ∈ X, ∑ x ∈ X, (x ⬝ᵥ y) ^ k =
      sphereMoment n k * X.card * r2 ^ (k / 2) * r2 ^ (k / 2) := by
    intro y hy
    rw [h k hk y, hX y hy]
  rw [Finset.sum_comm, Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [show 2 * m / 2 = m by omega]
    ring
  · rw [sphereMoment_odd]
    ring

/-- A rational vector as a point of MetricCodes' `Euclidean n`. -/
def ratVec {n : ℕ} (v : Fin n → ℚ) : Euclidean n := WithLp.toLp 2 (fun i => (v i : ℝ))

/-- The coordinates of `ratVec v` are those of `v`. -/
theorem ratVec_apply {n : ℕ} (v : Fin n → ℚ) (i : Fin n) : ratVec v i = (v i : ℝ) := rfl

/-- `⟪ratVec x, ratVec y⟫ = x ⬝ᵥ y`. -/
theorem inner_ratVec {n : ℕ} (x y : Fin n → ℚ) : ⟪ratVec x, ratVec y⟫_ℝ = ((x ⬝ᵥ y : ℚ) : ℝ) := by
  simp [ratVec, PiLp.inner_apply, dotProduct, mul_comm]

/-- `‖ratVec x‖² = x ⬝ᵥ x`. -/
theorem norm_ratVec_sq {n : ℕ} (x : Fin n → ℚ) : ‖ratVec x‖ ^ 2 = ((x ⬝ᵥ x : ℚ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_ratVec]

/-- In the Fischer inner product, `⟨⟨x, ·⟩^k, ⟨y, ·⟩^k⟩ = k! (x ⬝ᵥ y)^k`. -/
theorem polynomialInner_axis_pow_axis {n : ℕ} (x y : Fin n → ℚ) (k : ℕ) :
    Fischer.polynomialInner n (axisPolynomial n (ratVec x) ^ k) (axisPolynomial n (ratVec y) ^ k) =
      (k.factorial : ℝ) * ((x ⬝ᵥ y : ℚ) : ℝ) ^ k := by
  have hom : (axisPolynomial n (ratVec y) ^ k).IsHomogeneous k := by
    simpa using (axisPolynomial_isHomogeneous (ratVec y)).pow k
  rw [polynomialInner_axis_pow (ratVec x) k hom, map_pow, eval_axisPolynomial_point, inner_ratVec,
    dotProduct_comm y x]

/-- In the Fischer inner product, `⟨⟨x, ·⟩^{2m}, |·|^{2m}⟩ = (2m)! (x ⬝ᵥ x)^m`. -/
theorem polynomialInner_axis_pow_radial {n : ℕ} (x : Fin n → ℚ) (m : ℕ) :
    Fischer.polynomialInner n (axisPolynomial n (ratVec x) ^ (2 * m)) (radialPolynomial n ^ m) =
      ((2 * m).factorial : ℝ) * ((x ⬝ᵥ x : ℚ) : ℝ) ^ m := by
  rw [polynomialInner_axis_pow (ratVec x) (2 * m) ((radialPolynomial_isHomogeneous n).pow m), map_pow,
    eval_radialPolynomial_point, norm_ratVec_sq]

/-- Multiplication by `|·|²` is adjoint to the Laplacian in the Fischer inner product. -/
theorem polynomialInner_radial_mul (n : ℕ) (p q : MvPolynomial (Fin n) ℝ) :
    Fischer.polynomialInner n (radialPolynomial n * p) q =
      Fischer.polynomialInner n p (polynomialLaplacian n q) := by
  rw [polynomialLaplacian_apply]
  exact Fischer.polynomialInner_radial_laplacian n p q

/-- `Δ |·|^{2(m+1)} = 2 (m + 1)(2m + n) |·|^{2m}`. -/
theorem laplacian_radial_pow (n m : ℕ) :
    polynomialLaplacian n (radialPolynomial n ^ (m + 1)) =
      MvPolynomial.C (2 * ((m : ℝ) + 1) * (2 * (m : ℝ) + n)) * radialPolynomial n ^ m := by
  induction m with
  | zero =>
      rw [zero_add, pow_one, pow_zero, mul_one, polynomialLaplacian_radialPolynomial]
      congr 1
      push_cast
      ring
  | succ m ih =>
      rw [pow_succ' (radialPolynomial n) (m + 1),
        polynomialLaplacian_radial_mul _ ((radialPolynomial_isHomogeneous n).pow (m + 1)), ih,
        mul_left_comm (radialPolynomial n), ← pow_succ', ← add_mul, ← MvPolynomial.C_add]
      congr 2
      push_cast
      ring

/-- In the Fischer inner product, `⟨|·|^{2m}, |·|^{2m}⟩ = ∏_{j < m} 2 (j + 1)(2j + n)`. -/
theorem polynomialInner_radial_pow (n m : ℕ) :
    Fischer.polynomialInner n (radialPolynomial n ^ m) (radialPolynomial n ^ m) =
      ∏ j ∈ Finset.range m, (2 * ((j : ℝ) + 1) * (2 * (j : ℝ) + n)) := by
  induction m with
  | zero =>
      rw [pow_zero, Finset.prod_range_zero, ← MvPolynomial.C_1, MvPolynomial.C_apply,
        Fischer.polynomialInner_monomial, multiFactorial_zero]
      simp
  | succ m ih =>
      rw [Finset.prod_range_succ, ← ih]
      calc Fischer.polynomialInner n (radialPolynomial n ^ (m + 1)) (radialPolynomial n ^ (m + 1))
          = Fischer.polynomialInner n (radialPolynomial n * radialPolynomial n ^ m)
              (radialPolynomial n ^ (m + 1)) := by rw [← pow_succ']
        _ = Fischer.polynomialInner n (radialPolynomial n ^ m)
              (polynomialLaplacian n (radialPolynomial n ^ (m + 1))) := polynomialInner_radial_mul n _ _
        _ = _ := by
            rw [laplacian_radial_pow, MvPolynomial.C_mul', Fischer.polynomialInner_smul_right]
            ring

/-- `∏_{j < m} (2j + 1) · ∏_{j < m} 2 (j + 1) = (2m)!`. -/
theorem prod_odd_mul_prod_even (m : ℕ) :
    (∏ j ∈ Finset.range m, (2 * (j : ℝ) + 1)) * ∏ j ∈ Finset.range m, (2 * ((j : ℝ) + 1)) =
      ((2 * m).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      rw [← ih]
      ring

/-- `sphereMoment n (2m) · ⟨|·|^{2m}, |·|^{2m}⟩ = (2m)!` (`n ≥ 1`). -/
theorem sphereMoment_mul_prod {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (sphereMoment n (2 * m) : ℝ) * ∏ j ∈ Finset.range m, (2 * ((j : ℝ) + 1) * (2 * (j : ℝ) + n)) =
      ((2 * m).factorial : ℝ) := by
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  have hpos : ∀ j : ℕ, (0 : ℝ) < (n : ℝ) + 2 * (j : ℝ) := fun j => by
    have e1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e2 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hB : (∏ j ∈ Finset.range m, ((n : ℝ) + 2 * (j : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (hpos j).ne'
  have hBB : ∏ j ∈ Finset.range m, (2 * (j : ℝ) + n) = ∏ j ∈ Finset.range m, ((n : ℝ) + 2 * (j : ℝ)) :=
    Finset.prod_congr rfl fun j _ => add_comm _ _
  rw [sphereMoment, if_pos h1, h2, Finset.prod_mul_distrib]
  push_cast
  rw [hBB, ← prod_odd_mul_prod_even m, div_mul_eq_mul_div, div_eq_iff hB]
  ring

/-- The Fischer square norm of `G − a H`, expanded. -/
theorem polynomialInner_sub_C_mul {n : ℕ} (G H : MvPolynomial (Fin n) ℝ) (a : ℝ) :
    Fischer.polynomialInner n (G - MvPolynomial.C a * H) (G - MvPolynomial.C a * H) =
      Fischer.polynomialInner n G G - a * Fischer.polynomialInner n G H -
        a * Fischer.polynomialInner n H G + a ^ 2 * Fischer.polynomialInner n H H := by
  rw [MvPolynomial.C_mul', sub_eq_add_neg, ← neg_smul]
  simp only [Fischer.polynomialInner_add_left, Fischer.polynomialInner_add_right,
    Fischer.polynomialInner_smul_left, Fischer.polynomialInner_smul_right]
  ring

/-- **Gram identity to moment identity, through the Fischer inner product.** For `n ≥ 1`, `X` with every
`x ⬝ᵥ x = r2` and `Σ_{x,y} (x ⬝ᵥ y)^k = sphereMoment n k · |X|² · r2^k`, every `u` has
`Σ_x (x ⬝ᵥ u)^k = sphereMoment n k · |X| · r2^{k/2} · (u ⬝ᵥ u)^{k/2}`. -/
theorem isDesign_moment_of_gram {n : ℕ} (hn : 1 ≤ n) {r2 : ℚ} {X : Finset (Fin n → ℚ)}
    (hX : ∀ x ∈ X, x ⬝ᵥ x = r2) {k : ℕ}
    (hG : ∑ x ∈ X, ∑ y ∈ X, (x ⬝ᵥ y) ^ k = sphereMoment n k * (X.card : ℚ) ^ 2 * r2 ^ k)
    (u : Fin n → ℚ) :
    ∑ x ∈ X, (x ⬝ᵥ u) ^ k = sphereMoment n k * X.card * r2 ^ (k / 2) * (u ⬝ᵥ u) ^ (k / 2) := by
  have hGG : Fischer.polynomialInner n (∑ x ∈ X, axisPolynomial n (ratVec x) ^ k)
      (∑ x ∈ X, axisPolynomial n (ratVec x) ^ k) =
        (k.factorial : ℝ) * ∑ x ∈ X, ∑ y ∈ X, ((x ⬝ᵥ y : ℚ) : ℝ) ^ k := by
    rw [Fischer.polynomialInner_sum_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fischer.polynomialInner_sum_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => polynomialInner_axis_pow_axis x y k
  have key : (∑ x ∈ X, axisPolynomial n (ratVec x) ^ k) -
      MvPolynomial.C ((sphereMoment n k : ℝ) * (X.card : ℝ) * (r2 : ℝ) ^ (k / 2)) *
        radialPolynomial n ^ (k / 2) = 0 := by
    refine (Fischer.polynomialInner_self_eq_zero n _).mp ?_
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hS : ∑ x ∈ X, ∑ y ∈ X, ((x ⬝ᵥ y : ℚ) : ℝ) ^ (2 * m) =
          (sphereMoment n (2 * m) : ℝ) * (X.card : ℝ) ^ 2 * (r2 : ℝ) ^ (2 * m) := by
        exact_mod_cast hG
      have hGH : Fischer.polynomialInner n (∑ x ∈ X, axisPolynomial n (ratVec x) ^ (2 * m))
          (radialPolynomial n ^ m) = (X.card : ℝ) * (((2 * m).factorial : ℝ) * (r2 : ℝ) ^ m) := by
        have hx : ∀ x ∈ X, Fischer.polynomialInner n (axisPolynomial n (ratVec x) ^ (2 * m))
            (radialPolynomial n ^ m) = ((2 * m).factorial : ℝ) * (r2 : ℝ) ^ m := fun x hx => by
          rw [polynomialInner_axis_pow_radial, hX x hx]
        rw [Fischer.polynomialInner_sum_left, Finset.sum_congr rfl hx, Finset.sum_const, nsmul_eq_mul]
      have hHG : Fischer.polynomialInner n (radialPolynomial n ^ m)
          (∑ x ∈ X, axisPolynomial n (ratVec x) ^ (2 * m)) =
            (X.card : ℝ) * (((2 * m).factorial : ℝ) * (r2 : ℝ) ^ m) := by
        rw [Fischer.polynomialInner_comm, hGH]
      have hcP := sphereMoment_mul_prod hn m
      rw [show 2 * m / 2 = m by omega, polynomialInner_sub_C_mul, hGG, hGH, hHG, polynomialInner_radial_pow]
      linear_combination ((2 * m).factorial : ℝ) * hS +
        ((sphereMoment n (2 * m) : ℝ) * (X.card : ℝ) ^ 2 * (r2 : ℝ) ^ (2 * m)) * hcP
    · have hc : sphereMoment n (2 * m + 1) = 0 := sphereMoment_odd n m
      have hS0 : ∑ x ∈ X, ∑ y ∈ X, ((x ⬝ᵥ y : ℚ) : ℝ) ^ (2 * m + 1) = 0 := by
        have h0 : ∑ x ∈ X, ∑ y ∈ X, (x ⬝ᵥ y) ^ (2 * m + 1) = 0 := by
          rw [hG, hc]
          ring
        exact_mod_cast h0
      rw [polynomialInner_sub_C_mul, hGG, hS0, hc]
      simp
  have hev := congrArg (MvPolynomial.eval (fun i => ratVec u i)) key
  simp only [map_sub, map_zero, map_mul, map_sum, map_pow, MvPolynomial.eval_C, eval_axisPolynomial_point,
    eval_radialPolynomial_point, inner_ratVec, norm_ratVec_sq] at hev
  have h2 := sub_eq_zero.mp hev
  exact_mod_cast h2

/-- **Gram form to moment form** (`n ≥ 1`, every `x ⬝ᵥ x = r2`). -/
theorem isDesign_of_isDesignGram {n t : ℕ} {r2 : ℚ} {X : Finset (Fin n → ℚ)} (hn : 1 ≤ n)
    (hX : ∀ x ∈ X, x ⬝ᵥ x = r2) (h : IsDesignGram t r2 X) : IsDesign t r2 X :=
  fun k hk u => isDesign_moment_of_gram hn hX (h k hk) u

/-- **Moment form to Delsarte's test** (`n ≥ 2`, every `x ⬝ᵥ x = r2`, `r2 ≠ 0`). -/
theorem isDesignDelsarte_of_isDesign {n t : ℕ} {r2 : ℚ} {X : Finset (Fin n → ℚ)} (hn : 2 ≤ n)
    (hX : ∀ x ∈ X, x ⬝ᵥ x = r2) (hr : r2 ≠ 0) (h : IsDesign t r2 X) : IsDesignDelsarte t r2 X :=
  isDesignDelsarte_of_isDesignGram hn hr (isDesignGram_of_isDesign hX h)

/-- **Delsarte's test to the moment form** (`n ≥ 3`, every `x ⬝ᵥ x = r2`, `r2 ≠ 0`). -/
theorem isDesign_of_isDesignDelsarte {n t : ℕ} {r2 : ℚ} {X : Finset (Fin n → ℚ)} (hn : 3 ≤ n)
    (hX : ∀ x ∈ X, x ⬝ᵥ x = r2) (hr : r2 ≠ 0) (h : IsDesignDelsarte t r2 X) : IsDesign t r2 X :=
  isDesign_of_isDesignGram (by omega) hX (isDesignGram_of_isDesignDelsarte hn hr h)

/-- **The Delsarte–Goethals–Seidel equivalence.** For `n ≥ 3`, `r2 > 0` and `X ⊂ ℚⁿ` with every `x ⬝ᵥ x = r2`,
`X` is a spherical `t`-design in the moment form iff it passes Delsarte's Gegenbauer test up to degree `t`. -/
theorem isDesign_iff_isDesignDelsarte {n t : ℕ} {r2 : ℚ} {X : Finset (Fin n → ℚ)} (hn : 3 ≤ n)
    (hX : ∀ x ∈ X, x ⬝ᵥ x = r2) (hr : 0 < r2) : IsDesign t r2 X ↔ IsDesignDelsarte t r2 X :=
  ⟨isDesignDelsarte_of_isDesign (by omega) hX hr.ne', isDesign_of_isDesignDelsarte hn hX hr.ne'⟩

/-! ## 5. Dimension two: why `n ≥ 3` -/

/-- For `lam = 0` the tree's `gegenbauer 0 (k + 1)` is identically `0`. -/
theorem gegenbauer_zero_param (x : ℚ) (k : ℕ) : gegenbauer 0 (k + 1) x = 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [gegenbauer]
  | one => simp [gegenbauer]
  | more k ih0 ih1 =>
      rw [gegenbauer, ih1, ih0]
      ring

/-- In dimension `2` every finite set passes Delsarte's test. -/
theorem isDesignDelsarte_dim_two (t : ℕ) (r2 : ℚ) (X : Finset (Fin 2 → ℚ)) : IsDesignDelsarte t r2 X := by
  intro k hk1 _
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h0 : ((2 : ℕ) : ℚ) / 2 - 1 = 0 := by norm_num
  rw [h0]
  simp [gegenbauer_zero_param]

/-- In dimension `2` the equivalence fails: the single point `e₀` passes Delsarte's test of degree `1` and is not a
`1`-design. -/
theorem not_isDesign_iff_isDesignDelsarte_dim_two :
    ¬ (IsDesign 1 1 ({Pi.single 0 1} : Finset (Fin 2 → ℚ)) ↔
      IsDesignDelsarte 1 1 ({Pi.single 0 1} : Finset (Fin 2 → ℚ))) := by
  intro h
  have hD := h.mpr (isDesignDelsarte_dim_two 1 1 _) 1 le_rfl (Pi.single 0 1)
  rw [sphereMoment_one] at hD
  simp at hD

/-! ## 6. `E8` -/

/-- Every root of `E8` has `x ⬝ᵥ x = 2`. -/
theorem e8Roots_dot_self : ∀ x ∈ e8Roots, x ⬝ᵥ x = 2 := by
  intro x hx
  rw [e8Roots, Finset.mem_image] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [halve_dot_vendored]
  have h8 : ∑ i, z i * z i = 8 := by
    simp only [e8RootsDbl, Finset.mem_union, Finset.mem_filter] at hz
    rcases hz with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simpa [sq] using h
  rw [h8]
  norm_num

/-- **The 240 roots of `E8` are a spherical `7`-design in the moment form**: for `k ≤ 7` and every `u`,
`Σ_{roots} (x ⬝ᵥ u)^k = sphereMoment 8 k · 240 · 2^{k/2} · (u ⬝ᵥ u)^{k/2}`. -/
theorem e8_isDesign_seven : IsDesign 7 2 e8Roots :=
  (isDesign_iff_isDesignDelsarte (by norm_num) e8Roots_dot_self (by norm_num)).mpr
    e8_isDesignDelsarte_seven_vendored

/-- The `E8` roots are a `t`-design exactly for `t ≤ 7`. -/
theorem e8_isDesign_iff (t : ℕ) : IsDesign t 2 e8Roots ↔ t ≤ 7 := by
  constructor
  · intro h
    by_contra ht
    exact e8_not_isDesign_eight_vendored fun k hk u => h k (by omega) u
  · intro ht k hk u
    exact e8_isDesign_seven k (by omega) u

/-! ## 7. Schoenberg's positivity on the tree's Delsarte sums -/

/-- **Delsarte's sums are nonnegative** (Schoenberg): for `n ≥ 3`, `r2 > 0`, `X` with every `x ⬝ᵥ x = r2` and every
`k`, `0 ≤ Σ_{x,y ∈ X} gegenbauer (n/2 − 1) k (x ⬝ᵥ y / r2)`. -/
theorem gegenbauer_double_sum_nonneg {n : ℕ} (hn : 3 ≤ n) {r2 : ℚ} (hr : 0 < r2) {X : Finset (Fin n → ℚ)}
    (hX : ∀ x ∈ X, x ⬝ᵥ x = r2) (k : ℕ) :
    0 ≤ ∑ x ∈ X, ∑ y ∈ X, gegenbauer ((n : ℚ) / 2 - 1) k ((x ⬝ᵥ y) / r2) := by
  have hr' : (0 : ℝ) < r2 := by exact_mod_cast hr
  have hs0 : 0 < Real.sqrt (r2 : ℝ) := Real.sqrt_pos.mpr hr'
  have hss : Real.sqrt (r2 : ℝ) * Real.sqrt (r2 : ℝ) = r2 := Real.mul_self_sqrt hr'.le
  have hnorm : ∀ x ∈ X, ‖ratVec x‖ = Real.sqrt (r2 : ℝ) := by
    intro x hx
    rw [← Real.sqrt_sq (norm_nonneg (ratVec x)), norm_ratVec_sq, hX x hx]
  have hv : ∀ x ∈ X, ‖(Real.sqrt (r2 : ℝ))⁻¹ • ratVec x‖ = 1 := by
    intro x hx
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs0, hnorm x hx, inv_mul_cancel₀ hs0.ne']
  have hinner : ∀ x y : Fin n → ℚ, ⟪(Real.sqrt (r2 : ℝ))⁻¹ • ratVec x, (Real.sqrt (r2 : ℝ))⁻¹ • ratVec y⟫_ℝ =
      (((x ⬝ᵥ y) / r2 : ℚ) : ℝ) := by
    intro x y
    rw [real_inner_smul_left, real_inner_smul_right, inner_ratVec]
    have hinv : (Real.sqrt (r2 : ℝ))⁻¹ * (Real.sqrt (r2 : ℝ))⁻¹ = (r2 : ℝ)⁻¹ := by rw [← mul_inv, hss]
    push_cast
    linear_combination ((x ⬝ᵥ y : ℚ) : ℝ) * hinv
  have hpos := gegenbauer_sum_nonneg hn k X (fun x => (Real.sqrt (r2 : ℝ))⁻¹ • ratVec x) hv (fun _ => 1)
  simp only [one_mul] at hpos
  have hc : (0 : ℝ) ≤ (gegenbauer ((n : ℚ) / 2 - 1) k 1 : ℝ) := by
    exact_mod_cast (gegenbauer_one_pos hn k).le
  have key : ((∑ x ∈ X, ∑ y ∈ X, gegenbauer ((n : ℚ) / 2 - 1) k ((x ⬝ᵥ y) / r2) : ℚ) : ℝ) =
      (gegenbauer ((n : ℚ) / 2 - 1) k 1 : ℝ) * ∑ x ∈ X, ∑ y ∈ X, (Gegenbauer.normalized n k).eval
        ⟪(Real.sqrt (r2 : ℝ))⁻¹ • ratVec x, (Real.sqrt (r2 : ℝ))⁻¹ • ratVec y⟫_ℝ := by
    rw [Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Rat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [gegenbauer_eq_normalized (by omega), hinner]
  have hreal : (0 : ℝ) ≤ ((∑ x ∈ X, ∑ y ∈ X, gegenbauer ((n : ℚ) / 2 - 1) k ((x ⬝ᵥ y) / r2) : ℚ) : ℝ) := by
    rw [key]
    exact mul_nonneg hc hpos
  exact_mod_cast hreal

end RH.PackingJoins

end
