import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.HopfHaarUniqueness
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.HaarJunction
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.SU2Diag

/-!
# Native `SU(2)` junction (Schur) identity (`YMCentre/Toy2D/SchurJunction.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B3. Proves field (S) `schur_junction` of `OpenSU2CharacterStatements`
(`CharStatements.lean:43`) natively on the pinned `StatementsV3.sunHaar 2`:
`schur_junction_native : ∫ χ_k(g A g⁻¹ B) dg = χ_k(A) χ_k(B)/(k+1)`.

Route (no representation theory):
1. `schur_reduce`: Haar left/right invariance and `chiK_conj` move `A = P D_α P⁻¹`,
   `B = Q D_β Q⁻¹` (`exists_conj_cartan`, `SU2Diag.lean`) to the Cartan elements `D_α, D_β`.
2. `schur_cartan`: `½ Re tr (g D_α g⁻¹ D_β) = |g₀₀|² cos(α+β) + |g₁₀|² cos(α−β)`
   (`halfReTr_conj_cartan_mul`); in Hopf coordinates `|g₀₀|² = cos² η`, `|g₁₀|² = sin² η`, so
   `hopfIntegral_eq_eta_integral` and `hopfIntegral_eq_integral_sunHaar` reduce to one η-integral.
3. `integral_chebU_affine` (FTC, `T'_{k+1} = (k+1) U_k`, `T_derivative_eq_U`):
   `(k+1)(c₂−c₁) ∫₀^{π/2} U_k(cos²η c₁ + sin²η c₂) sin 2η = T_{k+1}(c₂) − T_{k+1}(c₁)`.
4. `integral_chebU_cartan`: with `c₁ = cos(α+β)`, `c₂ = cos(α−β)`, `T_real_cos` and `U_real_cos`
   give `U_k(cos α) U_k(cos β)/(k+1)` when `sin α sin β ≠ 0`; otherwise `cos α = ±1` or
   `cos β = ±1` and `U_eval_one`, `U_eval_neg_one`, `U_eval_neg` close it.
Scope: exact `SU(2)` Haar identity; no lattice or Yang–Mills content.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open StatementsV3 MeasureTheory Real
open YMCentre.Compactified (halfReTr cartan hopf hopfIntegral hopfIntegral_eq_eta_integral
  hopfIntegral_eq_integral_sunHaar hopf_normSq_zero_zero integral_sin_two_mul_half_pi)

/-- `(k+1)(c₂−c₁) ∫₀^{π/2} U_k(cos²η c₁ + sin²η c₂) sin 2η dη = T_{k+1}(c₂) − T_{k+1}(c₁)`. -/
theorem integral_chebU_affine (k : ℕ) (c₁ c₂ : ℝ) :
    ((k : ℝ) + 1) * (c₂ - c₁) * ∫ η in (0 : ℝ)..(π / 2),
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos η ^ 2 * c₁ + Real.sin η ^ 2 * c₂) *
          Real.sin (2 * η) =
      (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval c₂ -
        (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval c₁ := by
  have hT : Polynomial.derivative (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)) =
      (((k : ℤ) + 1 : ℤ) : Polynomial ℝ) * Polynomial.Chebyshev.U ℝ (k : ℤ) := by
    rw [Polynomial.Chebyshev.T_derivative_eq_U, add_sub_cancel_right]
  have hLc : Continuous fun η : ℝ => Real.cos η ^ 2 * c₁ + Real.sin η ^ 2 * c₂ := by fun_prop
  have hd : ∀ η ∈ Set.uIcc (0 : ℝ) (π / 2), HasDerivAt
      (fun η => (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval
        (Real.cos η ^ 2 * c₁ + Real.sin η ^ 2 * c₂))
      (((k : ℝ) + 1) * (c₂ - c₁) * ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval
        (Real.cos η ^ 2 * c₁ + Real.sin η ^ 2 * c₂) * Real.sin (2 * η))) η := by
    intro η _
    have hL : HasDerivAt (fun η => Real.cos η ^ 2 * c₁ + Real.sin η ^ 2 * c₂)
        (Real.sin (2 * η) * (c₂ - c₁)) η := by
      refine ((((Real.hasDerivAt_cos η).fun_pow 2).mul_const c₁).fun_add
        (((Real.hasDerivAt_sin η).fun_pow 2).mul_const c₂)).congr_deriv ?_
      norm_num [Real.sin_two_mul]
      ring
    refine (((Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).hasDerivAt _).comp η hL).congr_deriv ?_
    rw [hT, Polynomial.eval_mul, Polynomial.eval_intCast]
    push_cast
    ring
  have hint : IntervalIntegrable (fun η => ((k : ℝ) + 1) * (c₂ - c₁) *
      ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos η ^ 2 * c₁ + Real.sin η ^ 2 * c₂) *
        Real.sin (2 * η))) volume 0 (π / 2) :=
    (continuous_const.mul (((Polynomial.Chebyshev.U ℝ (k : ℤ)).continuous.comp hLc).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp

/-- `U_k(c x) = U_k(c) U_k(x)/(k+1)` when `c = cos θ` with `sin θ = 0` (`c = ±1`). -/
lemma chebU_mul_of_sin_eq_zero (k : ℕ) {θ : ℝ} (h : Real.sin θ = 0) (x : ℝ) :
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ * x) =
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x / ((k : ℝ) + 1) := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hc : (Real.cos θ - 1) * (Real.cos θ + 1) = 0 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    rw [h] at h1
    linear_combination h1
  rw [eq_div_iff hk]
  rcases mul_eq_zero.mp hc with h1 | h1
  · rw [show Real.cos θ = 1 by linarith, one_mul, Polynomial.Chebyshev.U_eval_one,
      Int.cast_natCast]
    ring
  · rw [show Real.cos θ = -1 by linarith, neg_one_mul, Polynomial.Chebyshev.U_eval_neg ℝ k x,
      Polynomial.Chebyshev.U_eval_neg_one ℝ (k : ℤ), Int.cast_natCast]
    ring

/-- The 1D junction integral: `∫₀^{π/2} U_k(cos²η cos(α+β) + sin²η cos(α−β)) sin 2η dη =
U_k(cos α) U_k(cos β)/(k+1)`. -/
theorem integral_chebU_cartan (k : ℕ) (α β : ℝ) :
    ∫ η in (0 : ℝ)..(π / 2), (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval
        (Real.cos η ^ 2 * Real.cos (α + β) + Real.sin η ^ 2 * Real.cos (α - β)) *
          Real.sin (2 * η) =
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos α) *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos β) / ((k : ℝ) + 1) := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  by_cases hs : Real.sin α * Real.sin β = 0
  · have hc1 : Real.cos (α + β) = Real.cos α * Real.cos β := by rw [Real.cos_add, hs, sub_zero]
    have hc2 : Real.cos (α - β) = Real.cos α * Real.cos β := by rw [Real.cos_sub, hs, add_zero]
    have e : ∀ η : ℝ, Real.cos η ^ 2 * (Real.cos α * Real.cos β) +
        Real.sin η ^ 2 * (Real.cos α * Real.cos β) = Real.cos α * Real.cos β := fun η => by
      rw [← add_mul, Real.cos_sq_add_sin_sq, one_mul]
    rw [hc1, hc2]
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, integral_sin_two_mul_half_pi, mul_one]
    rcases mul_eq_zero.mp hs with h | h
    · exact chebU_mul_of_sin_eq_zero k h _
    · rw [mul_comm (Real.cos α), mul_comm ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos α))]
      exact chebU_mul_of_sin_eq_zero k h _
  have hA := integral_chebU_affine k (Real.cos (α + β)) (Real.cos (α - β))
  set I := ∫ η in (0 : ℝ)..(π / 2), (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval
      (Real.cos η ^ 2 * Real.cos (α + β) + Real.sin η ^ 2 * Real.cos (α - β)) *
        Real.sin (2 * η)
  have hT : ∀ θ : ℝ, (Polynomial.Chebyshev.T ℝ ((k : ℤ) + 1)).eval (Real.cos θ) =
      Real.cos (((k : ℝ) + 1) * θ) := fun θ => by
    simp only [Polynomial.Chebyshev.T_real_cos, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hU : ∀ θ : ℝ, (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ =
      Real.sin (((k : ℝ) + 1) * θ) := fun θ => by
    have h := Polynomial.Chebyshev.U_real_cos θ (k : ℤ)
    simp only [Int.cast_natCast] at h
    exact h
  have hcd : 2 * (Real.sin α * Real.sin β) = Real.cos (α - β) - Real.cos (α + β) := by
    rw [Real.cos_sub, Real.cos_add]; ring
  have hpd : 2 * (Real.sin (((k : ℝ) + 1) * α) * Real.sin (((k : ℝ) + 1) * β)) =
      Real.cos (((k : ℝ) + 1) * (α - β)) - Real.cos (((k : ℝ) + 1) * (α + β)) := by
    rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]; ring
  have key : ((k : ℝ) + 1) * (2 * (Real.sin α * Real.sin β)) * I =
      2 * ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos α) * Real.sin α *
        ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos β) * Real.sin β)) := by
    rw [hcd, hU, hU, hpd, ← hT, ← hT]
    exact hA
  rw [eq_div_iff hk]
  have h2 : 2 * (Real.sin α * Real.sin β) * (I * ((k : ℝ) + 1) -
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos α) *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos β)) = 0 := by
    linear_combination key
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h (mul_ne_zero two_ne_zero hs)
  · linear_combination h

/-- `|hopf₁₀|² = sin² η`. -/
lemma normSq_hopf_one_zero (a η ζ : ℝ) :
    Complex.normSq ((hopf a η ζ).1 1 0) = Real.sin η ^ 2 := by
  have h := YMIRBasin.ConcreteHaar.normSq_col (hopf a η ζ)
  rw [hopf_normSq_zero_zero] at h
  rw [Real.sin_sq]; linarith

/-- (S) on Cartan elements. -/
theorem schur_cartan (k : ℕ) (α β : ℝ) :
    ∫ g, chiK k (g * cartan α * g⁻¹ * cartan β) ∂(sunHaar 2) =
      chiK k (cartan α) * chiK k (cartan β) / ((k : ℝ) + 1) := by
  have hc : Continuous fun g : SUN 2 => chiK k (g * cartan α * g⁻¹ * cartan β) :=
    (continuous_chiK k).comp
      (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const)
  have hfg : ∀ a η ζ : ℝ, chiK k (hopf a η ζ * cartan α * (hopf a η ζ)⁻¹ * cartan β) =
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval
        (Real.cos η ^ 2 * Real.cos (α + β) + Real.sin η ^ 2 * Real.cos (α - β)) := by
    intro a η ζ
    rw [chiK, halfReTr_conj_cartan_mul, hopf_normSq_zero_zero, normSq_hopf_one_zero]
  rw [← hopfIntegral_eq_integral_sunHaar _ hc,
    hopfIntegral_eq_eta_integral (f := fun g => chiK k (g * cartan α * g⁻¹ * cartan β)) hfg,
    chiK, chiK, halfReTr_cartan, halfReTr_cartan]
  exact integral_chebU_cartan k α β

/-- Conjugating `A` and `B` does not change the junction integral. -/
theorem schur_reduce (k : ℕ) (A B P Q : SUN 2) :
    ∫ g, chiK k (g * (P * A * P⁻¹) * g⁻¹ * (Q * B * Q⁻¹)) ∂(sunHaar 2) =
      ∫ g, chiK k (g * A * g⁻¹ * B) ∂(sunHaar 2) := by
  have h1 : ∀ g : SUN 2, chiK k (g * (P * A * P⁻¹) * g⁻¹ * (Q * B * Q⁻¹)) =
      chiK k (Q⁻¹ * (g * P) * A * (Q⁻¹ * (g * P))⁻¹ * B) := by
    intro g
    rw [← chiK_conj k Q⁻¹ (g * (P * A * P⁻¹) * g⁻¹ * (Q * B * Q⁻¹))]
    congr 1
    group
  calc ∫ g, chiK k (g * (P * A * P⁻¹) * g⁻¹ * (Q * B * Q⁻¹)) ∂(sunHaar 2)
      = ∫ g, (fun h => chiK k (Q⁻¹ * h * A * (Q⁻¹ * h)⁻¹ * B)) (g * P) ∂(sunHaar 2) :=
        integral_congr_ae (ae_of_all _ h1)
    _ = ∫ h, chiK k (Q⁻¹ * h * A * (Q⁻¹ * h)⁻¹ * B) ∂(sunHaar 2) :=
        integral_mul_right_eq_self (fun h => chiK k (Q⁻¹ * h * A * (Q⁻¹ * h)⁻¹ * B)) P
    _ = ∫ h, chiK k (h * A * h⁻¹ * B) ∂(sunHaar 2) :=
        integral_mul_left_eq_self (fun h => chiK k (h * A * h⁻¹ * B)) Q⁻¹

/-- **Field (S) `schur_junction`, native**: `∫ χ_k(g A g⁻¹ B) dg = χ_k(A) χ_k(B)/(k+1)`. -/
theorem schur_junction_native (k : ℕ) (A B : SUN 2) :
    ∫ g, chiK k (g * A * g⁻¹ * B) ∂(sunHaar 2) = chiK k A * chiK k B / ((k : ℝ) + 1) := by
  obtain ⟨P, α, rfl⟩ := exists_conj_cartan A
  obtain ⟨Q, β, rfl⟩ := exists_conj_cartan B
  rw [schur_reduce, schur_cartan, chiK_conj k P, chiK_conj k Q]

end YMCentre.Toy2D
