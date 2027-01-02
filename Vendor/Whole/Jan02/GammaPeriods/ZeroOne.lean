import Vendor.Whole.Dec25.InputJoins.DedekindFE
import Development.AbelianVarietyTheory.Proofs.HomogeneousIdeals.DedekindZetaEqSumRealEisenstein

/-!
# `L(χ, s)` of an imaginary quadratic field, between `0` and `1`

Tom, 2027-01-02: "Write it now" (the join of Lerch's formula to Alpöge's Chowla–Selberg theorem).

`K` is a quadratic field of discriminant `−d` and `χ` its Kronecker character. Chowla–Selberg is stated at `s = 1`, Lerch's formula at
`s = 0`. This file carries one to the other.

* `xi_eq`: Alpöge's entire `ξ_K` is, on all of `ℂ`, `d^{s/2} X(s) L(χ, s) Γ_ℝ(s + 1)`, with `X(s) = s(s − 1)Λ(s)` the entire
  function of Riemann's zeta.
* `fe_near_zero`: so `d^{s/2} Γ_ℝ(s + 1) L(χ, s)` is the same at `s` and at `1 − s`, near `0`. This is Hecke's equation for `K`
  divided by Riemann's for `ℚ`: no Gauss sum, no root number and no proof that `χ` is primitive are needed.
* **`LFunction_zero`**: `L(χ, 0) = h`, the class number, for `d > 4`.
* **`logDeriv_add`**: `L′/L(1) + L′/L(0) = γ + log 2π − log d`.

Used by name: `RH.InputJoins.DedekindFE.{xiK, xiK_one_sub, xiK_eq_of_one_lt}` (Hecke's equation for every number field, from Alpöge's
port), `GlobalTheory.{dedekindZeta_eq_mul_LFunction, LFunction_one_eq_classNumber}`, Mathlib's `digamma_one`, `digamma_one_half`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GammaPeriods

open Complex Filter Topology NumberField Module GlobalTheory
open NumberField.InfinitePlace RH.InputJoins.DedekindFE
open scoped Real

/-! ## Riemann's part -/

/-- `s(s − 1)Λ(s)`, written so that it is entire. -/
def zetaX (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

theorem zetaX_one_sub (s : ℂ) : zetaX (1 - s) = zetaX s := by
  unfold zetaX
  rw [completedRiemannZeta₀_one_sub]
  ring

theorem zetaX_zero : zetaX 0 = 1 := by simp [zetaX]

theorem differentiable_zetaX : Differentiable ℂ zetaX := by
  have h := differentiable_completedZeta₀
  unfold zetaX
  fun_prop

theorem zetaX_eq {s : ℂ} (hs : 1 < s.re) : zetaX s = s * (s - 1) * (Gammaℝ s * riemannZeta s) := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have h2 : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  rw [riemannZeta_def_of_ne_zero h0, mul_div_cancel₀ _ hG, completedRiemannZeta_eq]
  unfold zetaX
  have a : s * (1 / s) = 1 := mul_one_div_cancel h0
  have b : (1 - s) * (1 / (1 - s)) = 1 := mul_one_div_cancel h2
  linear_combination (s - 1) * a - s * b

/-! ## The field -/

section field

variable {K : Type} [Field K] [NumberField K] {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- A quadratic field of negative discriminant has one complex place and no real one. -/
theorem places (h2 : finrank ℚ K = 2) (hD : discr K = -d) : nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1 := by
  have h := sign_discr K
  have hr := card_add_two_mul_card_eq_rank K
  rw [h2] at hr
  have hc : nrComplexPlaces K ≠ 0 := by
    intro h0
    rw [h0, pow_zero, hD] at h
    have := Int.sign_eq_one_iff_pos.1 h
    omega
  constructor <;> omega

omit [NeZero d] in
theorem absDiscr (hD : discr K = -d) : ((|(discr K : ℝ)| : ℝ) : ℂ) = (d : ℂ) := by
  have h : |(discr K : ℝ)| = (d : ℝ) := by rw [hD]; simp
  rw [h, Complex.ofReal_natCast]

variable {χ : DirichletCharacter ℂ d}

/-- **`ξ_K` is Riemann's part times the L-function**, on all of `ℂ`. -/
theorem xi_eq (h2 : finrank ℚ K = 2) (hD : discr K = -d) (hχ : IsKroneckerChar χ) (s : ℂ) :
    xiK K s * (Gammaℝ (s + 1))⁻¹ = (d : ℂ) ^ (s / 2) * zetaX s * χ.LFunction s := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hL : Differentiable ℂ χ.LFunction :=
    DirichletCharacter.differentiable_LFunction (hχ.ne_one (Nat.pos_of_ne_zero (NeZero.ne d)))
  have hp : Differentiable ℂ fun s : ℂ ↦ (d : ℂ) ^ (s / 2) := (differentiable_id.div_const 2).const_cpow (Or.inl hd)
  have hG : Differentiable ℂ fun s : ℂ ↦ (Gammaℝ (s + 1))⁻¹ :=
    differentiable_Gammaℝ_inv.comp (differentiable_id.add_const (1 : ℂ))
  refine congrFun (RH.AlpogeStatements.eq_of_eq_on_re_gt_one
    (Z := fun s ↦ xiK K s * (Gammaℝ (s + 1))⁻¹)
    (Z' := fun s ↦ (d : ℂ) ^ (s / 2) * zetaX s * χ.LFunction s)
    ((xiK_differentiable K).mul hG) ((hp.mul differentiable_zetaX).mul hL) fun s hs ↦ ?_) s
  have hG1 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  obtain ⟨hr, hc⟩ := places h2 hD
  show xiK K s * (Gammaℝ (s + 1))⁻¹ = (d : ℂ) ^ (s / 2) * zetaX s * χ.LFunction s
  rw [mul_inv_eq_iff_eq_mul₀ hG1, xiK_eq_of_one_lt K s hs, absDiscr hD, hr, hc, pow_zero, mul_one, pow_one,
    ← Gammaℝ_mul_Gammaℝ_add_one, dedekindZeta_eq_mul_LFunction h2 hD hχ hs, zetaX_eq hs]
  ring

/-- **The equation between `s` and `1 − s`, near `0`.** -/
theorem fe_near_zero (h2 : finrank ℚ K = 2) (hD : discr K = -d) (hχ : IsKroneckerChar χ) :
    (fun s : ℂ ↦ (d : ℂ) ^ ((1 - s) / 2) * χ.LFunction (1 - s) * Gammaℝ (2 - s)) =ᶠ[𝓝 0]
      fun s ↦ (d : ℂ) ^ (s / 2) * χ.LFunction s * Gammaℝ (s + 1) := by
  have hz : ∀ᶠ s in 𝓝 (0 : ℂ), zetaX s ≠ 0 :=
    differentiable_zetaX.continuous.continuousAt.eventually_ne (by rw [zetaX_zero]; exact one_ne_zero)
  have hl : ∀ᶠ s in 𝓝 (0 : ℂ), -1 < s.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by show (-1 : ℝ) < (0 : ℂ).re; norm_num)
  have hr : ∀ᶠ s in 𝓝 (0 : ℂ), s.re < 1 :=
    (isOpen_lt continuous_re continuous_const).mem_nhds (by show (0 : ℂ).re < (1 : ℝ); norm_num)
  filter_upwards [hz, hl, hr] with s hz hl hr
  have g1 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith)
  have g2 : Gammaℝ (2 - s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [sub_re, re_ofNat]; linarith)
  have e1 := xi_eq h2 hD hχ s
  have e2 := xi_eq h2 hD hχ (1 - s)
  rw [xiK_one_sub, zetaX_one_sub, show (1 : ℂ) - s + 1 = 2 - s by ring, mul_inv_eq_iff_eq_mul₀ g2] at e2
  rw [mul_inv_eq_iff_eq_mul₀ g1] at e1
  exact mul_left_cancel₀ hz (by linear_combination e1 - e2)

/-! ## The value and the derivative at `0` -/

theorem gammaR_two : Gammaℝ 2 = (π : ℂ)⁻¹ := by
  rw [Gammaℝ_def, show (-2 / 2 : ℂ) = -1 by norm_num, show (2 / 2 : ℂ) = 1 by norm_num, cpow_neg_one, Complex.Gamma_one,
    mul_one]

/-- The value at `0` from the value at `1`. -/
theorem value_zero (h2 : finrank ℚ K = 2) (hD : discr K = -d) (hχ : IsKroneckerChar χ) :
    (d : ℂ) ^ (1 / 2 : ℂ) * χ.LFunction 1 * Gammaℝ 2 = χ.LFunction 0 := by
  have h := (fe_near_zero h2 hD hχ).eq_of_nhds
  simp only [sub_zero, zero_add, zero_div, cpow_zero, one_mul, Gammaℝ_one, mul_one] at h
  exact h

/-- **Dirichlet's class number formula at `0`**: `L(χ, 0) = h`. -/
theorem LFunction_zero (h2 : finrank ℚ K = 2) (hD : discr K = -d) (hd : 4 < d) (hχ : IsKroneckerChar χ)
    (σ : K →+* ℂ) : χ.LFunction 0 = (classNumber K : ℂ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
  have t : √(d : ℝ) * (π * classNumber K / √(d : ℝ)) * π⁻¹ = classNumber K := by
    have := Real.pi_pos
    field_simp
  rw [← value_zero h2 hD hχ, LFunction_one_eq_classNumber h2 hD hd hχ σ, gammaR_two,
    RH.CyclotomicStitch.FE.natCast_cpow_half, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul, t,
    Complex.ofReal_natCast]

/-- The logarithmic derivative of `Γ_ℝ` is `−½ log π + ½ ψ(z/2)`. -/
theorem hasDerivAt_gammaR {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt Gammaℝ (Gammaℝ z * (-(Complex.log π) / 2 + digamma (z / 2) / 2)) z := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz2 : 0 < (z / 2).re := by rw [Complex.div_ofNat_re]; linarith
  have hG : Complex.Gamma (z / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hz2
  have hdG : DifferentiableAt ℂ Complex.Gamma (z / 2) := Complex.differentiableAt_Gamma _ fun m h ↦ by
    have h3 := congrArg Complex.re h
    rw [Complex.neg_re, Complex.natCast_re] at h3
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hg : deriv Complex.Gamma (z / 2) = Complex.Gamma (z / 2) * digamma (z / 2) := by
    rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ hG]
  have h1 : HasDerivAt (fun s : ℂ ↦ -s / 2) (-1 / 2) z := (hasDerivAt_neg z).div_const 2
  have h2 : HasDerivAt (fun s : ℂ ↦ s / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  have h3 : HasDerivAt (fun s : ℂ ↦ (π : ℂ) ^ (-s / 2)) ((π : ℂ) ^ (-z / 2) * Complex.log π * (-1 / 2)) z :=
    h1.const_cpow (Or.inl hpi)
  have h4 : HasDerivAt (fun s : ℂ ↦ Complex.Gamma (s / 2)) (deriv Complex.Gamma (z / 2) * (1 / 2)) z :=
    HasDerivAt.comp z (h₂ := Complex.Gamma) (h := fun s : ℂ ↦ s / 2) hdG.hasDerivAt h2
  have h5 : HasDerivAt Gammaℝ ((π : ℂ) ^ (-z / 2) * Complex.log π * (-1 / 2) * Complex.Gamma (z / 2) +
      (π : ℂ) ^ (-z / 2) * (deriv Complex.Gamma (z / 2) * (1 / 2))) z := h3.mul h4
  refine h5.congr_deriv ?_
  rw [hg, Gammaℝ_def]
  ring

/-- **The two logarithmic derivatives add to a constant**: `L′/L(1) + L′/L(0) = γ + log 2π − log d`. -/
theorem logDeriv_add (h2 : finrank ℚ K = 2) (hD : discr K = -d) (hχ : IsKroneckerChar χ) (h0 : χ.LFunction 0 ≠ 0) :
    deriv χ.LFunction 1 / χ.LFunction 1 + deriv χ.LFunction 0 / χ.LFunction 0 =
      ((Real.eulerMascheroniConstant + Real.log (2 * π) - Real.log d : ℝ) : ℂ) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hL : Differentiable ℂ χ.LFunction :=
    DirichletCharacter.differentiable_LFunction (hχ.ne_one (Nat.pos_of_ne_zero (NeZero.ne d)))
  have v := value_zero h2 hD hχ
  have h1 : χ.LFunction 1 ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_mul] at v
    exact h0 v.symm
  have a1 : HasDerivAt (fun s : ℂ ↦ (1 - s) / 2) (-1 / 2) 0 := ((hasDerivAt_id (0 : ℂ)).const_sub 1).div_const 2
  have a2 : HasDerivAt (fun s : ℂ ↦ s / 2) (1 / 2) 0 := (hasDerivAt_id (0 : ℂ)).div_const 2
  have l1 : HasDerivAt (fun s : ℂ ↦ (d : ℂ) ^ ((1 - s) / 2)) ((d : ℂ) ^ (1 / 2 : ℂ) * Complex.log d * (-1 / 2)) 0 := by
    have h := a1.const_cpow (c := (d : ℂ)) (Or.inl hd)
    rwa [sub_zero] at h
  have l2 : HasDerivAt (fun s : ℂ ↦ χ.LFunction (1 - s)) (-deriv χ.LFunction 1) 0 :=
    HasDerivAt.comp_const_sub 1 0 (by rw [sub_zero]; exact (hL 1).hasDerivAt)
  have l3 : HasDerivAt (fun s : ℂ ↦ Gammaℝ (2 - s))
      (-(Gammaℝ 2 * (-(Complex.log π) / 2 + digamma (2 / 2) / 2))) 0 :=
    HasDerivAt.comp_const_sub 2 0 (by rw [sub_zero]; exact hasDerivAt_gammaR (by norm_num))
  have r1 : HasDerivAt (fun s : ℂ ↦ (d : ℂ) ^ (s / 2)) (Complex.log d * (1 / 2)) 0 := by
    have h := a2.const_cpow (c := (d : ℂ)) (Or.inl hd)
    rwa [zero_div, cpow_zero, one_mul] at h
  have r2 : HasDerivAt χ.LFunction (deriv χ.LFunction 0) 0 := (hL 0).hasDerivAt
  have r3 : HasDerivAt (fun s : ℂ ↦ Gammaℝ (s + 1))
      (Gammaℝ 1 * (-(Complex.log π) / 2 + digamma (1 / 2) / 2)) 0 :=
    HasDerivAt.comp_add_const 0 1 (by rw [zero_add]; exact hasDerivAt_gammaR (by norm_num))
  have hl := (l1.mul l2).mul l3
  have hr := ((r1.mul r2).mul r3).congr_of_eventuallyEq (fe_near_zero h2 hD hχ)
  have key := hl.unique hr
  simp only [Pi.mul_apply, sub_zero, zero_add, zero_div, cpow_zero, one_mul, mul_one, Gammaℝ_one] at key
  have q1 : digamma (2 / 2) = -(Real.eulerMascheroniConstant : ℂ) := by
    rw [show (2 / 2 : ℂ) = 1 by norm_num, digamma_one]
  have q2 : Complex.log π = ((Real.log π : ℝ) : ℂ) := (Complex.ofReal_log Real.pi_pos.le).symm
  have q3 : Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]
  have q4 : Complex.log (d : ℂ) = ((Real.log d : ℝ) : ℂ) := Complex.natCast_log.symm
  rw [q1, digamma_one_half, q2, q3, q4] at key
  rw [Real.log_mul two_ne_zero Real.pi_ne_zero, div_add_div _ _ h1 h0, div_eq_iff (mul_ne_zero h1 h0)]
  rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_add]
  linear_combination (-χ.LFunction 1) * key - (deriv χ.LFunction 1 + (Real.log d : ℂ) / 2 * χ.LFunction 1 +
    (-(Real.log π : ℂ) / 2 + -(Real.eulerMascheroniConstant : ℂ) / 2) * χ.LFunction 1) * v

end field

end RH.GammaPeriods
