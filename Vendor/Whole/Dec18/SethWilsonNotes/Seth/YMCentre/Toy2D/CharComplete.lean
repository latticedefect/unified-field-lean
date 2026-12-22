import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.CharExpansion

/-!
# Completeness: the plaquette weight is its character series (`YMCentre/Toy2D/CharComplete.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B4 (draft in `scratch/claude/t10/b4/`). Supply for the native torus Migdal formula.

**`hasSum_plaqWeight`**: `w(U) = Σ_k a_k χ_k(U)` for every `U ∈ SU(2)` and `β > 0`, with
`a_k = aW β k = (k+1) Z_β ĉ_k`. Completeness is proved natively, no Peter–Weyl import: the residual
`f = w − Σ a_k χ_k` is a continuous function of `½ Re tr`, orthogonal to every `χ_l`
(`char_orthonormal`, termwise integration via `integral_tsum_of_summable_integral_norm`), hence
to every `(½ Re tr)^n` (`2xU_{l+1} = U_{l+2} + U_l`), hence to every polynomial in `½ Re tr`;
Weierstrass (`exists_polynomial_near_of_continuousOn`) gives `∫ f² = 0`, and the Haar measure is
open-positive, so `f ≡ 0`.
Gates. K1: nothing here is SU(2)-specific beyond the class-function variable `½ Re tr` (the U(1)
analogue is the Fourier series of `e^{β cos θ}`). K2: coefficients are PATH_PLAN's `cHat`
(`aW_eq`). K3: no lattice here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open StatementsV3 MeasureTheory
open YMCentre.Compactified (halfReTr)

variable {β : ℝ}

/-- Residual `e^{β x} − Σ_k a_k U_k(x)`, `x = ½ Re tr U`. -/
def wResid (β x : ℝ) : ℝ :=
  Real.exp (β * x) - ∑' k, aW β k * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x

theorem continuous_wSeries (hβ : 0 < β) : Continuous fun U : SUN 2 => ∑' k, aW β k * chiK k U :=
  continuous_tsum (fun k => continuous_const.mul (continuous_chiK k)) (summable_aW hβ)
    fun k U => norm_aW_chiK_le k U

/-- `∫ (Σ_k a_k χ_k) χ_l = a_l` (termwise, absolutely convergent). -/
theorem integral_wSeries_mul_chiK (hβ : 0 < β) (l : ℕ) :
    ∫ U, (∑' k, aW β k * chiK k U) * chiK l U ∂(sunHaar 2) = aW β l := by
  have e : ∀ U, (∑' k, aW β k * chiK k U) * chiK l U = ∑' k, aW β k * (chiK k U * chiK l U) :=
    fun U => by rw [← tsum_mul_right]; exact tsum_congr fun k => by ring
  simp_rw [e]
  have hI : ∀ k, Integrable (fun U => aW β k * (chiK k U * chiK l U)) (sunHaar 2) := fun k =>
    (integrable_sunHaar ((continuous_chiK k).mul (continuous_chiK l))).const_mul _
  have hS : Summable fun k => ∫ U, ‖aW β k * (chiK k U * chiK l U)‖ ∂(sunHaar 2) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun U => norm_nonneg _)
      (fun k => integral_norm_le_of_le _ fun U => ?_) ((summable_aW hβ).mul_right (3 ^ l))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_chiK_le k U) (abs_chiK_le l U)
      (abs_nonneg _) (by positivity)) (abs_nonneg _)
  rw [← integral_tsum_of_summable_integral_norm hI hS]
  simp_rw [integral_const_mul, char_orthonormal openSU2CharacterStatements]
  rw [tsum_eq_single l fun k hk => by simp [hk]]
  simp

/-- **Character expansion of the plaquette weight** (`β > 0`): `w(U) = Σ_k a_k χ_k(U)`. -/
theorem hasSum_plaqWeight (hβ : 0 < β) (U : SUN 2) :
    HasSum (fun k => aW β k * chiK k U) (plaqWeight β U) := by
  have hfc : Continuous fun U : SUN 2 => wResid β (halfReTr U) := by
    have h := (continuous_plaqWeight β).sub (continuous_wSeries hβ)
    exact h
  have hFc : ContinuousOn (wResid β) (Set.Icc (-1) 1) := by
    have hexp : Continuous fun x : ℝ => Real.exp (β * x) := by fun_prop
    have hser : ContinuousOn (fun x : ℝ => ∑' k, aW β k *
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) (Set.Icc (-1) 1) := by
      refine continuousOn_tsum (fun k => (continuous_const.mul
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).continuous).continuousOn) (summable_aW hβ) ?_
      intro k x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_chebU_le (abs_le.mpr (Set.mem_Icc.mp hx)) k)
        (abs_nonneg _)
    have h := hexp.continuousOn.sub hser
    exact h
  -- (i) orthogonal to every character
  have h0 : ∀ l, ∫ V, wResid β (halfReTr V) * chiK l V ∂(sunHaar 2) = 0 := by
    intro l
    have e : ∀ V, wResid β (halfReTr V) * chiK l V =
        plaqWeight β V * chiK l V - (∑' k, aW β k * chiK k V) * chiK l V := fun V => sub_mul _ _ _
    have i1 : Integrable (fun V => plaqWeight β V * chiK l V) (sunHaar 2) :=
      integrable_sunHaar ((continuous_plaqWeight β).mul (continuous_chiK l))
    have i2 : Integrable (fun V => (∑' k, aW β k * chiK k V) * chiK l V) (sunHaar 2) :=
      integrable_sunHaar ((continuous_wSeries hβ).mul (continuous_chiK l))
    simp_rw [e]
    rw [integral_sub i1 i2, integral_wSeries_mul_chiK hβ l]
    exact sub_self _
  -- (ii) orthogonal to `(½ Re tr)^n χ_l`
  have key : ∀ (n l : ℕ),
      ∫ V, wResid β (halfReTr V) * halfReTr V ^ n * chiK l V ∂(sunHaar 2) = 0 := by
    intro n
    induction n with
    | zero => intro l; simpa using h0 l
    | succ n ih =>
      intro l
      have hc : ∀ j, Continuous fun V => wResid β (halfReTr V) * halfReTr V ^ n * chiK j V :=
        fun j => (hfc.mul (continuous_halfReTr.pow n)).mul (continuous_chiK j)
      rcases l with _ | l
      · have e : ∀ V, wResid β (halfReTr V) * halfReTr V ^ (n + 1) * chiK 0 V =
            1 / 2 * (wResid β (halfReTr V) * halfReTr V ^ n * chiK 1 V) := fun V => by
          rw [← two_halfReTr_mul_chiK_zero V]; ring
        simp_rw [e]
        rw [integral_const_mul, ih 1, mul_zero]
      · have e : ∀ V, wResid β (halfReTr V) * halfReTr V ^ (n + 1) * chiK (l + 1) V =
            1 / 2 * (wResid β (halfReTr V) * halfReTr V ^ n * chiK (l + 2) V) +
              1 / 2 * (wResid β (halfReTr V) * halfReTr V ^ n * chiK l V) := fun V => by
          linear_combination (1 / 2 * wResid β (halfReTr V) * halfReTr V ^ n) *
            two_halfReTr_mul_chiK l V
        simp_rw [e]
        rw [integral_add ((integrable_sunHaar (hc (l + 2))).const_mul (1 / 2 : ℝ))
          ((integrable_sunHaar (hc l)).const_mul (1 / 2 : ℝ)), integral_const_mul,
          integral_const_mul,
          ih, ih]
        ring
  -- (iii) orthogonal to every polynomial in `½ Re tr`
  have hpoly : ∀ p : Polynomial ℝ,
      ∫ V, wResid β (halfReTr V) * p.eval (halfReTr V) ∂(sunHaar 2) = 0 := by
    intro p
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have h := key i 0
      simp only [chiK_zero, mul_one] at h
      have e : ∀ V, wResid β (halfReTr V) * (p.coeff i * halfReTr V ^ i) =
          p.coeff i * (wResid β (halfReTr V) * halfReTr V ^ i) := fun V => by ring
      simp_rw [e]
      rw [integral_const_mul, h, mul_zero]
    · intro i _
      exact integrable_sunHaar (hfc.mul (continuous_const.mul (continuous_halfReTr.pow i)))
  -- (iv) Weierstrass: `∫ f² = 0`
  obtain ⟨M, hM⟩ : ∃ M, ∀ V : SUN 2, |wResid β (halfReTr V)| ≤ M := by
    obtain ⟨C, hC⟩ := (isCompact_univ.image hfc).isBounded.exists_norm_le
    exact ⟨C, fun V => hC _ ⟨V, Set.mem_univ _, rfl⟩⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have hsq : ∫ V, wResid β (halfReTr V) ^ 2 ∂(sunHaar 2) = 0 := by
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
      (integral_nonneg fun V => sq_nonneg _)
    have hM1 : (0 : ℝ) < M + 1 := by linarith
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (wResid β) hFc
      (ε / (M + 1)) (div_pos hε hM1)
    have hint1 : Integrable (fun V => wResid β (halfReTr V) ^ 2) (sunHaar 2) :=
      integrable_sunHaar (hfc.pow 2)
    have hint2 : Integrable (fun V => wResid β (halfReTr V) * p.eval (halfReTr V)) (sunHaar 2) :=
      integrable_sunHaar (hfc.mul (p.continuous.comp continuous_halfReTr))
    have e : ∫ V, wResid β (halfReTr V) ^ 2 ∂(sunHaar 2) = ∫ V, wResid β (halfReTr V) *
        (wResid β (halfReTr V) - p.eval (halfReTr V)) ∂(sunHaar 2) := by
      have h3 : ∫ V, wResid β (halfReTr V) * (wResid β (halfReTr V) - p.eval (halfReTr V))
          ∂(sunHaar 2) = ∫ V, (wResid β (halfReTr V) ^ 2 -
            wResid β (halfReTr V) * p.eval (halfReTr V)) ∂(sunHaar 2) :=
        integral_congr_ae (ae_of_all _ fun V => by ring)
      rw [h3, integral_sub hint1 hint2, hpoly p, sub_zero]
    have hb : ∀ V : SUN 2, ‖wResid β (halfReTr V) * (wResid β (halfReTr V) -
        p.eval (halfReTr V))‖ ≤ M * (ε / (M + 1)) := by
      intro V
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hM V) ?_ (abs_nonneg _) hM0
      rw [abs_sub_comm]
      exact (hp _ (Set.mem_Icc.mpr (abs_le.mp (abs_halfReTr_le V)))).le
    have h1 := norm_integral_le_of_norm_le_const (μ := sunHaar 2) (ae_of_all _ hb)
    rw [probReal_univ, mul_one, Real.norm_eq_abs, ← e] at h1
    have h2 : M * (ε / (M + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hM1]; nlinarith
    linarith [le_abs_self (∫ V, wResid β (halfReTr V) ^ 2 ∂(sunHaar 2))]
  -- (v) open positivity of Haar
  have hzero : wResid β (halfReTr U) = 0 := by
    by_contra hU
    have hpos : 0 < ∫ V, wResid β (halfReTr V) ^ 2 ∂(sunHaar 2) :=
      (hfc.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := sunHaar 2)
        (HasCompactSupport.of_compactSpace _) (fun V => sq_nonneg (wResid β (halfReTr V)))
        (x := U) (pow_ne_zero 2 hU)
    linarith
  have hval : ∑' k, aW β k * chiK k U = plaqWeight β U := by
    have e : wResid β (halfReTr U) = plaqWeight β U - ∑' k, aW β k * chiK k U := rfl
    linarith
  rw [← hval]
  exact ((summable_aW hβ).of_norm_bounded fun k => norm_aW_chiK_le k U).hasSum

end YMCentre.Toy2D
