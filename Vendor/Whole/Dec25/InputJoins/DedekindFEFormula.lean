import Vendor.Whole.Dec24.FieldWeilLevels.Levels

/-!
# The explicit formula on windows for a zeta function with several Γ-factors and the poles of `ζ`

`RH.FieldWeilLevels.Formula.explicit_formula` and `weil_nonneg_of_line` ask `RightLine Ξ a κ c`: one factor `Γ_ℝ(s + a)`, no
pole term, and `|c(n)| ≤ Λ(n)`. The completed Dedekind zeta function `s(s − 1) Λ_K(s)` of a number field of degree `d` has
`A = r₁ + r₂` factors `Γ_ℝ(s)`, `B = r₂` factors `Γ_ℝ(s + 1)`, the two terms `1/s + 1/(s − 1)`, and `|c(n)| ≤ d Λ(n)`, so
it is not an instance. Here is the same formula for that shape (`FieldLine`, `explicit_formula`, `weil_nonneg_of_line`).

Used by name, from `Vendor/Whole/Dec24/FieldWeilLevels/`: `Formula.archLineA_eq`, `Formula.rightLine_eq_combC`,
`Formula.comb_tsum_eq_combC`, `Formula.driver_pieces_integrable`, `Formula.archFun_growth`,
`Formula.zeroTransform_re_nonneg_of_line`, `Assembly.driver_pieces_integrable` (the pole pieces),
`PoleTerms.pole_lineIntegrals_sum`, `Xi.logDeriv_xi_eq_add_tsum` (Hadamard), `Xi.mellinWindow_zero_tsum_swap`,
`zeroLine_collapse`, `two_re_archFun`. The right side is linear in the log-derivative, so the one-factor evaluations are
applied to `Γ_ℝ(s)` with constant `κ/A`, to `Γ_ℝ(s + 1)` with constant `0`, and to the comb `c/d`.

New: `FieldLine`, the zero side with the integrability of the driver as hypothesis (`driver_eq_piZeroSum`; the tree's takes
it from `RightLine`), the linear assembly (`driver_eq_rightLine`), `weilFormF`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.InputJoins.DedekindFE.Formula

open RH.Thesis
open Complex MeasureTheory
open RH.FieldWeilLevels RH.FieldWeilLevels.Xi RH.FieldWeilLevels.ExplicitFormulaWindows
open RH.FieldWeilLevels.GuinandWeil RH.FieldWeilLevels.Assembly
open RH.FieldWeilLevels.Formula (archFun archLineA combC driver)
open scoped ArithmeticFunction

/-- The right-line form of `Ξ′/Ξ` for `Ξ = s(s − 1) e^{κ s} Γ_ℝ(s)^A Γ_ℝ(s + 1)^B D(s)`: on `Re s > 1`,
`Ξ′/Ξ(s) = 1/s + 1/(s − 1) + κ + A Γ_ℝ′/Γ_ℝ(s) + B Γ_ℝ′/Γ_ℝ(s + 1) − Σ_n c(n) n^{−s}`, with `|c(n)| ≤ d Λ(n)`. -/
structure FieldLine (Ξ : ℂ → ℂ) (A B κ d : ℝ) (c : ℕ → ℝ) : Prop where
  A_pos : 0 < A
  d_pos : 0 < d
  c_bound : ∀ n : ℕ, |c n| ≤ d * Λ n
  split : ∀ s : ℂ, 1 < s.re →
    logDeriv Ξ s = 1 / s + 1 / (s - 1) + ((κ : ℂ) + A * logDeriv Gammaℝ s + B * logDeriv Gammaℝ (s + 1))
      - ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-s)

/-- The Weil form with the pole term, the kernel `2κ + A k + B k_odd` (`k = archKernel` of `Γ_ℝ(s)`, `k_odd = archOdd` of
`Γ_ℝ(s + 1)`) and the comb `c`:
`2 M₀(g)² + (1/π) ∫₀^∞ ĝ(τ)² (2κ + A k(τ) + B k_odd(τ)) dτ − 2 Σ_{n ≤ x} c(n) n^{−½} A_g(log n)`. -/
def weilFormF (A B κ : ℝ) (c : ℕ → ℝ) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2
    + (1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2
        * (2 * κ + A * archKernel τ + B * RH.LPMargin.archOdd τ))
    - 2 * combC c x g

theorem archKernel_eq (κ τ : ℝ) :
    archKernel τ + 2 * κ = 2 * (archFun 0 κ (1/2 + (τ:ℂ) * Complex.I)).re := by
  rw [two_re_archFun 0 κ le_rfl τ]
  unfold archKernel
  rw [show ((1/2 : ℂ) + ((0:ℝ):ℂ)) / 2 = 1/4 by push_cast; norm_num]

theorem archOdd_eq (τ : ℝ) :
    RH.LPMargin.archOdd τ = 2 * (archFun 1 0 (1/2 + (τ:ℂ) * Complex.I)).re := by
  rw [two_re_archFun 1 0 zero_le_one τ]
  unfold RH.LPMargin.archOdd
  rw [show ((1/2 : ℂ) + ((1:ℝ):ℂ)) / 2 = 3/4 by push_cast; norm_num]
  ring

/-- The archimedean integrand of a window is integrable. -/
theorem arch_integrable {a : ℝ} (ha : 0 ≤ a) (κ : ℝ) (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Integrable (fun τ : ℝ => cosTransform g τ ^ 2 * (2 * (archFun a κ (1/2 + (τ:ℂ) * Complex.I)).re)) := by
  obtain ⟨C₀, hC₀u⟩ := mellinWindow_decay_uniform x hx g hg (1/2) (1/2)
  obtain ⟨C₁, hC₁0, hC₁⟩ := RH.FieldWeilLevels.Formula.archFun_growth ha κ 1 le_rfl
  have hhalf : ((1/2:ℝ):ℂ) = (1/2:ℂ) := by norm_num
  have hcos : ∀ τ : ℝ, |cosTransform g τ| ≤ C₀ / (1 + τ^2) := by
    intro τ
    have h := hC₀u (1/2) (Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩) τ
    rw [hhalf, mellinWindow_critical x g hg τ, Complex.norm_real, Real.norm_eq_abs] at h
    exact h
  have hC₀0 : 0 ≤ C₀ := by
    have h := (abs_nonneg _).trans (hcos 0)
    norm_num at h
    exact h
  have hcosc : Continuous (cosTransform g) := by
    have h := mellinWindow_vertical_continuous x g hg (1/2)
    have h2 := Complex.continuous_re.comp h
    refine h2.congr fun τ => ?_
    simp only [Function.comp_apply]
    rw [hhalf, mellinWindow_critical x g hg τ, Complex.ofReal_re]
  have hline : Continuous (fun τ:ℝ => (1/2:ℂ)+(τ:ℂ)*Complex.I) := by fun_prop
  have harchc : Continuous (fun τ : ℝ => archFun a κ (1/2 + (τ:ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun τ => ?_
    exact ContinuousAt.comp (f := fun τ:ℝ => (1/2:ℂ)+(τ:ℂ)*Complex.I)
      (RH.FieldWeilLevels.Formula.archFun_differentiableAt ha κ (by simp)).continuousAt hline.continuousAt
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (4*C₀^2*C₁))
    ((hcosc.pow 2).mul (continuous_const.mul (Complex.continuous_re.comp harchc))).aestronglyMeasurable ?_
  filter_upwards with τ
  have ht : (0:ℝ) < 1 + τ^2 := by positivity
  have hgr := hC₁ (1/2) τ le_rfl (by norm_num)
  rw [hhalf] at hgr
  have hre := (Complex.abs_re_le_norm (archFun a κ (1/2 + (τ:ℂ) * Complex.I))).trans hgr
  have habs : 1 + |τ| ≤ 2*(1+τ^2) := by nlinarith [sq_nonneg (|τ| - 1), sq_abs τ]
  have hsq : cosTransform g τ ^ 2 ≤ (C₀ / (1 + τ^2))^2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcos τ) 2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]
  calc cosTransform g τ ^ 2 * (2 * |(archFun a κ (1/2 + (τ:ℂ) * Complex.I)).re|)
      ≤ (C₀ / (1 + τ^2))^2 * (2 * (C₁ * (2*(1+τ^2)))) := by
        refine mul_le_mul hsq ?_ (by positivity) (by positivity)
        have := mul_le_mul_of_nonneg_left habs hC₁0.le
        linarith
    _ = 4*C₀^2*C₁ * (1+τ^2)⁻¹ := by field_simp; ring

/-! ## The zero side -/

/-- The driver is `π Σ_ρ m_ρ Z_g(ρ)`, for any `Ξ` with `ZeroData Ξ` whose driver integrand is integrable. The proof is that
of `RH.FieldWeilLevels.Formula.driver_split_zeroLine`, whose only use of `RightLine` is this integrability. -/
theorem driver_eq_piZeroSum (Ξ : ℂ → ℂ) [ZeroData Ξ] (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε)
    (hDint : Integrable (fun τ : ℝ => zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * logDeriv Ξ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))) :
    driver Ξ g (1+ε)
      = (Real.pi:ℂ) * ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val:ℂ) * zeroTransform g ρ.val := by
  obtain ⟨B, hBS4⟩ := logDeriv_xi_eq_add_tsum Ξ
  rw [← zeroLine_collapse Ξ x hx g hg ε hε B hBS4]
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  obtain ⟨C, hC0, hC⟩ := zeroTransform_line_decay x hx g hg (1+ε)
  have hAcont := zeroTransform_line_continuous x hx g hg (1+ε)
  have hAint : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hAcont.aestronglyMeasurable ?_
    filter_upwards with τ
    refine (hC τ).trans ?_
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (by nlinarith [sq_nonneg τ] : (1 + τ ^ 2) ≤ (1 + τ ^ 2) ^ 2)
  have hxine : ∀ τ : ℝ, Ξ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) ≠ 0 := by
    intro τ h0
    have h' := xi_strip Ξ _ h0
    have hre : ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)).re = 1+ε := by simp
    rw [hre] at h'
    linarith [h'.2]
  have hsub : ∀ τ : ℝ,
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          * logDeriv Ξ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        = B * zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' u : XiZeros Ξ, ((xiDivisor Ξ u.val : ℂ)
                * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val)) := by
    intro τ
    rw [hBS4 _ (hxine τ)]
    ring
  have htsum_int : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
        * ∑' u : XiZeros Ξ, ((xiDivisor Ξ u.val : ℂ)
            * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val))) := by
    refine ((hDint.sub (hAint.const_mul B)).congr ?_)
    filter_upwards with τ
    simp only [Pi.sub_apply]
    rw [hsub τ]
    ring
  have hswap := mellinWindow_zero_tsum_swap Ξ (x^2) hx2 (autocorr g) hgW (1+ε) hσ1
  simp only [mellinWindow_autocorr_eq] at hswap
  unfold driver
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsub),
    MeasureTheory.integral_add (hAint.const_mul B) htsum_int, MeasureTheory.integral_const_mul, hswap]
  rfl

/-! ## The right line -/

section Right

variable {Ξ : ℂ → ℂ} {A B κ d : ℝ} {c : ℕ → ℝ}

theorem FieldLine.scaled_bound (h : FieldLine Ξ A B κ d c) (n : ℕ) : |c n / d| ≤ Λ n := by
  rw [abs_div, abs_of_pos h.d_pos, div_le_iff₀ h.d_pos, mul_comm]
  exact h.c_bound n

theorem combC_scaled (hd : d ≠ 0) (x : ℝ) (g : ℝ → ℝ) : d * combC (fun n => c n / d) x g = combC c x g := by
  unfold combC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  field_simp

/-- On a line `Re s = σ > 1` the driver's integrand is the sum of the five pieces. -/
theorem FieldLine.line_split (h : FieldLine Ξ A B κ d c) (g : ℝ → ℝ) (σ : ℝ) (hσ : 1 < σ) (τ : ℝ) :
    zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I) * logDeriv Ξ ((σ:ℂ)+(τ:ℂ)*Complex.I)
      = zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I) * (1 / ((σ:ℂ)+(τ:ℂ)*Complex.I))
        + zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I) * (1 / (((σ:ℂ)+(τ:ℂ)*Complex.I) - 1))
        + (A:ℂ) * (zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I) * archFun 0 (κ/A) ((σ:ℂ)+(τ:ℂ)*Complex.I))
        + (B:ℂ) * (zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I) * archFun 1 0 ((σ:ℂ)+(τ:ℂ)*Complex.I))
        - (d:ℂ) * (zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)
          * ∑' n : ℕ, ((c n / d : ℝ) : ℂ) * (n : ℂ) ^ (-((σ:ℂ)+(τ:ℂ)*Complex.I))) := by
  set s : ℂ := (σ:ℂ)+(τ:ℂ)*Complex.I with hs
  have hre : s.re = σ := by simp [hs]
  have hA : (A:ℂ) ≠ 0 := by exact_mod_cast h.A_pos.ne'
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast h.d_pos.ne'
  have hsum : ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-s)
      = (d:ℂ) * ∑' n : ℕ, ((c n / d : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    push_cast
    field_simp
  rw [h.split s (by rw [hre]; exact hσ), hsum]
  unfold archFun
  push_cast
  rw [add_zero]
  field_simp
  ring

/-- The five pieces of the driver are integrable on `Re s = σ > 1`. -/
theorem FieldLine.pieces (h : FieldLine Ξ A B κ d c) (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (σ : ℝ) (hσ : 1 < σ) :
    Integrable (fun τ : ℝ => zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I) * (1 / ((σ:ℂ)+(τ:ℂ)*Complex.I)))
    ∧ Integrable (fun τ : ℝ => zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I) * (1 / (((σ:ℂ)+(τ:ℂ)*Complex.I) - 1)))
    ∧ Integrable (fun τ : ℝ => (A:ℂ) * (zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)
        * archFun 0 (κ/A) ((σ:ℂ)+(τ:ℂ)*Complex.I)))
    ∧ Integrable (fun τ : ℝ => (B:ℂ) * (zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)
        * archFun 1 0 ((σ:ℂ)+(τ:ℂ)*Complex.I)))
    ∧ Integrable (fun τ : ℝ => (d:ℂ) * (zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)
          * ∑' n : ℕ, ((c n / d : ℝ) : ℂ) * (n : ℂ) ^ (-((σ:ℂ)+(τ:ℂ)*Complex.I)))) := by
  obtain ⟨h1, h2, -, -⟩ := RH.FieldWeilLevels.Assembly.driver_pieces_integrable x hx g hg σ hσ
  obtain ⟨h3, h5⟩ := RH.FieldWeilLevels.Formula.driver_pieces_integrable le_rfl (κ/A) (fun n => c n / d)
    h.scaled_bound x hx g hg σ hσ
  obtain ⟨h4, -⟩ := RH.FieldWeilLevels.Formula.driver_pieces_integrable zero_le_one 0 (fun n => c n / d)
    h.scaled_bound x hx g hg σ hσ
  exact ⟨h1, h2, h3.const_mul _, h4.const_mul _, h5.const_mul _⟩

theorem FieldLine.driver_integrable (h : FieldLine Ξ A B κ d c) (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (σ : ℝ) (hσ : 1 < σ) :
    Integrable (fun τ : ℝ => zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)
      * logDeriv Ξ ((σ:ℂ)+(τ:ℂ)*Complex.I)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.pieces x hx g hg σ hσ
  exact ((((h1.add h2).add h3).add h4).sub h5).congr
    (Filter.Eventually.of_forall fun τ => (h.line_split g σ hσ τ).symm)

theorem integral_five {f₁ f₂ f₃ f₄ f₅ : ℝ → ℂ} (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃)
    (h₄ : Integrable f₄) (h₅ : Integrable f₅) :
    ∫ τ, (f₁ τ + f₂ τ + f₃ τ + f₄ τ - f₅ τ)
      = (∫ τ, f₁ τ) + (∫ τ, f₂ τ) + (∫ τ, f₃ τ) + (∫ τ, f₄ τ) - ∫ τ, f₅ τ := by
  have i₂ : Integrable (fun τ => f₁ τ + f₂ τ) := h₁.add h₂
  have i₃ : Integrable (fun τ => f₁ τ + f₂ τ + f₃ τ) := i₂.add h₃
  have i₄ : Integrable (fun τ => f₁ τ + f₂ τ + f₃ τ + f₄ τ) := i₃.add h₄
  rw [integral_sub i₄ h₅, integral_add i₃ h₄, integral_add i₂ h₃, integral_add h₁ h₂]

/-- **The right-line evaluation of the driver**: poles, `A` factors `Γ_ℝ(s)`, `B` factors `Γ_ℝ(s + 1)`, comb. -/
theorem FieldLine.driver_eq_rightLine (h : FieldLine Ξ A B κ d c) (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (ε : ℝ) (hε : 0 < ε) :
    driver Ξ g (1+ε) = 2 * (Real.pi:ℂ) * ((poleMoment g : ℝ) : ℂ) ^ 2
      + A * archLineA 0 (κ/A) g ε + B * archLineA 1 0 g ε - 2 * (Real.pi:ℂ) * ((combC c x g : ℝ) : ℂ) := by
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  have hcast : ((1+ε:ℝ):ℂ) = (1+ε:ℂ) := by push_cast; ring
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.pieces x hx g hg (1+ε) hσ1
  -- the poles
  have hpole := RH.FieldWeilLevels.PoleTerms.pole_lineIntegrals_sum (x^2) hx2 (autocorr g) hgW (1+ε) hσ1
  have hpm : ((poleMoment (autocorr g) : ℝ) : ℂ) = ((poleMoment g : ℝ) : ℂ) ^ 2 := by
    rw [← (mellinWindow_pole (x^2) (autocorr g) hgW).1, mellinWindow_autocorr_eq,
      (zeroTransform_pole x g hg).1]
  rw [hpm] at hpole
  simp only [mellinWindow_autocorr_eq] at hpole
  -- the comb
  have hcomb := RH.FieldWeilLevels.Formula.rightLine_eq_combC (fun n => c n / d) h.scaled_bound (x := x^2) hx2
    (autocorr g) hgW ε hε
  simp only [mellinWindow_autocorr_eq, ← hcast] at hcomb
  rw [RH.FieldWeilLevels.Formula.comb_tsum_eq_combC (fun n => c n / d) h.scaled_bound x hx g hg ε] at hcomb
  -- the archimedean lines
  have harch : ∀ a κ' : ℝ, (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * archFun a κ' (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) = archLineA a κ' g ε := by
    intro a κ'
    unfold archLineA
    simp only [hcast]
  unfold driver
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (h.line_split g (1+ε) hσ1))]
  refine (integral_five h1 h2 h3 h4 h5).trans ?_
  rw [hpole,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    harch, harch, hcomb, ← combC_scaled (c := c) h.d_pos.ne' x g]
  push_cast
  ring

/-- The archimedean side: `A · archLineA 0 (κ/A) + B · archLineA 1 0 = ∫₀^∞ ĝ² (2κ + A k + B k_odd)`. -/
theorem FieldLine.arch_eq (h : FieldLine Ξ A B κ d c) (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (ε : ℝ) (hε : 0 < ε) :
    A * archLineA 0 (κ/A) g ε + B * archLineA 1 0 g ε
      = ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2
          * (2 * κ + A * archKernel τ + B * RH.LPMargin.archOdd τ) : ℝ) : ℂ) := by
  rw [RH.FieldWeilLevels.Formula.archLineA_eq le_rfl (κ/A) x hx g hg ε hε,
    RH.FieldWeilLevels.Formula.archLineA_eq zero_le_one 0 x hx g hg ε hε, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_add ((arch_integrable le_rfl (κ/A) x hx g hg).const_mul A).integrableOn
      ((arch_integrable zero_le_one 0 x hx g hg).const_mul B).integrableOn]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  have hA := h.A_pos.ne'
  simp only
  rw [← archKernel_eq, ← archOdd_eq]
  field_simp
  ring

/-- **The explicit formula on windows** for `Ξ` with `ZeroData Ξ` and `FieldLine Ξ A B κ d c`: the sum over the zeros with
multiplicity converges absolutely and equals `weilFormF A B κ c x g`. -/
theorem explicit_formula [ZeroData Ξ] (h : FieldLine Ξ A B κ d c)
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Summable (fun ρ : XiZeros Ξ => (xiDivisor Ξ ρ.val : ℝ) * (zeroTransform g ρ.val).re) ∧
    weilFormF A B κ c x g = ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val : ℝ) * (zeroTransform g ρ.val).re := by
  refine ⟨zeroSum_summable Ξ x hx g hg, ?_⟩
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hR := h.driver_eq_rightLine x hx g hg 1 one_pos
  have hZ := driver_eq_piZeroSum Ξ x hx g hg 1 one_pos (h.driver_integrable x hx g hg (1+1) (by norm_num))
  have hA := h.arch_eq x hx g hg 1 one_pos
  have key : (Real.pi:ℂ) * ((weilFormF A B κ c x g : ℝ):ℂ)
      = (Real.pi:ℂ) * ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val:ℂ) * zeroTransform g ρ.val := by
    rw [← hZ, hR, add_assoc (2 * (Real.pi:ℂ) * ((poleMoment g : ℝ) : ℂ) ^ 2), hA]
    unfold weilFormF
    push_cast
    field_simp
  have hre := congrArg Complex.re (mul_left_cancel₀ hπ key)
  rw [Complex.ofReal_re, Complex.re_tsum (zeroSum_summable_complex Ξ x hx g hg)] at hre
  rw [hre]
  refine tsum_congr fun ρ => ?_
  rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]

/-- **Weil positivity from the critical line** for the same shape: if every zero of `Ξ` has real part `½`, then
`weilFormF A B κ c x g ≥ 0` on every window at every level `x > 1`. -/
theorem weil_nonneg_of_line [ZeroData Ξ] (h : FieldLine Ξ A B κ d c) (hline : ∀ ρ : ℂ, Ξ ρ = 0 → ρ.re = 1 / 2)
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) : 0 ≤ weilFormF A B κ c x g := by
  rw [(explicit_formula h x hx g hg).2]
  exact tsum_nonneg fun ρ => mul_nonneg (by exact_mod_cast xiDivisor_nonneg Ξ ρ.val)
    (RH.FieldWeilLevels.Formula.zeroTransform_re_nonneg_of_line hg (hline ρ.val ρ.property))

end Right

end RH.InputJoins.DedekindFE.Formula

#print axioms RH.InputJoins.DedekindFE.Formula.explicit_formula
#print axioms RH.InputJoins.DedekindFE.Formula.weil_nonneg_of_line
