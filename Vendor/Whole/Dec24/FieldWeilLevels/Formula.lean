import Vendor.Whole.Dec24.FieldWeilLevels.ZeroSide

/-!
# The explicit formula on windows for an `L`-function of the shape of `ξ`

`Ξ` with `ZeroData Ξ` (entire, `Ξ(0) = ½`, `Ξ(1 − s) = Ξ(s)`, zeros in the open strip, order one) and `RightLine Ξ a κ c`:
on `Re s > 1`, `Ξ′/Ξ(s) = κ + Γℝ′/Γℝ(s + a) − Σ_n c(n) n^{−s}` with `|c(n)| ≤ Λ(n)`. Then on every window `g` at every level
`x > 1`,

`Σ_ρ m_ρ Re Z_g(ρ) = (1/π) ∫₀^∞ ĝ(τ)² · 2 Re(κ + Γℝ′/Γℝ(½ + a + iτ)) dτ − 2 Σ_{n ≤ x} c(n) n^{−½} A_g(log n)`

(`explicit_formula`), the sum over the zeros of `Ξ` with their multiplicities, absolutely convergent. With every zero on
`Re s = ½`, every term is `m_ρ ĝ(Im ρ)² ≥ 0`, so the right side is nonnegative (`weil_nonneg_of_line`). This is the thesis's
derivation for `ξ` (`Vendor/Whole/Nov05/EFBridge.lean`) with the pole terms of `ζ` removed, the archimedean factor shifted
by `a` and the constant `κ` carried, and the prime comb twisted by `c`. On the proof path it turns GRH for `χ₋₄`, `χ₋₃`,
`χ₅` into the field Weil positivity `PFLevelK`, `PFLevelE`, `PFLevelG` at every level.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FieldWeilLevels.Formula

open RH.Thesis
open Complex MeasureTheory
open RH.FieldWeilLevels RH.FieldWeilLevels.Xi RH.FieldWeilLevels.ExplicitFormulaWindows
open RH.FieldWeilLevels.GuinandWeil RH.FieldWeilLevels.Assembly
open scoped ArithmeticFunction

/-- The right-line form of `Ξ′/Ξ`: on `Re s > 1`, `Ξ′/Ξ(s) = κ + Γℝ′/Γℝ(s + a) − Σ_n c(n) n^{−s}`, with `a ≥ 0` and
`|c(n)| ≤ Λ(n)`. On the proof path it is what the explicit formula reads of an `L`-function on the right of the strip:
for `L(s, χ)` with `χ` real primitive of conductor `N` and parity `a`, `κ = ½ log N` and `c(n) = Λ(n) χ(n)`. -/
class RightLine (Ξ : ℂ → ℂ) (a κ : ℝ) (c : ℕ → ℝ) : Prop where
  a_nonneg : 0 ≤ a
  c_bound : ∀ n : ℕ, |c n| ≤ Λ n
  split : ∀ s : ℂ, 1 < s.re →
    logDeriv Ξ s = (κ : ℂ) + logDeriv Gammaℝ (s + a) - ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-s)

/-- The archimedean factor `κ + Γℝ′/Γℝ(z + a)`. -/
def archFun (a κ : ℝ) (z : ℂ) : ℂ := (κ : ℂ) + logDeriv Gammaℝ (z + a)

/-- The twisted prime comb at level `x`: `Σ_{n ≤ x} c(n) n^{−½} A_g(log n)`. -/
def combC (c : ℕ → ℝ) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

/-- The driving vertical-line integral of `Z_g` against `Ξ′/Ξ`. -/
def driver (Ξ : ℂ → ℂ) (g : ℝ → ℝ) (σ : ℝ) : ℂ :=
  ∫ τ : ℝ, zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I) * logDeriv Ξ ((σ:ℂ)+(τ:ℂ)*Complex.I)

/-- The archimedean line integral on `Re = 1 + ε`. -/
def archLineA (a κ : ℝ) (g : ℝ → ℝ) (ε : ℝ) : ℂ :=
  ∫ τ : ℝ, zeroTransform g ((1+ε:ℂ)+(τ:ℂ)*Complex.I) * archFun a κ ((1+ε:ℂ)+(τ:ℂ)*Complex.I)

/-! ## The archimedean factor -/

/-- `Γℝ′/Γℝ` is differentiable on `Re w > 0`. -/
theorem logDeriv_Gammaℝ_differentiableAt {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ (logDeriv Gammaℝ) w := by
  have hOpen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hDiffOn : DifferentiableOn ℂ Complex.Gammaℝ {z : ℂ | 0 < z.re} :=
    fun z hz => (RH.FieldWeilLevels.ArchWeld.differentiableAt_Gammaℝ hz).differentiableWithinAt
  have hAnalytic : AnalyticOnNhd ℂ Complex.Gammaℝ {z : ℂ | 0 < z.re} :=
    hDiffOn.analyticOnNhd hOpen
  have hderivGdiff : DifferentiableAt ℂ (deriv Complex.Gammaℝ) w :=
    (hAnalytic.deriv w hw).differentiableAt
  exact hderivGdiff.div (RH.FieldWeilLevels.ArchWeld.differentiableAt_Gammaℝ hw)
    (Complex.Gammaℝ_ne_zero_of_re_pos hw)

theorem archFun_differentiableAt {a : ℝ} (ha : 0 ≤ a) (κ : ℝ) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (archFun a κ) z := by
  have hw : 0 < (z + a).re := by simp; linarith
  have h1 : DifferentiableAt ℂ (fun z : ℂ => logDeriv Gammaℝ (z + a)) z :=
    (logDeriv_Gammaℝ_differentiableAt hw).comp z (differentiableAt_id.add_const _)
  exact (differentiableAt_const _).add h1

theorem archFun_growth {a : ℝ} (ha : 0 ≤ a) (κ : ℝ) (b : ℝ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, 1 / 2 ≤ σ → σ ≤ b →
      ‖archFun a κ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖ ≤ C * (1 + |τ|) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := logDeriv_Gammaℝ_growth_wide (b + a) (by linarith)
  refine ⟨|κ| + C₁, by positivity, fun σ τ hσ hσb => ?_⟩
  have hpt : (σ : ℂ) + (τ : ℂ) * Complex.I + (a : ℂ) = ((σ + a : ℝ) : ℂ) + (τ : ℂ) * Complex.I := by
    push_cast; ring
  have hg := hC₁ (σ + a) τ (by linarith) (by linarith)
  unfold archFun
  rw [hpt]
  have h1 : (1 : ℝ) ≤ 1 + |τ| := by linarith [abs_nonneg τ]
  calc ‖(κ : ℂ) + logDeriv Gammaℝ (((σ + a : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖
      ≤ ‖(κ : ℂ)‖ + ‖logDeriv Gammaℝ (((σ + a : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ ≤ |κ| * (1 + |τ|) + C₁ * (1 + |τ|) := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : |κ| ≤ |κ| * (1 + |τ|) := le_mul_of_one_le_right (abs_nonneg _) h1
        linarith
    _ = (|κ| + C₁) * (1 + |τ|) := by ring

theorem archFun_conj {a : ℝ} (ha : 0 ≤ a) (κ : ℝ) {z : ℂ} (hz : 0 < z.re) :
    archFun a κ ((starRingEnd ℂ) z) = (starRingEnd ℂ) (archFun a κ z) := by
  have hw : 0 < (z + a).re := by simp; linarith
  have h := logDeriv_Gammaℝ_conj hw
  have hc : (starRingEnd ℂ) (z + (a : ℂ)) = (starRingEnd ℂ) z + (a : ℂ) := by
    rw [map_add, Complex.conj_ofReal]
  rw [hc] at h
  unfold archFun
  rw [map_add, Complex.conj_ofReal, h]

/-- The archimedean leg: the line `Re = 1 + ε` shifts to the critical line, and the two halves of the critical line fold
onto `(0, ∞)` by conjugation: `∫ Z_g(1+ε+iτ)(κ + Γℝ′/Γℝ(1+ε+iτ+a)) dτ = ∫₀^∞ ĝ(τ)² · 2 Re(κ + Γℝ′/Γℝ(½+iτ+a)) dτ`. -/
theorem archLineA_eq {a : ℝ} (ha : 0 ≤ a) (κ : ℝ) (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) :
    archLineA a κ g ε
      = ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2
          * (2 * (archFun a κ (1/2 + (τ:ℂ) * Complex.I)).re) : ℝ):ℂ) := by
  have hcast : ((1+ε:ℝ):ℂ) = (1+ε:ℂ) := by push_cast; ring
  have hhalf : ((1/2:ℝ):ℂ) = (1/2:ℂ) := by norm_num
  have hd : ∀ z : ℂ, z.re ∈ Set.Icc (1/2:ℝ) (1+ε) →
      DifferentiableAt ℂ (fun z => (mellinWindow g z) ^ 2 * archFun a κ z) z := by
    intro z hz
    have hz0 : 0 < z.re := lt_of_lt_of_le (by norm_num) (Set.mem_Icc.mp hz).1
    exact ((mellinWindow_differentiable x hx g hg z).pow 2).mul (archFun_differentiableAt ha κ hz0)
  obtain ⟨C₀, hC₀u⟩ := mellinWindow_decay_uniform x hx g hg (1/2) (1+ε)
  obtain ⟨C₁, hC₁0, hC₁⟩ := archFun_growth ha κ (1+ε) (by linarith)
  have hC₀0 : 0 ≤ C₀ := by
    have h := hC₀u (1/2) (Set.mem_Icc.mpr ⟨le_rfl, by linarith⟩) 0
    norm_num at h
    exact le_trans (norm_nonneg _) h
  have hdecF : ∀ σ' ∈ Set.Icc (1/2:ℝ) (1+ε), ∀ τ : ℝ,
      ‖(mellinWindow g ((σ':ℂ)+(τ:ℂ)*Complex.I)) ^ 2
          * archFun a κ ((σ':ℂ)+(τ:ℂ)*Complex.I)‖
        ≤ (2*C₀^2*C₁) / (1 + τ^2) := by
    intro σ' hσ' τ
    obtain ⟨hσ'l, hσ'r⟩ := Set.mem_Icc.mp hσ'
    have hmw := hC₀u σ' hσ' τ
    have hgr := hC₁ σ' τ hσ'l hσ'r
    have ht : (0:ℝ) < 1 + τ^2 := by positivity
    have habs : 1 + |τ| ≤ 2*(1+τ^2) := by
      nlinarith [sq_nonneg (|τ| - 1), sq_abs τ]
    calc ‖(mellinWindow g ((σ':ℂ)+(τ:ℂ)*Complex.I)) ^ 2
            * archFun a κ ((σ':ℂ)+(τ:ℂ)*Complex.I)‖
        = ‖mellinWindow g ((σ':ℂ)+(τ:ℂ)*Complex.I)‖ ^ 2
            * ‖archFun a κ ((σ':ℂ)+(τ:ℂ)*Complex.I)‖ := by
          rw [norm_mul, norm_pow]
      _ ≤ (C₀/(1+τ^2))^2 * (C₁*(1+|τ|)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hmw 2) hgr (norm_nonneg _)
            (by positivity)
      _ ≤ (2*C₀^2*C₁)/(1+τ^2) := by
          rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) ht]
          have hkey : C₀^2 * (C₁*(1+|τ|)) ≤ C₀^2 * C₁ * (2*(1+τ^2)) := by
            have := mul_le_mul_of_nonneg_left habs (mul_nonneg (sq_nonneg C₀) hC₁0.le)
            nlinarith [this]
          have hkey2 := mul_le_mul_of_nonneg_right hkey ht.le
          nlinarith [hkey2]
  have hshift : (∫ τ:ℝ, (mellinWindow g (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
        * archFun a κ (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I))
      = ∫ τ:ℝ, (mellinWindow g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
        * archFun a κ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) :=
    lineShift_of_differentiable (fun z => (mellinWindow g z)^2 * archFun a κ z)
      (1/2) (1+ε) (by linarith) hd ⟨2*C₀^2*C₁, hdecF⟩
  have harch : archLineA a κ g ε
      = ∫ τ:ℝ, (mellinWindow g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
        * archFun a κ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) := by
    unfold archLineA
    simp only [← hcast]
    congr 1
    funext τ
    rw [zeroTransform_sq x g hg]
  rw [harch, ← hshift]
  set H : ℝ → ℂ := fun τ => (mellinWindow g (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I))^2
      * archFun a κ (((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I) with hHdef
  have hline2 : Continuous (fun τ:ℝ => ((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I) := by fun_prop
  have hHcont : Continuous H := by
    rw [hHdef]
    refine continuous_iff_continuousAt.mpr fun τ => ?_
    have hFat : ContinuousAt (fun z => (mellinWindow g z)^2 * archFun a κ z)
        ((fun τ:ℝ => ((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I) τ) := by
      refine (hd _ ?_).continuousAt
      have : ((((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I)).re = (1/2:ℝ) := by simp
      rw [this]
      exact Set.mem_Icc.mpr ⟨le_rfl, by linarith⟩
    exact ContinuousAt.comp (f := fun τ:ℝ => ((1/2:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      hFat hline2.continuousAt
  have hHbd : ∀ τ : ℝ, ‖H τ‖ ≤ (2*C₀^2*C₁) / (1+τ^2) := by
    intro τ
    simp only [hHdef]
    exact hdecF (1/2) (Set.mem_Icc.mpr ⟨le_rfl, by linarith⟩) τ
  have hHint : Integrable H := by
    refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (2*C₀^2*C₁))
      hHcont.aestronglyMeasurable ?_
    filter_upwards with τ
    calc ‖H τ‖ ≤ (2*C₀^2*C₁) / (1+τ^2) := hHbd τ
      _ = (2*C₀^2*C₁) * (1+τ^2)⁻¹ := div_eq_mul_inv _ _
  have hHnegcont : Continuous (fun τ : ℝ => H (-τ)) := hHcont.comp continuous_neg
  have hHnegint : Integrable (fun τ : ℝ => H (-τ)) := by
    refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (2*C₀^2*C₁))
      hHnegcont.aestronglyMeasurable ?_
    filter_upwards with τ
    have h := hHbd (-τ)
    rw [show (1 + (-τ)^2 : ℝ) = 1 + τ^2 by ring] at h
    calc ‖H (-τ)‖ ≤ (2*C₀^2*C₁) / (1+τ^2) := h
      _ = (2*C₀^2*C₁) * (1+τ^2)⁻¹ := div_eq_mul_inv _ _
  have hHadd : ∀ τ : ℝ, H (-τ) + H τ
      = ((cosTransform g τ^2 * (2 * (archFun a κ (1/2 + (τ:ℂ) * Complex.I)).re) : ℝ):ℂ) := by
    intro τ
    simp only [hHdef]
    rw [hhalf]
    have hzre : (0:ℝ) < ((1/2:ℂ)+(τ:ℂ)*Complex.I).re := by
      simp
    have hzconj := archFun_conj ha κ (z := (1/2:ℂ)+(τ:ℂ)*Complex.I) hzre
    have hconj_pt : (starRingEnd ℂ) ((1/2:ℂ)+(τ:ℂ)*Complex.I)
        = (1/2:ℂ)+((-τ:ℝ):ℂ)*Complex.I := by
      rw [map_add, map_mul, Complex.conj_I,
        show (starRingEnd ℂ) ((1/2:ℂ)) = (1/2:ℂ) from by
          rw [← hhalf, Complex.conj_ofReal],
        Complex.conj_ofReal]
      push_cast
      ring
    rw [hconj_pt] at hzconj
    rw [mellinWindow_critical x g hg (-τ), mellinWindow_critical x g hg τ,
      cosTransform_even g τ, hzconj]
    rw [show (((cosTransform g τ:ℝ):ℂ))^2
          * (starRingEnd ℂ) (archFun a κ ((1/2:ℂ)+(τ:ℂ)*Complex.I))
        + (((cosTransform g τ:ℝ):ℂ))^2 * archFun a κ ((1/2:ℂ)+(τ:ℂ)*Complex.I)
        = (((cosTransform g τ:ℝ):ℂ))^2 * (archFun a κ ((1/2:ℂ)+(τ:ℂ)*Complex.I)
            + (starRingEnd ℂ) (archFun a κ ((1/2:ℂ)+(τ:ℂ)*Complex.I))) from by ring,
      Complex.add_conj]
    push_cast
    ring
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0:ℝ))
    hHint.integrableOn hHint.integrableOn
  have hrefl : (∫ τ in Set.Iic (0:ℝ), H τ) = ∫ τ in Set.Ioi (0:ℝ), H (-τ) := by
    have h := integral_comp_neg_Iic (0:ℝ) (fun y => H (-y))
    simp only [neg_neg, neg_zero] at h
    exact h
  calc (∫ τ:ℝ, H τ)
      = (∫ τ in Set.Iic (0:ℝ), H τ) + ∫ τ in Set.Ioi (0:ℝ), H τ := hsplit.symm
    _ = (∫ τ in Set.Ioi (0:ℝ), H (-τ)) + ∫ τ in Set.Ioi (0:ℝ), H τ := by rw [hrefl]
    _ = ∫ τ in Set.Ioi (0:ℝ), (H (-τ) + H τ) :=
        (MeasureTheory.integral_add hHnegint.integrableOn hHint.integrableOn).symm
    _ = ∫ τ in Set.Ioi (0:ℝ),
          ((cosTransform g τ^2 * (2 * (archFun a κ (1/2 + (τ:ℂ) * Complex.I)).re) : ℝ):ℂ) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun τ _ => hHadd τ)
    _ = ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2
          * (2 * (archFun a κ (1/2 + (τ:ℂ) * Complex.I)).re) : ℝ):ℂ) :=
        integral_ofReal

/-! ## The twisted prime comb on the right line -/

theorem combC_summable (c : ℕ → ℝ) (hc : ∀ n : ℕ, |c n| ≤ Λ n) (ε : ℝ) (hε : 0 < ε) :
    Summable (fun n : ℕ => |c n| * (n : ℝ) ^ (-(1 + ε) : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (fun n => mul_le_mul_of_nonneg_right (hc n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (comb_summable ε hε)

/-- On `Re = 1 + ε` the window transform against `Σ c(n) n^{−s}` is the comb `2π Σ c(n) n^{−(1+ε)} g(log n) n^{½+ε}`
(Mellin inversion term by term). -/
theorem rightLine_eq_combC (c : ℕ → ℝ) (hc : ∀ n : ℕ, |c n| ≤ Λ n) {x : ℝ} (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (ε : ℝ) (hε : 0 < ε) :
    ∫ τ : ℝ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        (∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))
      = 2 * (Real.pi : ℂ) * ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)) := by
  classical
  have hcast : ((1 + ε : ℝ) : ℂ) = (1 + ε : ℂ) := by push_cast; ring
  have hc0 : c 0 = 0 := by
    have h := hc 0
    rw [ArithmeticFunction.map_zero] at h
    exact abs_nonpos_iff.mp h
  have hnormcpow : ∀ (n : ℕ) (τ : ℝ),
      ‖(n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))‖ = (n : ℝ) ^ (-(1 + ε) : ℝ) := by
    intro n τ
    have hre : (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)).re = -(1 + ε) := by simp
    rw [norm_natCast_cpow_of_re_ne_zero n (by rw [hre]; intro h; linarith), hre]
  have contMW : Continuous (fun τ : ℝ => mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I)) := by
    have := mellinWindow_vert_continuous g hg (1 + ε)
    simp only [hcast] at this
    exact this
  have hContF : ∀ n : ℕ, Continuous (fun τ : ℝ =>
      mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [hc0, Complex.ofReal_zero, zero_mul, mul_zero]
      exact continuous_const
    · have hncne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      exact contMW.mul (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hncne)))
  have hnormF : ∀ (n : ℕ) (τ : ℝ),
      ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))‖
      = (|c n| * (n : ℝ) ^ (-(1 + ε) : ℝ)) *
          ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I)‖ := by
    intro n τ
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnormcpow n τ]
    ring
  have hFint : ∀ n : ℕ, Integrable (fun τ : ℝ =>
      mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))) := by
    intro n
    obtain ⟨Cd, hCd⟩ := mellinWindow_decay x hx g hg (1 + ε)
    simp only [hcast] at hCd
    apply Integrable.mono' (g := fun τ : ℝ => (|c n| * (n : ℝ) ^ (-(1 + ε) : ℝ)) * (Cd / (1 + τ ^ 2)))
    · apply Integrable.const_mul
      have he : (fun τ : ℝ => Cd / (1 + τ ^ 2)) = fun τ => Cd * (1 + τ ^ 2)⁻¹ := by
        funext τ; rw [div_eq_mul_inv]
      rw [he]; exact integrable_inv_one_add_sq.const_mul Cd
    · exact (hContF n).aestronglyMeasurable
    · filter_upwards with τ
      rw [hnormF n τ]
      apply mul_le_mul_of_nonneg_left (hCd τ)
      exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hFsum : Summable (fun n : ℕ => ∫ τ : ℝ,
      ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))‖) := by
    have hB0 : ∀ n : ℕ, (∫ τ : ℝ,
        ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))‖)
        = (|c n| * (n : ℝ) ^ (-(1 + ε) : ℝ)) *
            (∫ τ : ℝ, ‖mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I)‖) := by
      intro n
      simp_rw [hnormF n]
      rw [integral_const_mul]
    simp_rw [hB0]
    exact (combC_summable c hc ε hε).mul_right _
  have hB : ∀ n : ℕ, (∫ τ : ℝ,
      mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
        ((c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))))
      = (c n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          (2 * (Real.pi : ℂ) *
            ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ))) := by
    intro n
    rcases eq_or_ne n 0 with hn | hn
    · subst hn; simp [hc0]
    · have hncne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      have hpt : ∀ τ : ℝ,
          mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
            ((c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))
          = ((c n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ))) *
              (mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
                Complex.exp (-(τ : ℂ) * (Real.log n : ℂ) * Complex.I)) := by
        intro τ
        have hcpow : (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))
            = (n : ℂ) ^ (-(1 + ε : ℂ)) *
                Complex.exp (-(τ : ℂ) * (Real.log n : ℂ) * Complex.I) := by
          rw [show -((1 + ε : ℂ) + (τ : ℂ) * Complex.I)
                = (-(1 + ε : ℂ)) + (-((τ : ℂ) * Complex.I)) from by ring,
            Complex.cpow_add _ _ hncne]
          congr 1
          rw [Complex.cpow_def_of_ne_zero hncne,
            show Complex.log (n : ℂ) = ((Real.log (n : ℝ)) : ℂ) from by
              rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (by positivity)]]
          congr 1
          push_cast; ring
        rw [hcpow]; ring
      simp_rw [hpt]
      rw [integral_const_mul]
      congr 1
      have hatom := mellinWindow_inversion x hx g hg (1 + ε) (Real.log n)
      simp only [hcast] at hatom
      have hne : (1 / (2 * (Real.pi : ℂ))) ≠ 0 :=
        one_div_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      rw [show ((1 : ℝ) / 2 + ε) = 1 + ε - 1 / 2 from by ring]
      apply mul_left_cancel₀ hne
      rw [hatom, ← mul_assoc,
        one_div_mul_cancel (show (2 : ℂ) * (Real.pi : ℂ) ≠ 0 from
          mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)), one_mul]
  calc ∫ τ : ℝ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          (∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I)))
      = ∫ τ : ℝ, ∑' n : ℕ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))) := by
        apply MeasureTheory.integral_congr_ae; filter_upwards with τ; rw [← tsum_mul_left]
    _ = ∑' n : ℕ, ∫ τ : ℝ, mellinWindow g ((1 + ε : ℂ) + (τ : ℂ) * Complex.I) *
          ((c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℂ) + (τ : ℂ) * Complex.I))) :=
        (integral_tsum_of_summable_integral_norm hFint hFsum).symm
    _ = ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          (2 * (Real.pi : ℂ) *
            ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ))) :=
        tsum_congr hB
    _ = 2 * (Real.pi : ℂ) * ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-(1 + ε : ℂ)) *
          ((g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)) := by
        rw [← tsum_mul_left]; apply tsum_congr; intro n; ring

/-- The comb's tsum is the finite comb `combC c x g`: the weights fold to `n^{−½}` and `A_g(log n) = 0` for `n > x`. -/
theorem comb_tsum_eq_combC (c : ℕ → ℝ) (hc : ∀ n : ℕ, |c n| ≤ Λ n) (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (ε : ℝ) :
    (∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ))
        * ((autocorr g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)))
      = ((combC c x g : ℝ) : ℂ) := by
  have hc0 : c 0 = 0 := by
    have h := hc 0
    rw [ArithmeticFunction.map_zero] at h
    exact abs_nonpos_iff.mp h
  have hvanish : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊,
      (c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ))
        * ((autocorr g (Real.log n) : ℂ)
            * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ)) = 0 := by
    intro n hn
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h0 | hbig
    · have hn0 : n = 0 := by omega
      subst hn0
      simp [hc0]
    · have hnx : x < (n : ℝ) := by
        have h1 := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hbig
        linarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
      have hlog : Real.log x < |Real.log n| := by
        have hlt : Real.log x < Real.log n := Real.log_lt_log (by linarith) hnx
        rwa [abs_of_nonneg (Real.log_nonneg hn1)]
      rw [autocorr_eq_zero_of_window x hx g hg _ hlog]
      simp
  rw [tsum_eq_sum hvanish]
  unfold combC
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hcpow : (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) = (((n : ℝ) ^ (-(1 + ε) : ℝ) : ℝ) : ℂ) := by
    rw [show -((1 + ε : ℝ) : ℂ) = ((-(1 + ε) : ℝ) : ℂ) by push_cast; ring,
      show (n : ℂ) = (((n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow hn0.le]
  have hexp : Real.exp ((1 / 2 + ε) * Real.log n) = (n : ℝ) ^ ((1 / 2 + ε) : ℝ) := by
    rw [Real.rpow_def_of_pos hn0, mul_comm]
  have hmulr : (n : ℝ) ^ (-(1 + ε) : ℝ) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ)
      = (n : ℝ) ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add hn0]
    congr 1
    ring
  have hsqrt : (n : ℝ) ^ (-(1 / 2) : ℝ) = 1 / Real.sqrt n := by
    rw [Real.rpow_neg hn0.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  have hreal : c n * (n : ℝ) ^ (-(1 + ε) : ℝ)
        * (autocorr g (Real.log n) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ))
      = c n / Real.sqrt n * autocorr g (Real.log n) := by
    rw [show c n * (n : ℝ) ^ (-(1 + ε) : ℝ)
          * (autocorr g (Real.log n) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ))
        = c n * ((n : ℝ) ^ (-(1 + ε) : ℝ) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ))
          * autocorr g (Real.log n) from by ring,
      hmulr, hsqrt]
    ring
  calc (c n : ℂ) * (n : ℂ) ^ (-((1 + ε : ℝ) : ℂ))
        * ((autocorr g (Real.log n) : ℂ) * (Real.exp ((1 / 2 + ε) * Real.log n) : ℂ))
      = ((c n * (n : ℝ) ^ (-(1 + ε) : ℝ)
          * (autocorr g (Real.log n) * (n : ℝ) ^ ((1 / 2 + ε) : ℝ)) : ℝ) : ℂ) := by
        rw [hcpow, hexp]
        push_cast
        ring
    _ = ((c n / Real.sqrt n * autocorr g (Real.log n) : ℝ) : ℂ) := by rw [hreal]

/-- The two right-line pieces of the driver are integrable: window decay against linear growth (the archimedean factor)
and against a bounded Dirichlet series (the comb). -/
theorem driver_pieces_integrable {a : ℝ} (ha : 0 ≤ a) (κ : ℝ) (c : ℕ → ℝ) (hc : ∀ n : ℕ, |c n| ≤ Λ n)
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (σ : ℝ) (hσ : 1 < σ) :
    Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * archFun a κ ((σ : ℂ) + (τ : ℂ) * Complex.I))
    ∧ Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
        * ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
  obtain ⟨C, hC0, hC⟩ := zeroTransform_line_decay x hx g hg σ
  have hAcont := zeroTransform_line_continuous x hx g hg σ
  have hline : Continuous (fun τ : ℝ => (σ : ℂ) + (τ : ℂ) * Complex.I) := by fun_prop
  have hre : ∀ τ : ℝ, ((σ : ℂ) + (τ : ℂ) * Complex.I).re = σ := by
    intro τ; simp
  have hquart : ∀ τ : ℝ, C / ((1 + τ ^ 2) ^ 2) ≤ C / (1 + τ ^ 2) := by
    intro τ
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (by nlinarith [sq_nonneg τ] : (1 + τ ^ 2) ≤ (1 + τ ^ 2) ^ 2)
  have hmaj : ∀ K : ℝ, Integrable (fun τ : ℝ => K * (1 + τ ^ 2)⁻¹) :=
    fun K => integrable_inv_one_add_sq.const_mul K
  obtain ⟨C₁, hC₁0, hC₁⟩ := archFun_growth ha κ σ (by linarith)
  have h3 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * archFun a κ ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
    have hp3cont : Continuous (fun τ : ℝ =>
        zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
          * archFun a κ ((σ : ℂ) + (τ : ℂ) * Complex.I)) := by
      refine hAcont.mul (continuous_iff_continuousAt.mpr fun τ => ?_)
      exact ContinuousAt.comp (f := fun τ : ℝ => (σ : ℂ) + (τ : ℂ) * Complex.I)
        (archFun_differentiableAt ha κ (by rw [hre τ]; linarith)).continuousAt hline.continuousAt
    refine Integrable.mono' (hmaj (2 * C * C₁)) hp3cont.aestronglyMeasurable ?_
    filter_upwards with τ
    rw [norm_mul]
    have hgr := hC₁ σ τ (by linarith) le_rfl
    have ht : (0 : ℝ) < 1 + τ ^ 2 := by positivity
    have habs : 1 + |τ| ≤ 2 * (1 + τ ^ 2) := by
      nlinarith [sq_nonneg (|τ| - 1), sq_abs τ]
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖archFun a κ ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
        ≤ (C / ((1 + τ ^ 2) ^ 2)) * (C₁ * (1 + |τ|)) :=
          mul_le_mul (hC τ) hgr (norm_nonneg _) (by positivity)
      _ ≤ 2 * C * C₁ * (1 + τ ^ 2)⁻¹ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have hmulkey : C * C₁ * (1 + |τ|) ≤ C * C₁ * (2 * (1 + τ ^ 2)) :=
            mul_le_mul_of_nonneg_left habs (mul_nonneg hC0 hC₁0.le)
          have hinv : 2 * C * C₁ * (1 + τ ^ 2)⁻¹ * (1 + τ ^ 2) ^ 2
              = 2 * C * C₁ * (1 + τ ^ 2) := by
            rw [show 2 * C * C₁ * (1 + τ ^ 2)⁻¹ * (1 + τ ^ 2) ^ 2
                = 2 * C * C₁ * (1 + τ ^ 2) * ((1 + τ ^ 2)⁻¹ * (1 + τ ^ 2)) from by ring,
              inv_mul_cancel₀ ht.ne', mul_one]
          rw [hinv]
          nlinarith [hmulkey]
  have hc0 : c 0 = 0 := by
    have h := hc 0
    rw [ArithmeticFunction.map_zero] at h
    exact abs_nonpos_iff.mp h
  have hnormcpow : ∀ (n : ℕ) (τ : ℝ),
      ‖(n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ = (n : ℝ) ^ (-σ : ℝ) := by
    intro n τ
    have hre' : (-((σ : ℂ) + (τ : ℂ) * Complex.I)).re = -σ := by simp
    rw [norm_natCast_cpow_of_re_ne_zero n (by rw [hre']; intro h; linarith), hre']
  have hZsum : Summable (fun n : ℕ => |c n| * (n : ℝ) ^ (-σ : ℝ)) := by
    have h := combC_summable c hc (σ - 1) (by linarith)
    refine h.congr fun n => ?_
    rw [show (-(1 + (σ - 1)) : ℝ) = -σ by ring]
  set Z : ℝ := ∑' n : ℕ, |c n| * (n : ℝ) ^ (-σ : ℝ) with hZdef
  have hnorm_term : ∀ (τ : ℝ) (n : ℕ),
      ‖(c n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖
        = |c n| * (n : ℝ) ^ (-σ : ℝ) := by
    intro τ n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnormcpow n τ]
  have htsum_bd : ∀ τ : ℝ,
      ‖∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ ≤ Z := by
    intro τ
    have hsum_norm : Summable (fun n : ℕ =>
        ‖(c n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖) :=
      hZsum.congr fun n => (hnorm_term τ n).symm
    calc ‖∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖
        ≤ ∑' n : ℕ, ‖(c n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ = Z := by rw [hZdef]; exact tsum_congr (hnorm_term τ)
  have htsum_cont : Continuous (fun τ : ℝ =>
      ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
    refine continuous_tsum (fun n => ?_) hZsum (fun n τ => le_of_eq (hnorm_term τ n))
    rcases eq_or_ne n 0 with hn | hn
    · subst hn
      simp only [hc0, Complex.ofReal_zero, zero_mul]
      exact continuous_const
    · have hncne : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      exact continuous_const.mul
        (Continuous.const_cpow (by fun_prop) (Or.inl hncne))
  have h4 : Integrable (fun τ : ℝ => zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)
      * ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))) := by
    refine Integrable.mono' (hmaj (C * Z))
      ((hAcont.mul htsum_cont).aestronglyMeasurable) ?_
    filter_upwards with τ
    rw [norm_mul]
    calc ‖zeroTransform g ((σ : ℂ) + (τ : ℂ) * Complex.I)‖
          * ‖∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * Complex.I))‖
        ≤ (C / (1 + τ ^ 2)) * Z := by
          have hZ0 : 0 ≤ Z := tsum_nonneg fun n =>
            mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          exact mul_le_mul (le_trans (hC τ) (hquart τ)) (htsum_bd τ) (norm_nonneg _)
            (by positivity)
      _ = C * Z * (1 + τ ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
  exact ⟨h3, h4⟩

/-! ## The driver, two ways -/

section Driver

variable (Ξ : ℂ → ℂ) [ZeroData Ξ] (a κ : ℝ) (c : ℕ → ℝ) [RightLine Ξ a κ c]

include a κ c in
/-- On `Re = 1 + ε` the right-line form of `Ξ′/Ξ` splits the integrand into the archimedean and comb pieces. -/
theorem driver_line_split (σ : ℝ) (hσ : 1 < σ) (g : ℝ → ℝ) (τ : ℝ) :
    zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I) * logDeriv Ξ ((σ:ℂ)+(τ:ℂ)*Complex.I)
      = zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I) * archFun a κ ((σ:ℂ)+(τ:ℂ)*Complex.I)
        - zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)
          * ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((σ:ℂ)+(τ:ℂ)*Complex.I)) := by
  have hre : ((σ:ℂ)+(τ:ℂ)*Complex.I).re = σ := by simp
  rw [RightLine.split (Ξ := Ξ) (a := a) (κ := κ) (c := c) _ (by rw [hre]; exact hσ)]
  unfold archFun
  ring

include a κ c in
/-- The driver's integrand on `Re = 1 + ε` is integrable. -/
theorem driver_integrable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (σ : ℝ) (hσ : 1 < σ) :
    Integrable (fun τ : ℝ => zeroTransform g ((σ:ℂ)+(τ:ℂ)*Complex.I)
      * logDeriv Ξ ((σ:ℂ)+(τ:ℂ)*Complex.I)) := by
  obtain ⟨h3, h4⟩ := driver_pieces_integrable (RightLine.a_nonneg (Ξ := Ξ) (a := a) (κ := κ) (c := c)) κ c
    (RightLine.c_bound (Ξ := Ξ) (a := a) (κ := κ) (c := c)) x hx g hg σ hσ
  refine (h3.sub h4).congr ?_
  filter_upwards with τ
  exact (driver_line_split Ξ a κ c σ hσ g τ).symm

include a κ c in
/-- **The right-line evaluation**: `driver(1 + ε) = archLineA − 2π · combC`. -/
theorem driver_eq_rightLine (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (ε : ℝ) (hε : 0 < ε) :
    driver Ξ g (1+ε) = archLineA a κ g ε - 2 * (Real.pi:ℂ) * ((combC c x g : ℝ) : ℂ) := by
  have ha := RightLine.a_nonneg (Ξ := Ξ) (a := a) (κ := κ) (c := c)
  have hc := RightLine.c_bound (Ξ := Ξ) (a := a) (κ := κ) (c := c)
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  have hcast : ((1+ε:ℝ):ℂ) = (1+ε:ℂ) := by push_cast; ring
  obtain ⟨h3, h4⟩ := driver_pieces_integrable ha κ c hc x hx g hg (1+ε) hσ1
  have hdriver : driver Ξ g (1+ε)
      = (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * archFun a κ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        - ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)) := by
    unfold driver
    rw [← MeasureTheory.integral_sub h3 h4]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall (driver_line_split Ξ a κ c (1+ε) hσ1 g))
  have harch : (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * archFun a κ (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) = archLineA a κ g ε := by
    unfold archLineA
    simp only [hcast]
  have hcomb := rightLine_eq_combC c hc (x := x^2) hx2 (autocorr g) hgW ε hε
  simp only [mellinWindow_autocorr_eq, ← hcast] at hcomb
  have hcombval : (∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
      * ∑' n : ℕ, (c n : ℂ) * (n : ℂ) ^ (-((((1+ε:ℝ):ℂ))+(τ:ℂ)*Complex.I)))
      = 2 * (Real.pi:ℂ) * ((combC c x g : ℝ) : ℂ) := by
    rw [hcomb, comb_tsum_eq_combC c hc x hx g hg ε]
  rw [hdriver, harch, hcombval]

include a κ c in
/-- **The zero-side split**: substituting Hadamard's `Ξ′/Ξ = B + Σ_ρ m_ρ(1/(s − ρ) + 1/ρ)` and swapping the integral with
the zero series. -/
theorem driver_split_zeroLine (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (ε : ℝ) (hε : 0 < ε) (B : ℂ)
    (hBS4 : ∀ s : ℂ, Ξ s ≠ 0 →
      logDeriv Ξ s = B + ∑' u : XiZeros Ξ,
        ((xiDivisor Ξ u.val : ℂ) * (1 / (s - u.val) + 1 / u.val))) :
    driver Ξ g (1+ε)
      = B * lineMass g (1+ε)
        + ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val:ℂ) * perZeroIntegral g (1+ε) ρ.val := by
  have hx2 : (1:ℝ) < x^2 := by nlinarith
  have hgW : IsWindow (x^2) (autocorr g) := autocorr_isWindow x hx g hg
  have hσ1 : (1:ℝ) < 1+ε := by linarith
  obtain ⟨C, hC0, hC⟩ := zeroTransform_line_decay x hx g hg (1+ε)
  have hAcont := zeroTransform_line_continuous x hx g hg (1+ε)
  have hquart : ∀ τ : ℝ, C / ((1 + τ ^ 2) ^ 2) ≤ C / (1 + τ ^ 2) := by
    intro τ
    exact div_le_div_of_nonneg_left hC0 (by positivity)
      (by nlinarith [sq_nonneg τ] : (1 + τ ^ 2) ≤ (1 + τ ^ 2) ^ 2)
  have hAint : Integrable (fun τ : ℝ =>
      zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
      hAcont.aestronglyMeasurable ?_
    filter_upwards with τ
    calc ‖zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)‖
        ≤ C / (1 + τ ^ 2) := le_trans (hC τ) (hquart τ)
      _ = C * (1 + τ ^ 2)⁻¹ := div_eq_mul_inv C _
  have hDint := driver_integrable Ξ a κ c x hx g hg (1+ε) hσ1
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
  calc driver Ξ g (1+ε)
      = ∫ τ : ℝ, (B * zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
          + zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' u : XiZeros Ξ, ((xiDivisor Ξ u.val : ℂ)
                * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val))) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsub)
    _ = (∫ τ : ℝ, B * zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I))
        + ∫ τ : ℝ, zeroTransform g (((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I)
            * ∑' u : XiZeros Ξ, ((xiDivisor Ξ u.val : ℂ)
                * (1 / ((((1+ε:ℝ):ℂ)+(τ:ℂ)*Complex.I) - u.val) + 1 / u.val)) :=
        MeasureTheory.integral_add (hAint.const_mul B) htsum_int
    _ = B * lineMass g (1+ε)
        + ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val:ℂ) * perZeroIntegral g (1+ε) ρ.val := by
        rw [MeasureTheory.integral_const_mul, hswap]
        rfl

include a κ c in
/-- The zero-side value of the driver: `driver(1 + ε) = π Σ_ρ m_ρ Z_g(ρ)`. -/
theorem driver_eq_piZeroSum (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (ε : ℝ) (hε : 0 < ε) :
    driver Ξ g (1+ε)
      = (Real.pi:ℂ) * ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val:ℂ) * zeroTransform g ρ.val := by
  obtain ⟨B, hBS4⟩ := logDeriv_xi_eq_add_tsum Ξ
  rw [driver_split_zeroLine Ξ a κ c x hx g hg ε hε B hBS4]
  exact zeroLine_collapse Ξ x hx g hg ε hε B hBS4

end Driver

/-! ## The explicit formula -/

/-- The prime-and-archimedean side of the explicit formula at level `x`:
`(1/π) ∫₀^∞ ĝ(τ)² · 2 Re(κ + Γℝ′/Γℝ(½ + a + iτ)) dτ − 2 Σ_{n ≤ x} c(n) n^{−½} A_g(log n)`. -/
def weilFormL (a κ : ℝ) (c : ℕ → ℝ) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2
      * (2 * (archFun a κ (1/2 + (τ:ℂ) * Complex.I)).re))
    - 2 * combC c x g

/-- **The explicit formula on windows.** For `Ξ` with `ZeroData Ξ` and `RightLine Ξ a κ c`, on every window `g` at every
level `x > 1`: `Σ_ρ m_ρ Re Z_g(ρ)` converges absolutely and equals `weilFormL a κ c x g`. On the proof path it is the
zero side of the field Weil forms of `L(s, χ₋₄)`, `L(s, χ₋₃)`, `L(s, χ₅)`. -/
theorem explicit_formula (Ξ : ℂ → ℂ) [ZeroData Ξ] (a κ : ℝ) (c : ℕ → ℝ) [RightLine Ξ a κ c]
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    Summable (fun ρ : XiZeros Ξ => (xiDivisor Ξ ρ.val : ℝ) * (zeroTransform g ρ.val).re) ∧
    weilFormL a κ c x g = ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val : ℝ) * (zeroTransform g ρ.val).re := by
  refine ⟨zeroSum_summable Ξ x hx g hg, ?_⟩
  have ha := RightLine.a_nonneg (Ξ := Ξ) (a := a) (κ := κ) (c := c)
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hA := driver_eq_rightLine Ξ a κ c x hx g hg 1 one_pos
  have hB := driver_eq_piZeroSum Ξ a κ c x hx g hg 1 one_pos
  have harch := archLineA_eq ha κ x hx g hg 1 one_pos
  have key : (Real.pi:ℂ) * ((weilFormL a κ c x g : ℝ):ℂ)
      = (Real.pi:ℂ) * ∑' ρ : XiZeros Ξ, (xiDivisor Ξ ρ.val:ℂ) * zeroTransform g ρ.val := by
    have hw : ((weilFormL a κ c x g : ℝ):ℂ)
        = (1 / (Real.pi:ℂ)) * ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2
            * (2 * (archFun a κ (1/2 + (τ:ℂ) * Complex.I)).re) : ℝ):ℂ)
          - 2 * ((combC c x g : ℝ):ℂ) := by
      unfold weilFormL
      push_cast
      ring
    rw [← hB, hA, harch, hw, mul_sub, ← mul_assoc, mul_one_div_cancel hπ, one_mul]
    ring
  have hval := mul_left_cancel₀ hπ key
  have hre := congrArg Complex.re hval
  rw [Complex.ofReal_re, Complex.re_tsum (zeroSum_summable_complex Ξ x hx g hg)] at hre
  rw [hre]
  apply tsum_congr
  intro ρ
  rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]

/-- On the critical line the zero transform is the square of the cosine transform: `Re Z_g(½ + iγ) = ĝ(γ)² ≥ 0`. -/
theorem zeroTransform_re_nonneg_of_line {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {ρ : ℂ}
    (hρ : ρ.re = 1 / 2) : 0 ≤ (zeroTransform g ρ).re := by
  have hz : ρ = 1 / 2 + (ρ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hρ]
  rw [hz, zeroTransform_sq x g hg, mellinWindow_critical x g hg ρ.im]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

/-- **Weil positivity from the critical line.** If every zero of `Ξ` has real part `½`, then `weilFormL a κ c x g ≥ 0` on
every window at every level `x > 1`. On the proof path it is the converse of the field Weil criteria: GRH for the
character gives the positivity of its Weil form at every level. -/
theorem weil_nonneg_of_line (Ξ : ℂ → ℂ) [ZeroData Ξ] (a κ : ℝ) (c : ℕ → ℝ) [RightLine Ξ a κ c]
    (hline : ∀ ρ : ℂ, Ξ ρ = 0 → ρ.re = 1 / 2)
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) : 0 ≤ weilFormL a κ c x g := by
  rw [(explicit_formula Ξ a κ c x hx g hg).2]
  refine tsum_nonneg fun ρ => mul_nonneg (by exact_mod_cast xiDivisor_nonneg Ξ ρ.val) ?_
  exact zeroTransform_re_nonneg_of_line hg (hline ρ.val ρ.property)

end RH.FieldWeilLevels.Formula
