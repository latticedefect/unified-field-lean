import Vendor.Whole.Dec24.FieldWeilLevels.LChi
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_EisensteinChain
import Vendor.Whole.Nov16.GoldenChain
import Vendor.Whole.Dec24.FieldLines.GaussianLines
import Vendor.Whole.Dec24.FieldLines.EisensteinGoldenLines
import Vendor.Whole.Dec24.CyclotomicStitch.GaussianFE
import Vendor.Whole.Nov05.EFBridge
import Theorems.Thm_RH_Hub_mathlibRH_imp_thesisRH
import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_WCK_chiC_ne_one
import Vendor.Whole.Nov16.ChiNeg3

/-!
# Field Weil positivity at every level, from GRH for `χ₋₄`, `χ₋₃`, `χ₅`

The Weil forms of the record's three quadratic fields, `weilFormK = weilForm + weilFormChi` (`ℚ(i)`),
`weilFormE = weilForm + weilFormChi3` (`ℚ(√−3)`), `weilFormG = weilForm + weilFormChi5` (`ℚ(√5)`), are nonnegative on every
window at every level `x > 1`: `PFLevelK x`, `PFLevelE x`, `PFLevelG x` (`pfLevelK`, `pfLevelE`, `pfLevelG`), with no
condition on the pole moment. The `ζ` half is the thesis's stability from RH (`RH.EFBridge.stability_of_rh_copy`, with
`RH.riemann_hypothesis`). The character half is new: `weilFormChi x g` is the explicit-formula sum
`Σ_ρ m_ρ Re Z_g(ρ)` over the zeros of the completed `L(s, χ₋₄)` (`explicit_formula_chi4`), and likewise for `χ₋₃`, `χ₅`;
with GRH for the character (`RH.FieldLines.Gaussian.grhChi4`, `RH.FieldLines.Eisenstein.grhChi3`,
`RH.FieldLines.Golden.grhChi5`) every zero is on `Re s = ½`, where `Z_g(½ + iγ) = ĝ(γ)² ≥ 0`. These are the converses of the
field Weil criteria `WeilCriterionK`, `WeilCriterionE`, `WeilCriterionG`: on the proof path they are the inputs of the
`ℚ(i)`, photon and golden level-chain doors at every level, now theorems.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FieldWeilLevels

open RH.Thesis RH.FieldWeilLevels.Xi RH.FieldWeilLevels.Formula RH.FieldWeilLevels.LChi
open RH.FieldWeilLevels.ExplicitFormulaWindows
open Complex
open scoped ArithmeticFunction

attribute [local instance 1000] ZMod.decidableEq

/-! ## GRH puts the zeros of `Ξχ` on the line -/

section Generic

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-- A zero of `Ξχ` is a zero of `L(s, χ)` in the open strip. -/
theorem LFunction_eq_zero_of_Ξχ (hR : RealPrim χ) {ρ : ℂ} (h : Ξχ χ ρ = 0) :
    0 < ρ.re ∧ ρ.re < 1 ∧ DirichletCharacter.LFunction χ ρ = 0 := by
  haveI := zeroData hR
  obtain ⟨h0, h1⟩ := xi_strip (Ξχ χ) ρ h
  refine ⟨h0, h1, ?_⟩
  have hF : Fχ χ ρ = 0 := by
    unfold Ξχ at h
    rwa [div_eq_zero_iff, or_iff_left (mul_ne_zero two_ne_zero (Fχ_zero_ne hR))] at h
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inr (level_ne_one χ hR.ne_one)),
    (Fχ_eq_zero_iff ρ).1 hF, zero_div]

/-- **GRH for `χ` in the strip puts every zero of `Ξχ` on `Re s = ½`.** -/
theorem Ξχ_zero_on_line (hR : RealPrim χ)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ ρ = 0 → ρ.re = 1 / 2)
    (ρ : ℂ) (h : Ξχ χ ρ = 0) : ρ.re = 1 / 2 := by
  obtain ⟨h0, h1, hL⟩ := LFunction_eq_zero_of_Ξχ hR h
  exact hGRH ρ h0 h1 hL

/-- **The explicit formula of `L(s, χ)` on windows**, for a real primitive character of parity `a` with root number `1`:
`weilFormL a (½ log N) (Λ χ) x g = Σ_ρ m_ρ Re Z_g(ρ)` over the zeros of `Ξχ` (those of `Λ(s, χ)`), absolutely convergent. -/
theorem explicit_formula_chi (hR : RealPrim χ) (a : ℝ) (ha : a = 0 ∨ a = 1)
    (hγ : ∀ s : ℂ, χ.gammaFactor s = Gammaℝ (s + a))
    (hreal : ∀ n : ℕ, (((χ n).re : ℝ) : ℂ) = χ n)
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    letI := zeroData hR
    Summable (fun ρ : XiZeros (Ξχ χ) => (xiDivisor (Ξχ χ) ρ.val : ℝ) * (zeroTransform g ρ.val).re) ∧
    weilFormL a (Real.log N / 2) (cχ χ) x g
      = ∑' ρ : XiZeros (Ξχ χ), (xiDivisor (Ξχ χ) ρ.val : ℝ) * (zeroTransform g ρ.val).re := by
  letI := zeroData hR
  haveI := rightLine hR a ha hγ hreal
  exact explicit_formula (Ξχ χ) a (Real.log N / 2) (cχ χ) x hx g hg

/-- **Weil positivity of `L(s, χ)` from GRH for `χ`**, at every level `x > 1`. -/
theorem weilFormL_nonneg_of_grh (hR : RealPrim χ) (a : ℝ) (ha : a = 0 ∨ a = 1)
    (hγ : ∀ s : ℂ, χ.gammaFactor s = Gammaℝ (s + a))
    (hreal : ∀ n : ℕ, (((χ n).re : ℝ) : ℂ) = χ n)
    (hGRH : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ ρ = 0 → ρ.re = 1 / 2)
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    0 ≤ weilFormL a (Real.log N / 2) (cχ χ) x g := by
  letI := zeroData hR
  haveI := rightLine hR a ha hγ hreal
  exact weil_nonneg_of_line (Ξχ χ) a (Real.log N / 2) (cχ χ) (Ξχ_zero_on_line hR hGRH) x hx g hg

end Generic

/-- `2 Re(κ + Γℝ′/Γℝ(½ + iτ + a)) = Re ψ((½ + a)/2 + iτ/2) − log π + 2κ`. -/
theorem two_re_archFun (a κ : ℝ) (ha : 0 ≤ a) (τ : ℝ) :
    2 * (archFun a κ (1/2 + (τ:ℂ) * Complex.I)).re
      = (Complex.digamma ((1/2 + a) / 2 + (τ:ℂ) / 2 * Complex.I)).re - Real.log Real.pi + 2 * κ := by
  unfold archFun
  have hre : (0:ℝ) < (1/2 + (τ:ℂ) * Complex.I + (a:ℂ)).re := by simp; linarith
  rw [RH.FieldWeilLevels.ArchWeld.logDeriv_Gammaℝ hre]
  have harg : (1/2 + (τ:ℂ) * Complex.I + (a:ℂ)) / 2 = (1/2 + a) / 2 + (τ:ℂ) / 2 * Complex.I := by ring
  rw [harg]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.neg_re]
  ring

/-- The twisted comb of `combC` is the record's comb when the coefficient is `Λ(n)` times the real character. -/
theorem combC_eq {c : ℕ → ℝ} {χr : ℕ → ℝ} (h : ∀ n, c n = Λ n * χr n) (x : ℝ) (g : ℝ → ℝ) :
    combC c x g = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * χr n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ)) := by
  unfold combC
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [h n]

/-! ## `ℚ(i)`: `χ₋₄` -/

section Gaussian

open RH.Plans.DedekindGaussian

theorem realPrim_chiC : RealPrim chiC where
  ne_one := RH.WCK.chiC_ne_one
  prim := RH.CyclotomicStitch.FE.chiC_isPrimitive
  inv := RH.CyclotomicStitch.FE.chiC_inv
  root := RH.CyclotomicStitch.FE.rootNumber_chiC

theorem chiC_re (n : ℕ) : (chiC (n : ZMod 4)).re = chi4 n := by
  simp [chiC, chi4, MulChar.ringHomComp_apply]

theorem chiC_real (n : ℕ) : (((chiC (n : ZMod 4)).re : ℝ) : ℂ) = chiC (n : ZMod 4) := by
  simp [chiC, MulChar.ringHomComp_apply]

theorem chiC_gammaFactor (s : ℂ) : chiC.gammaFactor s = Gammaℝ (s + ((1:ℝ):ℂ)) := by
  rw [RH.CyclotomicStitch.FE.chiC_odd.gammaFactor_def]; simp

/-- **`weilFormChi` is the Weil form of `L(s, χ₋₄)`** in the explicit-formula normalisation: archimedean factor
`½ log 4 + Γℝ′/Γℝ(s + 1)`, comb `Λ(n) χ₋₄(n)`. -/
theorem weilFormChi_eq_weilFormL (x : ℝ) (g : ℝ → ℝ) :
    weilFormChi x g = weilFormL 1 (Real.log (4:ℕ) / 2) (cχ chiC) x g := by
  unfold weilFormChi weilFormL
  have hk : ∀ τ : ℝ, archKernelChi τ
      = 2 * (archFun 1 (Real.log (4:ℕ) / 2) (1/2 + (τ:ℂ) * Complex.I)).re := by
    intro τ
    rw [two_re_archFun 1 _ (by norm_num) τ]
    unfold archKernelChi RH.LPMargin.archOdd
    rw [show ((1/2 : ℂ) + ((1:ℝ):ℂ)) / 2 = 3/4 by push_cast; norm_num]
    push_cast
    ring
  have harch : ∀ τ : ℝ, cosTransform g τ ^ 2 * archKernelChi τ
      = cosTransform g τ ^ 2 * (2 * (archFun 1 (Real.log (4:ℕ) / 2) (1/2 + (τ:ℂ) * Complex.I)).re) :=
    fun τ => by rw [hk τ]
  have hcomb : combC (cχ chiC) x g = primeCombChi x g := by
    rw [combC_eq (χr := chi4) (fun n => by unfold cχ; rw [chiC_re]) x g]
    rfl
  simp_rw [harch]
  rw [hcomb]

/-- **The explicit formula of `L(s, χ₋₄)` on windows**: `weilFormChi x g = Σ_ρ m_ρ Re Z_g(ρ)` over the zeros of the
completed `L(s, χ₋₄)`, absolutely convergent. -/
theorem explicit_formula_chi4 (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    letI := zeroData realPrim_chiC
    Summable (fun ρ : XiZeros (Ξχ chiC) => (xiDivisor (Ξχ chiC) ρ.val : ℝ) * (zeroTransform g ρ.val).re) ∧
    weilFormChi x g
      = ∑' ρ : XiZeros (Ξχ chiC), (xiDivisor (Ξχ chiC) ρ.val : ℝ) * (zeroTransform g ρ.val).re := by
  rw [weilFormChi_eq_weilFormL]
  exact explicit_formula_chi realPrim_chiC 1 (Or.inr rfl) chiC_gammaFactor chiC_real x hx g hg

/-- **Weil positivity for `L(s, χ₋₄)` on windows, at every level**, from GRH for `χ₋₄`
(`RH.FieldLines.Gaussian.grhChi4`). -/
theorem weilFormChi_nonneg (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) : 0 ≤ weilFormChi x g := by
  rw [weilFormChi_eq_weilFormL]
  exact weilFormL_nonneg_of_grh realPrim_chiC 1 (Or.inr rfl) chiC_gammaFactor chiC_real
    (fun ρ h0 h1 hz => RH.FieldLines.Gaussian.grhChi4 ρ h0 h1 hz) x hx g hg

/-- `ζ`'s Weil form is nonnegative on every window at every level (the thesis's stability, from RH). -/
theorem weilForm_nonneg (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) : 0 ≤ weilForm x g :=
  RH.EFBridge.stability_of_rh_copy (RH.Hub.mathlibRH_imp_thesisRH RH.riemann_hypothesis) x hx g hg

/-- **`PFLevelK` at every level `x > 1`**: the `ℚ(i)` Weil form `weilForm + weilFormChi` is nonnegative on every
pole-free window. -/
theorem pfLevelK (x : ℝ) (hx : 1 < x) : PFLevelK x := fun g hg _ =>
  add_nonneg (weilForm_nonneg x hx g hg) (weilFormChi_nonneg x hx g hg)

end Gaussian

/-! ## `ℚ(√−3)`: `χ₋₃` -/

section Eisenstein

open RH.EisChain RH.PhotonSector

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem chiNeg3_inv : chiNeg3⁻¹ = chiNeg3 :=
  ((quadraticChar_isQuadratic (ZMod 3)).comp (Int.castRingHom ℂ)).inv

theorem realPrim_chiNeg3 : RealPrim chiNeg3 where
  ne_one := RH.PhotonSector.chiNeg3_ne_one
  prim := RH.CyclotomicStitch.FE.isPrimitive_of_ne_one 3 RH.PhotonSector.chiNeg3_ne_one
  inv := chiNeg3_inv
  root := RH.CyclotomicStitch.FE.gaussSign_three chiNeg3 RH.PhotonSector.chiNeg3_ne_one chiNeg3_inv

theorem chiNeg3_re (n : ℕ) : (chiNeg3 (n : ZMod 3)).re = chi3 n := by
  rw [← RH.EisCriterion.chi3_ofReal n, Complex.ofReal_re]

theorem chiNeg3_real (n : ℕ) : (((chiNeg3 (n : ZMod 3)).re : ℝ) : ℂ) = chiNeg3 (n : ZMod 3) := by
  rw [chiNeg3_re, RH.EisCriterion.chi3_ofReal]

theorem chiNeg3_odd : chiNeg3.Odd := by
  show chiNeg3 (-1) = -1
  rw [show (-1 : ZMod 3) = 2 by decide, RH.PhotonSector.chiNeg3_two]

theorem chiNeg3_gammaFactor (s : ℂ) : chiNeg3.gammaFactor s = Gammaℝ (s + ((1:ℝ):ℂ)) := by
  rw [chiNeg3_odd.gammaFactor_def]; simp

/-- **`weilFormChi3` is the Weil form of `L(s, χ₋₃)`** in the explicit-formula normalisation. -/
theorem weilFormChi3_eq_weilFormL (x : ℝ) (g : ℝ → ℝ) :
    weilFormChi3 x g = weilFormL 1 (Real.log (3:ℕ) / 2) (cχ chiNeg3) x g := by
  unfold weilFormChi3 weilFormL
  have hk : ∀ τ : ℝ, archKernelChi3 τ
      = 2 * (archFun 1 (Real.log (3:ℕ) / 2) (1/2 + (τ:ℂ) * Complex.I)).re := by
    intro τ
    rw [two_re_archFun 1 _ (by norm_num) τ]
    unfold archKernelChi3 RH.LPMargin.archOdd
    rw [show ((1/2 : ℂ) + ((1:ℝ):ℂ)) / 2 = 3/4 by push_cast; norm_num]
    push_cast
    ring
  have harch : ∀ τ : ℝ, cosTransform g τ ^ 2 * archKernelChi3 τ
      = cosTransform g τ ^ 2 * (2 * (archFun 1 (Real.log (3:ℕ) / 2) (1/2 + (τ:ℂ) * Complex.I)).re) :=
    fun τ => by rw [hk τ]
  have hcomb : combC (cχ chiNeg3) x g = primeCombChi3 x g := by
    rw [combC_eq (χr := chi3) (fun n => by unfold cχ; rw [chiNeg3_re]) x g]
    rfl
  simp_rw [harch]
  rw [hcomb]

/-- **The explicit formula of `L(s, χ₋₃)` on windows.** -/
theorem explicit_formula_chi3 (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    letI := zeroData realPrim_chiNeg3
    Summable (fun ρ : XiZeros (Ξχ chiNeg3) =>
      (xiDivisor (Ξχ chiNeg3) ρ.val : ℝ) * (zeroTransform g ρ.val).re) ∧
    weilFormChi3 x g
      = ∑' ρ : XiZeros (Ξχ chiNeg3), (xiDivisor (Ξχ chiNeg3) ρ.val : ℝ) * (zeroTransform g ρ.val).re := by
  rw [weilFormChi3_eq_weilFormL]
  exact explicit_formula_chi realPrim_chiNeg3 1 (Or.inr rfl) chiNeg3_gammaFactor chiNeg3_real x hx g hg

/-- **Weil positivity for `L(s, χ₋₃)` at every level**, from GRH for `χ₋₃` (`RH.FieldLines.Eisenstein.grhChi3`). -/
theorem weilFormChi3_nonneg (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) : 0 ≤ weilFormChi3 x g := by
  rw [weilFormChi3_eq_weilFormL]
  exact weilFormL_nonneg_of_grh realPrim_chiNeg3 1 (Or.inr rfl) chiNeg3_gammaFactor chiNeg3_real
    RH.FieldLines.Eisenstein.grhChi3 x hx g hg

/-- **`PFLevelE` at every level `x > 1`**: the `ℚ(√−3)` Weil form `weilForm + weilFormChi3` is nonnegative on every
pole-free window. -/
theorem pfLevelE (x : ℝ) (hx : 1 < x) : PFLevelE x := fun g hg _ =>
  add_nonneg (weilForm_nonneg x hx g hg) (weilFormChi3_nonneg x hx g hg)

end Eisenstein

/-! ## `ℚ(√5)`: `χ₅` -/

section Golden

open RH.Bootstrap.GoldenChain RH.Golden

theorem chi5_inv : chi5⁻¹ = chi5 :=
  ((quadraticChar_isQuadratic (ZMod 5)).comp (Int.castRingHom ℂ)).inv

theorem realPrim_chi5 : RealPrim chi5 where
  ne_one := RH.Golden.chi5_ne_one
  prim := RH.CyclotomicStitch.FE.isPrimitive_of_ne_one 5 RH.Golden.chi5_ne_one
  inv := chi5_inv
  root := RH.CyclotomicStitch.FE.gaussSign_five chi5 RH.Golden.chi5_ne_one chi5_inv

theorem chi5_re (n : ℕ) : (chi5 (n : ZMod 5)).re = chi5v n := by
  rw [← chi5v_ofReal n, Complex.ofReal_re]

theorem chi5_real (n : ℕ) : (((chi5 (n : ZMod 5)).re : ℝ) : ℂ) = chi5 (n : ZMod 5) := by
  rw [chi5_re, chi5v_ofReal]

theorem chi5_even : chi5.Even := by
  show chi5 (-1) = 1
  have h := chi5v_ofReal 4
  rw [show ((4 : ℕ) : ZMod 5) = -1 by decide] at h
  rw [← h]
  norm_num [chi5v]

theorem chi5_gammaFactor (s : ℂ) : chi5.gammaFactor s = Gammaℝ (s + ((0:ℝ):ℂ)) := by
  rw [chi5_even.gammaFactor_def]; simp

/-- **`weilFormChi5` is the Weil form of `L(s, χ₅)`** in the explicit-formula normalisation. -/
theorem weilFormChi5_eq_weilFormL (x : ℝ) (g : ℝ → ℝ) :
    weilFormChi5 x g = weilFormL 0 (Real.log (5:ℕ) / 2) (cχ chi5) x g := by
  unfold weilFormChi5 weilFormL
  have hk : ∀ τ : ℝ, archKernelChi5 τ
      = 2 * (archFun 0 (Real.log (5:ℕ) / 2) (1/2 + (τ:ℂ) * Complex.I)).re := by
    intro τ
    rw [two_re_archFun 0 _ (by norm_num) τ]
    unfold archKernelChi5 archKernel
    rw [show ((1/2 : ℂ) + ((0:ℝ):ℂ)) / 2 = 1/4 by push_cast; norm_num]
    push_cast
    ring
  have harch : ∀ τ : ℝ, cosTransform g τ ^ 2 * archKernelChi5 τ
      = cosTransform g τ ^ 2 * (2 * (archFun 0 (Real.log (5:ℕ) / 2) (1/2 + (τ:ℂ) * Complex.I)).re) :=
    fun τ => by rw [hk τ]
  have hcomb : combC (cχ chi5) x g = primeCombChi5 x g := by
    rw [combC_eq (χr := chi5v) (fun n => by unfold cχ; rw [chi5_re]) x g]
    rfl
  simp_rw [harch]
  rw [hcomb]

/-- **The explicit formula of `L(s, χ₅)` on windows.** -/
theorem explicit_formula_chi5 (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    letI := zeroData realPrim_chi5
    Summable (fun ρ : XiZeros (Ξχ chi5) => (xiDivisor (Ξχ chi5) ρ.val : ℝ) * (zeroTransform g ρ.val).re) ∧
    weilFormChi5 x g
      = ∑' ρ : XiZeros (Ξχ chi5), (xiDivisor (Ξχ chi5) ρ.val : ℝ) * (zeroTransform g ρ.val).re := by
  rw [weilFormChi5_eq_weilFormL]
  exact explicit_formula_chi realPrim_chi5 0 (Or.inl rfl) chi5_gammaFactor chi5_real x hx g hg

/-- **Weil positivity for `L(s, χ₅)` at every level**, from GRH for `χ₅` (`RH.FieldLines.Golden.grhChi5`). -/
theorem weilFormChi5_nonneg (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) : 0 ≤ weilFormChi5 x g := by
  rw [weilFormChi5_eq_weilFormL]
  exact weilFormL_nonneg_of_grh realPrim_chi5 0 (Or.inl rfl) chi5_gammaFactor chi5_real
    RH.FieldLines.Golden.grhChi5 x hx g hg

/-- **`PFLevelG` at every level `x > 1`**: the golden Weil form `weilForm + weilFormChi5` is nonnegative on every
pole-free window. -/
theorem pfLevelG (x : ℝ) (hx : 1 < x) : PFLevelG x := fun g hg _ =>
  add_nonneg (weilForm_nonneg x hx g hg) (weilFormChi5_nonneg x hx g hg)

end Golden

end RH.FieldWeilLevels
