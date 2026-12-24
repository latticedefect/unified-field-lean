import Vendor.Whole.Dec24.CyclotomicStitch.CyclotomicFE
import Vendor.Whole.Dec16.ShtukaRH.ShtukaRH

/-!
# Hecke's functional equation for `ℚ(i) = ℚ(ζ_4)`

The tree's `RH.ShtukaRH.dedekindZeta_eq_gaussLFun` gives `ζ_K = ζ · L(χ₄)` on `Re s > 1` for every `K` with
`IsCyclotomicExtension {4} ℚ K`, with `χ₄` read in `ℂ` (`RH.Plans.DedekindGaussian.chiC`). With `|d_K| = 4`, `r₁ = 0`,
`r₂ = 1`, `χ₄` odd and primitive of conductor `4` with Gauss sum `e(1/4) − e(3/4) = 2i` (root number `1`), the completed
`Λ_K(s) = 4^{s/2} Γ_ℂ(s) g(s)/(s − 1)` is `ξ(s) · 4^{s/2} Λ(χ₄, s)` and Mathlib's two functional equations give
`Λ_K(1 − s) = Λ_K(s)` off the integers (`completedDedekind_one_sub_four`), for OpenAI's continuation too
(`openai_continuation_four`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CyclotomicStitch.FE

open NumberField NumberField.InfinitePlace

attribute [local instance 1000] ZMod.decidableEq

/-- `χ₄(3) = −1` in `ℂ`. -/
theorem chiC_three : RH.Plans.DedekindGaussian.chiC 3 = -1 := by
  have h := RH.ShtukaRH.chiC_natCast 3
  rw [ZMod.χ₄_nat_three_mod_four (by norm_num)] at h
  simpa using h

/-- `χ₄(2) = 0` in `ℂ`. -/
theorem chiC_two : RH.Plans.DedekindGaussian.chiC 2 = 0 := by
  have h := RH.ShtukaRH.chiC_natCast 2
  rw [ZMod.χ₄_nat_eq_if_mod_four] at h
  simpa using h

/-- `χ₄` is odd. -/
theorem chiC_odd : RH.Plans.DedekindGaussian.chiC.Odd := by
  show RH.Plans.DedekindGaussian.chiC (-1) = -1
  rw [show (-1 : ZMod 4) = 3 by decide, chiC_three]

/-- `χ₄` is primitive (conductor `4`): the hypothesis of Mathlib's functional equation for `L(χ₄, s)`. -/
theorem chiC_isPrimitive : RH.Plans.DedekindGaussian.chiC.IsPrimitive := by
  set χ := RH.Plans.DedekindGaussian.chiC with hχdef
  have hd : χ.conductor ∣ 2 ^ 2 := χ.conductor_dvd_level
  obtain ⟨i, hi, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  interval_cases i
  · exfalso
    have h1 : χ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.2 (by simpa using hc)
    have h3 := chiC_three
    rw [← hχdef, h1, MulChar.one_apply (IsUnit.of_mul_eq_one (a := (3 : ZMod 4)) 3 (by decide))] at h3
    norm_num at h3
  · exfalso
    have hft := χ.factorsThrough_conductor
    rw [hc, pow_one] at hft
    obtain ⟨h, χ₀, hχ₀⟩ := hft
    have hco : IsCoprime (3 : ℤ) ((4 : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]; rfl
    have h3 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ h hco
    rw [← hχ₀, Int.cast_ofNat, chiC_three, show ((3 : ℤ) : ZMod 2) = 1 by decide, map_one] at h3
    norm_num at h3
  · exact hc

/-- `χ₄⁻¹ = χ₄`. -/
theorem chiC_inv : RH.Plans.DedekindGaussian.chiC⁻¹ = RH.Plans.DedekindGaussian.chiC :=
  (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).inv

/-- The Gauss sum of `χ₄` is `e(1/4) − e(3/4) = 2i`, so its root number is `1`. -/
theorem rootNumber_chiC : RH.Plans.DedekindGaussian.chiC.rootNumber = 1 := by
  have : Fact (1 < 4) := ⟨by norm_num⟩
  have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have hg : gaussSum RH.Plans.DedekindGaussian.chiC (ZMod.stdAddChar (N := 4)) = 2 * Complex.I := by
    rw [gaussSum, hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have e1 := stdAddChar_natCast 4 1
    have e3 := stdAddChar_natCast 4 3
    simp only [Nat.cast_ofNat, Nat.cast_one] at e1 e3
    rw [MulChar.map_zero, MulChar.map_one, chiC_two, chiC_three, e1, e3]
    have a1 : 2 * Real.pi * 1 / 4 = Real.pi / 2 := by ring
    have a3 : 2 * Real.pi * 3 / 4 = Real.pi / 2 + Real.pi := by ring
    rw [a1, a3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast
    ring
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [DirichletCharacter.rootNumber, if_neg chiC_odd.not_even, hg, pow_one, natCast_cpow_half]
  simp only [Nat.cast_ofNat, h4]
  rw [mul_div_cancel_right₀ _ Complex.I_ne_zero]
  push_cast
  norm_num

/-- `|d_{ℚ(i)}| = 4` (Mathlib's `discr_prime_pow` at `2²`). -/
theorem discr_four : |(discr (CyclotomicField 4 ℚ) : ℝ)| = 4 := by
  have : IsCyclotomicExtension {2 ^ 2} ℚ (CyclotomicField 4 ℚ) := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; infer_instance
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd := IsCyclotomicExtension.Rat.discr_prime_pow 2 2 (CyclotomicField 4 ℚ)
  rw [Nat.totient_prime_pow Nat.prime_two two_pos] at hd
  norm_num at hd
  rw [hd]
  norm_num

/-- `ℚ(i)` has no real place. -/
theorem nrRealPlaces_four : nrRealPlaces (CyclotomicField 4 ℚ) = 0 :=
  IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 4) (CyclotomicField 4 ℚ) (by norm_num)

/-- `ℚ(i)` has one complex place. -/
theorem nrComplexPlaces_four : nrComplexPlaces (CyclotomicField 4 ℚ) = 1 := by
  rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 (CyclotomicField 4 ℚ),
    show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two two_pos]
  norm_num

/-- Every continuation `g` of `(s − 1) ζ_{ℚ(i)}` has `g(s)/(s − 1) = ζ(s) L(χ₄, s)` on `ℂ ∖ {1}`. -/
theorem continuation_eq_four (g : ℂ → ℂ) (hgd : Differentiable ℂ g)
    (hg : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta (CyclotomicField 4 ℚ) s) {s : ℂ} (hs : s ≠ 1) :
    g s / (s - 1) = riemannZeta s * RH.Plans.DedekindGaussian.chiC.LFunction s := by
  have hne : RH.Plans.DedekindGaussian.chiC ≠ 1 := fun h => by
    have h3 := chiC_three
    rw [h, MulChar.one_apply (IsUnit.of_mul_eq_one (a := (3 : ZMod 4)) 3 (by decide))] at h3
    norm_num at h3
  have hZ : DifferentiableOn ℂ (fun s => g s / (s - 1)) {1}ᶜ := fun z hz =>
    ((hgd z).div (differentiableAt_id.sub_const 1) (sub_ne_zero.2 hz)).differentiableWithinAt
  have hW : DifferentiableOn ℂ (fun s => riemannZeta s * RH.Plans.DedekindGaussian.chiC.LFunction s) {1}ᶜ :=
    fun z hz => ((differentiableAt_riemannZeta hz).mul
      (DirichletCharacter.differentiable_LFunction hne).differentiableAt).differentiableWithinAt
  exact RH.ERHBridge.ERHBridge.eqOn_compl_one
    (fun s => riemannZeta s * RH.Plans.DedekindGaussian.chiC.LFunction s) _ _ hZ
    (fun s hs' => by
      have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 (by rintro rfl; simp at hs')
      show g s / (s - 1) = _
      rw [hg s hs', mul_div_cancel_left₀ _ hs1, RH.ShtukaRH.dedekindZeta_eq_gaussLFun hs'])
    hW (fun _ _ => rfl) hs

/-- Off the integers, `Λ_{ℚ(i)}(s) = ξ(s) · 4^{s/2} Λ(χ₄, s)`. -/
theorem completedDedekind_eq_four (g : ℂ → ℂ) (hgd : Differentiable ℂ g)
    (hg : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta (CyclotomicField 4 ℚ) s)
    {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    completedDedekind (CyclotomicField 4 ℚ) g s =
      completedRiemannZeta s * ((4 : ℂ) ^ (s / 2) * RH.Plans.DedekindGaussian.chiC.completedLFunction s) := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hs1 : s ≠ 1 := by simpa using hs 1
  have hxi : completedRiemannZeta s = Complex.Gammaℝ s * riemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ (gammaR_ne_zero hs)]
  have hΛ : RH.Plans.DedekindGaussian.chiC.completedLFunction s =
      Complex.Gammaℝ (s + 1) * RH.Plans.DedekindGaussian.chiC.LFunction s := by
    have h := gammaFactor_ne_zero 4 RH.Plans.DedekindGaussian.chiC hs
    rw [chiC_odd.gammaFactor_def] at h
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ s (Or.inr (by norm_num)),
      chiC_odd.gammaFactor_def, mul_div_cancel₀ _ h]
  unfold completedDedekind
  rw [discr_four, nrRealPlaces_four, nrComplexPlaces_four, pow_zero, mul_one, pow_one,
    continuation_eq_four g hgd hg hs1, hxi, hΛ, ← Complex.Gammaℝ_mul_Gammaℝ_add_one]
  push_cast
  ring

/-- **Hecke's functional equation for `ℚ(i)`**, for every continuation of `(s − 1) ζ_{ℚ(i)}`. On the proof path:
`RH.NFExplicit.HeckeFE` at the Gaussian field, from Mathlib's functional equations of `ξ` and `L(χ₄, s)`. -/
theorem completedDedekind_one_sub_four (g : ℂ → ℂ) (hgd : Differentiable ℂ g)
    (hg : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta (CyclotomicField 4 ℚ) s)
    (s : ℂ) (hs : ∀ n : ℤ, s ≠ n) :
    completedDedekind (CyclotomicField 4 ℚ) g (1 - s) = completedDedekind (CyclotomicField 4 ℚ) g s := by
  have hs' : ∀ n : ℤ, 1 - s ≠ n := fun n h => hs (1 - n) (by push_cast; linear_combination -h)
  rw [completedDedekind_eq_four g hgd hg hs', completedDedekind_eq_four g hgd hg hs,
    completedRiemannZeta_one_sub, chiC_isPrimitive.completedLFunction_one_sub, rootNumber_chiC, chiC_inv]
  have h4 : (4 : ℂ) ^ ((1 - s) / 2) * (4 : ℂ) ^ (s - 1 / 2) = (4 : ℂ) ^ (s / 2) := by
    rw [← Complex.cpow_add _ _ (by norm_num)]; congr 1; ring
  push_cast
  rw [← h4]
  ring

/-- OpenAI's continuation at `ℚ(i)`: ERH and Hecke's functional equation on one `g`. -/
theorem openai_continuation_four :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta (CyclotomicField 4 ℚ) s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, (∀ n : ℤ, s ≠ n) →
        completedDedekind (CyclotomicField 4 ℚ) g (1 - s) = completedDedekind (CyclotomicField 4 ℚ) g s := by
  obtain ⟨g, hgd, hg1, hg, hline⟩ := RH.OpenAIERH.dedekindZeta_criticalLine (CyclotomicField 4 ℚ)
  exact ⟨g, hgd, hg1, hg, hline, completedDedekind_one_sub_four g hgd hg⟩

end RH.CyclotomicStitch.FE
