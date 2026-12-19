import Mathlib
import Vendor.Whole.Dec19.HeckeDimension.LevelOne

/-!
# Hecke's spaces above the cusp: the reduction to one invariant function

A non-constant Hecke form `h` of width `λ`, weight `0` and sign `1` (`IsWeightZeroForm`) multiplies every space
`M(λ, k, γ)` into itself (`IsHeckeForm.weightZero_pow_mul`). If `p(h) f` vanishes identically for a non-zero form `f`,
so does `p(h)` (`eval_eq_zero_of_mul_eq_zero`), and a weight-zero form that satisfies a non-zero polynomial is constant
(`const_of_eval_eq_zero`); so the forms `hⁿ f` are linearly independent (`linearIndependent_pow_mul`), and every non-zero
space of width `λ` is infinite-dimensional (`not_finite_of_weightZero`). With this, `InfiniteAboveCusp` follows from a
non-constant weight-zero form at every width `λ > 2` and the non-vanishing of the spaces there (`infiniteAboveCusp_of`);
at even widths the non-vanishing is `heckeSpace_even_ne_bot` (`not_finite_even_of_weightZero`). At width `1` there is no
such form (`not_hasWeightZeroForm_one`).

On the proof path: it reduces the part of Hecke's dimension theorem above the cusp, where a single functional equation
does not determine its Dirichlet series, to the existence of one invariant function and the non-vanishing of the spaces.
-/

set_option autoImplicit false

open Complex UpperHalfPlane

namespace RH.HeckeDimension

/-- `h` is a non-constant Hecke form of width `λ`, weight zero and sign one. -/
def IsWeightZeroForm (lam : ℝ) (h : ℍ → ℂ) : Prop :=
  IsHeckeForm lam 0 1 h ∧ ¬ ∃ c : ℂ, ∀ τ : ℍ, h τ = c

/-- There is a non-constant Hecke form of width `λ`, weight zero and sign one. -/
def HasWeightZeroForm (lam : ℝ) : Prop := ∃ h : ℍ → ℂ, IsWeightZeroForm lam h

/-- Multiplying by a form of weight zero and sign one keeps the signature. -/
theorem IsHeckeForm.weightZero_mul {lam k : ℝ} {γ : ℂ} {h f : ℍ → ℂ} (hh : IsHeckeForm lam 0 1 h)
    (hf : IsHeckeForm lam k γ f) : IsHeckeForm lam k γ (h * f) := by
  simpa using hh.mul hf

/-- Multiplying by a power of a form of weight zero and sign one keeps the signature. -/
theorem IsHeckeForm.weightZero_pow_mul {lam k : ℝ} {γ : ℂ} {h f : ℍ → ℂ} (hh : IsHeckeForm lam 0 1 h)
    (hf : IsHeckeForm lam k γ f) (n : ℕ) : IsHeckeForm lam k γ (h ^ n * f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact hh.weightZero_mul ih

/-- The upper half-plane in `ℂ` is preconnected. -/
theorem isPreconnected_upperHalfPlaneSet : IsPreconnected {z : ℂ | 0 < z.im} :=
  (convex_halfSpace_im_gt 0).isPreconnected

/-- A Hecke form, read on the upper half-plane in `ℂ`, is analytic there. -/
theorem IsHeckeForm.analyticOnNhd {lam k : ℝ} {γ : ℂ} {f : ℍ → ℂ} (hf : IsHeckeForm lam k γ f) :
    AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
  hf.holo.analyticOnNhd isOpen_upperHalfPlaneSet

/-- If `p(h) f` vanishes identically and `f` does not, then `p(h)` vanishes identically. -/
theorem eval_eq_zero_of_mul_eq_zero {lam k : ℝ} {γ : ℂ} {h f : ℍ → ℂ} (hh : IsHeckeForm lam 0 1 h)
    (hf : IsHeckeForm lam k γ f) (hf0 : f ≠ 0) (p : Polynomial ℂ)
    (hp : ∀ τ : ℍ, p.eval (h τ) * f τ = 0) : ∀ τ : ℍ, p.eval (h τ) = 0 := by
  have hph : AnalyticOnNhd ℂ (fun z => p.eval ((h ∘ UpperHalfPlane.ofComplex) z)) {z : ℂ | 0 < z.im} :=
    ((p.differentiable.comp_differentiableOn hh.holo)).analyticOnNhd isOpen_upperHalfPlaneSet
  rcases hph.eq_zero_or_eq_zero_of_mul_eq_zero hf.analyticOnNhd
      (fun z _ => hp _) isPreconnected_upperHalfPlaneSet with H | H
  · intro τ
    simpa [ofComplex_apply] using H (τ : ℂ) τ.im_pos
  · exact absurd (funext fun τ => by simpa [ofComplex_apply] using H (τ : ℂ) τ.im_pos) hf0

/-- A form of weight zero that satisfies a non-zero polynomial identically is constant. -/
theorem const_of_eval_eq_zero {lam : ℝ} {h : ℍ → ℂ} (hh : IsHeckeForm lam 0 1 h) {p : Polynomial ℂ}
    (hp0 : p ≠ 0) (hp : ∀ τ : ℍ, p.eval (h τ) = 0) : ∃ c : ℂ, ∀ τ : ℍ, h τ = c := by
  have hmaps : Set.MapsTo (h ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} (p.rootSet ℂ) := by
    intro z _
    rw [Polynomial.mem_rootSet]
    exact ⟨hp0, by simpa using hp _⟩
  refine ⟨h UpperHalfPlane.I, fun τ => ?_⟩
  have := isPreconnected_upperHalfPlaneSet.constant_of_mapsTo
    (p.rootSet_finite ℂ).isDiscrete hh.holo.continuousOn hmaps
    (x := (τ : ℂ)) (y := ((UpperHalfPlane.I : ℍ) : ℂ)) τ.im_pos UpperHalfPlane.I.im_pos
  simpa only [Function.comp_apply, ofComplex_apply] using this

/-- `h ↦ hⁿ f` as functions: linear independence before passing to the subspace. -/
theorem linearIndependent_pow_mul_fun {lam k : ℝ} {γ : ℂ} {h f : ℍ → ℂ} (hh : IsWeightZeroForm lam h)
    (hf : IsHeckeForm lam k γ f) (hf0 : f ≠ 0) :
    LinearIndependent ℂ (fun n : ℕ => h ^ n * f) := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  set p : Polynomial ℂ := ∑ j ∈ s, Polynomial.C (c j) * Polynomial.X ^ j with hpdef
  have hpe : ∀ τ : ℍ, p.eval (h τ) * f τ = 0 := by
    intro τ
    have := congrFun hs τ
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul,
      Pi.zero_apply] at this
    rw [hpdef, Polynomial.eval_finsetSum, Finset.sum_mul, ← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_assoc]
  have hp0 : p = 0 := by
    by_contra hne
    exact hh.2 (const_of_eval_eq_zero hh.1 hne (eval_eq_zero_of_mul_eq_zero hh.1 hf hf0 p hpe))
  have hc := congrArg (fun q : Polynomial ℂ => q.coeff i) hp0
  simp only [hpdef, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rwa [Finset.sum_ite_eq s i (fun j => c j), if_pos hi] at hc

/-- **The powers of a non-constant weight-zero form times a non-zero form are linearly independent.** -/
theorem linearIndependent_pow_mul {lam k : ℝ} {γ : ℂ} {h f : ℍ → ℂ} (hh : IsWeightZeroForm lam h)
    (hf : IsHeckeForm lam k γ f) (hf0 : f ≠ 0) :
    LinearIndependent ℂ
      (fun n : ℕ => (⟨h ^ n * f, hh.1.weightZero_pow_mul hf n⟩ : heckeSpace lam k γ)) :=
  LinearIndependent.of_comp (heckeSpace lam k γ).subtype (linearIndependent_pow_mul_fun hh hf hf0)

/-- **The reduction**: a non-constant weight-zero form makes every non-zero space of its width infinite-dimensional. -/
theorem not_finite_of_weightZero {lam k : ℝ} {γ : ℂ} (h0 : HasWeightZeroForm lam)
    (h1 : heckeSpace lam k γ ≠ ⊥) : ¬ Module.Finite ℂ (heckeSpace lam k γ) := by
  intro hfin
  obtain ⟨h, hh⟩ := h0
  obtain ⟨f, hfm, hf0⟩ := (Submodule.ne_bot_iff _).mp h1
  have := (linearIndependent_pow_mul hh (mem_heckeSpace.mp hfm) hf0).finite
  exact not_finite ℕ

/-- Above the cusp every space of positive weight and sign `±1` is non-zero. -/
def NonzeroAboveCusp : Prop :=
  ∀ lam k : ℝ, 2 < lam → 0 < k → ∀ γ : ℂ, γ = 1 ∨ γ = -1 → heckeSpace lam k γ ≠ ⊥

/-- `InfiniteAboveCusp` from a non-constant weight-zero form at every width above the cusp and the non-vanishing of the
spaces there. -/
theorem infiniteAboveCusp_of (h0 : ∀ lam : ℝ, 2 < lam → HasWeightZeroForm lam) (h1 : NonzeroAboveCusp) :
    InfiniteAboveCusp := fun lam k hlam hk γ hγ =>
  not_finite_of_weightZero (h0 lam hlam) (h1 lam k hlam hk γ hγ)

/-- At even widths and half-integral weights the weight-zero form alone is needed. -/
theorem not_finite_even_of_weightZero {n m : ℕ} (h0 : HasWeightZeroForm (n * 2)) :
    ¬ Module.Finite ℂ (heckeSpace (n * 2) (m * (1 / 2)) 1) :=
  not_finite_of_weightZero h0 (heckeSpace_even_ne_bot n m)

/-- At width one there is no non-constant weight-zero form. -/
theorem not_hasWeightZeroForm_one : ¬ HasWeightZeroForm 1 := by
  rintro ⟨h, hh, hnc⟩
  have hh' : IsHeckeForm 1 ((0 : ℕ) : ℝ) (levelOneSign 0) h := by
    simpa [levelOneSign] using hh
  obtain ⟨F, hF⟩ := exists_modularForm_of_isHeckeForm (k := 0) ⟨0, rfl⟩ hh'
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const F
  exact hnc ⟨c, fun τ => by rw [← hF, hc]; rfl⟩

end RH.HeckeDimension
