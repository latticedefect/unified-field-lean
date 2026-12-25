-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/a/Integrability/ComplexIntegrands.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan
-/

-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim8.MagicFunction.a.Basic  -- PORT: was `public import SpherePacking.Dim8.MagicFunction.a.Basic`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.FG.Basic  -- PORT: was `public import SpherePacking.ModularForms.FG.Basic`

import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold  -- PORT: was `public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold`
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.Derivative  -- PORT: was `import SpherePacking.ModularForms.Derivative`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Holomorphy of the complex integrands

This file proves that the complex integrands used in the definition of the auxiliary integrals
`I₁'`-`I₆'` are holomorphic on the upper half-plane set `upperHalfPlaneSet`.

## Main statements
* `φ₀''_holo`, `φ₂''_holo`
* `Φ₁'_holo`, `Φ₃'_holo`, `Φ₅'_holo`, `Φ₆'_holo`
* `Φ₁'_contDiffOn_ℂ`, `Φ₃'_contDiffOn_ℂ`, `Φ₅'_contDiffOn_ℂ`, `Φ₆'_contDiffOn_ℂ`
* `Φ₁'_contDiffOn`, `Φ₃'_contDiffOn`, `Φ₅'_contDiffOn`, `Φ₆'_contDiffOn`
-/

open scoped Function Manifold _root_.Function  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open MagicFunction.Parametrisations MagicFunction.a.RealIntegrals MagicFunction.a.RadialFunctions MagicFunction.a.ComplexIntegrands MagicFunction.a.RealIntegrands

open Complex Real Set Filter intervalIntegral ContDiff UpperHalfPlane _root_.Complex _root_.Set _root_.Filter _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

local notation "ℍ₀" => upperHalfPlaneSet

local notation "Holo(" f ")" => DifferentiableOn ℂ f ℍ₀

local notation "MDiff(" f ")" => MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f ℍ₀

section Helpers

namespace UpperHalfPlane
open _root_.UpperHalfPlane  -- PORT: inside `SPPort.<name>` the root namespace's names and notation are not in scope; open them

theorem range_upperHalfPlane_coe : range UpperHalfPlane.coe = ℍ₀ := range_coe

theorem zero_not_mem_upperHalfPlaneSet : (0 : ℂ) ∉ ℍ₀ := by simp

end UpperHalfPlane

end Helpers

namespace MagicFunction.a.ComplexIntegrands

variable {r : ℝ} (hr : r ≥ 0)

private theorem differentiableOn_Delta_ofComplex :
    DifferentiableOn ℂ ((Δ : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) ℍ₀ := by
  refine (UpperHalfPlane.mdifferentiable_iff (f := (Δ : ℍ → ℂ))).1 ?_
  simpa [Delta_apply] using!
    (Delta.holo' :
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z => (Delta z : ℂ)))

private theorem Delta_ofComplex_ne_zero : ∀ z ∈ ℍ₀, Δ (UpperHalfPlane.ofComplex z) ≠ 0 := by
  intro z hz
  simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hz] using
    Δ_ne_zero (UpperHalfPlane.ofComplex z)

section Holo_Lemmas

private lemma differentiableOn_E₂_E₄_E₆_Delta :
    DifferentiableOn ℂ (E₂ ∘ UpperHalfPlane.ofComplex) ℍ₀ ∧
      DifferentiableOn ℂ ((E₄ : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) ℍ₀ ∧
        DifferentiableOn ℂ ((E₆ : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) ℍ₀ ∧
          DifferentiableOn ℂ ((Δ : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) ℍ₀ := by
  refine ⟨(mdifferentiable_iff (f := E₂)).1 E₂_holo', ?_⟩
  refine ⟨(mdifferentiable_iff (f := (E₄ : ℍ → ℂ))).1 E₄.holo', ?_⟩
  exact ⟨(mdifferentiable_iff (f := (E₆ : ℍ → ℂ))).1 E₆.holo', differentiableOn_Delta_ofComplex⟩

private lemma mapsTo_smulAux' (g : GL (Fin 2) ℝ) : MapsTo (UpperHalfPlane.smulAux' g) ℍ₀ ℍ₀ := by
  intro z hz
  simpa [upperHalfPlaneSet, UpperHalfPlane.smulAux] using
    (UpperHalfPlane.smulAux g ⟨z, by simpa [upperHalfPlaneSet] using hz⟩).2

/-! # Complex Differentiability -/

/-- `φ₀''` is holomorphic on `upperHalfPlaneSet`. -/
theorem φ₀''_holo : Holo(φ₀'') := by  -- PORT: dropped `public`
  have hF := UpperHalfPlane.mdifferentiable_iff.mp F_holo
  have hΔ := UpperHalfPlane.mdifferentiable_iff.mp Delta.holo'
  have h_eq :
    EqOn φ₀'' (fun z => (F ∘ UpperHalfPlane.ofComplex) z / (Δ ∘ UpperHalfPlane.ofComplex) z)
      ℍ₀ := fun z hz => by simp [φ₀''_def hz, F, φ₀, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  refine DifferentiableOn.congr ?_ h_eq
  exact hF.div hΔ fun z hz => by
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz, Δ_ne_zero]

/-- `φ₂''` is holomorphic on `upperHalfPlaneSet`. -/
theorem φ₂''_holo : Holo(φ₂'') := by  -- PORT: dropped `public`
  -- As for `φ₀''_holo`, work on `upperHalfPlaneSet` and transfer from the composite with
  -- `UpperHalfPlane.ofComplex`.
  rcases differentiableOn_E₂_E₄_E₆_Delta with ⟨hE₂, hE₄, hE₆, hΔ⟩
  have hNum :
      DifferentiableOn ℂ
        (fun z : ℂ =>
          (E₄ (UpperHalfPlane.ofComplex z)) *
            ((E₂ (UpperHalfPlane.ofComplex z)) * (E₄ (UpperHalfPlane.ofComplex z)) -
                E₆ (UpperHalfPlane.ofComplex z)))
        ℍ₀ :=
    hE₄.mul ((hE₂.mul hE₄).sub hE₆)
  have hQuot := hNum.div hΔ Delta_ofComplex_ne_zero
  refine hQuot.congr fun z hz => ?_
  have hz' : 0 < z.im := by simpa [upperHalfPlaneSet] using hz
  simp [φ₂'', φ₂', hz', UpperHalfPlane.ofComplex_apply_of_im_pos hz']

/-- The integrand `Φ₁' r` is holomorphic on `upperHalfPlaneSet`. -/
theorem Φ₁'_holo : Holo(Φ₁' r) := by  -- PORT: dropped `public`
  refine DifferentiableOn.mul ?_ ((Complex.differentiable_exp.comp <| (differentiable_const _).mul
      differentiable_fun_id).differentiableOn)
  refine DifferentiableOn.mul ?_ <| (differentiable_fun_id.differentiableOn.add_const 1).pow 2
  apply φ₀''_holo.comp
  · apply (differentiableOn_const (-1)).div
    · exact differentiableOn_id.add_const 1
    · intro z hz h0
      exact (ne_of_gt hz) (by simpa using congrArg Complex.im h0)
  · let g : GL (Fin 2) ℝ := Units.mk (!![0, -1; 1, 1]) (!![1, 1; -1, 0])
      (by simp [Matrix.one_fin_two]) (by simp [Matrix.one_fin_two])
    have : ∀ z ∈ ℍ₀, UpperHalfPlane.smulAux' g z = -1 / (z + 1) := fun _ _ ↦ by
      simp [smulAux', g, num, denom, σ]
    exact MapsTo.congr (mapsTo_smulAux' g) this

/-- The integrand `Φ₁' r` is smooth as a complex function on `upperHalfPlaneSet`. -/
theorem Φ₁'_contDiffOn_ℂ :  -- PORT: dropped `public`
    ContDiffOn ℂ ∞ (Φ₁' r) ℍ₀ :=
  Φ₁'_holo.contDiffOn isOpen_upperHalfPlaneSet

theorem Φ₂'_holo : Holo(Φ₂' r) := Φ₁'_holo

theorem Φ₂'_contDiffOn_ℂ : ContDiffOn ℂ ∞ (Φ₂' r) ℍ₀ := Φ₁'_contDiffOn_ℂ

/-- The integrand `Φ₃' r` is holomorphic on `upperHalfPlaneSet`. -/
theorem Φ₃'_holo : Holo(Φ₃' r) := by  -- PORT: dropped `public`
  refine DifferentiableOn.mul ?_ ((Complex.differentiable_exp.comp <| (differentiable_const _).mul
      differentiable_fun_id).differentiableOn)
  refine DifferentiableOn.mul ?_ <| (differentiable_fun_id.differentiableOn.sub_const 1).pow 2
  apply φ₀''_holo.comp
  · apply (differentiableOn_const (-1)).div
    · exact differentiableOn_id.sub_const 1
    · intro z hz h0
      exact (ne_of_gt hz) (by simpa using congrArg Complex.im h0)
  · let g : GL (Fin 2) ℝ := Units.mk (!![0, -1; 1, -1]) (!![-1, 1; -1, 0])
      (by simp [Matrix.one_fin_two]) (by simp [Matrix.one_fin_two])
    have : ∀ z ∈ ℍ₀, UpperHalfPlane.smulAux' g z = -1 / (z - 1) := fun _ _ ↦ by
      simp [smulAux', g, num, denom, σ, ← sub_eq_add_neg]
    exact MapsTo.congr (mapsTo_smulAux' g) this

/-- The integrand `Φ₃' r` is smooth as a complex function on `upperHalfPlaneSet`. -/
theorem Φ₃'_contDiffOn_ℂ :  -- PORT: dropped `public`
    ContDiffOn ℂ ∞ (Φ₃' r) ℍ₀ :=
  Φ₃'_holo.contDiffOn isOpen_upperHalfPlaneSet

theorem Φ₄'_holo : Holo(Φ₄' r) := Φ₃'_holo

theorem Φ₄'_contDiffOn_ℂ : ContDiffOn ℂ ∞ (Φ₄' r) ℍ₀ := Φ₃'_contDiffOn_ℂ

/-- The integrand `Φ₅' r` is holomorphic on `upperHalfPlaneSet`. -/
theorem Φ₅'_holo : Holo(Φ₅' r) := by  -- PORT: dropped `public`
  refine DifferentiableOn.mul ?_ ((Complex.differentiable_exp.comp <| (differentiable_const _).mul
      differentiable_fun_id).differentiableOn)
  refine DifferentiableOn.mul ?_ <| differentiableOn_pow 2
  apply φ₀''_holo.comp
  · apply (differentiableOn_const (-1)).div differentiableOn_id
    intro _ hz
    exact ne_of_mem_of_not_mem hz <| UpperHalfPlane.zero_not_mem_upperHalfPlaneSet  -- PORT: qualified; the file's `open UpperHalfPlane` comes before `SPPort.UpperHalfPlane` exists
  · let g : GL (Fin 2) ℝ := Units.mk (!![0, -1; 1, 0]) (!![0, 1; -1, 0])
      (by simp [Matrix.one_fin_two]) (by simp [Matrix.one_fin_two])
    have : ∀ z ∈ ℍ₀, UpperHalfPlane.smulAux' g z = -1 / z := fun _ _ ↦ by
      simp [smulAux', g, num, denom, σ, ← sub_eq_add_neg]
    exact MapsTo.congr (mapsTo_smulAux' g) this

/-- The integrand `Φ₅' r` is smooth as a complex function on `upperHalfPlaneSet`. -/
theorem Φ₅'_contDiffOn_ℂ :  -- PORT: dropped `public`
    ContDiffOn ℂ ∞ (Φ₅' r) ℍ₀ :=
  Φ₅'_holo.contDiffOn isOpen_upperHalfPlaneSet

/-- The integrand `Φ₆' r` is holomorphic on `upperHalfPlaneSet`. -/
theorem Φ₆'_holo : Holo(Φ₆' r) := by  -- PORT: dropped `public`
  have hExp : DifferentiableOn ℂ (fun z : ℂ => cexp (π * (Complex.I : ℂ) * r * z)) ℍ₀ := by fun_prop
  simpa [Φ₆'] using! φ₀''_holo.mul hExp

/-- The integrand `Φ₆' r` is smooth as a complex function on `upperHalfPlaneSet`. -/
theorem Φ₆'_contDiffOn_ℂ :  -- PORT: dropped `public`
    ContDiffOn ℂ ∞ (Φ₆' r) ℍ₀ :=
  Φ₆'_holo.contDiffOn isOpen_upperHalfPlaneSet

end Holo_Lemmas

section ContDiffOn_Real

/-! ## Real differentiability -/

/-- The integrand `Φ₁' r` is smooth as a real function on `upperHalfPlaneSet`. -/
theorem Φ₁'_contDiffOn : ContDiffOn ℝ ∞ (Φ₁' r) ℍ₀ :=  -- PORT: dropped `public`
  (Φ₁'_contDiffOn_ℂ (r := r)).restrict_scalars ℝ

theorem Φ₂'_contDiffOn : ContDiffOn ℝ ∞ (Φ₂' r) ℍ₀ := Φ₂'_contDiffOn_ℂ.restrict_scalars ℝ

/-- The integrand `Φ₃' r` is smooth as a real function on `upperHalfPlaneSet`. -/
theorem Φ₃'_contDiffOn : ContDiffOn ℝ ∞ (Φ₃' r) ℍ₀ :=  -- PORT: dropped `public`
  (Φ₃'_contDiffOn_ℂ (r := r)).restrict_scalars ℝ

theorem Φ₄'_contDiffOn : ContDiffOn ℝ ∞ (Φ₄' r) ℍ₀ := Φ₄'_contDiffOn_ℂ.restrict_scalars ℝ  -- PORT: dropped `public`

/-- The integrand `Φ₅' r` is smooth as a real function on `upperHalfPlaneSet`. -/
theorem Φ₅'_contDiffOn : ContDiffOn ℝ ∞ (Φ₅' r) ℍ₀ := Φ₅'_contDiffOn_ℂ.restrict_scalars ℝ  -- PORT: dropped `public`

/-- The integrand `Φ₆' r` is smooth as a real function on `upperHalfPlaneSet`. -/
theorem Φ₆'_contDiffOn : ContDiffOn ℝ ∞ (Φ₆' r) ℍ₀ :=  -- PORT: dropped `public`
  (Φ₆'_contDiffOn_ℂ (r := r)).restrict_scalars ℝ

end MagicFunction.a.ComplexIntegrands.ContDiffOn_Real

end SPPort  -- PORT: see the namespace line

namespace UpperHalfPlane  -- PORT: aliases for dot notation on the port's extensions of `UpperHalfPlane`
export SPPort.UpperHalfPlane (range_upperHalfPlane_coe zero_not_mem_upperHalfPlaneSet)
end UpperHalfPlane
