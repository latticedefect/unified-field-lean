-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ModularForms/DimGenCongLevels/Basic.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.NumberTheory.ModularForms.NormTrace  -- PORT: was `public import Mathlib.NumberTheory.ModularForms.NormTrace`
import Mathlib.LinearAlgebra.FiniteDimensional.Basic  -- PORT: was `public import Mathlib.LinearAlgebra.FiniteDimensional.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Finite-dimensionality in small weights

This file records basic `FiniteDimensional` results for modular forms on finite-index subgroups of
`SL(2, ℤ)`, using Mathlib's `NormTrace` API.

## Main statements
* `finiteDimensional_modularForm_neg_weight`
* `finiteDimensional_modularForm_weight_zero`
-/

namespace SpherePacking.ModularForms

open scoped MatrixGroups
open UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open _root_.ModularForm hiding E₄ E₆  -- PORT: was `open ModularForm hiding E₄ E₆`; Mathlib's `ModularForm` is `_root_.ModularForm` inside `SPPort`
open ModularForm  -- PORT: and the port's own `ModularForm`

noncomputable section

private lemma isArithmetic_of_finiteIndex (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    (Γ : Subgroup (GL (Fin 2) ℝ)).IsArithmetic :=
  (Subgroup.isArithmetic_iff_finiteIndex (Γ := Γ)).2 inferInstance

/-- Modular forms of negative weight form a finite-dimensional vector space. -/
lemma finiteDimensional_modularForm_neg_weight (Γ : Subgroup SL(2, ℤ))  -- PORT: dropped `public`
    (hΓ : Subgroup.index Γ ≠ 0)
    (k : ℤ) (hk : k < 0) : FiniteDimensional ℂ (ModularForm Γ k) := by
  haveI : Γ.FiniteIndex := ⟨hΓ⟩
  haveI : (Γ : Subgroup (GL (Fin 2) ℝ)).IsArithmetic := isArithmetic_of_finiteIndex (Γ := Γ)
  have hz : ∀ f : ModularForm Γ k, f = 0 :=
    ModularForm.isZero_of_neg_weight (𝒢 := (Γ : Subgroup (GL (Fin 2) ℝ))) (k := k) hk
  haveI : Subsingleton (ModularForm Γ k) := ⟨fun f g => by simp [hz f, hz g]⟩
  refine (Module.finite_def).2 ?_
  have htop : (⊤ : Submodule ℂ (ModularForm Γ k)) = ⊥ := by ext f; simp [Subsingleton.elim f 0]
  simpa [htop] using (Submodule.fg_bot : (⊥ : Submodule ℂ (ModularForm Γ k)).FG)

/-- Modular forms of weight `0` are finite-dimensional (in fact, equivalent to `ℂ`). -/
lemma finiteDimensional_modularForm_weight_zero (Γ : Subgroup SL(2, ℤ))  -- PORT: dropped `public`
    (hΓ : Subgroup.index Γ ≠ 0) :
    FiniteDimensional ℂ (ModularForm Γ (0 : ℤ)) := by
  haveI : Γ.FiniteIndex := ⟨hΓ⟩
  haveI : (Γ : Subgroup (GL (Fin 2) ℝ)).IsArithmetic := isArithmetic_of_finiteIndex (Γ := Γ)
  let e : ModularForm Γ (0 : ℤ) ≃ₗ[ℂ] ℂ :=
  { toFun := fun f => f I
    invFun := fun c => ModularForm.const (Γ := (Γ : Subgroup (GL (Fin 2) ℝ))) c
    left_inv := by
      intro f
      obtain ⟨c, hc⟩ :=
        ModularForm.eq_const_of_weight_zero (𝒢 := (Γ : Subgroup (GL (Fin 2) ℝ))) f
      ext z; simp [hc]
    right_inv := by intro c; simp
    map_add' := by simp
    map_smul' := by simp }
  exact LinearEquiv.finiteDimensional e.symm

end

end SpherePacking.ModularForms

end SPPort  -- PORT: see the namespace line
