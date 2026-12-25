-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/Dim8/MagicFunction/a/Basic.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Copyright (c) 2025 Sidharth Hariharan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sidharth Hariharan

M4R File
-/

-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.EisensteinBase  -- PORT: was `public import SpherePacking.ModularForms.EisensteinBase`
import Vendor.Whole.Dec14.LeechLattice.SP.MagicFunction.IntegralParametrisations  -- PORT: was `public import SpherePacking.MagicFunction.IntegralParametrisations`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Integral representation of the magic function `a`

We define the complex integrands and real reparametrizations used to build the scalar integrals
`I₁'`, ..., `I₆'` and their radial versions on `V = EuclideanSpace ℝ (Fin 8)`. The resulting sum
is the function `a`.

## Main definitions
* `MagicFunction.a.RealIntegrals.a'` and `MagicFunction.a.RadialFunctions.a`

## Main statements
* `MagicFunction.a.RadialFunctions.a_eq`
-/


local notation "V" => EuclideanSpace ℝ (Fin 8)

open scoped UpperHalfPlane _root_.UpperHalfPlane  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open Set Complex Real MagicFunction.Parametrisations _root_.Set _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

noncomputable section

variable (r : ℝ)

namespace MagicFunction.a.ComplexIntegrands

/-- The first complex integrand used to define the magic function `a`.

The prime indicates this is a complex-variable integrand, before reparametrizing to `Φ₁`. -/
def Φ₁' : ℂ → ℂ := fun z ↦  -- PORT: dropped `@[expose]`, dropped `public`
  φ₀'' (-1 / (z + 1)) * (z + 1) ^ 2 * cexp (π * I * r * (z : ℂ))

/-- A copy of `Φ₁'` used for uniform indexing.

The prime indicates this is a complex-variable integrand, before reparametrizing to `Φ₂`. -/
def Φ₂' : ℂ → ℂ := Φ₁' r  -- PORT: dropped `@[expose]`, dropped `public`

/-- The third complex integrand used to define the magic function `a`.

The prime indicates this is a complex-variable integrand, before reparametrizing to `Φ₃`. -/
def Φ₃' : ℂ → ℂ := fun z ↦  -- PORT: dropped `@[expose]`, dropped `public`
  φ₀'' (-1 / (z - 1)) * (z - 1) ^ 2 * cexp (π * I * r * (z : ℂ))

/-- A copy of `Φ₃'` used for uniform indexing.

The prime indicates this is a complex-variable integrand, before reparametrizing to `Φ₄`. -/
def Φ₄' : ℂ → ℂ := Φ₃' r  -- PORT: dropped `@[expose]`, dropped `public`

/-- The fifth complex integrand used to define the magic function `a`.

The prime indicates this is a complex-variable integrand, before reparametrizing to `Φ₅`. -/
def Φ₅' : ℂ → ℂ := fun z ↦  -- PORT: dropped `@[expose]`, dropped `public`
  φ₀'' (-1 / z) * z ^ 2 * cexp (π * I * r * (z : ℂ))

/-- The sixth complex integrand used to define the magic function `a`.

The prime indicates this is a complex-variable integrand, before reparametrizing to `Φ₆`. -/
def Φ₆' : ℂ → ℂ := fun z ↦  -- PORT: dropped `@[expose]`, dropped `public`
  φ₀'' (z) * cexp (π * I * r * (z : ℂ))

end MagicFunction.a.ComplexIntegrands

namespace MagicFunction.a.RealIntegrands

open MagicFunction.a.ComplexIntegrands

/-- The first real-variable integrand, obtained from `Φ₁'` by the parametrization `z₁'`. -/
def Φ₁ : ℝ → ℂ := fun t ↦ I * Φ₁' r (z₁' t)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The second real-variable integrand, obtained from `Φ₂'` by the parametrization `z₂'`. -/
def Φ₂ : ℝ → ℂ := fun t ↦ Φ₂' r (z₂' t)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The third real-variable integrand, obtained from `Φ₃'` by the parametrization `z₃'`. -/
def Φ₃ : ℝ → ℂ := fun t ↦ I * Φ₃' r (z₃' t)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The fourth real-variable integrand, obtained from `Φ₄'` by the parametrization `z₄'`. -/
def Φ₄ : ℝ → ℂ := fun t ↦ -1 * Φ₄' r (z₄' t)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The fifth real-variable integrand, obtained from `Φ₅'` by the parametrization `z₅'`. -/
def Φ₅ : ℝ → ℂ := fun t ↦ I * Φ₅' r (z₅' t)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The sixth real-variable integrand, obtained from `Φ₆'` by the parametrization `z₆'`. -/
def Φ₆ : ℝ → ℂ := fun t ↦ I * Φ₆' r (z₆' t)  -- PORT: dropped `@[expose]`, dropped `public`

section Def

-- We write some API that allows us to express the `(Φᵢ r)` as functions when needed.

/-- Unfolding lemma for `Φ₁`. -/
lemma Φ₁_def : Φ₁ r = fun t ↦ I * Φ₁' r (z₁' t) :=  -- PORT: dropped `public`
  rfl

/-- Unfolding lemma for `Φ₂`. -/
lemma Φ₂_def : Φ₂ r = fun t ↦ Φ₂' r (z₂' t) :=  -- PORT: dropped `public`
  rfl

/-- Unfolding lemma for `Φ₃`. -/
lemma Φ₃_def : Φ₃ r = fun t ↦ I * Φ₃' r (z₃' t) :=  -- PORT: dropped `public`
  rfl

/-- Unfolding lemma for `Φ₄`. -/
lemma Φ₄_def : Φ₄ r = fun t ↦ -1 * Φ₄' r (z₄' t) :=  -- PORT: dropped `public`
  rfl

/-- Unfolding lemma for `Φ₅`. -/
lemma Φ₅_def : Φ₅ r = fun t ↦ I * Φ₅' r (z₅' t) :=  -- PORT: dropped `public`
  rfl

/-- Unfolding lemma for `Φ₆`. -/
lemma Φ₆_def : Φ₆ r = fun t ↦ I * Φ₆' r (z₆' t) :=  -- PORT: dropped `public`
  rfl

end Def

end MagicFunction.a.RealIntegrands
namespace MagicFunction.a.RealIntegrals

open MagicFunction.a.RealIntegrands

/-- The first scalar integral entering the definition of `a'`.

The prime indicates the input is the scalar parameter `r`, before radializing to `I₁`. -/
def I₁' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₁ x t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The second scalar integral entering the definition of `a'`.

The prime indicates the input is the scalar parameter `r`, before radializing to `I₂`. -/
def I₂' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₂ x t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The third scalar integral entering the definition of `a'`.

The prime indicates the input is the scalar parameter `r`, before radializing to `I₃`. -/
def I₃' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₃ x t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The fourth scalar integral entering the definition of `a'`.

The prime indicates the input is the scalar parameter `r`, before radializing to `I₄`. -/
def I₄' : ℝ → ℂ := fun x ↦ ∫ t in (0 : ℝ)..1, Φ₄ x t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The fifth scalar integral entering the definition of `a'`.

The prime indicates the input is the scalar parameter `r`, before radializing to `I₅`. -/
def I₅' : ℝ → ℂ := fun x ↦ -2 * ∫ t in (0 : ℝ)..1, Φ₅ x t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The sixth scalar integral entering the definition of `a'`.

The prime indicates the input is the scalar parameter `r`, before radializing to `I₆`. -/
def I₆' : ℝ → ℂ := fun x ↦ 2 * ∫ t in Ici (1 : ℝ), Φ₆ x t  -- PORT: dropped `@[expose]`, dropped `public`

/-- The scalar version of the magic function `a`, defined as the sum of `I₁'`, ..., `I₆'`.

The prime indicates the input is the scalar parameter `r`, before radializing to `a`. -/
def a' : ℝ → ℂ := fun x ↦ I₁' x + I₂' x + I₃' x + I₄' x + I₅' x + I₆' x  -- PORT: dropped `@[expose]`, dropped `public`

end MagicFunction.a.RealIntegrals
open MagicFunction.a.RealIntegrals

namespace MagicFunction.a.RadialFunctions

/-- The radial function on `V` induced by `I₁'` via `r = ‖x‖ ^ 2`. -/
def I₁ : V → ℂ := fun x ↦ I₁' (‖x‖ ^ 2)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The radial function on `V` induced by `I₂'` via `r = ‖x‖ ^ 2`. -/
def I₂ : V → ℂ := fun x ↦ I₂' (‖x‖ ^ 2)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The radial function on `V` induced by `I₃'` via `r = ‖x‖ ^ 2`. -/
def I₃ : V → ℂ := fun x ↦ I₃' (‖x‖ ^ 2)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The radial function on `V` induced by `I₄'` via `r = ‖x‖ ^ 2`. -/
def I₄ : V → ℂ := fun x ↦ I₄' (‖x‖ ^ 2)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The radial function on `V` induced by `I₅'` via `r = ‖x‖ ^ 2`. -/
def I₅ : V → ℂ := fun x ↦ I₅' (‖x‖ ^ 2)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The radial function on `V` induced by `I₆'` via `r = ‖x‖ ^ 2`. -/
def I₆ : V → ℂ := fun x ↦ I₆' (‖x‖ ^ 2)  -- PORT: dropped `@[expose]`, dropped `public`

/-- The magic function `a` as a radial function on `V`. -/
def a : V → ℂ := fun x ↦ a' (‖x‖ ^ 2)  -- PORT: dropped `@[expose]`, dropped `public`

open intervalIntegral

section Eq

open MagicFunction.a.ComplexIntegrands MagicFunction.a.RealIntegrands

/-- Unfolding lemma expressing `a` as the sum of the six radial integrals `I₁`, ..., `I₆`. -/
lemma a_eq (x : V) : a x = I₁ x + I₂ x + I₃ x + I₄ x + I₅ x + I₆ x := rfl  -- PORT: dropped `public`

/-- Unfolding lemma for `I₁` in terms of `I₁'`. -/
lemma I₁_eq (x : V) : I₁ x = I₁' (‖x‖ ^ 2) := rfl  -- PORT: dropped `public`

/-- Unfolding lemma for `I₂` in terms of `I₂'`. -/
lemma I₂_eq (x : V) : I₂ x = I₂' (‖x‖ ^ 2) := rfl  -- PORT: dropped `public`

/-- Unfolding lemma for `I₃` in terms of `I₃'`. -/
lemma I₃_eq (x : V) : I₃ x = I₃' (‖x‖ ^ 2) := rfl  -- PORT: dropped `public`

/-- Unfolding lemma for `I₄` in terms of `I₄'`. -/
lemma I₄_eq (x : V) : I₄ x = I₄' (‖x‖ ^ 2) := rfl  -- PORT: dropped `public`

/-- Unfolding lemma for `I₅` in terms of `I₅'`. -/
lemma I₅_eq (x : V) : I₅ x = I₅' (‖x‖ ^ 2) := rfl  -- PORT: dropped `public`

/-- Unfolding lemma for `I₆` in terms of `I₆'`. -/
lemma I₆_eq (x : V) : I₆ x = I₆' (‖x‖ ^ 2) := rfl  -- PORT: dropped `public`

/-- An explicit integral expression for `I₁'` after rewriting `Φ₁` and the parametrization `z₁'`. -/
lemma I₁'_eq (r : ℝ) : I₁' r = ∫ t in (0 : ℝ)..1, -I  -- PORT: dropped `public`
    * φ₀'' (-1 / (I * t))
    * t ^ 2
    * cexp (-π * I * r)
    * cexp (-π * r * t) := by
  simp only [I₁', Φ₁, Φ₁']
  apply integral_congr
  simp only [EqOn, zero_le_one, uIcc_of_le, mem_Icc, neg_mul, and_imp]
  intro t ht₀ ht₁
  simp only [z₁'_eq_of_mem (t := t) ⟨ht₀, ht₁⟩]
  calc
  _ = I * φ₀'' (-1 / (I * t)) * (I * t) ^ 2 * cexp (-π * r * (I + t)) := by
      conv_rhs => rw [mul_assoc, mul_assoc]
      conv_lhs => rw [mul_assoc]
      congr 2 <;> ring_nf
      rw [I_sq]
      ring_nf
  _ = I * φ₀'' (-1 / (I * t)) * (I * t) ^ 2 * cexp (-π * I * r) * cexp (-π * r * t) := by
      conv_rhs => rw [mul_assoc]
      rw [← Complex.exp_add]
      congr
      ring_nf
  _ = _ := by
      rw [mul_pow, I_sq]
      ring_nf

/-- Rewrite `I₁'` as an integral over `Ioc 0 1`. -/
lemma I₁'_eq_Ioc (r : ℝ) : I₁' r = ∫ (t : ℝ) in Ioc 0 1, -I  -- PORT: dropped `public`
    * φ₀'' (-1 / (I * t))
    * t ^ 2
    * cexp (-π * I * r)
    * cexp (-π * r * t) := by simp [I₁'_eq, intervalIntegral_eq_integral_uIoc]

/-- An explicit integral expression for `I₂'` after rewriting `Φ₂` and the parametrization `z₂'`. -/
lemma I₂'_eq (r : ℝ) : I₂' r = ∫ t in (0 : ℝ)..1,  -- PORT: dropped `public`
    φ₀'' (-1 / (t + I))
    * (t + I) ^ 2
    * cexp (-π * I * r)
    * cexp (π * I * r * t)
    * cexp (-π * r) := by
  simp only [I₂', Φ₂, Φ₂', Φ₁']
  apply integral_congr
  simp only [EqOn, zero_le_one, uIcc_of_le, mem_Icc, neg_mul, and_imp]
  intro t ht₀ ht₁
  simp only [z₂'_eq_of_mem (t := t) ⟨ht₀, ht₁⟩]
  calc
  _ = φ₀'' (-1 / (t + I)) * (t + I) ^ 2 * cexp (π * I * r * (-1 + t + I)) := by
      congr 2 <;> ring_nf
  _ = _ := by
      conv_rhs => rw [mul_assoc, mul_assoc]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr
      ring_nf
      rw [I_sq]
      ring_nf

/-- An explicit integral expression for `I₃'` after rewriting `Φ₃` and the parametrization `z₃'`. -/
lemma I₃'_eq (r : ℝ) : I₃' r = ∫ t in (0 : ℝ)..1, -I  -- PORT: dropped `public`
    * φ₀'' (-1 / (I * t))
    * t ^ 2
    * cexp (π * I * r)
    * cexp (-π * r * t) := by
  simp only [I₃', Φ₃, Φ₃']
  apply integral_congr
  simp only [EqOn, zero_le_one, uIcc_of_le, mem_Icc, neg_mul, and_imp]
  intro t ht₀ ht₁
  simp only [z₃'_eq_of_mem (t := t) ⟨ht₀, ht₁⟩]
  calc
  _ = I * φ₀'' (-1 / (I * t)) * (I * t) ^ 2 * cexp (-π * r * (-I + t)) := by
      conv_rhs => rw [mul_assoc, mul_assoc]
      conv_lhs => rw [mul_assoc]
      congr 2 <;> ring_nf
      rw [I_sq]
      ring_nf
  _ = I * φ₀'' (-1 / (I * t)) * (I * t) ^ 2 * cexp (π * I * r) * cexp (-π * r * t) := by
    conv_rhs => rw [mul_assoc]
    rw [← Complex.exp_add]
    congr
    ring_nf
  _ = _ := by
    rw [mul_pow, I_sq]
    ring_nf

/-- An explicit integral expression for `I₄'` after rewriting `Φ₄` and the parametrization `z₄'`. -/
lemma I₄'_eq (r : ℝ) : I₄' r = ∫ t in (0 : ℝ)..1, -1  -- PORT: dropped `public`
    * φ₀'' (-1 / (-t + I))
    * (-t + I) ^ 2
    * cexp (π * I * r)
    * cexp (-π * I * r * t)
    * cexp (-π * r) := by
  simp only [I₄', Φ₄, Φ₄', Φ₃']
  apply integral_congr
  simp only [EqOn, zero_le_one, uIcc_of_le, mem_Icc, neg_mul, and_imp]
  intro t ht₀ ht₁
  simp only [z₄'_eq_of_mem (t := t) ⟨ht₀, ht₁⟩]
  calc
  _ = -1 * φ₀'' (-1 / (-t + I)) * (-t + I) ^ 2 * cexp (π * I * r * (1 - t + I)) := by ring_nf
  _ = _ := by
      conv_rhs => rw [mul_assoc, mul_assoc]
      rw [← Complex.exp_add, ← Complex.exp_add]
      ring_nf
      rw [I_sq]
      ring_nf

/-- An explicit integral expression for `I₅'` after rewriting `Φ₅` and the parametrization `z₅'`. -/
lemma I₅'_eq (r : ℝ) : I₅' r = -2 * ∫ t in (0 : ℝ)..1, -I  -- PORT: dropped `public`
    * φ₀'' (-1 / (I * t))
    * t ^ 2
    * cexp (-π * r * t) := by
  simp only [I₅', Φ₅, Φ₅']; congr 1
  apply integral_congr
  simp only [EqOn, zero_le_one, uIcc_of_le, mem_Icc, neg_mul, and_imp]
  intro t ht₀ ht₁
  simp only [z₅'_eq_of_mem (t := t) ⟨ht₀, ht₁⟩]
  calc
  _ = I * φ₀'' (-1 / (I * t)) * (I * t) ^ 2 * cexp (-π * r * t) := by
      conv_rhs => rw [mul_assoc, mul_assoc]
      conv_lhs => rw [mul_assoc]
      congr 2
      ring_nf
      rw [I_sq]
      ring_nf
  _ = _ := by
    rw [mul_pow, I_sq]
    ring_nf

/-- Rewrite `I₅'` as an integral over `Ioc 0 1`. -/
lemma I₅'_eq_Ioc (r : ℝ) : I₅' r = -2 * ∫ (t : ℝ) in Ioc 0 1, -I  -- PORT: dropped `public`
    * φ₀'' (-1 / (I * t))
    * t ^ 2
    * cexp (-π * r * t) := by simp [I₅'_eq, intervalIntegral_eq_integral_uIoc]

/-- An explicit integral expression for `I₆'` after rewriting `Φ₆` and the parametrization `z₆'`. -/
lemma I₆'_eq (r : ℝ) : I₆' r = 2 * ∫ t in Ici (1 : ℝ), I  -- PORT: dropped `public`
    * φ₀'' (I * t)
    * cexp (-π * r * t) := by
  simp only [I₆', Φ₆, Φ₆']
  congr 1
  apply MeasureTheory.setIntegral_congr_fun (X := ℝ) (E := ℂ) (measurableSet_Ici)
  simp only [EqOn, neg_mul]
  intro t ht
  simp [z₆'_eq_of_mem ht]
  ring_nf
  simp [I_sq]

attribute [simp]
  MagicFunction.a.RealIntegrands.Φ₁_def
  MagicFunction.a.RealIntegrands.Φ₂_def
  MagicFunction.a.RealIntegrands.Φ₃_def
  MagicFunction.a.RealIntegrands.Φ₄_def
  MagicFunction.a.RealIntegrands.Φ₅_def
  MagicFunction.a.RealIntegrands.Φ₆_def
  MagicFunction.a.RadialFunctions.a_eq
  MagicFunction.a.RadialFunctions.I₁_eq
  MagicFunction.a.RadialFunctions.I₂_eq
  MagicFunction.a.RadialFunctions.I₃_eq
  MagicFunction.a.RadialFunctions.I₄_eq
  MagicFunction.a.RadialFunctions.I₅_eq
  MagicFunction.a.RadialFunctions.I₆_eq

end MagicFunction.a.RadialFunctions.Eq

end

end SPPort  -- PORT: see the namespace line
