-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ModularForms/QExpansionLemmas/QExpansionAlgebra.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.QExpansionLemmas.LimitsAtInfinity  -- PORT: was `import SpherePacking.ModularForms.QExpansionLemmas.LimitsAtInfinity`

import Mathlib.Analysis.CStarAlgebra.Classes  -- PORT: was `public import Mathlib.Analysis.CStarAlgebra.Classes`
import Mathlib.Data.Real.StarOrdered  -- PORT: was `public import Mathlib.Data.Real.StarOrdered`
import Mathlib.NumberTheory.ModularForms.Cusps  -- PORT: was `public import Mathlib.NumberTheory.ModularForms.Cusps`
import Mathlib.NumberTheory.ModularForms.QExpansion  -- PORT: was `public import Mathlib.NumberTheory.ModularForms.QExpansion`
import Mathlib.Order.CompletePartialOrder  -- PORT: was `public import Mathlib.Order.CompletePartialOrder`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Algebra of `qExpansion`

This file records basic algebraic properties of `qExpansion`, mostly for comparing `qExpansion`s of
functions that are definitionally equal and for interacting with subtraction, scalar multiplication
and powers.

## Main statements
* `qExpansion_ext2`
* `qExpansion_sub1`
* `qExpansion_smul2`
* `qExpansion_pow`
-/
open scoped Interval Real NNReal ENNReal Topology BigOperators Nat MatrixGroups CongruenceSubgroup _root_.ENNReal  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

open UpperHalfPlane TopologicalSpace Set MeasureTheory intervalIntegral Metric Filter Function Complex MatrixGroups SlashInvariantFormClass ModularFormClass _root_.UpperHalfPlane _root_.Set _root_.Filter _root_.Function _root_.Complex  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)
open _root_.ModularForm  -- PORT: was `open ModularForm hiding E₄ E₆`; the hidden names are not imported by this file, and Mathlib's `ModularForm` is `_root_.ModularForm` inside `SPPort`
variable {k : ℤ} {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup SL(2, ℤ)} (n : ℕ) (f : F)

lemma cuspFunction_congr_funLike
    {α β : Type*} [FunLike α ℍ ℂ] [FunLike β ℍ ℂ] (h : ℝ) (f : α) (g : β) (hf : ⇑f = ⇑g) :
    cuspFunction h f = cuspFunction h g := by
  rw [hf]

/-- If two `FunLike` objects have the same underlying function, then their `qExpansion`s agree. -/
lemma qExpansion_ext2 {α β : Type*} [FunLike α ℍ ℂ] [FunLike β ℍ ℂ] (f : α) (g : β)  -- PORT: dropped `public`
    (h : ⇑f = ⇑g) :
    qExpansion 1 f = qExpansion 1 g := by
  rw [h]

/-- On `Γ(1)`, `qExpansion` commutes with subtraction. -/
lemma qExpansion_sub1 {a b : ℤ} (f : ModularForm Γ(1) a) (g : ModularForm Γ(1) b) :  -- PORT: dropped `public`
    qExpansion 1 (f - g) = qExpansion 1 f - qExpansion 1 g := by
  simpa using!
    (ModularForm.qExpansion_sub (h := (1 : ℝ)) (by norm_num)
      (by simp [CongruenceSubgroup.strictPeriods_Gamma]) f g)

/-- `qExpansion` commutes with scalar multiplication. -/
lemma qExpansion_smul2 (a : ℂ) (f : ModularForm Γ(n) k) [hn : NeZero n] :  -- PORT: dropped `public`
    a • qExpansion n f = qExpansion n (a • f) := by
  simpa using!
    (ModularForm.qExpansion_smul (h := (n : ℝ)) (Nat.cast_pos.mpr (NeZero.pos n))
      (by
        simp [CongruenceSubgroup.strictPeriods_Gamma]) a f).symm

/-- The `qExpansion` of a power agrees with the power of the `qExpansion`. -/
lemma qExpansion_pow (f : ModularForm Γ(1) k) (n : ℕ) :  -- PORT: dropped `public`
    qExpansion 1 ((((DirectSum.of (ModularForm Γ(1)) k) f) ^ n) (n * k)) =
      (qExpansion 1 f) ^ n := by
  simpa using!
    (ModularForm.qExpansion_of_pow (h := (1 : ℝ)) (k := k) (by norm_num)
      (by simp [CongruenceSubgroup.strictPeriods_Gamma]) f n)

end SPPort  -- PORT: see the namespace line
