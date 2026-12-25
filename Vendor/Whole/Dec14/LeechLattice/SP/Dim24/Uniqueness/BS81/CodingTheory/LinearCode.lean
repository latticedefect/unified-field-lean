-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/LinearCode.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.Defs  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.GolayBounds  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayBounds`
import Mathlib.Algebra.Module.Pi  -- PORT: was `public import Mathlib.Algebra.Module.Pi`
import Mathlib.Algebra.Module.Submodule.Basic  -- PORT: was `public import Mathlib.Algebra.Module.Submodule.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Linear codes as submodules

This file turns a project-local `IsLinearCode` hypothesis (closure under `0` and `+`) into a
Mathlib `Submodule` over `ZMod 2`, so that we can use standard submodule language.
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.LinearCode

noncomputable section

/-- The submodule associated to a project-local `IsLinearCode` hypothesis. -/
def submodule {n : ℕ} (C : Code n) (hC : IsLinearCode C) :  -- PORT: dropped `@[expose]`, dropped `public`
    Submodule (ZMod 2) (BinWord n) where
  carrier := C
  zero_mem' := hC.1
  add_mem' := by
    intro x y hx hy
    exact hC.2 x y hx hy
  smul_mem' := by
    intro a x hx
    rcases GolayBounds.zmod2_eq_zero_or_eq_one a with rfl | rfl
    · simpa using (show (0 : BinWord n) ∈ C from hC.1)
    · simpa using hx

/-- Membership in `submodule C hC` is definitionally the same as membership in `C`. -/
@[simp] lemma mem_submodule {n : ℕ} {C : Code n} {hC : IsLinearCode C} {x : BinWord n} :  -- PORT: dropped `public`
    x ∈ submodule (n := n) C hC ↔ x ∈ C := Iff.rfl

attribute [grind =] mem_submodule

end

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.LinearCode

end SPPort  -- PORT: see the namespace line
