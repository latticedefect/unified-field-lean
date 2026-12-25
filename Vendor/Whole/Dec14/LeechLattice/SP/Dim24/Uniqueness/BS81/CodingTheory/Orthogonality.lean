-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/Orthogonality.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.CodingTheory.Defs  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.Defs`
import Mathlib.Algebra.BigOperators.Group.Finset.Basic  -- PORT: was `public import Mathlib.Algebra.BigOperators.Group.Finset.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Dot product and orthogonality for binary words

We keep this file small: only the definitions and basic bilinearity lemmas needed for the Golay/Witt
uniqueness development.
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.CodingTheory
noncomputable section

open scoped BigOperators

/-- The dot product on binary words over `ZMod 2`. -/
def dot {n : ℕ} (x y : BinWord n) : ZMod 2 :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∑ i : Fin n, x i * y i

/-- `dot 0 y = 0`. -/
@[simp] lemma dot_zero_left {n : ℕ} (y : BinWord n) : dot 0 y = 0 := by  -- PORT: dropped `public`
  simp [dot]

/-- `dot x 0 = 0`. -/
@[simp] lemma dot_zero_right {n : ℕ} (x : BinWord n) : dot x 0 = 0 := by  -- PORT: dropped `public`
  simp [dot]

/-- Additivity of `dot` in the left argument. -/
lemma dot_add_left {n : ℕ} (x₁ x₂ y : BinWord n) :  -- PORT: dropped `public`
    dot (x₁ + x₂) y = dot x₁ y + dot x₂ y := by
  simp [dot, add_mul, Finset.sum_add_distrib]

/-- Additivity of `dot` in the right argument. -/
lemma dot_add_right {n : ℕ} (x y₁ y₂ : BinWord n) :  -- PORT: dropped `public`
    dot x (y₁ + y₂) = dot x y₁ + dot x y₂ := by
  simp [dot, mul_add, Finset.sum_add_distrib]

/-- A code is self-orthogonal if all pairs of codewords have dot product `0`. -/
def IsSelfOrthogonal {n : ℕ} (C : Code n) : Prop :=  -- PORT: dropped `@[expose]`, dropped `public`
  ∀ ⦃x y : BinWord n⦄, x ∈ C → y ∈ C → dot x y = 0

end

end SpherePacking.Dim24.Uniqueness.BS81.CodingTheory

end SPPort  -- PORT: see the namespace line
