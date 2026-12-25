-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/Thm15/Dn/MinVec.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.InnerProductSpace.PiL2  -- PORT: was `public import Mathlib.Analysis.InnerProductSpace.PiL2`
import Mathlib.Algebra.Module.Submodule.Basic  -- PORT: was `public import Mathlib.Algebra.Module.Submodule.Basic`
import Mathlib.Data.Set.Finite.Basic  -- PORT: was `public import Mathlib.Data.Set.Finite.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Minimal vectors in the root lattice `Dₙ`

This file defines the set `minVecDn` of minimal vectors of the root lattice `Dₙ` and the lattice
`latticeDn` as their `ℤ`-span.

These are the basic objects used in the BS81 arguments that count and constrain vectors in `Dₙ`.

## Main definitions
* `minVecDn`
* `latticeDn`
-/

namespace SpherePacking.Dim24.Uniqueness.BS81.Thm15.Dn
noncomputable section

open scoped RealInnerProductSpace

variable (n : ℕ)

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- Standard basis vector in `ℝⁿ`. -/
def eStd (i : Fin n) : ℝⁿ :=  -- PORT: dropped `@[expose]`, dropped `public`
  EuclideanSpace.single i (1 : ℝ)

/-- Sign choices `{+1,-1}` as integers. -/
def Sign : Set ℤ := {z : ℤ | z = 1 ∨ z = -1}  -- PORT: dropped `@[expose]`, dropped `public`

lemma Sign_finite : (Sign).Finite := by
  simp [Sign, Set.setOf_or]

/-- Minimal vectors of `Dₙ`: the set `{ ±√2 e_i ± √2 e_j | i ≠ j }`. -/
def minVecDn : Set ℝⁿ :=  -- PORT: dropped `@[expose]`, dropped `public`
  {x : ℝⁿ |
    ∃ i j : Fin n,
      i ≠ j ∧
        ∃ s t : ℤ,
          s ∈ Sign ∧ t ∈ Sign ∧
            x =
              (Real.sqrt 2) • ((s : ℝ) • eStd (n := n) i) +
                (Real.sqrt 2) • ((t : ℝ) • eStd (n := n) j)}

/-- The root lattice `Dₙ` as the ℤ-span of its minimal vectors. -/
def latticeDn : Submodule ℤ ℝⁿ :=  -- PORT: dropped `public`
  Submodule.span ℤ (minVecDn (n := n))

end

end SpherePacking.Dim24.Uniqueness.BS81.Thm15.Dn

end SPPort  -- PORT: see the namespace line
