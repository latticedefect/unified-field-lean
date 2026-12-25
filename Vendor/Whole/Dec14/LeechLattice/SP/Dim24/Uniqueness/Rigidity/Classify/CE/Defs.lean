-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/Rigidity/Classify/CE/Defs.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Defs  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Defs  -- PORT: was `public import SpherePacking.Dim24.LeechLattice.Defs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Instances  -- PORT: was `import SpherePacking.Dim24.LeechLattice.Instances`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.LeechLattice.Norm  -- PORT: was `import SpherePacking.Dim24.LeechLattice.Norm`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Core definitions for the CE Section 8 route

This folder hosts the components of the uniqueness argument among periodic packings in `ℝ²⁴`
following Cohn-Elkies (2003), Section 8, as used in `dim_24.tex`.

This file contains only definitions (no theorems), so other modules can import it without
creating heavy dependencies.

## Main definitions
* `Uniqueness.RigidityClassify.CE.leechKissingVectors`
* `Uniqueness.RigidityClassify.CE.contactSet`
* `Uniqueness.RigidityClassify.CE.dualLatticeSet`
* `Uniqueness.RigidityClassify.CE.IsKissingConfiguration`
-/

namespace SpherePacking.Dim24.Uniqueness.RigidityClassify.CE

noncomputable section

open scoped RealInnerProductSpace

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/--
The Leech kissing configuration (vectors of norm `2`) as a set in `ℝ²⁴`.

This deliberately avoids depending on any min-shell API: it is just the subset of the Leech
lattice with Euclidean norm `2` (equivalently, squared norm `4`).
-/
  -- PORT: dropped `@[expose]`
def leechKissingVectors : Set ℝ²⁴ :=  -- PORT: dropped `public`
  {v : ℝ²⁴ | v ∈ (LeechLattice : Set ℝ²⁴) ∧ ‖v‖ = (2 : ℝ)}

/-- Contact vectors at a center `x0`: differences `(y - x0)` of norm `2`. -/
  -- PORT: dropped `@[expose]`
def contactSet (S : PeriodicSpherePacking 24) (x0 : S.centers) : Set ℝ²⁴ :=  -- PORT: dropped `public`
  {v : ℝ²⁴ | ∃ y : S.centers, y ≠ x0 ∧ (y : ℝ²⁴) - (x0 : ℝ²⁴) = v ∧
      ‖v‖ = (2 : ℝ)}

/-- A naive dual-lattice set: vectors with integer inner products with all lattice translations.

This is a convenient interface for the Fourier-side slack constraints in CE §8. -/
  -- PORT: dropped `@[expose]`
def dualLatticeSet (S : PeriodicSpherePacking 24) : Set ℝ²⁴ :=  -- PORT: dropped `public`
  {y : ℝ²⁴ | ∀ v : ℝ²⁴, v ∈ S.lattice → ∃ m : ℤ, ⟪y, v⟫ = (m : ℝ)}

/--
A kissing configuration in `ℝ²⁴` (radius/separation `2`), presented as a set of vectors.

This is the shape needed for the external uniqueness input (Bannai-Sloane).
-/
  -- PORT: dropped `@[expose]`
def IsKissingConfiguration (X : Set ℝ²⁴) : Prop :=  -- PORT: dropped `public`
  Finite X ∧
    (∀ x ∈ X, ‖x‖ = (2 : ℝ)) ∧
      (∀ ⦃x y⦄, x ∈ X → y ∈ X → x ≠ y → ‖x - y‖ ≥ (2 : ℝ))

end
end SpherePacking.Dim24.Uniqueness.RigidityClassify.CE

end SPPort  -- PORT: see the namespace line
