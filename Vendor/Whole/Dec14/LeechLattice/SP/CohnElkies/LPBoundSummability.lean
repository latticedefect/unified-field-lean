-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/CohnElkies/LPBoundSummability.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Algebra.Module.ZLattice.Summable  -- PORT: was `public import Mathlib.Algebra.Module.ZLattice.Summable`
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier  -- PORT: was `public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier`
import Vendor.Whole.Dec14.LeechLattice.SP.CohnElkies.LPBoundAux  -- PORT: was `import SpherePacking.CohnElkies.LPBoundAux`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)


/-!
# Summability lemmas for the LP bound

For a Schwartz function `f` on `ℝᵈ`, the restriction of `f` to any translate of a discrete
`ℤ`-lattice is absolutely summable, by Schwartz decay.

We use this to justify exchanging lattice `tsum`s with other operations in the Cohn-Elkies
argument.
-/

open scoped BigOperators
open scoped SchwartzMap _root_.SchwartzMap  -- PORT: also opens the root namespace (inside `SPPort` a bare name opens only `SPPort.<name>`)

namespace SpherePacking.CohnElkies

variable {d : ℕ}

namespace LPBoundSummability

open SpherePacking.CohnElkies.LPBoundAux

section ZLattice

variable (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ]
variable (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (a : EuclideanSpace ℝ (Fin d))

/-- A Schwartz function is summable on any translate of a discrete `ℤ`-lattice. -/
theorem summable_lattice_translate :  -- PORT: dropped `public`
    Summable (fun ℓ : Λ => f (a + (ℓ : EuclideanSpace ℝ (Fin d)))) :=
  Summable.of_norm (summable_norm_comp_add_zlattice (Λ := Λ) f a)

/-- The real part of a Schwartz function is summable on any translate of a discrete `ℤ`-lattice. -/
theorem summable_lattice_translate_re :  -- PORT: dropped `public`
    Summable (fun ℓ : Λ => (f (a + (ℓ : EuclideanSpace ℝ (Fin d)))).re) :=
  Complex.reCLM.summable (summable_lattice_translate (Λ := Λ) f a)

end SpherePacking.CohnElkies.LPBoundSummability.ZLattice

end SPPort  -- PORT: see the namespace line
