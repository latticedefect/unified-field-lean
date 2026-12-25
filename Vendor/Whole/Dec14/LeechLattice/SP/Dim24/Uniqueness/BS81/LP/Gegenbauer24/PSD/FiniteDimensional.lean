-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Uniqueness/BS81/LP/Gegenbauer24/PSD/FiniteDimensional.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.BS81.LP.Gegenbauer24.PSD.Harmonic  -- PORT: was `public import SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.PSD.Harmonic`
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs  -- PORT: was `public import Mathlib.LinearAlgebra.FiniteDimensional.Defs`
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Finite dimensionality of the homogeneous pieces `Pk k`

This file shows that the degree-`k` homogeneous component `Pk k` of `MvPolynomial (Fin 24) ℝ` is
finite dimensional. This is used later to deduce completeness of the Fischer inner product spaces.

## Main statements
* `finiteDimensional_Pk`
-/
namespace SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.PSD.Fischer
noncomputable section

open scoped BigOperators

open Finsupp MvPolynomial

/-- The homogeneous piece `Pk k` is finite dimensional. -/
noncomputable instance finiteDimensional_Pk (k : ℕ) : FiniteDimensional ℝ (Pk k) := by  -- PORT: dropped `public`
  -- Unfold to the concrete `homogeneousSubmodule`.
  change FiniteDimensional ℝ ↥(MvPolynomial.homogeneousSubmodule Var ℝ k)
  -- Let `S` be the (finite) set of exponent vectors of degree `k`.
  let S : Set (Var →₀ ℕ) := expSet k
  have hEq :
      (MvPolynomial.homogeneousSubmodule Var ℝ k : Submodule ℝ (MvPolynomial Var ℝ)) =
        AddMonoidAlgebra.supported ℝ ℝ S := by  -- PORT: was `Finsupp.supported (α := Var →₀ ℕ) (M := ℝ) ℝ S`; `AddMonoidAlgebra` is a structure on our pin and `homogeneousSubmodule_eq_finsupp_supported` now states `AddMonoidAlgebra.supported`
    simpa [S, expSet] using (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (σ := Var) (R := ℝ) k)  -- PORT: added `expSet` to the simp set; outside the module system `simp` no longer sees through it to `{d | degree d = k}`
  haveI : Finite S :=
    (Set.finite_coe_iff.mpr (expSet_finite k))
  haveI : FiniteDimensional ℝ (S →₀ ℝ) := by infer_instance
  -- Map `homogeneousSubmodule` into `S →₀ ℝ` using the equality `hEq` and `supportedEquivFinsupp`.
  let eST :=
    LinearEquiv.ofEq (MvPolynomial.homogeneousSubmodule Var ℝ k)
      (AddMonoidAlgebra.supported ℝ ℝ S) hEq  -- PORT: was `(Finsupp.supported (α := Var →₀ ℕ) (M := ℝ) ℝ S)`, as in `hEq`
  let eSup := (AddMonoidAlgebra.supportedEquivFinsupp (R := ℝ) (S := ℝ) (s := S))  -- PORT: was `Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ) (s := S)`; the `AddMonoidAlgebra` version of the same equivalence
  let f : ↥(MvPolynomial.homogeneousSubmodule Var ℝ k) →ₗ[ℝ] (S →₀ ℝ) :=
    eSup.toLinearMap.comp eST.toLinearMap
  have hf : Function.Injective f := eSup.injective.comp eST.injective
  exact FiniteDimensional.of_injective f hf

end

end SpherePacking.Dim24.Uniqueness.BS81.LP.Gegenbauer24.PSD.Fischer

end SPPort  -- PORT: see the namespace line
