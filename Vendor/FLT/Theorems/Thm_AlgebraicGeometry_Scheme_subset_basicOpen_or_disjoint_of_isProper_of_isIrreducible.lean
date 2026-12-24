import Mathlib
import Vendor.FLT.Definitions.Def_SheafOfModules_Monoidal
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ModulesTensorPow
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ModulesSectionsTensor
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ModulesProjPresentation
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ModulesSectionZeroScheme
import P2M.Util
import Vendor.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k)) [IsProper t]
    (Z : Set X) (hZ : IsClosed Z) (hZ' : IsIrreducible Z) (U : X.Opens) (hZU : Z ⊆ U) (g : Γ(X, U)) :
    Z ⊆ X.basicOpen g ∨ Disjoint Z (X.basicOpen g) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_subset_basicOpen_or_disjoint_of_isProper_of_isIrreducible.solution
