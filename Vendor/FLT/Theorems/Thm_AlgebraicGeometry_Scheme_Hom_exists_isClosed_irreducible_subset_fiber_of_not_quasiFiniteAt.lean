import Mathlib
import Vendor.FLT.Definitions.Def_SheafOfModules_Monoidal
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ModulesTensorPow
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ModulesSectionsTensor
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ModulesProjPresentation
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ModulesSectionZeroScheme
import P2M.Util
import Vendor.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_Hom_exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

open scoped CategoryTheory.MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.Scheme.Hom.exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) (hx : ¬ f.QuasiFiniteAt x) :
    ∃ Z : Set X, IsClosed Z ∧ IsIrreducible Z ∧ x ∈ Z ∧ Z ≠ {x} ∧
      Z ⊆ f.base ⁻¹' closure {f.base x} := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_Hom_exists_isClosed_irreducible_subset_fiber_of_not_quasiFiniteAt.solution
