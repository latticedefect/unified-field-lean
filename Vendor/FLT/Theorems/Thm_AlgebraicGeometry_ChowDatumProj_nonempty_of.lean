import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ProjSpace
import P2M.Util
import Vendor.FLT.P2M.Sol.S_AlgebraicGeometry_ChowDatumProj_nonempty_of
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u
theorem AlgebraicGeometry.ChowDatumProj.nonempty_of {R : Type u} [CommRing R] {V : Scheme.{u}}
    (π : V ⟶ Spec (.of R)) : Nonempty (ChowDatum π) → Nonempty (ChowDatumProj π) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_ChowDatumProj_nonempty_of.solution
