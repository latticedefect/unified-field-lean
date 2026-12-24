import Vendor.FLT.Definitions.Def_AlgebraicGeometry_RelEffCartierDivSum
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_RelEffCartierDivFunctor
import P2M.Util
import Vendor.FLT.P2M.Sol.S_AlgebraicGeometry_RelEffCartierDiv_isUniversal_empty
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.isUniversal_empty {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) :
    (RelEffCartierDiv.empty f (𝟙 S)).IsUniversal := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_RelEffCartierDiv_isUniversal_empty.solution
