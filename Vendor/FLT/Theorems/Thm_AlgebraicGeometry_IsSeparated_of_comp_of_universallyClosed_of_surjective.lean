import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import P2M.Util
import Vendor.FLT.P2M.Sol.S_AlgebraicGeometry_IsSeparated_of_comp_of_universallyClosed_of_surjective
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.IsSeparated.of_comp_of_universallyClosed_of_surjective
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsSeparated (f ≫ g)] [UniversallyClosed f]
    [Surjective f] : IsSeparated g := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_IsSeparated_of_comp_of_universallyClosed_of_surjective.solution
