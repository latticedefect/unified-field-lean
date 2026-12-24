import Mathlib
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ModulesDet
import P2M.Util
import Vendor.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry
theorem AlgebraicGeometry.Scheme.Modules.nonempty_exteriorPower_free_iso_unit (X : Scheme.{u}) (n : ℕ) :
    Nonempty ((Scheme.Modules.exteriorPower X n).obj (SheafOfModules.free.{u} (ULift.{u} (Fin n))) ≅
      SheafOfModules.unit X.ringCatSheaf) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_nonempty_exteriorPower_free_iso_unit.solution
