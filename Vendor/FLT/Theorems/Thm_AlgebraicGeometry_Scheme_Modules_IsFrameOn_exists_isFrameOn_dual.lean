import Mathlib
import Vendor.FLT.Definitions.Def_SheafOfModules_Monoidal
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ModulesSectionsTensor
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ModulesIhomSections
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ModulesDet
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_ModulesNormModule
import P2M.Util
import Vendor.FLT.P2M.Sol.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_exists_isFrameOn_dual
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite

theorem AlgebraicGeometry.Scheme.Modules.IsFrameOn.exists_isFrameOn_dual
    {X : Scheme.{u}} {P : X.Modules} {U V : X.Opens} {p : Γ(P, U)}
    (hp : Scheme.Modules.IsFrameOn p V) (hVU : V ≤ U) :
    ∃ q : Γ(Scheme.Modules.dual P, V), Scheme.Modules.IsFrameOn q V ∧
      Scheme.Modules.ihomEval P (𝟙_ X.Modules) V (P.presheaf.map (homOfLE hVU).op p) q =
        Scheme.Modules.unitSection V := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_IsFrameOn_exists_isFrameOn_dual.solution
