import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Localization.Away.Basic
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_OModulePresheafConstructions
import P2M.Util
import Vendor.FLT.P2M.Sol.S_AlgebraicGeometry_OModulePresheaf_hasDevissageStep
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry

universe u
theorem AlgebraicGeometry.OModulePresheaf.hasDevissageStep : OModulePresheaf.HasDevissageStep.{u} := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_OModulePresheaf_hasDevissageStep.solution
