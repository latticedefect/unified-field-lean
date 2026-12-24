import Mathlib
import Vendor.FLT.Definitions.Def_JacJ1Iface
import Vendor.FLT.Definitions.Def_ModularCurve_ReductionModL
import Vendor.FLT.Definitions.Def_ModularCurve_ReductionOfPointsAgreesModL
import Vendor.FLT.Definitions.Def_ModularCurve_HeckeModule
import Vendor.FLT.Definitions.Def_AlgebraicGeometry_NeronModelEndomorphismExtension
import Vendor.FLT.Definitions.Def_GaloisRep_Flat
import Vendor.P2M.Definitions.Def_AlgebraicCurve_CurveModel
import Vendor.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
import Vendor.FLT.Definitions.Def_ModularCurve_FibreModel
import Vendor.FLT.Definitions.Def_ModularCurve_IgusaScheme
import Vendor.FLT.Definitions.Def_AlgebraicCurve_CurveModelConstruction
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ValuationSubring_charP_residueField_of_liesOverPrime
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  ModularCurve AlgebraicCurve IsLocalRing ModularCurve.IgusaScheme ModularCurve.CharPModel

open scoped TensorProduct

noncomputable section

theorem ValuationSubring.charP_residueField_of_liesOverPrime
    (ℓ : ℕ) [Fact ℓ.Prime] (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime ℓ) : CharP (ResidueField ↥A) ℓ := by p2m_exact_reverting @_root_.P2MW.S_ValuationSubring_charP_residueField_of_liesOverPrime.solution
