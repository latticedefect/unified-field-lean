import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_UVCrossingModel
import Vendor.FLT.Definitions.Def_ModularCurve_UVCrossingGaussOrder
import Vendor.FLT.Definitions.Def_ModularCurve_UVCrossingDominantIndices
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_UVCrossingModel_setOf_horizontal_mem_finite
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open ModularCurve ModularCurve.UVCrossingModel IsLocalRing

theorem ModularCurve.UVCrossingModel.setOf_horizontal_mem_finite
    {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e)
    (x : UVCrossingModel W (ϖ ^ e)) (hx : x ≠ 0) :
    {P : PrimeSpectrum (UVCrossingModel W (ϖ ^ e)) | P.asIdeal ≠ ⊥ ∧ const (ϖ ^ e) ϖ ∉ P.asIdeal ∧ x ∈ P.asIdeal}.Finite := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_UVCrossingModel_setOf_horizontal_mem_finite.solution
