import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_UVCrossingModel
import Vendor.FLT.Definitions.Def_ModularCurve_UVCrossingGaussOrder
import Vendor.FLT.Definitions.Def_ModularCurve_UVCrossingDominantIndices
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_UVCrossingModel_finsum_rank_mul_length_eq_circleIndexDrop
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u

open ModularCurve ModularCurve.UVCrossingModel IsLocalRing

theorem ModularCurve.UVCrossingModel.finsum_rank_mul_length_eq_circleIndexDrop
    {W : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W]
    (ϖ : W) (hϖ : Irreducible ϖ) (e : ℕ) (he : 1 ≤ e) (q : ℕ) (hq : 1 ≤ q)
    (x : UVCrossingModel W (ϖ ^ e)) (hx : x ≠ 0)
    (ab : PowerSeries W × PowerSeries W) (hb : PowerSeries.constantCoeff ab.2 = 0)
    (habx : mk (ϖ ^ e) (inU ab.1 + inV ab.2) = x) (p : ℕ) (hp1 : 1 ≤ p) (hpe : p + 1 ≤ q * e) :
    ∑ᶠ (P : PrimeSpectrum (UVCrossingModel W (ϖ ^ e)))
      (_ : P.asIdeal ≠ ⊥ ∧ const (ϖ ^ e) ϖ ∉ P.asIdeal ∧ (q : ℕ∞) * Module.length W (UVCrossingModel W (ϖ ^ e) ⧸ (P.asIdeal ⊔ Ideal.span {U (ϖ ^ e)})) = ((p * Module.finrank W (UVCrossingModel W (ϖ ^ e) ⧸ P.asIdeal) : ℕ) : ℕ∞)),
      (Module.finrank W (UVCrossingModel W (ϖ ^ e) ⧸ P.asIdeal) : ℕ∞) *
        Module.length (Localization.AtPrime P.asIdeal)
              (LocalizedModule P.asIdeal.primeCompl (UVCrossingModel W (ϖ ^ e) ⧸ Ideal.span {x})) =
      (circleIndexDrop (fun w => (q : ℕ∞) * IsDiscreteValuationRing.addVal W w) (q * e) p ab : ℕ∞) := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_UVCrossingModel_finsum_rank_mul_length_eq_circleIndexDrop.solution
