import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_CuspSpace
import Vendor.FLT.Definitions.Def_ModularCurve_GenusNumerics
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_CuspSpace_normalFormCriterion

open OnePoint
theorem ModularCurve.CuspSpace.normalFormCriterion {N : ℕ} (hN : N ≠ 0) :
    ModularCurve.CuspSpace.NormalFormCriterion N := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_CuspSpace_normalFormCriterion.solution
