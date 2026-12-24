import Vendor.FLT.Definitions.Def_ModularCurve_AtkinLehner
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_IsFrickeAutFull_eq_frickeInvolutionFull
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open ModularCurve AlgebraicCurve IntermediateField
theorem ModularCurve.IsFrickeAutFull.eq_frickeInvolutionFull {N : ℕ} [NeZero N] {σ : modularFunctionFieldFull N ≃ₐ[ℚ] modularFunctionFieldFull N} (hσ : IsFrickeAutFull N σ) : σ = frickeInvolutionFull N := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_IsFrickeAutFull_eq_frickeInvolutionFull.solution
