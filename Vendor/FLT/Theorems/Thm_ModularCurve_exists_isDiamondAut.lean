import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_X1Diamond
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_exists_isDiamondAut
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem ModularCurve.exists_isDiamondAut (M : ℕ) [NeZero M] {d : ℕ} (hd : Nat.Coprime d M) :
    ∃ σ : ModularCurve.x1FunctionField M ≃ₐ[ℚ] ModularCurve.x1FunctionField M,
      ModularCurve.IsDiamondAut M d σ := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_exists_isDiamondAut.solution
