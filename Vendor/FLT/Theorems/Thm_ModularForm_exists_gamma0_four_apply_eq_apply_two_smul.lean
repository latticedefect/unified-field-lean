import Mathlib
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularForm_exists_gamma0_four_apply_eq_apply_two_smul
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

open scoped MatrixGroups

theorem ModularForm.exists_gamma0_four_apply_eq_apply_two_smul {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    ∃ g : ModularForm (CongruenceSubgroup.Gamma0 4) k,
      ∀ z : UpperHalfPlane, g z = f ((⟨2, two_pos⟩ : {x : ℝ // 0 < x}) • z) := by p2m_exact_reverting @_root_.P2MW.S_ModularForm_exists_gamma0_four_apply_eq_apply_two_smul.solution
