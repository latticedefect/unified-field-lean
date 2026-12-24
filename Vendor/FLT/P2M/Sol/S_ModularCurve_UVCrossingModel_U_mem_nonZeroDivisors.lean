import Vendor.FLT.Definitions.Def_ModularCurve_UVCrossingModel
import Vendor.FLT.Theorems.Thm_ModularCurve_UVCrossingModel_const_mem_nonZeroDivisors
import Vendor.FLT.Theorems.Thm_ModularCurve_UVCrossingModel_U_mul_V
import P2M.Util
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace P2MW.S_ModularCurve_UVCrossingModel_U_mem_nonZeroDivisors

open ModularCurve ModularCurve.UVCrossingModel in
theorem solution {W : Type*} [CommRing W] {π : W} (hπ : π ∈ nonZeroDivisors W) :
    U π ∈ nonZeroDivisors (UVCrossingModel W π) :=
  by
  have h := ModularCurve.UVCrossingModel.const_mem_nonZeroDivisors hπ
  rw [← ModularCurve.UVCrossingModel.U_mul_V] at h
  exact (mul_mem_nonZeroDivisors.mp h).1
