import Vendor.Whole.Dec30.WaveSystem.TrackB.Translation
import Vendor.Whole.Dec30.WaveSystem.TrackB.Abstract
import Vendor.Whole.Dec30.WaveSystem.TrackB.HalfLine
import Vendor.Whole.Dec30.WaveSystem.TrackB.HilbertSum
import Vendor.Whole.Dec30.WaveSystem.TrackB.FiniteLine
import Vendor.Whole.Dec30.WaveSystem.TrackB.Cusp

/-! `#print axioms` for every theorem of `Vendor/Whole/Dec30/WaveSystem/TrackB/` (expected: `propext`, `Classical.choice`,
`Quot.sound`). -/

-- Translation
#print axioms RH.WaveSystem.TrackB.coeFn_translIso
#print axioms RH.WaveSystem.TrackB.ae_comp_sub
#print axioms RH.WaveSystem.TrackB.ae_eq_comp_sub
#print axioms RH.WaveSystem.TrackB.translIso_add
#print axioms RH.WaveSystem.TrackB.translIso_zero
#print axioms RH.WaveSystem.TrackB.transl
#print axioms RH.WaveSystem.TrackB.transl_apply
#print axioms RH.WaveSystem.TrackB.coeFn_transl
#print axioms RH.WaveSystem.TrackB.transl_zero
#print axioms RH.WaveSystem.TrackB.transl_add

-- Abstract
#print axioms RH.WaveSystem.TrackB.eq_of_exp_mul_eq
#print axioms RH.WaveSystem.TrackB.ExpSystem.U_neg
#print axioms RH.WaveSystem.TrackB.ExpSystem.inner_U_right
#print axioms RH.WaveSystem.TrackB.ExpSystem.mem_Dp
#print axioms RH.WaveSystem.TrackB.ExpSystem.Dp_closed
#print axioms RH.WaveSystem.TrackB.ExpSystem.U_mem_Dm_orth
#print axioms RH.WaveSystem.TrackB.ExpSystem.inner_e_U
#print axioms RH.WaveSystem.TrackB.ExpSystem.inner_e_U_self
#print axioms RH.WaveSystem.TrackB.ExpSystem.outgoing
#print axioms RH.WaveSystem.TrackB.ExpSystem.toLP
#print axioms RH.WaveSystem.TrackB.ExpSystem.toLP_U
#print axioms RH.WaveSystem.TrackB.ExpSystem.toLP_Dp
#print axioms RH.WaveSystem.TrackB.ExpSystem.toLP_Dm
#print axioms RH.WaveSystem.TrackB.ExpSystem.mem_K
#print axioms RH.WaveSystem.TrackB.ExpSystem.e_mem_K
#print axioms RH.WaveSystem.TrackB.ExpSystem.eq_zero_of_inner_e
#print axioms RH.WaveSystem.TrackB.ExpSystem.Z_mem_K
#print axioms RH.WaveSystem.TrackB.ExpSystem.inner_e_Z
#print axioms RH.WaveSystem.TrackB.ExpSystem.isEigen_imp
#print axioms RH.WaveSystem.TrackB.ExpSystem.Z_eigen_of_minimal
#print axioms RH.WaveSystem.TrackB.ExpSystem.isEigen_of_minimal
#print axioms RH.WaveSystem.TrackB.ExpSystem.isEigen_iff_of_orthogonal
#print axioms RH.WaveSystem.TrackB.ExpSystem.Z_e_of_orthogonal
#print axioms RH.WaveSystem.TrackB.ExpSystem.mem_K_iff_single
#print axioms RH.WaveSystem.TrackB.ExpSystem.Z_single
#print axioms RH.WaveSystem.TrackB.ExpSystem.isEigen_iff_single

-- HalfLine
#print axioms RH.WaveSystem.TrackB.mem_DmL2
#print axioms RH.WaveSystem.TrackB.transl_mem_DmL2
#print axioms RH.WaveSystem.TrackB.ae_ne_zero
#print axioms RH.WaveSystem.TrackB.mem_DmL2_orth_iff
#print axioms RH.WaveSystem.TrackB.expFun_of_nonneg
#print axioms RH.WaveSystem.TrackB.expFun_of_neg
#print axioms RH.WaveSystem.TrackB.memLp_expFun
#print axioms RH.WaveSystem.TrackB.coeFn_expL2
#print axioms RH.WaveSystem.TrackB.expL2_ne_zero
#print axioms RH.WaveSystem.TrackB.expL2_mem_orth
#print axioms RH.WaveSystem.TrackB.inner_expL2
#print axioms RH.WaveSystem.TrackB.shift_expL2
#print axioms RH.WaveSystem.TrackB.lineSystem
#print axioms RH.WaveSystem.TrackB.lineLP_U
#print axioms RH.WaveSystem.TrackB.lineLP_mem_Dm
#print axioms RH.WaveSystem.TrackB.lineLP_mem_Dp
#print axioms RH.WaveSystem.TrackB.lineLP_mem_Dp_laplace
#print axioms RH.WaveSystem.TrackB.lineLP_isEigen_imp
#print axioms RH.WaveSystem.TrackB.lineLP_isEigen_of_minimal
#print axioms RH.WaveSystem.TrackB.lineLP_e_mem_K
#print axioms RH.WaveSystem.TrackB.expLP_mem_Dp
#print axioms RH.WaveSystem.TrackB.expLP_K
#print axioms RH.WaveSystem.TrackB.expLP_inner_transl
#print axioms RH.WaveSystem.TrackB.expLP_Z
#print axioms RH.WaveSystem.TrackB.expLP_isEigen_iff

-- HilbertSum
#print axioms RH.WaveSystem.TrackB.memℓp_transl
#print axioms RH.WaveSystem.TrackB.hsTranslIso_apply
#print axioms RH.WaveSystem.TrackB.hsTranslIso_add
#print axioms RH.WaveSystem.TrackB.hsTranslIso_zero
#print axioms RH.WaveSystem.TrackB.hsTransl
#print axioms RH.WaveSystem.TrackB.hsTransl_apply
#print axioms RH.WaveSystem.TrackB.mem_DmHS
#print axioms RH.WaveSystem.TrackB.mem_DmHS_orth_iff
#print axioms RH.WaveSystem.TrackB.hsProfile_inner_left
#print axioms RH.WaveSystem.TrackB.hsProfile_orth
#print axioms RH.WaveSystem.TrackB.hsProfile_ne_zero
#print axioms RH.WaveSystem.TrackB.hsProfile_shift
#print axioms RH.WaveSystem.TrackB.hsSystem
#print axioms RH.WaveSystem.TrackB.hsLP_U
#print axioms RH.WaveSystem.TrackB.hsLP_mem_Dm
#print axioms RH.WaveSystem.TrackB.hsLP_mem_Dp
#print axioms RH.WaveSystem.TrackB.hsLP_isEigen_iff
#print axioms RH.WaveSystem.TrackB.hsLP_Z
#print axioms RH.WaveSystem.TrackB.hsLP_profile_mem_K

-- Cusp
#print axioms RH.WaveSystem.TrackB.cuspRate_re
#print axioms RH.WaveSystem.TrackB.cuspLP
#print axioms RH.WaveSystem.TrackB.cuspLP_modularSpectrum
#print axioms RH.WaveSystem.TrackB.cuspLP_isEigen_iff_zeta
#print axioms RH.WaveSystem.TrackB.cusp_rh_iff_vertical
#print axioms RH.WaveSystem.TrackB.cusp_rh_iff_decay
#print axioms RH.WaveSystem.TrackB.cuspLP_eigen_re
#print axioms RH.WaveSystem.TrackB.cuspLP_eigenmode
#print axioms RH.WaveSystem.TrackB.cuspLineLP_isEigen_imp
#print axioms RH.WaveSystem.TrackB.cuspRate_injective
#print axioms RH.WaveSystem.TrackB.cuspFiniteLP
#print axioms RH.WaveSystem.TrackB.cuspFiniteLP_isEigen_iff
#print axioms RH.WaveSystem.TrackB.cuspFiniteLP_K

-- FiniteLine
#print axioms RH.WaveSystem.TrackB.expChar_apply
#print axioms RH.WaveSystem.TrackB.expChar_injective
#print axioms RH.WaveSystem.TrackB.linearIndependent_expL2
#print axioms RH.WaveSystem.TrackB.exists_minimal_vector
#print axioms RH.WaveSystem.TrackB.lineLP_isEigen_iff_of_finite
#print axioms RH.WaveSystem.TrackB.lineLP_K_of_finite
