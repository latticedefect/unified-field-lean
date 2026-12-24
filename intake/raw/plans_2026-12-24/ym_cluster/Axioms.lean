import Vendor.Whole.Dec24.TransferCluster.OneSided
import Vendor.Whole.Dec24.TransferCluster.TorusCluster

/-! Axioms of every theorem of `Vendor.Whole.Dec24.TransferCluster`. Run: `lake env lean intake/raw/plans_2026-12-24/ym_cluster/Axioms.lean`. -/

-- VacuumCluster
#print axioms RH.TransferCluster.inner_pow_perp
#print axioms RH.TransferCluster.norm_pow_perp_le
#print axioms RH.TransferCluster.pow_apply_eigen
#print axioms RH.TransferCluster.inner_pow_sub_le
#print axioms RH.TransferCluster.hasRatio_cluster
#print axioms RH.TransferCluster.norm_cls_mul_le
#print axioms RH.TransferCluster.uniformGap_cluster
#print axioms RH.TransferCluster.iterate_smul_apply
#print axioms RH.TransferCluster.gram_eq_chainZ

-- OneSided
#print axioms RH.TransferCluster.symm_smul
#print axioms RH.TransferCluster.smul_eigen_one
#print axioms RH.TransferCluster.hasRatio_of_oneSided
#print axioms RH.TransferCluster.oneSided_of_hasRatio
#print axioms RH.TransferCluster.uniformGap_of_oneSided
#print axioms RH.TransferCluster.uniformGap_iff_oneSided

-- SlicePair
#print axioms RH.TransferCluster.memLp_mul
#print axioms RH.TransferCluster.mulOp_ae
#print axioms RH.TransferCluster.norm_mulOp_le
#print axioms RH.TransferCluster.mulOp_symm
#print axioms RH.TransferCluster.mulOp_one
#print axioms RH.TransferCluster.leftMul_apply
#print axioms RH.TransferCluster.kerOp_leftMul
#print axioms RH.TransferCluster.iterV_zero
#print axioms RH.TransferCluster.iterV_succ
#print axioms RH.TransferCluster.continuous_pathV
#print axioms RH.TransferCluster.integral_pathV
#print axioms RH.TransferCluster.pathV_eq_prod
#print axioms RH.TransferCluster.prod_cyclicV
#print axioms RH.TransferCluster.cyclicV_eq
#print axioms RH.TransferCluster.hasSum_traceV
#print axioms RH.TransferCluster.iterV_const
#print axioms RH.TransferCluster.kerOp_iterV_single
#print axioms RH.TransferCluster.prod_insKer
#print axioms RH.TransferCluster.inner_pow_comm
#print axioms RH.TransferCluster.hasSum_cyclicPair_eigen
#print axioms RH.TransferCluster.integral_slices_mul
#print axioms RH.TransferCluster.hasSum_slicePair_eigen
#print axioms RH.TransferCluster.integral_cyclic_shift
#print axioms RH.TransferCluster.transfer_pow_nonneg
#print axioms RH.TransferCluster.sliceObs_reflection_nonneg

-- TorusCluster
#print axioms RH.TransferCluster.hasSum_swap_of_nonneg
#print axioms RH.TransferCluster.mul_le_add_pow
#print axioms RH.TransferCluster.abs_mul_abs_le
#print axioms RH.TransferCluster.thermal_block
#print axioms RH.TransferCluster.norm_le_of_eigenbasis
#print axioms RH.TransferCluster.connected_le
#print axioms RH.TransferCluster.spectral_cluster
#print axioms RH.TransferCluster.purity_cube_bound
#print axioms RH.TransferCluster.box_spectrum
#print axioms RH.TransferCluster.abs_wilsonExpectation_le
#print axioms RH.TransferCluster.abs_sliceObs_le
#print axioms RH.TransferCluster.torus_cluster

