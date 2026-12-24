import YMCentre.Unrestricted.MidSlicePurity4D
import YMCentre.Unrestricted.WeakCouplingNegControls
import YMCentre.Unrestricted.WeakCouplingSeamAndPosControl
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Exhaustive Axiom Audit & Concrete Typed Non-Vacuity Examples (Unrestricted Track C + Addendum)
Audits all 129 public declarations across the 13 `YMCentre.Unrestricted.*` modules (ZERO `Toy2D`,
ZERO `SU2ConvSqrt`, ZERO character expansion, ZERO strong-coupling witness) and checks concrete
typed non-vacuity at `β = 0` and Regime II `β = 2`, plus all Track C model controls (NC-1..NC-3, PC-1). -/
open YMCentre.Unrestricted

/-! ### 1. Exhaustive `#print axioms` across all 13 modules (129 declarations) -/
-- FeatureKernelOp (23)
#print axioms YMCentre.Unrestricted.FeatureData
#print axioms YMCentre.Unrestricted.cont_int
#print axioms YMCentre.Unrestricted.inner_toLp_left
#print axioms YMCentre.Unrestricted.toLp_norm_le_sup
#print axioms YMCentre.Unrestricted.integralKernelCLM_eq_toLp
#print axioms YMCentre.Unrestricted.fKernelComp
#print axioms YMCentre.Unrestricted.fKernelComp_apply
#print axioms YMCentre.Unrestricted.fKernelPow
#print axioms YMCentre.Unrestricted.fKernelPow_zero
#print axioms YMCentre.Unrestricted.fKernelPow_succ
#print axioms YMCentre.Unrestricted.fIteratedTrace
#print axioms YMCentre.Unrestricted.fKernelComp_assoc
#print axioms YMCentre.Unrestricted.fKernelPow_add
#print axioms YMCentre.Unrestricted.integralKernelCLM_fKernelComp
#print axioms YMCentre.Unrestricted.integralKernelCLM_fKernelPow
#print axioms YMCentre.Unrestricted.FeatureData.symm
#print axioms YMCentre.Unrestricted.FeatureData.flipKernel_eq
#print axioms YMCentre.Unrestricted.FeatureData.op_isSymmetric
#print axioms YMCentre.Unrestricted.FeatureData.inner_op_eq_tsum
#print axioms YMCentre.Unrestricted.FeatureData.op_nonneg
#print axioms YMCentre.Unrestricted.FeatureData.op_bessel_eigenvalue_sum_le
#print axioms YMCentre.Unrestricted.FeatureData.feat_mem_ker_orth
#print axioms YMCentre.Unrestricted.FeatureData.slice_mem_ker_orth
-- FeatureSpectralTrace (9)
#print axioms YMCentre.Unrestricted.specOfFeature
#print axioms YMCentre.Unrestricted.eigVecF
#print axioms YMCentre.Unrestricted.eigFunF
#print axioms YMCentre.Unrestricted.op_eigVecF
#print axioms YMCentre.Unrestricted.eigVecF_inner
#print axioms YMCentre.Unrestricted.eigFunF_ae_eq
#print axioms YMCentre.Unrestricted.eigFunF_integral_mul
#print axioms YMCentre.Unrestricted.feature_parseval_inner
#print axioms YMCentre.Unrestricted.fIteratedTrace_eq_Z
-- FeatureMercer (3)
#print axioms YMCentre.Unrestricted.featureKernel_hasSum
#print axioms YMCentre.Unrestricted.featureKernelPow_hasSum
#print axioms YMCentre.Unrestricted.featureKernelPow_eq_tsum
-- FeatureCyclicIntegrals (5)
#print axioms YMCentre.Unrestricted.uContinuousMap_prod_sm
#print axioms YMCentre.Unrestricted.uChain_integral
#print axioms YMCentre.Unrestricted.uCyclic_oneSlice_integral
#print axioms YMCentre.Unrestricted.uCyclic_trace_eq_fIteratedTrace
#print axioms YMCentre.Unrestricted.uCyclic_twoSlice_integral
-- FeatureSliceCov (2)
#print axioms YMCentre.Unrestricted.fMatEntry
#print axioms YMCentre.Unrestricted.periodic_feature_cov_le
-- UnrestrictedRectWilsonBase (40)
#print axioms YMCentre.Unrestricted.uHalfReTr
#print axioms YMCentre.Unrestricted.sun2_coe_inv
#print axioms YMCentre.Unrestricted.continuous_uHalfReTr
#print axioms YMCentre.Unrestricted.uHalfReTr_conj
#print axioms YMCentre.Unrestricted.uHalfReTr_inv
#print axioms YMCentre.Unrestricted.uNormPlaqWeight
#print axioms YMCentre.Unrestricted.continuous_uNormPlaqWeight
#print axioms YMCentre.Unrestricted.uCont_integrable
#print axioms YMCentre.Unrestricted.instUNeZeroComp
#print axioms YMCentre.Unrestricted.uRectShift
#print axioms YMCentre.Unrestricted.uRectPlaq
#print axioms YMCentre.Unrestricted.uRectLocalDensity
#print axioms YMCentre.Unrestricted.uRectWilsonAction
#print axioms YMCentre.Unrestricted.uRectHaar
#print axioms YMCentre.Unrestricted.instIsProbURectHaar
#print axioms YMCentre.Unrestricted.uRectWilsonZ
#print axioms YMCentre.Unrestricted.uRectWilsonZ_diag
#print axioms YMCentre.Unrestricted.uRectWilsonZ_zero
#print axioms YMCentre.Unrestricted.uRectWilsonZ_perm
#print axioms YMCentre.Unrestricted.uSliceHaar
#print axioms YMCentre.Unrestricted.uGaugeHaar
#print axioms YMCentre.Unrestricted.instIsProbUSliceHaar
#print axioms YMCentre.Unrestricted.instIsOpenPosUSliceHaar
#print axioms YMCentre.Unrestricted.instIsProbUGaugeHaar
#print axioms YMCentre.Unrestricted.instIsOpenPosUGaugeHaar
#print axioms YMCentre.Unrestricted.instIsMulRightInvUGaugeHaar
#print axioms YMCentre.Unrestricted.instIsMulLeftInvUGaugeHaar
#print axioms YMCentre.Unrestricted.instUNeZeroSnoc
#print axioms YMCentre.Unrestricted.uSpatialShift
#print axioms YMCentre.Unrestricted.uSpatialPlaq
#print axioms YMCentre.Unrestricted.uSpatialHalfWeight
#print axioms YMCentre.Unrestricted.uTempPlaq
#print axioms YMCentre.Unrestricted.cont_uLink
#print axioms YMCentre.Unrestricted.cont_uGauge
#print axioms YMCentre.Unrestricted.cont_uTempPlaq_of
#print axioms YMCentre.Unrestricted.continuous_uSpatialHalfWeight
#print axioms YMCentre.Unrestricted.continuous_uRectBoltz
#print axioms YMCentre.Unrestricted.uWilsonTransferKernel
#print axioms YMCentre.Unrestricted.uWilsonTransferKernel_pos
#print axioms YMCentre.Unrestricted.integral_uWilsonTransferKernel_pos
-- UnrestrictedRectWilson (4)
#print axioms YMCentre.Unrestricted.uRectSliceAt
#print axioms YMCentre.Unrestricted.continuous_uRectSliceAt
#print axioms YMCentre.Unrestricted.uRectWilson_slice_integral
#print axioms YMCentre.Unrestricted.uRectWilsonZ_eq_cyclic_trace
-- SU2HadamardFeatures (7)
#print axioms YMCentre.Unrestricted.frobCoord
#print axioms YMCentre.Unrestricted.continuous_frobCoord
#print axioms YMCentre.Unrestricted.abs_frobCoord_le_one
#print axioms YMCentre.Unrestricted.uHalfReTr_mul_inv_eq_frobDot
#print axioms YMCentre.Unrestricted.sliceFrobCoord
#print axioms YMCentre.Unrestricted.rawWilsonFeat
#print axioms YMCentre.Unrestricted.wilsonFeatureData
-- WilsonUnrestrictedCapstone4D (9)
#print axioms YMCentre.Unrestricted.wilsonCoupledBox4D_unrestricted
#print axioms YMCentre.Unrestricted.wilsonCoupledBox4D_unrestricted_Z
#print axioms YMCentre.Unrestricted.wilsonCoupledBox4D_unrestricted_diag
#print axioms YMCentre.Unrestricted.wilsonCoupledBox4D_unrestricted_zero
#print axioms YMCentre.Unrestricted.wilson_conditional_physical_rate_unrestricted
#print axioms YMCentre.Unrestricted.uWilsonSliceExp
#print axioms YMCentre.Unrestricted.uWilsonSliceVar
#print axioms YMCentre.Unrestricted.uWilsonTwoSliceCov
#print axioms YMCentre.Unrestricted.wilson_periodic_twoSlice_cov_le_unrestricted
-- MidSliceHellinger (11)
#print axioms YMCentre.Unrestricted.thermalSum
#print axioms YMCentre.Unrestricted.thermalSum_bounds_one_sub_purity
#print axioms YMCentre.Unrestricted.fKernelPow_pos
#print axioms YMCentre.Unrestricted.fKernelPow_symm
#print axioms YMCentre.Unrestricted.sliceMarginalDensity
#print axioms YMCentre.Unrestricted.midSliceDensity
#print axioms YMCentre.Unrestricted.midSliceHellingerSq
#print axioms YMCentre.Unrestricted.midSliceTV
#print axioms YMCentre.Unrestricted.midSlice_bc_eq
#print axioms YMCentre.Unrestricted.midSliceHellingerSq_bounds
#print axioms YMCentre.Unrestricted.kernel_midSlice_hellinger_identity
-- MidSlicePurity4D (3)
#print axioms YMCentre.Unrestricted.wilson_midSlice_hellinger_identity
#print axioms YMCentre.Unrestricted.wilson_purity_deficit_equiv_hellinger
#print axioms YMCentre.Unrestricted.wilson_physical_rate_and_cov_of_midSlice_hellinger
-- WeakCouplingNegControls (11)
#print axioms YMCentre.Unrestricted.oscSpectrum
#print axioms YMCentre.Unrestricted.oscSpectrum_Z
#print axioms YMCentre.Unrestricted.oscSpectrum_purity
#print axioms YMCentre.Unrestricted.latMasslessDisp
#print axioms YMCentre.Unrestricted.massless4DPurity
#print axioms YMCentre.Unrestricted.massless_4d_lattice_purity_le
#print axioms YMCentre.Unrestricted.maxwell_u1_purity_deficit_gt
#print axioms YMCentre.Unrestricted.pert_su2_small_vol_purity_deficit_gt
#print axioms YMCentre.Unrestricted.rotorChargeSq
#print axioms YMCentre.Unrestricted.compactU1RotorSpectrum
#print axioms YMCentre.Unrestricted.compact_u1_rotor_purity_le
-- WeakCouplingSeamAndPosControl (2)
#print axioms YMCentre.Unrestricted.sharp_seam_splice_uv_lower_bound
#print axioms YMCentre.Unrestricted.massive_4d_continuum_purity_gt_79_80

/-! ### 2. Concrete Typed Non-Vacuity Examples (Regime II `β = 2`, `β = 0`, Controls) -/
example : (wilsonCoupledBox4D_unrestricted (2 : ℝ) (by norm_num)).Z (fun _ => 2) =
    @StatementsV3.wilsonPartitionFunction 2 2 ⟨by decide⟩ (2 : ℝ) :=
  wilsonCoupledBox4D_unrestricted_diag (2 : ℝ) (by norm_num) 2 (by decide)

example : (wilsonCoupledBox4D_unrestricted 0 le_rfl).Z (fun _ => 2) = 1 :=
  wilsonCoupledBox4D_unrestricted_zero (fun _ => 2) (fun _ => by decide)

example : 63 / 100 < 1 - massless4DPurity 4 2 := maxwell_u1_purity_deficit_gt (by decide)

example : 95 / 100 < 1 - massless4DPurity 4 6 := pert_su2_small_vol_purity_deficit_gt (by decide)

example : ((compactU1RotorSpectrum (4 : ℝ) (by norm_num) 2 (by decide)).purity 2) ^ 3 ≤ 8 / 125 :=
  (compact_u1_rotor_purity_le (β := (4 : ℝ)) (by norm_num) (L₀ := 2) (by decide)).2

example : (2 * (2 * (8 : ℕ) : ℝ) ^ 3) / (Real.exp (4 * Real.arsinh 2) - 1) ≤
    ∑ k : Fin 3 → Fin (2 * 8), 2 / (Real.exp (2 * (2 * Real.arsinh (Real.sqrt (((6 : ℝ) / (8 : ℕ)) ^ 2 / 4 +
      ∑ j : Fin 3, Real.sin (Real.pi * ((k j).1 : ℝ) / (2 * (8 : ℕ))) ^ 2)))) - 1) :=
  sharp_seam_splice_uv_lower_bound (M := (6 : ℝ)) (by norm_num) (L₀ := 8) (by norm_num)

example (S : Finset (Fin 3 → ℤ)) :
    79 / 80 < ∏ n ∈ S, Real.tanh (Real.sqrt ((12 : ℝ) ^ 2 + Real.pi ^ 2 * ∑ j : Fin 3, (n j : ℝ) ^ 2) / 2) :=
  massive_4d_continuum_purity_gt_79_80 (M := (12 : ℝ)) le_rfl S

example :
    let K := uWilsonTransferKernel (2 : ℝ) (fun _ => 4)
    let μ := uSliceHaar (fun _ => 4)
    let u₀ := 1 - (wilsonCoupledBox4D_unrestricted (2 : ℝ) (by norm_num)).purityLast (fun _ => 4) 2
    let EH2 := ∫ x, ∫ y, sliceMarginalDensity μ K 1 x * sliceMarginalDensity μ K 1 y * midSliceHellingerSq μ K 1 x y ∂μ ∂μ
    let ETV := ∫ x, ∫ y, sliceMarginalDensity μ K 1 x * sliceMarginalDensity μ K 1 y * midSliceTV μ K 1 x y ∂μ ∂μ
    EH2 ≤ u₀ ∧ u₀ ≤ 2 * EH2 ∧ u₀ ≤ 2 * ETV :=
  wilson_purity_deficit_equiv_hellinger (2 : ℝ) (by norm_num) (fun _ => 4) (m := 1) le_rfl
