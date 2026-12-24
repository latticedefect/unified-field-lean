import YMCentre.Spectral.WilsonPeriodicCov4D
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Exhaustive Axiom & Non-Vacuity Audit for `YMCentre.Spectral` (10-Module Packet)
Checks `#print axioms` on every non-private declaration across all 10 modules and instantiates
key headline theorems with concrete typed parameters. -/
open YMCentre.Spectral

-- 1. CompactIntegralKernel
#print axioms flipKernel
#print axioms flipKernel_apply
#print axioms flipKernel_flipKernel
#print axioms integralKernelCont
#print axioms integralKernelCont_apply
#print axioms integralKernelCLM
#print axioms integralKernelCLM_apply_ae
#print axioms integralKernelCLM_opNorm_le
#print axioms integralKernelCLM_isCompact
#print axioms integralKernelCLM_adjoint
#print axioms kernelGram
#print axioms kernelGram_apply
#print axioms psdOp
#print axioms psdOp_eq_integralKernelCLM
#print axioms psdOp_isSymmetric
#print axioms psdOp_nonneg
#print axioms psdOp_isCompact
#print axioms psdOp_bessel_eigenvalue_sum_le
#print axioms kernelSlice_mem_ker_orth
#print axioms eigenvector_continuous_rep

-- 2. SU2ConvSqrt
#print axioms normPlaqWeight
#print axioms normPlaqWeight_eq
#print axioms normPlaqWeight_zero
#print axioms continuous_normPlaqWeight
#print axioms normPlaqWeight_conj
#print axioms chiK_conv
#print axioms sqrtCoeff
#print axioms summable_sqrtCoeff
#print axioms convSqrt
#print axioms continuous_convSqrt
#print axioms convSqrt_conj
#print axioms convSqrt_conv

-- 3. PeriodicArcsCore
#print axioms PosSpectrum.weight
#print axioms PosSpectrum.weight_nonneg
#print axioms PosSpectrum.summable_weight
#print axioms PosSpectrum.tsum_weight
#print axioms PosSpectrum.purity_le_vacWeight
#print axioms PosSpectrum.excitedWeight_le_one_sub_purity
#print axioms PosSpectrum.tsum_excitedWeight
#print axioms PosSpectrum.weight_zero_le_one
#print axioms PosSpectrum.periodic_cov_mixed_le
#print axioms matExp
#print axioms matVar
#print axioms matCov
#print axioms periodic_l2_counterexample
#print axioms one_sub_inv_cosh_le_half_sq
#print axioms purity_splice_excision
#print axioms purity_splice_no_excision

-- 4. CompactPSDTrace
#print axioms kernelComp
#print axioms kernelComp_apply
#print axioms kernelPow
#print axioms kernelPow_zero
#print axioms kernelPow_succ
#print axioms iteratedKernelTrace
#print axioms integralKernelCLM_kernelComp
#print axioms integralKernelCLM_kernelPow
#print axioms specOfKernel
#print axioms eigVec
#print axioms eigFun
#print axioms psdOp_eigVec
#print axioms eigVec_inner
#print axioms eigFun_ae_eq
#print axioms eigFun_integral_mul
#print axioms kernel_parseval_inner
#print axioms iteratedKernelTrace_eq_Z

-- 5. RectangularWilsonBase
#print axioms instNeZeroComp
#print axioms rectShift
#print axioms rectPlaq
#print axioms rectLocalDensity
#print axioms rectWilsonAction
#print axioms rectHaar
#print axioms instIsProbabilityMeasureRectHaar
#print axioms rectWilsonZ
#print axioms rectWilsonZ_diag
#print axioms rectWilsonZ_zero
#print axioms rectWilsonZ_perm
#print axioms sliceHaar
#print axioms gaugeHaar
#print axioms instIsProbabilityMeasureSliceHaar
#print axioms instIsOpenPosMeasureSliceHaar
#print axioms instIsProbabilityMeasureGaugeHaar
#print axioms instIsOpenPosMeasureGaugeHaar
#print axioms instIsMulRightInvariantGaugeHaar
#print axioms instNeZeroSnoc
#print axioms spatialShift
#print axioms spatialPlaq
#print axioms spatialHalfWeight
#print axioms wilsonSqrtKernel
#print axioms wilsonSqrtKernel_apply
#print axioms wilsonTransferKernel
#print axioms kernelGram_wilsonSqrtKernel
#print axioms wilsonTransferKernel_pos
#print axioms integral_kernelGram_wilsonSqrtKernel_pos
#print axioms rectSliceAt
#print axioms continuous_rectSliceAt
#print axioms rectWilson_slice_integral
#print axioms rectWilsonZ_eq_cyclic_trace

-- 6. WilsonSpectralCapstone4D
#print axioms continuousMap_prod_sm
#print axioms chain_integral
#print axioms cyclic_trace_eq_iteratedKernelTrace
#print axioms wilsonCoupledBox4D
#print axioms wilsonCoupledBox4D_diag
#print axioms wilsonCoupledBox4D_zero
#print axioms wilson_conditional_physical_rate
#print axioms continuous_rectBoltz
#print axioms wilson_strong_coupling_purity_and_gap

-- 7. KernelMercer
#print axioms kernelGram_hasSum
#print axioms kernelPow_hasSum
#print axioms kernelPow_eq_tsum

-- 8. CyclicSliceIntegrals
#print axioms cyclic_oneSlice_integral
#print axioms cyclic_twoSlice_integral

-- 9. PeriodicSliceBridge
#print axioms matEntry
#print axioms periodic_kernel_cov_le

-- 10. WilsonPeriodicCov4D
#print axioms wilsonSliceExp
#print axioms wilsonSliceVar
#print axioms wilsonTwoSliceCov
#print axioms wilson_periodic_twoSlice_cov_le

-- Concrete typed non-vacuity checks
example : (wilsonCoupledBox4D 0 le_rfl).Z (fun _ => 2) = 1 :=
  wilsonCoupledBox4D_zero (fun _ => 2) (fun _ => le_rfl)

example : (wilsonCoupledBox4D (1 / 400000) (by norm_num)).Z (fun _ => 4) =
    StatementsV3.wilsonPartitionFunction 2 4 (1 / 400000) :=
  wilsonCoupledBox4D_diag (1 / 400000) (by norm_num) 4 (by omega)

example : 1 - 1 / 100 ≤ (wilsonCoupledBox4D (1 / 400000) (by norm_num)).purityLast (fun _ => 4) 2 :=
  (wilson_strong_coupling_purity_and_gap (1 / 400000) (by norm_num) (by norm_num)).1

example : ∃ T : Matrix (Fin 2) (Fin 2) ℝ, T.PosSemidef ∧ (∀ a b : Fin 2, 0 < T a b) ∧
    (∀ k : ℕ, (T ^ k).trace = 1 + (1 / 2 : ℝ) ^ k) ∧
    (∃ v₀ v₁ : Fin 2 → ℝ, v₀ ⬝ᵥ v₀ = 1 ∧ v₁ ⬝ᵥ v₁ = 1 ∧ v₀ ⬝ᵥ v₁ = 0 ∧ T.mulVec v₀ = v₀ ∧ T.mulVec v₁ = (1 / 2 : ℝ) • v₁) ∧
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    0 < matVar T F 4 ∧ (1 - (1 / 10 : ℝ)) * matVar T F 4 < matCov T F 4 2 :=
  periodic_l2_counterexample (r := 1 / 2) (ε := 1 / 10) (by norm_num) (by norm_num) (N := 4) (t := 2) (by omega) (by omega) (by omega) (by norm_num) (by norm_num)

example (f g : C(SliceConfig (fun _ : Fin 3 => 2), ℝ)) :
    let s := specOfKernel (sliceHaar (fun _ : Fin 3 => 2)) (wilsonSqrtKernel 1 zero_le_one (fun _ : Fin 3 => 2))
      (integral_kernelGram_wilsonSqrtKernel_pos 1 zero_le_one (fun _ : Fin 3 => 2))
    |wilsonTwoSliceCov 1 (fun _ : Fin 3 => 2) 4 2 f g| ≤
      ((s.lam 1 / s.lam 0) ^ 2 + (s.lam 1 / s.lam 0) ^ (4 - 2) + (1 - s.purity 4) / s.purity 4) *
        (Real.sqrt (wilsonSliceVar 1 (fun _ : Fin 3 => 2) 4 f) * Real.sqrt (wilsonSliceVar 1 (fun _ : Fin 3 => 2) 4 g)) +
      (1 - s.purity 4) * (‖f - ContinuousMap.const _ (wilsonSliceExp 1 (fun _ : Fin 3 => 2) 4 f)‖ *
        ‖g - ContinuousMap.const _ (wilsonSliceExp 1 (fun _ : Fin 3 => 2) 4 g)‖) :=
  wilson_periodic_twoSlice_cov_le 1 zero_le_one (fun _ : Fin 3 => 2) (N := 4) (t := 2) (by omega) (by omega) (by omega) f g
