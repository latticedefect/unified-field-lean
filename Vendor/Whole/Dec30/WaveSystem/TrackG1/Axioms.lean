import Vendor.Whole.Dec30.WaveSystem.TrackG1.Resonance

/-!
# Wave system, layer L5, Track G1: axiom check

`#print axioms` on every theorem and definition of `WaveSystem/TrackG1/` (modules `ExpL`, `PhiFar`, `Decay`, `LineShift`,
`FourierSide`, `Orth`, `ContourGen`, `ExpRes`, `Resonance`). Proved means each line shows only `propext`, `Classical.choice`, `Quot.sound`: no `sorryAx`, no new
axiom.

The headline statements: **`scat_orth`** (`f ∈ DmL2ᗮ → g ∈ DmL2 → ⟪expL, g⟫ = 0 → ⟪f, scat g⟫ = 0`), **`scat_mem_DmL2`**,
**`Dp_orth_Dm`** (`D₊ ⊥ D₋` on the spectral energy space), `exists_nontrivial` (the hypotheses are met by nonzero vectors);
on the way: **`norm_phi_le_far`** (`‖φ‖ ≤ Cfar` on `Re s ≥ 3/2`), **`norm_hhat_le_decay`**, **`line_eq_zero`** (the contour),
**`inner_scat_profL_line`** (`⟪f, scat g⟫` on the critical line), **`inner_scat_test`**, **`exists_sub_mem_orth`**.
The stretch: **`res_orth`** (for a nontrivial zero `ρ`, `e_ρ = 1_{u<0} e^{(½ − ρ̄/2)u}` is orthogonal to `scat` of the
constrained incoming space), **`res_mem_K`** (the two conditions of Track G2's `mem_K_iff`, and `outRep⁻¹ e_ρ ≠ 0`),
**`shift_resL`**, **`phiT_one_sub_half`**, **`Rf_symm_resL`**, **`contour_gen`**.

What is not here: nothing beyond the module docstrings' "What is not here".
-/

-- ExpL.lean
#print axioms RH.WaveSystem.TrackG1.expFun
#print axioms RH.WaveSystem.TrackG1.expFun_of_neg
#print axioms RH.WaveSystem.TrackG1.expFun_of_nonneg
#print axioms RH.WaveSystem.TrackG1.memLp_expFun
#print axioms RH.WaveSystem.TrackG1.expL
#print axioms RH.WaveSystem.TrackG1.coeFn_expL
#print axioms RH.WaveSystem.TrackG1.inner_expL
#print axioms RH.WaveSystem.TrackG1.expL_mem_DmL2
#print axioms RH.WaveSystem.TrackG1.expL_ne_zero

-- PhiFar.lean
#print axioms RH.WaveSystem.TrackG1.betaC
#print axioms RH.WaveSystem.TrackG1.betaC_nonneg
#print axioms RH.WaveSystem.TrackG1.norm_betaIntegral_le
#print axioms RH.WaveSystem.TrackG1.norm_Gamma_half
#print axioms RH.WaveSystem.TrackG1.norm_Gamma_sub_half_le
#print axioms RH.WaveSystem.TrackG1.norm_Gammaℝ
#print axioms RH.WaveSystem.TrackG1.Cfar
#print axioms RH.WaveSystem.TrackG1.two_sub_pos
#print axioms RH.WaveSystem.TrackG1.Cfar_nonneg
#print axioms RH.WaveSystem.TrackG1.norm_div_completed_le
#print axioms RH.WaveSystem.TrackG1.norm_phi_le_far
#print axioms RH.WaveSystem.TrackG1.norm_phiT_le_far

-- Decay.lean
#print axioms RH.WaveSystem.TrackG1.halfT
#print axioms RH.WaveSystem.TrackG1.halfT_k
#print axioms RH.WaveSystem.TrackG1.hhat_halfT
#print axioms RH.WaveSystem.TrackG1.reflT
#print axioms RH.WaveSystem.TrackG1.reflT_k
#print axioms RH.WaveSystem.TrackG1.hhat_reflT
#print axioms RH.WaveSystem.TrackG1.halfT_supp
#print axioms RH.WaveSystem.TrackG1.conjP_supp
#print axioms RH.WaveSystem.TrackG1.reflT_supp
#print axioms RH.WaveSystem.TrackG1.lap_supp
#print axioms RH.WaveSystem.TrackG1.norm_hhat_le_of_ge
#print axioms RH.WaveSystem.TrackG1.one_add_sq_le_norm
#print axioms RH.WaveSystem.TrackG1.norm_hhat_le_decay

-- LineShift.lean
#print axioms RH.WaveSystem.TrackG1.conj_hhat_conjP
#print axioms RH.WaveSystem.TrackG1.conj_line
#print axioms RH.WaveSystem.TrackG1.conj_line_half
#print axioms RH.WaveSystem.TrackG1.line_eq_line
#print axioms RH.WaveSystem.TrackG1.norm_line_le
#print axioms RH.WaveSystem.TrackG1.line_eq_zero

-- FourierSide.lean
#print axioms RH.WaveSystem.TrackG1.profS
#print axioms RH.WaveSystem.TrackG1.tilt_zero
#print axioms RH.WaveSystem.TrackG1.coe_profS
#print axioms RH.WaveSystem.TrackG1.profL
#print axioms RH.WaveSystem.TrackG1.coeFn_profL
#print axioms RH.WaveSystem.TrackG1.fourierInv_profS
#print axioms RH.WaveSystem.TrackG1.dil_symm
#print axioms RH.WaveSystem.TrackG1.coeFn_Rf_symm_profL
#print axioms RH.WaveSystem.TrackG1.coeFn_MSc
#print axioms RH.WaveSystem.TrackG1.sqc_mul_self
#print axioms RH.WaveSystem.TrackG1.inner_scat_profL
#print axioms RH.WaveSystem.TrackG1.mSc_eq
#print axioms RH.WaveSystem.TrackG1.inner_scat_profL_line

-- Orth.lean
#print axioms RH.WaveSystem.TrackG1.ofRealProfile_k
#print axioms RH.WaveSystem.TrackG1.inner_profL_ofReal
#print axioms RH.WaveSystem.TrackG1.exists_pos_supp
#print axioms RH.WaveSystem.TrackG1.supp_le_of_tsupport
#print axioms RH.WaveSystem.TrackG1.ofReal_supp_ge
#print axioms RH.WaveSystem.TrackG1.ofReal_supp_le
#print axioms RH.WaveSystem.TrackG1.profL_sub_smul
#print axioms RH.WaveSystem.TrackG1.inner_expL_profL
#print axioms RH.WaveSystem.TrackG1.inner_scat_test
#print axioms RH.WaveSystem.TrackG1.inner_symm_scat
#print axioms RH.WaveSystem.TrackG1.exists_sub_mem_orth_of
#print axioms RH.WaveSystem.TrackG1.inner_scat_eq_zero_of
#print axioms RH.WaveSystem.TrackG1.exists_sub_mem_orth
#print axioms RH.WaveSystem.TrackG1.scat_mem_DmL2
#print axioms RH.WaveSystem.TrackG1.scat_orth
#print axioms RH.WaveSystem.TrackG1.scat_orth'
#print axioms RH.WaveSystem.TrackG1.Dp_orth_Dm
#print axioms RH.WaveSystem.TrackG1.shift_expL_one
#print axioms RH.WaveSystem.TrackG1.inner_expL_transl_neg_one
#print axioms RH.WaveSystem.TrackG1.exists_nontrivial

-- ContourGen.lean
#print axioms RH.WaveSystem.TrackG1.rect_identity_gen
#print axioms RH.WaveSystem.TrackG1.contour_gen
#print axioms RH.WaveSystem.TrackG1.tendsto_horizontal

-- ExpRes.lean
#print axioms RH.WaveSystem.TrackG1.resA
#print axioms RH.WaveSystem.TrackG1.resA_re
#print axioms RH.WaveSystem.TrackG1.conj_resA
#print axioms RH.WaveSystem.TrackG1.resFun
#print axioms RH.WaveSystem.TrackG1.resFun_of_neg
#print axioms RH.WaveSystem.TrackG1.resFun_of_nonneg
#print axioms RH.WaveSystem.TrackG1.memLp_resFun
#print axioms RH.WaveSystem.TrackG1.resL
#print axioms RH.WaveSystem.TrackG1.coeFn_resL
#print axioms RH.WaveSystem.TrackG1.resL_mem_DmL2
#print axioms RH.WaveSystem.TrackG1.resL_ne_zero
#print axioms RH.WaveSystem.TrackG1.resE
#print axioms RH.WaveSystem.TrackG1.norm_inv_le
#print axioms RH.WaveSystem.TrackG1.memLp_resE
#print axioms RH.WaveSystem.TrackG1.dilP
#print axioms RH.WaveSystem.TrackG1.dil_profL
#print axioms RH.WaveSystem.TrackG1.hhat_dilP
#print axioms RH.WaveSystem.TrackG1.sqc_two_pi_div
#print axioms RH.WaveSystem.TrackG1.coeFn_Rf_profL
#print axioms RH.WaveSystem.TrackG1.integral_exp_Iio
#print axioms RH.WaveSystem.TrackG1.inner_resL_Rf
#print axioms RH.WaveSystem.TrackG1.inner_resE
#print axioms RH.WaveSystem.TrackG1.Rf_symm_resL

-- Resonance.lean
#print axioms RH.WaveSystem.TrackG1.resPhi
#print axioms RH.WaveSystem.TrackG1.resPhi_eq
#print axioms RH.WaveSystem.TrackG1.resPhi_differentiableAt
#print axioms RH.WaveSystem.TrackG1.norm_inv_sub_le_re
#print axioms RH.WaveSystem.TrackG1.norm_inv_sub_le_im
#print axioms RH.WaveSystem.TrackG1.resF
#print axioms RH.WaveSystem.TrackG1.resF_differentiableAt
#print axioms RH.WaveSystem.TrackG1.continuous_resF_line
#print axioms RH.WaveSystem.TrackG1.norm_resF_far
#print axioms RH.WaveSystem.TrackG1.res_line_eq_line
#print axioms RH.WaveSystem.TrackG1.res_line_eq_zero
#print axioms RH.WaveSystem.TrackG1.mSc_eq_phiT
#print axioms RH.WaveSystem.TrackG1.inner_resL_scat
#print axioms RH.WaveSystem.TrackG1.res_orth_of
#print axioms RH.WaveSystem.TrackG1.phiT_one_sub_half
#print axioms RH.WaveSystem.TrackG1.re_one_sub_half
#print axioms RH.WaveSystem.TrackG1.resA_one_sub_half
#print axioms RH.WaveSystem.TrackG1.half_lt_re
#print axioms RH.WaveSystem.TrackG1.res_orth
#print axioms RH.WaveSystem.TrackG1.res_mem_DmL2
#print axioms RH.WaveSystem.TrackG1.res_mem_K
#print axioms RH.WaveSystem.TrackG1.shift_resL
#print axioms RH.WaveSystem.TrackG1.neg_resA_one_sub_half
