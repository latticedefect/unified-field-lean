import Vendor.Whole.Dec30.WaveSystem.TrackE1.HalfLine

/-!
# Track E1: the axioms of every theorem

`#print axioms` on every theorem of `Vendor/Whole/Dec30/WaveSystem/TrackE1/`. Proved means only `propext`,
`Classical.choice`, `Quot.sound`: no `sorry`, no new `axiom`.
-/

-- The headline statements and the constructions they are about
#print axioms RH.WaveSystem.TrackE1.eisTransform
#print axioms RH.WaveSystem.TrackE1.eisHalf
#print axioms RH.WaveSystem.TrackE1.Hc
#print axioms RH.WaveSystem.TrackE1.Sym
#print axioms RH.WaveSystem.TrackE1.Jop
#print axioms RH.WaveSystem.TrackE1.symEquiv
#print axioms RH.WaveSystem.TrackE1.oneH_mem_closure
#print axioms RH.WaveSystem.TrackE1.decomp_three
#print axioms RH.WaveSystem.TrackE1.eisTransform_pseis
#print axioms RH.WaveSystem.TrackE1.range_eisTransform
#print axioms RH.WaveSystem.TrackE1.exists_eisTransform_ne_zero
#print axioms RH.WaveSystem.TrackE1.eisHalf_pseis_ae

-- ProfileSpace.lean
#print axioms RH.WaveSystem.TrackE1.Profile.k_injective
#print axioms RH.WaveSystem.TrackE1.Profile.k_zero
#print axioms RH.WaveSystem.TrackE1.Profile.k_add
#print axioms RH.WaveSystem.TrackE1.Profile.k_neg
#print axioms RH.WaveSystem.TrackE1.Profile.k_sub
#print axioms RH.WaveSystem.TrackE1.Profile.k_smul
#print axioms RH.WaveSystem.TrackE1.Profile.k_nsmul
#print axioms RH.WaveSystem.TrackE1.Profile.k_zsmul
#print axioms RH.WaveSystem.TrackE1.Profile.h_add
#print axioms RH.WaveSystem.TrackE1.Profile.h_smul
#print axioms RH.WaveSystem.TrackE1.hhat_add
#print axioms RH.WaveSystem.TrackE1.hhat_smul
#print axioms RH.WaveSystem.TrackE1.eisT_add
#print axioms RH.WaveSystem.TrackE1.eisT_smul
#print axioms RH.WaveSystem.TrackE1.pseis_add
#print axioms RH.WaveSystem.TrackE1.pseis_smul'
#print axioms RH.WaveSystem.TrackE1.pseisH_add
#print axioms RH.WaveSystem.TrackE1.pseisH_smul
#print axioms RH.WaveSystem.TrackE1.pseisL_apply
#print axioms RH.WaveSystem.TrackE1.span_range_pseisH

-- Constants.lean
#print axioms RH.WaveSystem.TrackE1.inner_oneH_self
#print axioms RH.WaveSystem.TrackE1.norm_oneH_sq
#print axioms RH.WaveSystem.TrackE1.inner_oneH_Qv
#print axioms RH.WaveSystem.TrackE1.norm_three_div_pi
#print axioms RH.WaveSystem.TrackE1.norm_sq_Qv
#print axioms RH.WaveSystem.TrackE1.integral_norm_hhat_sq
#print axioms RH.WaveSystem.TrackE1.integrable_norm_hhat_sq
#print axioms RH.WaveSystem.TrackE1.norm_phi_line_neg
#print axioms RH.WaveSystem.TrackE1.integral_norm_eisT_sq_le
#print axioms RH.WaveSystem.TrackE1.norm_sq_Qv_le
#print axioms RH.WaveSystem.TrackE1.hhat_shift_one
#print axioms RH.WaveSystem.TrackE1.wt_shift
#print axioms RH.WaveSystem.TrackE1.tendsto_shift
#print axioms RH.WaveSystem.TrackE1.hhat_bump_one
#print axioms RH.WaveSystem.TrackE1.hhat_bump_ne
#print axioms RH.WaveSystem.TrackE1.oneH_mem_closure

-- Decomp.lean
#print axioms RH.WaveSystem.TrackE1.mem_Hc
#print axioms RH.WaveSystem.TrackE1.oneH_mem_Kc
#print axioms RH.WaveSystem.TrackE1.pseisH_mem_Kc
#print axioms RH.WaveSystem.TrackE1.span_one_le_Kc
#print axioms RH.WaveSystem.TrackE1.isClosed_Kc
#print axioms RH.WaveSystem.TrackE1.isClosed_Hc
#print axioms RH.WaveSystem.TrackE1.one_sup_Hc
#print axioms RH.WaveSystem.TrackE1.decomp_three
#print axioms RH.WaveSystem.TrackE1.Hc_orth_one
#print axioms RH.WaveSystem.TrackE1.one_orth_Hc
#print axioms RH.WaveSystem.TrackE1.Kc_orth_cusp
#print axioms RH.WaveSystem.TrackE1.Hc_orth_cusp
#print axioms RH.WaveSystem.TrackE1.one_orth_cusp

-- Transform.lean
#print axioms RH.WaveSystem.TrackE1.continuous_hL
#print axioms RH.WaveSystem.TrackE1.memLp_hL
#print axioms RH.WaveSystem.TrackE1.hL_add
#print axioms RH.WaveSystem.TrackE1.hL_smul
#print axioms RH.WaveSystem.TrackE1.hL_neg
#print axioms RH.WaveSystem.TrackE1.continuous_uL
#print axioms RH.WaveSystem.TrackE1.norm_uL
#print axioms RH.WaveSystem.TrackE1.ae_ne_zero
#print axioms RH.WaveSystem.TrackE1.uL_eq
#print axioms RH.WaveSystem.TrackE1.eisT_ae
#print axioms RH.WaveSystem.TrackE1.memLp_refl
#print axioms RH.WaveSystem.TrackE1.memLp_eisT
#print axioms RH.WaveSystem.TrackE1.eisTL2_ae
#print axioms RH.WaveSystem.TrackE1.eisTL2_add
#print axioms RH.WaveSystem.TrackE1.eisTL2_smul
#print axioms RH.WaveSystem.TrackE1.norm_sq_toLp
#print axioms RH.WaveSystem.TrackE1.norm_sq_eisTL2
#print axioms RH.WaveSystem.TrackE1.Qv_add
#print axioms RH.WaveSystem.TrackE1.Qv_smul
#print axioms RH.WaveSystem.TrackE1.Qv_mem_Hc
#print axioms RH.WaveSystem.TrackE1.coe_QcL
#print axioms RH.WaveSystem.TrackE1.continuous_projOff
#print axioms RH.WaveSystem.TrackE1.projOff_of_inner
#print axioms RH.WaveSystem.TrackE1.projOff_pseisH
#print axioms RH.WaveSystem.TrackE1.denseRange_QcL
#print axioms RH.WaveSystem.TrackE1.norm_kap_sq
#print axioms RH.WaveSystem.TrackE1.norm_EL
#print axioms RH.WaveSystem.TrackE1.eisTransformCLM_QcL
#print axioms RH.WaveSystem.TrackE1.norm_eisTransformCLM
#print axioms RH.WaveSystem.TrackE1.eisTransform_apply
#print axioms RH.WaveSystem.TrackE1.eisTransform_pseis
#print axioms RH.WaveSystem.TrackE1.eisTransform_pseis_ae
#print axioms RH.WaveSystem.TrackE1.inner_eisTransform
#print axioms RH.WaveSystem.TrackE1.norm_eisTransform_pseis

-- LineDense.lean
#print axioms RH.WaveSystem.TrackE1.AL_add_aux
#print axioms RH.WaveSystem.TrackE1.AL_smul_aux
#print axioms RH.WaveSystem.TrackE1.AL_ae
#print axioms RH.WaveSystem.TrackE1.hhat_dilate
#print axioms RH.WaveSystem.TrackE1.hL_dilate
#print axioms RH.WaveSystem.TrackE1.tilt_testQ
#print axioms RH.WaveSystem.TrackE1.coe_tiltS
#print axioms RH.WaveSystem.TrackE1.AL_dilate
#print axioms RH.WaveSystem.TrackE1.orth_range_AL
#print axioms RH.WaveSystem.TrackE1.closure_range_AL
#print axioms RH.WaveSystem.TrackE1.denseRange_AL

-- Range.lean
#print axioms RH.WaveSystem.TrackE1.phi_conj_line
#print axioms RH.WaveSystem.TrackE1.phi_mul_line
#print axioms RH.WaveSystem.TrackE1.eisT_neg
#print axioms RH.WaveSystem.TrackE1.uL_neg_eq
#print axioms RH.WaveSystem.TrackE1.uL_mul_uL_neg
#print axioms RH.WaveSystem.TrackE1.ae_comp_neg
#print axioms RH.WaveSystem.TrackE1.Jop_add_aux
#print axioms RH.WaveSystem.TrackE1.Jop_smul_aux
#print axioms RH.WaveSystem.TrackE1.Jop_norm_aux
#print axioms RH.WaveSystem.TrackE1.Jop_ae
#print axioms RH.WaveSystem.TrackE1.Jop_Jop
#print axioms RH.WaveSystem.TrackE1.mem_Sym_iff_J
#print axioms RH.WaveSystem.TrackE1.isClosed_Sym
#print axioms RH.WaveSystem.TrackE1.mem_Sym
#print axioms RH.WaveSystem.TrackE1.eisTL2_eq
#print axioms RH.WaveSystem.TrackE1.eisTL2_mem_Sym
#print axioms RH.WaveSystem.TrackE1.range_le_Sym
#print axioms RH.WaveSystem.TrackE1.isClosed_range_eisTransform
#print axioms RH.WaveSystem.TrackE1.kap_ne_zero
#print axioms RH.WaveSystem.TrackE1.eisTL2_mem_range
#print axioms RH.WaveSystem.TrackE1.Sym_le_range
#print axioms RH.WaveSystem.TrackE1.range_eisTransform
#print axioms RH.WaveSystem.TrackE1.Sym_ne_bot
#print axioms RH.WaveSystem.TrackE1.exists_eisTransform_ne_zero

-- HalfLine.lean
#print axioms RH.WaveSystem.TrackE1.norm_sq_Lp
#print axioms RH.WaveSystem.TrackE1.norm_neg_Sym
#print axioms RH.WaveSystem.TrackE1.integral_norm_sq_Sym
#print axioms RH.WaveSystem.TrackE1.resL_ae
#print axioms RH.WaveSystem.TrackE1.rt2_mul_irt2
#print axioms RH.WaveSystem.TrackE1.norm_rt2_sq
#print axioms RH.WaveSystem.TrackE1.norm_resSym
#print axioms RH.WaveSystem.TrackE1.preimage_neg_Ioi
#print axioms RH.WaveSystem.TrackE1.mp_neg_half
#print axioms RH.WaveSystem.TrackE1.memLp_extFun
#print axioms RH.WaveSystem.TrackE1.extL_ae
#print axioms RH.WaveSystem.TrackE1.extFun_neg
#print axioms RH.WaveSystem.TrackE1.extL_mem_Sym
#print axioms RH.WaveSystem.TrackE1.resSym_ext
#print axioms RH.WaveSystem.TrackE1.resSym_surjective
#print axioms RH.WaveSystem.TrackE1.eisSym_surjective
#print axioms RH.WaveSystem.TrackE1.eisHalf_apply
#print axioms RH.WaveSystem.TrackE1.rt2_mul_kap
#print axioms RH.WaveSystem.TrackE1.eisHalf_pseis_ae
#print axioms RH.WaveSystem.TrackE1.norm_sq_Qv_half
