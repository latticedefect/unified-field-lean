import Vendor.Whole.Dec30.WaveSystem.TrackF2.Incoming

/-!
# Wave system, layer L3, Track F2: axiom check

`#print axioms` on every theorem and definition of `WaveSystem/TrackF2/` (modules `Modulation`, `FourierShift`, `Dilation`,
`Energy`, `TransRep`, `Automorphic`, `Outgoing`, `Incoming`). Proved means each line shows only `propext`, `Classical.choice`,
`Quot.sound`: no `sorryAx`, no new axiom.

The headline statements: `modL2_add`, `continuous_modL2` (the modulation group); **`fourier_transl`**, `fourierInv_transl`,
**`fourier_modL2`**, `transl_eq_conj` (Fourier turns translation into modulation on `L²(ℝ)`); `dil_modL2`, `dil_transl`;
**`integral_norm_sq_gluFun`**, **`gluE`**, **`gluE_waveFun`**, `wave_eq`, `wave_add`, `continuous_wave` (the energy space in
spectral coordinates and the free wave group); **`Rf_modL2`**, **`transRep_wave`**, `inRep_wave`, `outRep_wave`,
**`outRep_eq_scat`**, `scat_transl` (the translation representations and the scattering operator); **`memLp_tEis`**,
**`norm_sq_energyData`**, `transRep_wave_energy` (automorphic energy data); **`hhat_velP`**, **`outRep_outData`**,
**`outRep_outData_support`**, **`outRep_mem_Dp`**, **`energy_outData`** (the outgoing representation of cusp data is the
profile); **`inRep_inData`**, **`inRep_mem_Dm`**, **`outRep_inData`** (incoming cusp data, and the scattering operator acting
on its profile).

What is not here: nothing beyond the module docstrings' "What is not here".
-/

-- Modulation.lean
#print axioms RH.WaveSystem.TrackF2.memLp_mul
#print axioms RH.WaveSystem.TrackF2.mulL
#print axioms RH.WaveSystem.TrackF2.coeFn_mulL
#print axioms RH.WaveSystem.TrackF2.mulL_mulL
#print axioms RH.WaveSystem.TrackF2.mulL_one
#print axioms RH.WaveSystem.TrackF2.norm_mulL
#print axioms RH.WaveSystem.TrackF2.norm_conj_eq
#print axioms RH.WaveSystem.TrackF2.mul_conj_eq_one
#print axioms RH.WaveSystem.TrackF2.measurable_conj_comp
#print axioms RH.WaveSystem.TrackF2.mulL_conj_right
#print axioms RH.WaveSystem.TrackF2.mulU
#print axioms RH.WaveSystem.TrackF2.mulU_apply
#print axioms RH.WaveSystem.TrackF2.coeFn_mulU
#print axioms RH.WaveSystem.TrackF2.norm_mul_one
#print axioms RH.WaveSystem.TrackF2.mulU_mul
#print axioms RH.WaveSystem.TrackF2.chr
#print axioms RH.WaveSystem.TrackF2.norm_chr
#print axioms RH.WaveSystem.TrackF2.continuous_chr
#print axioms RH.WaveSystem.TrackF2.measurable_chr
#print axioms RH.WaveSystem.TrackF2.chr_add
#print axioms RH.WaveSystem.TrackF2.chr_zero
#print axioms RH.WaveSystem.TrackF2.chr_mul_comm
#print axioms RH.WaveSystem.TrackF2.chr_eq_cos_sin
#print axioms RH.WaveSystem.TrackF2.modL2
#print axioms RH.WaveSystem.TrackF2.coeFn_modL2
#print axioms RH.WaveSystem.TrackF2.modL2_add
#print axioms RH.WaveSystem.TrackF2.modL2_zero
#print axioms RH.WaveSystem.TrackF2.norm_sq_modL2_sub
#print axioms RH.WaveSystem.TrackF2.norm_chr_sub_le
#print axioms RH.WaveSystem.TrackF2.continuous_modL2

-- FourierShift.lean
#print axioms RH.WaveSystem.TrackF2.fourier_comp_sub
#print axioms RH.WaveSystem.TrackF2.fourierInv_comp_sub
#print axioms RH.WaveSystem.TrackF2.transl_toLp
#print axioms RH.WaveSystem.TrackF2.coe_compSubConst
#print axioms RH.WaveSystem.TrackF2.fourier_transl_toLp
#print axioms RH.WaveSystem.TrackF2.fourierInv_transl_toLp
#print axioms RH.WaveSystem.TrackF2.denseRange_schwartz
#print axioms RH.WaveSystem.TrackF2.fourier_transl
#print axioms RH.WaveSystem.TrackF2.fourierInv_transl
#print axioms RH.WaveSystem.TrackF2.fourier_modL2
#print axioms RH.WaveSystem.TrackF2.transl_eq_conj
#print axioms RH.WaveSystem.TrackF2.modL2_eq_conj

-- Dilation.lean
#print axioms RH.WaveSystem.TrackF2.sqc
#print axioms RH.WaveSystem.TrackF2.norm_sqc_sq
#print axioms RH.WaveSystem.TrackF2.sqc_mul
#print axioms RH.WaveSystem.TrackF2.mp_mul
#print axioms RH.WaveSystem.TrackF2.ae_comp_mul
#print axioms RH.WaveSystem.TrackF2.memLp_dil
#print axioms RH.WaveSystem.TrackF2.dil_add_aux
#print axioms RH.WaveSystem.TrackF2.dil_smul_aux
#print axioms RH.WaveSystem.TrackF2.norm_dil_aux
#print axioms RH.WaveSystem.TrackF2.dilIso
#print axioms RH.WaveSystem.TrackF2.coeFn_dilIso
#print axioms RH.WaveSystem.TrackF2.dilIso_dilIso
#print axioms RH.WaveSystem.TrackF2.dilIso_one
#print axioms RH.WaveSystem.TrackF2.dilIso_eq_one
#print axioms RH.WaveSystem.TrackF2.dil
#print axioms RH.WaveSystem.TrackF2.dil_apply
#print axioms RH.WaveSystem.TrackF2.coeFn_dil
#print axioms RH.WaveSystem.TrackF2.dil_dil
#print axioms RH.WaveSystem.TrackF2.dil_modL2
#print axioms RH.WaveSystem.TrackF2.dil_transl

-- Energy.lean
#print axioms RH.WaveSystem.TrackF2.ae_pos
#print axioms RH.WaveSystem.TrackF2.ae_neg
#print axioms RH.WaveSystem.TrackF2.irt2_mul_irt2
#print axioms RH.WaveSystem.TrackF2.norm_irt2_sq
#print axioms RH.WaveSystem.TrackF2.gluFun
#print axioms RH.WaveSystem.TrackF2.gluFun_pos
#print axioms RH.WaveSystem.TrackF2.gluFun_neg
#print axioms RH.WaveSystem.TrackF2.memLp_gluFun
#print axioms RH.WaveSystem.TrackF2.par_I
#print axioms RH.WaveSystem.TrackF2.integrableOn_sq
#print axioms RH.WaveSystem.TrackF2.integral_norm_sq_gluFun
#print axioms RH.WaveSystem.TrackF2.glu0
#print axioms RH.WaveSystem.TrackF2.glu0_ae
#print axioms RH.WaveSystem.TrackF2.glu0_add
#print axioms RH.WaveSystem.TrackF2.glu0_smul
#print axioms RH.WaveSystem.TrackF2.norm_glu
#print axioms RH.WaveSystem.TrackF2.gluIso
#print axioms RH.WaveSystem.TrackF2.reflL
#print axioms RH.WaveSystem.TrackF2.reflL_ae
#print axioms RH.WaveSystem.TrackF2.invA
#print axioms RH.WaveSystem.TrackF2.invB
#print axioms RH.WaveSystem.TrackF2.invA_ae
#print axioms RH.WaveSystem.TrackF2.invB_ae
#print axioms RH.WaveSystem.TrackF2.gluE_inv
#print axioms RH.WaveSystem.TrackF2.gluE
#print axioms RH.WaveSystem.TrackF2.gluE_apply
#print axioms RH.WaveSystem.TrackF2.coeFn_gluE
#print axioms RH.WaveSystem.TrackF2.cosM
#print axioms RH.WaveSystem.TrackF2.sinM
#print axioms RH.WaveSystem.TrackF2.measurable_cosM
#print axioms RH.WaveSystem.TrackF2.measurable_sinM
#print axioms RH.WaveSystem.TrackF2.norm_cosM_le
#print axioms RH.WaveSystem.TrackF2.norm_sinM_le
#print axioms RH.WaveSystem.TrackF2.mcos
#print axioms RH.WaveSystem.TrackF2.msin
#print axioms RH.WaveSystem.TrackF2.waveFun
#print axioms RH.WaveSystem.TrackF2.waveFun_fst_ae
#print axioms RH.WaveSystem.TrackF2.waveFun_snd_ae
#print axioms RH.WaveSystem.TrackF2.gluE_waveFun
#print axioms RH.WaveSystem.TrackF2.wave
#print axioms RH.WaveSystem.TrackF2.wave_apply
#print axioms RH.WaveSystem.TrackF2.wave_eq
#print axioms RH.WaveSystem.TrackF2.gluE_wave
#print axioms RH.WaveSystem.TrackF2.wave_add
#print axioms RH.WaveSystem.TrackF2.wave_zero
#print axioms RH.WaveSystem.TrackF2.continuous_wave

-- TransRep.lean
#print axioms RH.WaveSystem.TrackF2.Rf
#print axioms RH.WaveSystem.TrackF2.Rf_apply
#print axioms RH.WaveSystem.TrackF2.Rf_modL2
#print axioms RH.WaveSystem.TrackF2.transRep
#print axioms RH.WaveSystem.TrackF2.transRep_apply
#print axioms RH.WaveSystem.TrackF2.transRep_wave
#print axioms RH.WaveSystem.TrackF2.transRep_symm_transl
#print axioms RH.WaveSystem.TrackF2.mulU_modL2
#print axioms RH.WaveSystem.TrackF2.mIn
#print axioms RH.WaveSystem.TrackF2.mSc
#print axioms RH.WaveSystem.TrackF2.mOut
#print axioms RH.WaveSystem.TrackF2.measurable_mIn
#print axioms RH.WaveSystem.TrackF2.measurable_mSc
#print axioms RH.WaveSystem.TrackF2.measurable_mOut
#print axioms RH.WaveSystem.TrackF2.norm_mIn
#print axioms RH.WaveSystem.TrackF2.norm_mSc
#print axioms RH.WaveSystem.TrackF2.norm_mOut
#print axioms RH.WaveSystem.TrackF2.mOut_pos
#print axioms RH.WaveSystem.TrackF2.mOut_nonpos
#print axioms RH.WaveSystem.TrackF2.mIn_nonpos
#print axioms RH.WaveSystem.TrackF2.MIn
#print axioms RH.WaveSystem.TrackF2.MOut
#print axioms RH.WaveSystem.TrackF2.MSc
#print axioms RH.WaveSystem.TrackF2.inRep
#print axioms RH.WaveSystem.TrackF2.outRep
#print axioms RH.WaveSystem.TrackF2.inRep_apply
#print axioms RH.WaveSystem.TrackF2.outRep_apply
#print axioms RH.WaveSystem.TrackF2.inRep_wave
#print axioms RH.WaveSystem.TrackF2.outRep_wave
#print axioms RH.WaveSystem.TrackF2.scat
#print axioms RH.WaveSystem.TrackF2.scat_apply
#print axioms RH.WaveSystem.TrackF2.outRep_eq_scat
#print axioms RH.WaveSystem.TrackF2.scat_transl

-- Automorphic.lean
#print axioms RH.WaveSystem.TrackF2.abs_le_quarter_add_sq
#print axioms RH.WaveSystem.TrackF2.memLp_tEis
#print axioms RH.WaveSystem.TrackF2.specA
#print axioms RH.WaveSystem.TrackF2.specA_ae
#print axioms RH.WaveSystem.TrackF2.energyData
#print axioms RH.WaveSystem.TrackF2.transRep_wave_energy
#print axioms RH.WaveSystem.TrackF2.wave_energyData_fst
#print axioms RH.WaveSystem.TrackF2.wave_energyData_snd
#print axioms RH.WaveSystem.TrackF2.norm_sq_specA
#print axioms RH.WaveSystem.TrackF2.norm_sq_QcL
#print axioms RH.WaveSystem.TrackF2.re_inner_ae
#print axioms RH.WaveSystem.TrackF2.re_inner_lap
#print axioms RH.WaveSystem.TrackF2.integrableOn_lapw
#print axioms RH.WaveSystem.TrackF2.norm_sq_energyData
#print axioms RH.WaveSystem.TrackF2.norm_sq_transRep_energy

-- Outgoing.lean
#print axioms RH.WaveSystem.TrackF2.velP
#print axioms RH.WaveSystem.TrackF2.velP_k
#print axioms RH.WaveSystem.TrackF2.hhat_velP
#print axioms RH.WaveSystem.TrackF2.velP_k_eq_zero
#print axioms RH.WaveSystem.TrackF2.hasDerivAt_tilt_half
#print axioms RH.WaveSystem.TrackF2.tilt_velP
#print axioms RH.WaveSystem.TrackF2.kapS
#print axioms RH.WaveSystem.TrackF2.coe_kapS
#print axioms RH.WaveSystem.TrackF2.fourierInv_kapS
#print axioms RH.WaveSystem.TrackF2.outData
#print axioms RH.WaveSystem.TrackF2.eisHalf_QcL_ae
#print axioms RH.WaveSystem.TrackF2.const_one
#print axioms RH.WaveSystem.TrackF2.coeFn_MOut
#print axioms RH.WaveSystem.TrackF2.dil_MOut_outData
#print axioms RH.WaveSystem.TrackF2.outRep_outData
#print axioms RH.WaveSystem.TrackF2.outRep_outData_support
#print axioms RH.WaveSystem.TrackF2.transl_support
#print axioms RH.WaveSystem.TrackF2.outRep_wave_outData_support
#print axioms RH.WaveSystem.TrackF2.outRep_mem_Dp
#print axioms RH.WaveSystem.TrackF2.norm_sq_outData
#print axioms RH.WaveSystem.TrackF2.energy_outData

-- Incoming.lean
#print axioms RH.WaveSystem.TrackF2.kapR
#print axioms RH.WaveSystem.TrackF2.kapRS
#print axioms RH.WaveSystem.TrackF2.coe_kapRS
#print axioms RH.WaveSystem.TrackF2.fourierInv_kapRS
#print axioms RH.WaveSystem.TrackF2.inData
#print axioms RH.WaveSystem.TrackF2.coeFn_MIn
#print axioms RH.WaveSystem.TrackF2.negEis_ae
#print axioms RH.WaveSystem.TrackF2.dil_MIn_inData
#print axioms RH.WaveSystem.TrackF2.inRep_inData
#print axioms RH.WaveSystem.TrackF2.outRep_inData
#print axioms RH.WaveSystem.TrackF2.inRep_inData_support
#print axioms RH.WaveSystem.TrackF2.transl_support_above
#print axioms RH.WaveSystem.TrackF2.inRep_wave_inData_support
#print axioms RH.WaveSystem.TrackF2.inRep_mem_Dm
