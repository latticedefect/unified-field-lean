import Vendor.Whole.Dec30.WaveSystem.EisensteinLine
import Vendor.Whole.Dec30.WaveSystem.PhiBound
import Vendor.Whole.Dec30.WaveSystem.Profile
import Vendor.Whole.Dec30.WaveSystem.HalfPoint
import Vendor.Whole.Dec30.WaveSystem.Plancherel
import Vendor.Whole.Dec30.WaveSystem.ContinuousSpectrum
import Vendor.Whole.Dec30.WaveSystem.Resonances
import Vendor.Whole.Dec30.WaveSystem.ModularSpectrum
import Vendor.Whole.Dec30.WaveSystem.Wired
import Vendor.Whole.Dec30.WaveSystem.EvenCoeff
import Vendor.Whole.Dec30.WaveSystem.EvenSector

/-! `#print axioms` for layer 1a of the wave system and the bound on `φ` (2c) (expected: `propext`, `Classical.choice`, `Quot.sound`). -/

#print axioms RH.WaveSystem.completedZeta_ne_zero_of_one_le_re
#print axioms RH.WaveSystem.eisCont_eq
#print axioms RH.WaveSystem.lambda_line_ne
#print axioms RH.WaveSystem.lambda_line_ne'
#print axioms RH.WaveSystem.eisCont_differentiableAt_line
#print axioms RH.WaveSystem.eisCont_functional
#print axioms RH.WaveSystem.eisCont_line
#print axioms RH.WaveSystem.eisCont_unique
#print axioms RH.WaveSystem.norm_phi_le_of_im_pos
#print axioms RH.WaveSystem.norm_phi_le
#print axioms RH.WaveSystem.norm_phi_le_two_mul
#print axioms RH.WaveSystem.gapFn_eq
#print axioms RH.WaveSystem.ctFill_eq
#print axioms RH.WaveSystem.continuousAt_ctFill₂
#print axioms RH.WaveSystem.ctPair_eq_ctFill
#print axioms RH.WaveSystem.continuousOn_eisStar_all
#print axioms RH.WaveSystem.lap1_eisStar_all
#print axioms RH.WaveSystem.lap1_eisCont_all
#print axioms RH.WaveSystem.contDiffOn_eisStar_all
#print axioms RH.WaveSystem.lap1_eisStar_half
#print axioms RH.WaveSystem.integral_eisStar_half
#print axioms RH.WaveSystem.plancherel_pseis
#print axioms RH.WaveSystem.eisCoeff_eq
#print axioms RH.WaveSystem.plancherel_pseis_spectral
#print axioms RH.WaveSystem.norm_sq_pseis
#print axioms RH.WaveSystem.mem_cusp_iff
#print axioms RH.WaveSystem.decomp_pseis
#print axioms RH.WaveSystem.cconst_lap
#print axioms RH.WaveSystem.Qv_lap
#print axioms RH.WaveSystem.eisTransform_lap
#print axioms RH.WaveSystem.eisHalf_lap
#print axioms RH.WaveSystem.continuous_spectrum
#print axioms RH.WaveSystem.resVec_mem_K
#print axioms RH.WaveSystem.resVec_ne_zero
#print axioms RH.WaveSystem.wave_resVec_sub_mem_Dp
#print axioms RH.WaveSystem.Z_resVec
#print axioms RH.WaveSystem.surface_isEigen_of_pole
#print axioms RH.WaveSystem.surface_modularSpectrum_mpr
#print axioms RH.WaveSystem.surface_resonance_decay
#print axioms RH.WaveSystem.surface_vertical_imp_rh
#print axioms RH.WaveSystem.surface_modularSpectrum
#print axioms RH.WaveSystem.surface_isEigen_iff_zeta
#print axioms RH.WaveSystem.laxPhillips_modular_exists
#print axioms RH.WaveSystem.surface_rh_iff_vertical
#print axioms RH.WaveSystem.surface_rh_iff_decay
#print axioms RH.WaveSystem.surface_spectrum_vertical
#print axioms RH.WaveSystem.surface_isEigen_iff_res
#print axioms RH.WaveSystem.surface_eigen_lattice_mode
#print axioms RH.WaveSystem.lattice_mode_surface
#print axioms RH.WaveSystem.surface_spectrum_inner_depth
#print axioms RH.WaveSystem.resonances_inner_horizon
#print axioms RH.WaveSystem.msKernel_self_re_nonneg
#print axioms RH.WaveSystem.inner_resVec
#print axioms RH.WaveSystem.inner_resVec_ne_zero
#print axioms RH.WaveSystem.EvenCoeff.integrable_coeff_sq_of
#print axioms RH.WaveSystem.EvenCoeff.psiE_refl
#print axioms RH.WaveSystem.EvenCoeff.dI_psiE_refl
#print axioms RH.WaveSystem.EvenCoeff.integrableOn_strip_psiE
#print axioms RH.WaveSystem.EvenCoeff.evenCoeffL2_psiE
#print axioms RH.WaveSystem.EvenCoeff.evenCoeffL2_eigen
#print axioms RH.WaveSystem.EvenCoeff.psiE_inv
#print axioms RH.WaveSystem.EvenCoeff.psiE_negconj
#print axioms RH.WaveSystem.EvenCoeff.psiE_ct_full
#print axioms RH.WaveSystem.EvenCoeff.symWave_psiE
#print axioms RH.WaveSystem.EvenCoeff.symWave_eigen
#print axioms RH.WaveSystem.EvenSector.even_waves_of_selberg
#print axioms RH.WaveSystem.EvenSector.even_sector
