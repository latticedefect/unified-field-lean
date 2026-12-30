import Vendor.Whole.Dec30.WaveSystem.TrackC2.EvenExt
import Vendor.Whole.Dec30.WaveSystem.TrackC2.Realisation
import Vendor.Whole.Dec30.WaveSystem.TrackC2.Wirtinger

/-!
# Track C2: the axioms of every theorem

`#print axioms` on every theorem of `Vendor/Whole/Dec30/WaveSystem/TrackC2/`. Proved means only `propext`,
`Classical.choice`, `Quot.sound`.
-/

-- EvenExt.lean
#print axioms RH.WaveSystem.TrackC2.extE_of_mem
#print axioms RH.WaveSystem.TrackC2.extE_of_mem_tile
#print axioms RH.WaveSystem.TrackC2.extE_of_not
#print axioms RH.WaveSystem.TrackC2.ext_even
#print axioms RH.WaveSystem.TrackC2.EvenF.enorm
#print axioms RH.WaveSystem.TrackC2.measurable_extE
#print axioms RH.WaveSystem.TrackC2.EvenF.ae_eq
#print axioms RH.WaveSystem.TrackC2.measurable_EE
#print axioms RH.WaveSystem.TrackC2.even_EE
#print axioms RH.WaveSystem.TrackC2.EE_tile
#print axioms RH.WaveSystem.TrackC2.sq_EE
#print axioms RH.WaveSystem.TrackC2.EE_ae
#print axioms RH.WaveSystem.TrackC2.EE_add
#print axioms RH.WaveSystem.TrackC2.EE_smul
#print axioms RH.WaveSystem.TrackC2.local_L1E
#print axioms RH.WaveSystem.TrackC2.locInt_EE
#print axioms RH.WaveSystem.TrackC2.psiE_smooth
#print axioms RH.WaveSystem.TrackC2.psiE_add
#print axioms RH.WaveSystem.TrackC2.psiE_smul
#print axioms RH.WaveSystem.TrackC2.op_even
#print axioms RH.WaveSystem.TrackC2.psiE_even
#print axioms RH.WaveSystem.TrackC2.psiE_continuous
#print axioms RH.WaveSystem.TrackC2.bound_tileE
#print axioms RH.WaveSystem.TrackC2.psiE_sq
#print axioms RH.WaveSystem.TrackC2.memLp_psiE
#print axioms RH.WaveSystem.TrackC2.KopE_ae
#print axioms RH.WaveSystem.TrackC2.EE_KopE
#print axioms RH.WaveSystem.TrackC2.pair_symmE
#print axioms RH.WaveSystem.TrackC2.coe_ae_EE
#print axioms RH.WaveSystem.TrackC2.KopE_symm
#print axioms RH.WaveSystem.TrackC2.grad_leE
#print axioms RH.WaveSystem.TrackC2.gradE_sq

-- Symmetry.lean
#print axioms RH.WaveSystem.TrackC2.coe_T_smul
#print axioms RH.WaveSystem.TrackC2.coe_S_smul
#print axioms RH.WaveSystem.TrackC2.im_T_smul
#print axioms RH.WaveSystem.TrackC2.im_S_smul
#print axioms RH.WaveSystem.TrackC2.im_J_smul
#print axioms RH.WaveSystem.TrackC2.latQ_T
#print axioms RH.WaveSystem.TrackC2.latQ_J
#print axioms RH.WaveSystem.TrackC2.latQ_S
#print axioms RH.WaveSystem.TrackC2.latTheta_congr
#print axioms RH.WaveSystem.TrackC2.eisStar_congr
#print axioms RH.WaveSystem.TrackC2.eisStar_T
#print axioms RH.WaveSystem.TrackC2.eisStar_S
#print axioms RH.WaveSystem.TrackC2.eisStar_J
#print axioms RH.WaveSystem.TrackC2.Es_coe
#print axioms RH.WaveSystem.TrackC2.ofComplex_eq
#print axioms RH.WaveSystem.TrackC2.Es_add_one
#print axioms RH.WaveSystem.TrackC2.Es_neg_inv
#print axioms RH.WaveSystem.TrackC2.Es_neg_conj
#print axioms RH.WaveSystem.TrackC2.sym_Es
#print axioms RH.WaveSystem.TrackC2.Sym.reflect_half
#print axioms RH.WaveSystem.TrackC2.Sym.reflect_zero
#print axioms RH.WaveSystem.TrackC2.Sym.inv_conj
#print axioms RH.WaveSystem.TrackC2.px_zero
#print axioms RH.WaveSystem.TrackC2.px_half
#print axioms RH.WaveSystem.TrackC2.radial_zero
#print axioms RH.WaveSystem.TrackC2.integral_half

-- GreenNeumann.lean
#print axioms RH.WaveSystem.TrackC2.neu_of_sym
#print axioms RH.WaveSystem.TrackC2.continuousOn_fv
#print axioms RH.WaveSystem.TrackC2.continuousOn_cfv
#print axioms RH.WaveSystem.TrackC2.continuousOn_vX
#print axioms RH.WaveSystem.TrackC2.continuousOn_vY
#print axioms RH.WaveSystem.TrackC2.continuousOn_dX
#print axioms RH.WaveSystem.TrackC2.continuousOn_dY
#print axioms RH.WaveSystem.TrackC2.hasDerivAt_vX
#print axioms RH.WaveSystem.TrackC2.hasDerivAt_vY
#print axioms RH.WaveSystem.TrackC2.ftc_Ioo
#print axioms RH.WaveSystem.TrackC2.vX_zero
#print axioms RH.WaveSystem.TrackC2.vX_half
#print axioms RH.WaveSystem.TrackC2.arc_comb
#print axioms RH.WaveSystem.TrackC2.sqrt_three_quarters_nonneg
#print axioms RH.WaveSystem.TrackC2.integral_dX
#print axioms RH.WaveSystem.TrackC2.sqrt_pos_of_half
#print axioms RH.WaveSystem.TrackC2.continuousOn_arc
#print axioms RH.WaveSystem.TrackC2.integrableOn_arc
#print axioms RH.WaveSystem.TrackC2.integrableOn_top
#print axioms RH.WaveSystem.TrackC2.integral_dY
#print axioms RH.WaveSystem.TrackC2.arc_subst
#print axioms RH.WaveSystem.TrackC2.green2_trunc
#print axioms RH.WaveSystem.TrackC2.dX_add_dY

-- CuspTerms.lean
#print axioms RH.WaveSystem.TrackC2.Wave.c1
#print axioms RH.WaveSystem.TrackC2.Wave.cont
#print axioms RH.WaveSystem.TrackC2.Wave.neu
#print axioms RH.WaveSystem.TrackC2.Wave.continuousAt_a
#print axioms RH.WaveSystem.TrackC2.Wave.continuousOn_a
#print axioms RH.WaveSystem.TrackC2.Wave.continuousOn_a'
#print axioms RH.WaveSystem.TrackC2.ioo_half
#print axioms RH.WaveSystem.TrackC2.integral_fv_half
#print axioms RH.WaveSystem.TrackC2.integral_py_half
#print axioms RH.WaveSystem.TrackC2.integrable_top
#print axioms RH.WaveSystem.TrackC2.integrable_top_conj
#print axioms RH.WaveSystem.TrackC2.bdry_split
#print axioms RH.WaveSystem.TrackC2.conj_sq_ofReal
#print axioms RH.WaveSystem.TrackC2.hasDerivAt_wr
#print axioms RH.WaveSystem.TrackC2.integral_ab
#print axioms RH.WaveSystem.TrackC2.tendsto_fluxW

-- Truncation.lean
#print axioms RH.WaveSystem.TrackC2.measurableSet_above
#print axioms RH.WaveSystem.TrackC2.lamT_of_le
#print axioms RH.WaveSystem.TrackC2.lamT_of_lt
#print axioms RH.WaveSystem.TrackC2.sqrt_mul_exp_le_one
#print axioms RH.WaveSystem.TrackC2.bounded_lamT
#print axioms RH.WaveSystem.TrackC2.aestronglyMeasurable_lamT
#print axioms RH.WaveSystem.TrackC2.integrableOn_inv_sq
#print axioms RH.WaveSystem.TrackC2.integrableOn_dens
#print axioms RH.WaveSystem.TrackC2.integral_rem_half
#print axioms RH.WaveSystem.TrackC2.dens_eq
#print axioms RH.WaveSystem.TrackC2.integrableOn_corr
#print axioms RH.WaveSystem.TrackC2.integral_corr
#print axioms RH.WaveSystem.TrackC2.trunc_split

-- MSAbstract.lean
#print axioms RH.WaveSystem.TrackC2.green_eigen
#print axioms RH.WaveSystem.TrackC2.trunc_identity
#print axioms RH.WaveSystem.TrackC2.ms_abstract

-- CuspDerivative.lean
#print axioms RH.WaveSystem.TrackC2.Fs_coe
#print axioms RH.WaveSystem.TrackC2.Fs_eq_op
#print axioms RH.WaveSystem.TrackC2.py_Fs
#print axioms RH.WaveSystem.TrackC2.eisStar_le_pow
#print axioms RH.WaveSystem.TrackC2.py_Fs_le

-- EisWave.lean
#print axioms RH.WaveSystem.TrackC2.hasDerivAt_ofReal_cpow'
#print axioms RH.WaveSystem.TrackC2.hasDerivAt_ctE
#print axioms RH.WaveSystem.TrackC2.hasDerivAt_ctE'
#print axioms RH.WaveSystem.TrackC2.measurable_ctE
#print axioms RH.WaveSystem.TrackC2.hypLap_pt
#print axioms RH.WaveSystem.TrackC2.Es_eq_Fs
#print axioms RH.WaveSystem.TrackC2.Es_pt
#print axioms RH.WaveSystem.TrackC2.wave_Es

-- MSKernel.lean
#print axioms RH.WaveSystem.TrackC2.conj_cpow_ofReal
#print axioms RH.WaveSystem.TrackC2.phi_eq
#print axioms RH.WaveSystem.TrackC2.wr_ctE

-- Realisation.lean
#print axioms RH.WaveSystem.TrackC2.region_ne
#print axioms RH.WaveSystem.TrackC2.wave_of_region
#print axioms RH.WaveSystem.TrackC2.truncC_pt
#print axioms RH.WaveSystem.TrackC2.truncC_coe
#print axioms RH.WaveSystem.TrackC2.mem_table_of_tile
#print axioms RH.WaveSystem.TrackC2.volume_tile_ne_top
#print axioms RH.WaveSystem.TrackC2.memLp_truncC
#print axioms RH.WaveSystem.TrackC2.truncEis_ae
#print axioms RH.WaveSystem.TrackC2.inner_truncEis
#print axioms RH.WaveSystem.TrackC2.maassSelbergRealisation
#print axioms RH.WaveSystem.TrackC2.ms_line_nonneg

-- Wirtinger.lean
#print axioms RH.WaveSystem.TrackC2.wirtinger
#print axioms RH.WaveSystem.TrackC2.wirtinger_half
