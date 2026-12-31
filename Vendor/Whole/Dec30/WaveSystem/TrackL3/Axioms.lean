import Vendor.Whole.Dec30.WaveSystem.TrackL3.Bessel
import Vendor.Whole.Dec30.WaveSystem.TrackL3.PhaseZero

/-!
# Track L3: the axioms of every theorem

`#print axioms` on every theorem of `Vendor/Whole/Dec30/WaveSystem/TrackL3/`. Proved means only `propext`,
`Classical.choice`, `Quot.sound`.

The four results of L6c: (A) `norm_truncLine_sq`, `norm_truncLine_sq_real` (Maass–Selberg on the critical line);
(B) `phase_eq`, `phase_integral`, `phase_integral_zero` (the winding of `φ`, from `t = 1` and from `t = 0`); (C) `integral_norm_truncLine_sq_le` (the integrated bound);
(D) `pairE_eq_inner`, `bessel_truncLine`, `integral_bessel_le` (the Bessel step).
-/

-- Uniform.lean
#print axioms RH.WaveSystem.TrackL3.continuousOn_ofComplex_pt
#print axioms RH.WaveSystem.TrackL3.ofComplex_pt
#print axioms RH.WaveSystem.TrackL3.bound_eisStar
#print axioms RH.WaveSystem.TrackL3.two_mul_ne_zero_one
#print axioms RH.WaveSystem.TrackL3.completedZeta_two_mul_ne_zero
#print axioms RH.WaveSystem.TrackL3.tendsto_invLam_half
#print axioms RH.WaveSystem.TrackL3.continuousOn_invLam
#print axioms RH.WaveSystem.TrackL3.bound_invLam
#print axioms RH.WaveSystem.TrackL3.wave_half_le
#print axioms RH.WaveSystem.TrackL3.fv_Es
#print axioms RH.WaveSystem.TrackL3.mem_box_of_table
#print axioms RH.WaveSystem.TrackL3.uniform_lamT

-- MSLine.lean
#print axioms RH.WaveSystem.TrackL3.ne_of_im_ne
#print axioms RH.WaveSystem.TrackL3.integral_dens_diag
#print axioms RH.WaveSystem.TrackL3.tendsto_msKernel_diag
#print axioms RH.WaveSystem.TrackL3.continuousAt_lamT_param
#print axioms RH.WaveSystem.TrackL3.line_ne
#print axioms RH.WaveSystem.TrackL3.tendsto_integral_dens
#print axioms RH.WaveSystem.TrackL3.integral_dens_line
#print axioms RH.WaveSystem.TrackL3.wave_line
#print axioms RH.WaveSystem.TrackL3.truncLine_ae
#print axioms RH.WaveSystem.TrackL3.truncLine_zero
#print axioms RH.WaveSystem.TrackL3.inner_self_truncLine
#print axioms RH.WaveSystem.TrackL3.norm_truncLine_sq_msLine
#print axioms RH.WaveSystem.TrackL3.conj_phi_line
#print axioms RH.WaveSystem.TrackL3.conj_cpow_line
#print axioms RH.WaveSystem.TrackL3.norm_cpow_line
#print axioms RH.WaveSystem.TrackL3.osc_eq
#print axioms RH.WaveSystem.TrackL3.norm_osc_le
#print axioms RH.WaveSystem.TrackL3.norm_truncLine_sq
#print axioms RH.WaveSystem.TrackL3.norm_truncLine_sq_real

-- ZetaArg.lean
#print axioms RH.WaveSystem.TrackL3.differentiableAt_logDeriv_zeta
#print axioms RH.WaveSystem.TrackL3.ne_one_of_im_pos
#print axioms RH.WaveSystem.TrackL3.continuousOn_logDeriv_zeta_line
#print axioms RH.WaveSystem.TrackL3.intervalIntegrable_logDeriv_zeta_line
#print axioms RH.WaveSystem.TrackL3.intervalIntegrable_re_logDeriv_zeta_one
#print axioms RH.WaveSystem.TrackL3.rect_zeta
#print axioms RH.WaveSystem.TrackL3.top_edge_bound
#print axioms RH.WaveSystem.TrackL3.re_logDeriv_zeta_one_ge
#print axioms RH.WaveSystem.TrackL3.log_le_two_log
#print axioms RH.WaveSystem.TrackL3.zeta_winding

-- Phase.lean
#print axioms RH.WaveSystem.TrackL3.phase_eq
#print axioms RH.WaveSystem.TrackL3.phase_im
#print axioms RH.WaveSystem.TrackL3.phase_re
#print axioms RH.WaveSystem.TrackL3.continuousAt_logDeriv_Lam
#print axioms RH.WaveSystem.TrackL3.one_add_ne
#print axioms RH.WaveSystem.TrackL3.Lam_one_add_ne_zero
#print axioms RH.WaveSystem.TrackL3.continuousAt_phase
#print axioms RH.WaveSystem.TrackL3.gamma_part
#print axioms RH.WaveSystem.TrackL3.continuous_gamma_part
#print axioms RH.WaveSystem.TrackL3.phase_integral

-- Bound.lean
#print axioms RH.WaveSystem.TrackL3.norm_truncLine_sq_eq_re
#print axioms RH.WaveSystem.TrackL3.norm_truncLine_sq_le_of_abs_le
#print axioms RH.WaveSystem.TrackL3.continuousAt_osc
#print axioms RH.WaveSystem.TrackL3.continuousOn_norm_truncLine_sq
#print axioms RH.WaveSystem.TrackL3.aestronglyMeasurable_norm_truncLine_sq
#print axioms RH.WaveSystem.TrackL3.intervalIntegrable_norm_truncLine_sq
#print axioms RH.WaveSystem.TrackL3.re_logDeriv_Lam_neg
#print axioms RH.WaveSystem.TrackL3.osc_neg
#print axioms RH.WaveSystem.TrackL3.norm_truncLine_sq_neg
#print axioms RH.WaveSystem.TrackL3.integral_norm_truncLine_sq_le

-- Bessel.lean
#print axioms RH.WaveSystem.TrackL3.pairE_eq_inner
#print axioms RH.WaveSystem.TrackL3.bessel_truncLine
#print axioms RH.WaveSystem.TrackL3.bessel_line
#print axioms RH.WaveSystem.TrackL3.integral_bessel_le

-- PhaseZero.lean
#print axioms RH.WaveSystem.TrackL3.Gres_eq
#print axioms RH.WaveSystem.TrackL3.Gres_one
#print axioms RH.WaveSystem.TrackL3.differentiableAt_Gres
#print axioms RH.WaveSystem.TrackL3.continuousAt_logDeriv_Gres
#print axioms RH.WaveSystem.TrackL3.logDeriv_Lam_eq_Gres
#print axioms RH.WaveSystem.TrackL3.phase_bound_zero
#print axioms RH.WaveSystem.TrackL3.continuousOn_phase_full
#print axioms RH.WaveSystem.TrackL3.phase_integral_zero
