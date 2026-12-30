import Vendor.Whole.Dec30.WaveSystem.TrackD1.Orthogonal
import Vendor.Whole.Dec30.WaveSystem.TrackD1.InnerLine

/-!
# Track D1: the axioms of every theorem

`#print axioms` on every theorem of `Vendor/Whole/Dec30/WaveSystem/TrackD1/` (layer 2c, steps 1–3). Proved means only
`propext`, `Classical.choice`, `Quot.sound`.

The deliverables for assembly: `inner_one_pseis`, `inner_Es_pseis`, `orthogonal_pseis`, `inner_pseis`.
-/

-- Pseis.lean
#print axioms RH.WaveSystem.TrackD1.exists_support
#print axioms RH.WaveSystem.TrackD1.exists_bound
#print axioms RH.WaveSystem.TrackD1.h_low
#print axioms RH.WaveSystem.TrackD1.h_high
#print axioms RH.WaveSystem.TrackD1.im_smul_cases
#print axioms RH.WaveSystem.TrackD1.eisW_eq_tsum_inStrip
#print axioms RH.WaveSystem.TrackD1.injective_botW
#print axioms RH.WaveSystem.TrackD1.latS_le
#print axioms RH.WaveSystem.TrackD1.eisW_le
#print axioms RH.WaveSystem.TrackD1.mem_verticalStrip_self
#print axioms RH.WaveSystem.TrackD1.eisW_lt_top
#print axioms RH.WaveSystem.TrackD1.tile_verticalStrip
#print axioms RH.WaveSystem.TrackD1.incEis_eq_zero
#print axioms RH.WaveSystem.TrackD1.incEis_le_eisW
#print axioms RH.WaveSystem.TrackD1.incEis_le_tile
#print axioms RH.WaveSystem.TrackD1.pseis_smul
#print axioms RH.WaveSystem.TrackD1.even_pseis
#print axioms RH.WaveSystem.TrackD1.measurable_h
#print axioms RH.WaveSystem.TrackD1.measurable_term
#print axioms RH.WaveSystem.TrackD1.tsum_enorm_term
#print axioms RH.WaveSystem.TrackD1.enorm_window
#print axioms RH.WaveSystem.TrackD1.incEis_enorm_lt_top
#print axioms RH.WaveSystem.TrackD1.summable_pseis
#print axioms RH.WaveSystem.TrackD1.pseis_eq_zero_of_im
#print axioms RH.WaveSystem.TrackD1.exists_pseis_eq_zero
#print axioms RH.WaveSystem.TrackD1.measurable_pseis
#print axioms RH.WaveSystem.TrackD1.norm_pseis_le_tile
#print axioms RH.WaveSystem.TrackD1.memLp_pseis
#print axioms RH.WaveSystem.TrackD1.pseisH_ae
-- Unfold.lean
#print axioms RH.WaveSystem.TrackD1.measurable_ofComplex
#print axioms RH.WaveSystem.TrackD1.cpt_of_pos
#print axioms RH.WaveSystem.TrackD1.coe_cpt
#print axioms RH.WaveSystem.TrackD1.cpt_re
#print axioms RH.WaveSystem.TrackD1.cpt_im
#print axioms RH.WaveSystem.TrackD1.measurable_cpt
#print axioms RH.WaveSystem.TrackD1.halfStripR_eq
#print axioms RH.WaveSystem.TrackD1.integral_halfStrip_coord
#print axioms RH.WaveSystem.TrackD1.integral_halfStripR
#print axioms RH.WaveSystem.TrackD1.lintegral_halfStrip_coord'
#print axioms RH.WaveSystem.TrackD1.integrableOn_coord
#print axioms RH.WaveSystem.TrackD1.lintegral_tile_enorm_pseis
#print axioms RH.WaveSystem.TrackD1.integral_tile_pseis
#print axioms RH.WaveSystem.TrackD1.integral_tile_pseis_coord
#print axioms RH.WaveSystem.TrackD1.lintegral_strip_le
#print axioms RH.WaveSystem.TrackD1.integral_tile_pseis_extE
-- Inner.lean
#print axioms RH.WaveSystem.TrackD1.integral_Ioi_comp_exp
#print axioms RH.WaveSystem.TrackD1.integrableOn_Ioi_comp_exp
#print axioms RH.WaveSystem.TrackD1.integrand_exp
#print axioms RH.WaveSystem.TrackD1.integral_h_cpow
#print axioms RH.WaveSystem.TrackD1.continuous_hhat_integrand
#print axioms RH.WaveSystem.TrackD1.integrable_hhat_integrand
#print axioms RH.WaveSystem.TrackD1.integrableOn_h_cpow
#print axioms RH.WaveSystem.TrackD1.lintegral_strip_ne_top_of_tile
#print axioms RH.WaveSystem.TrackD1.lintegral_strip_cont_ne_top
#print axioms RH.WaveSystem.TrackD1.oneH_ae
#print axioms RH.WaveSystem.TrackD1.inner_one_pseis
#print axioms RH.WaveSystem.TrackD1.eisStar_W
#print axioms RH.WaveSystem.TrackD1.even_Es
#print axioms RH.WaveSystem.TrackD1.integral_half_Es
#print axioms RH.WaveSystem.TrackD1.conj_ofReal_cpow
#print axioms RH.WaveSystem.TrackD1.integral_tile_Es_pseis
#print axioms RH.WaveSystem.TrackD1.inner_Es_pseis
#print axioms RH.WaveSystem.TrackD1.integral_tile_Es_pseis_of_one_lt
-- Orthogonal.lean
#print axioms RH.WaveSystem.TrackD1.measurable_extE_f
#print axioms RH.WaveSystem.TrackD1.inner_pseisH_eq
#print axioms RH.WaveSystem.TrackD1.inner_pseisH_exp
#print axioms RH.WaveSystem.TrackD1.measurable_ctHalf_aux
#print axioms RH.WaveSystem.TrackD1.locallyIntegrable_ct
#print axioms RH.WaveSystem.TrackD1.orthogonal_iff_forall
#print axioms RH.WaveSystem.TrackD1.orthogonal_pseis
-- LatticeSum.lean
#print axioms RH.WaveSystem.TrackD1.im_div_normSq_botW
#print axioms RH.WaveSystem.TrackD1.eisSummandS_botW
#print axioms RH.WaveSystem.TrackD1.tsum_strip_cpow
#print axioms RH.WaveSystem.TrackD1.norm_eisensteinE_le
#print axioms RH.WaveSystem.TrackD1.two_mul_line_re
#print axioms RH.WaveSystem.TrackD1.line_ne
#print axioms RH.WaveSystem.TrackD1.continuous_eisCont_line
-- Mellin.lean
#print axioms RH.WaveSystem.TrackD1.ofReal_cpow_eq_exp
#print axioms RH.WaveSystem.TrackD1.h_eq_integral
#print axioms RH.WaveSystem.TrackD1.term_eq_integral
#print axioms RH.WaveSystem.TrackD1.continuous_hhat_line
#print axioms RH.WaveSystem.TrackD1.continuous_jterm
#print axioms RH.WaveSystem.TrackD1.enorm_jterm
#print axioms RH.WaveSystem.TrackD1.pseis_eq_integral
#print axioms RH.WaveSystem.TrackD1.ae_pseis_eq_integral
-- InnerLine.lean
#print axioms RH.WaveSystem.TrackD1.parseval_line
#print axioms RH.WaveSystem.TrackD1.phi_term
#print axioms RH.WaveSystem.TrackD1.integrable_Phi
#print axioms RH.WaveSystem.TrackD1.inner_pseis
