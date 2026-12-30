import Vendor.Whole.Dec30.WaveSystem.TrackK1.Together
import Vendor.Whole.Dec30.WaveSystem.TrackK1.EveryLevel
import Vendor.Whole.Dec30.WaveSystem.TrackK1.Converse

/-!
# Wave system, Track K1: axiom prints

Every theorem of Track K1 (161). Proved means `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`.
No `sorry`, no `axiom`, no `native_decide`; the three certificates (`K_mul_Z`, `N45_mul_W`, `B167z_eq`) are kernel `decide`.
-/

-- Algebra
#print axioms RH.WaveSystem.TrackK1.Qk_vac
#print axioms RH.WaveSystem.TrackK1.fk_eq
#print axioms RH.WaveSystem.TrackK1.fk_prod
#print axioms RH.WaveSystem.TrackK1.Rk_prod
#print axioms RH.WaveSystem.TrackK1.fk_ofReal

-- Count
#print axioms RH.WaveSystem.TrackK1.Q_pos
#print axioms RH.WaveSystem.TrackK1.CellData.f_eq
#print axioms RH.WaveSystem.TrackK1.CellData.q_pos
#print axioms RH.WaveSystem.TrackK1.CellData.lam_lt
#print axioms RH.WaveSystem.TrackK1.CellData.lam_le
#print axioms RH.WaveSystem.TrackK1.CellData.f_cont
#print axioms RH.WaveSystem.TrackK1.CellData.R_cont
#print axioms RH.WaveSystem.TrackK1.CellData.f_zero
#print axioms RH.WaveSystem.TrackK1.CellData.Q_pos_all
#print axioms RH.WaveSystem.TrackK1.CellData.f_pos
#print axioms RH.WaveSystem.TrackK1.CellData.f_vac
#print axioms RH.WaveSystem.TrackK1.CellData.R_vac_pos
#print axioms RH.WaveSystem.TrackK1.CellData.f_one_ne
#print axioms RH.WaveSystem.TrackK1.CellData.s_div_Q_lt
#print axioms RH.WaveSystem.TrackK1.CellData.Below_pos
#print axioms RH.WaveSystem.TrackK1.CellData.f_eq_F
#print axioms RH.WaveSystem.TrackK1.CellData.F_lt
#print axioms RH.WaveSystem.TrackK1.CellData.F_zero_of_f
#print axioms RH.WaveSystem.TrackK1.CellData.below_unique
#print axioms RH.WaveSystem.TrackK1.CellData.edge_sq
#print axioms RH.WaveSystem.TrackK1.CellData.in_disc
#print axioms RH.WaveSystem.TrackK1.CellData.below_exists
#print axioms RH.WaveSystem.TrackK1.CellData.below_none

-- Above
#print axioms RH.WaveSystem.TrackK1.Qvac_div_Q_le
#print axioms RH.WaveSystem.TrackK1.CellData.A_pos
#print axioms RH.WaveSystem.TrackK1.CellData.R_eq_G
#print axioms RH.WaveSystem.TrackK1.CellData.G_lt
#print axioms RH.WaveSystem.TrackK1.CellData.G_zero_of_f
#print axioms RH.WaveSystem.TrackK1.CellData.above_unique
#print axioms RH.WaveSystem.TrackK1.CellData.q_mul_edge
#print axioms RH.WaveSystem.TrackK1.CellData.one_lt_sqrt
#print axioms RH.WaveSystem.TrackK1.CellData.inv_q_lt_edge
#print axioms RH.WaveSystem.TrackK1.CellData.R_edge_neg
#print axioms RH.WaveSystem.TrackK1.CellData.above_exists
#print axioms RH.WaveSystem.TrackK1.CellData.above_none
#print axioms RH.WaveSystem.TrackK1.CellData.zero_cases

-- Reality
#print axioms RH.WaveSystem.TrackK1.Qk_re
#print axioms RH.WaveSystem.TrackK1.Qk_im
#print axioms RH.WaveSystem.TrackK1.normSq_of_Q_zero
#print axioms RH.WaveSystem.TrackK1.im_div_Q
#print axioms RH.WaveSystem.TrackK1.CellData.fC_ofReal
#print axioms RH.WaveSystem.TrackK1.CellData.real_of_zero

-- Spectral
#print axioms RH.WaveSystem.TrackK1.Family.sqm_pos
#print axioms RH.WaveSystem.TrackK1.Family.sqm_mul_self
#print axioms RH.WaveSystem.TrackK1.Family.S_herm
#print axioms RH.WaveSystem.TrackK1.Family.S_mul_U
#print axioms RH.WaveSystem.TrackK1.Family.Q_mul_P
#print axioms RH.WaveSystem.TrackK1.Family.BR_mul_P
#print axioms RH.WaveSystem.TrackK1.Family.B_diag
#print axioms RH.WaveSystem.TrackK1.Family.spec_eigen
#print axioms RH.WaveSystem.TrackK1.Family.wt_eq
#print axioms RH.WaveSystem.TrackK1.Family.wt_nonneg
#print axioms RH.WaveSystem.TrackK1.Family.wt_sum
#print axioms RH.WaveSystem.TrackK1.Family.mass_sum_mulVec
#print axioms RH.WaveSystem.TrackK1.Family.BR_const
#print axioms RH.WaveSystem.TrackK1.Family.spec_dichotomy
#print axioms RH.WaveSystem.TrackK1.Family.const_of_vac

-- Vacuum
#print axioms RH.WaveSystem.TrackK1.Family.vac_exists
#print axioms RH.WaveSystem.TrackK1.Family.vac_unique
#print axioms RH.WaveSystem.TrackK1.Family.spec_vac
#print axioms RH.WaveSystem.TrackK1.Family.wt_vac_pos

-- Identity
#print axioms RH.WaveSystem.TrackK1.det_open_spectral
#print axioms RH.WaveSystem.TrackK1.Family.QC_mul_PC
#print axioms RH.WaveSystem.TrackK1.Family.B_diagC
#print axioms RH.WaveSystem.TrackK1.Family.dop_eq_fk
#print axioms RH.WaveSystem.TrackK1.Family.dop_eq

-- BoundState
#print axioms RH.WaveSystem.TrackK1.Family.q_pos
#print axioms RH.WaveSystem.TrackK1.Family.sqrt_pos
#print axioms RH.WaveSystem.TrackK1.Family.tq_sq
#print axioms RH.WaveSystem.TrackK1.Family.tq_inv
#print axioms RH.WaveSystem.TrackK1.Family.eval_Pz_fC
#print axioms RH.WaveSystem.TrackK1.Family.eval_Pz_real
#print axioms RH.WaveSystem.TrackK1.Family.cd_q
#print axioms RH.WaveSystem.TrackK1.Family.q_div_sq
#print axioms RH.WaveSystem.TrackK1.Family.q_div
#print axioms RH.WaveSystem.TrackK1.Family.bound_real
#print axioms RH.WaveSystem.TrackK1.Family.vacuum_zero
#print axioms RH.WaveSystem.TrackK1.Family.vacuum_pole
#print axioms RH.WaveSystem.TrackK1.Family.vacuum_pole_Ps
#print axioms RH.WaveSystem.TrackK1.Family.none_above_vacuum

-- Edges
#print axioms RH.WaveSystem.TrackK1.Family.in_unit
#print axioms RH.WaveSystem.TrackK1.Family.of_u
#print axioms RH.WaveSystem.TrackK1.Family.eval_neg_one
#print axioms RH.WaveSystem.TrackK1.Family.eval_edge_neg
#print axioms RH.WaveSystem.TrackK1.Family.eval_edge_pos
#print axioms RH.WaveSystem.TrackK1.Family.below_unique_z
#print axioms RH.WaveSystem.TrackK1.Family.below_exists_z
#print axioms RH.WaveSystem.TrackK1.Family.below_none_z
#print axioms RH.WaveSystem.TrackK1.Family.above_iff
#print axioms RH.WaveSystem.TrackK1.Family.above_unique_z
#print axioms RH.WaveSystem.TrackK1.Family.above_exists_z
#print axioms RH.WaveSystem.TrackK1.Family.above_none_z

-- Simple
#print axioms RH.WaveSystem.TrackK1.Rk_ofReal
#print axioms RH.WaveSystem.TrackK1.Family.eval_Rpoly
#print axioms RH.WaveSystem.TrackK1.Family.DopPoly_eq
#print axioms RH.WaveSystem.TrackK1.Family.lin_eq
#print axioms RH.WaveSystem.TrackK1.Family.rootMultiplicity_vacuum
#print axioms RH.WaveSystem.TrackK1.Family.rootMultiplicity_vacuum_Ps

-- KosterSlater
#print axioms RH.WaveSystem.TrackK1.Q_nonneg
#print axioms RH.WaveSystem.TrackK1.Family.f_eq_det
#print axioms RH.WaveSystem.TrackK1.Family.det_Nr
#print axioms RH.WaveSystem.TrackK1.Family.f_green
#print axioms RH.WaveSystem.TrackK1.Family.prod_erase_pos
#print axioms RH.WaveSystem.TrackK1.Family.det_Nr_edge_neg
#print axioms RH.WaveSystem.TrackK1.Family.det_Nr_edge_pos
#print axioms RH.WaveSystem.TrackK1.Family.above_none_ks
#print axioms RH.WaveSystem.TrackK1.Family.above_exists_ks
#print axioms RH.WaveSystem.TrackK1.Family.below_none_ks
#print axioms RH.WaveSystem.TrackK1.Family.below_exists_ks

-- Consequences
#print axioms RH.WaveSystem.TrackK1.Family.tq_ne
#print axioms RH.WaveSystem.TrackK1.Family.norm_tq
#print axioms RH.WaveSystem.TrackK1.Family.only_vacuum
#print axioms RH.WaveSystem.TrackK1.Family.eval_mirror
#print axioms RH.WaveSystem.TrackK1.Family.mirror_in_disc
#print axioms RH.WaveSystem.TrackK1.Family.isEigenZ_of_resonance_nonreal
#print axioms RH.WaveSystem.TrackK1.Family.spectrum_resonances

-- Edge167
#print axioms RH.WaveSystem.TrackK1.K_mul_Z
#print axioms RH.WaveSystem.TrackK1.BR_167
#print axioms RH.WaveSystem.TrackK1.K_mul_Y
#print axioms RH.WaveSystem.TrackK1.Family.Nr_edge_mul

-- Network167
#print axioms RH.WaveSystem.TrackK1.hR167
#print axioms RH.WaveSystem.TrackK1.hq167
#print axioms RH.WaveSystem.TrackK1.q167
#print axioms RH.WaveSystem.TrackK1.q167C
#print axioms RH.WaveSystem.TrackK1.B167z_eq
#print axioms RH.WaveSystem.TrackK1.Bc167
#print axioms RH.WaveSystem.TrackK1.tq167
#print axioms RH.WaveSystem.TrackK1.model167_eq
#print axioms RH.WaveSystem.TrackK1.Pz167
#print axioms RH.WaveSystem.TrackK1.dop_one_ne_zero_167
#print axioms RH.WaveSystem.TrackK1.vacuum_simple_167
#print axioms RH.WaveSystem.TrackK1.bound_real_167
#print axioms RH.WaveSystem.TrackK1.edge_entry

-- Loops167
#print axioms RH.WaveSystem.TrackK1.Nr_Minv
#print axioms RH.WaveSystem.TrackK1.sqrt2_bounds
#print axioms RH.WaveSystem.TrackK1.edge_signs
#print axioms RH.WaveSystem.TrackK1.loop_edge_signs
#print axioms RH.WaveSystem.TrackK1.only_vacuum_167
#print axioms RH.WaveSystem.TrackK1.modularSpectrum_167_resonances'
#print axioms RH.WaveSystem.TrackK1.nonreal_eigen_167

-- Resonance167
#print axioms RH.WaveSystem.TrackK1.Family.det_Nr_neg_between
#print axioms RH.WaveSystem.TrackK1.Family.real_resonance
#print axioms RH.WaveSystem.TrackK1.N45_mul_W
#print axioms RH.WaveSystem.TrackK1.Nr45
#print axioms RH.WaveSystem.TrackK1.Nr45_mul
#print axioms RH.WaveSystem.TrackK1.nonzero_eigen_167

-- EveryLevel
#print axioms RH.WaveSystem.TrackK1.Bc_eq_stepC
#print axioms RH.WaveSystem.TrackK1.bound_states_every_level

-- Together
#print axioms RH.WaveSystem.TrackK1.decEq_fin15
#print axioms RH.WaveSystem.TrackK1.ray_and_network

-- Converse
#print axioms RH.WaveSystem.TrackK1.fk_at_root
#print axioms RH.WaveSystem.TrackK1.Qk_cont
#print axioms RH.WaveSystem.TrackK1.conv_below
#print axioms RH.WaveSystem.TrackK1.conv_above
#print axioms RH.WaveSystem.TrackK1.Family.eval_Pz_scaled
#print axioms RH.WaveSystem.TrackK1.Family.second_bound_state
