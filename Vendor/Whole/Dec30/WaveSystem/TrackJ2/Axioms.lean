import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Structure
import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Shift
import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Model
import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Spectrum
import Vendor.Whole.Dec30.WaveSystem.TrackJ2.RayModel
import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Echo
import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Cert167
import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Spectrum167
import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Surface

/-!
# Wave system, Track J2: axiom check

`#print axioms` on every theorem of Track J2 (134 theorems in 9 modules). Proved means only `propext`, `Classical.choice`,
`Quot.sound`: no `sorry`, no new `axiom`.

**Non-triviality.** `K_ne_bot_167` (the interaction space of the opened 167 network is not zero) and `isEigenZ_zero_167` (its
compressed wave operator has the eigenvalue `0`) show the eigenvalue predicate holds somewhere in the disc; `photon_not_eigen_167`
shows it fails at `1/√2`, inside the disc, and `ray_no_eigen` that it fails everywhere for the ray alone. So
`modularSpectrum_167` separates points.
-/

-- Structure
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.mem_K
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.K_le_Dm_orth
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.K_le_Dp_orth
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.Dp_le_K_orth
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.inner_symm_left
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.U_mem_Dm_orth
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.Z_eq
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.U_sub_Z_mem_Dp
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.Z_mem_K
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.iterate_U_mem_Dp
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.iterate_U_sub
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.Z_iterate
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.norm_Z_le
#print axioms RH.WaveSystem.TrackJ2.LaxPhillipsZ.norm_le_one
#print axioms RH.WaveSystem.TrackJ2.LP_symm_eq
#print axioms RH.WaveSystem.TrackJ2.ofLP_K
#print axioms RH.WaveSystem.TrackJ2.ofLP_Z
#print axioms RH.WaveSystem.TrackJ2.ofLP_isEigenZ

-- Shift
#print axioms RH.WaveSystem.TrackJ2.summable_sq
#print axioms RH.WaveSystem.TrackJ2.shiftBy_apply
#print axioms RH.WaveSystem.TrackJ2.norm_shiftBy
#print axioms RH.WaveSystem.TrackJ2.U_apply
#print axioms RH.WaveSystem.TrackJ2.U_symm_apply
#print axioms RH.WaveSystem.TrackJ2.delta_apply
#print axioms RH.WaveSystem.TrackJ2.inner_delta
#print axioms RH.WaveSystem.TrackJ2.inner_delta_right
#print axioms RH.WaveSystem.TrackJ2.mem_Dp
#print axioms RH.WaveSystem.TrackJ2.mem_Hin
#print axioms RH.WaveSystem.TrackJ2.Dp_closed
#print axioms RH.WaveSystem.TrackJ2.Hin_le_Dp_orth
#print axioms RH.WaveSystem.TrackJ2.Dp_orth_le_Hin
#print axioms RH.WaveSystem.TrackJ2.Dp_orth_eq
#print axioms RH.WaveSystem.TrackJ2.U_Dp
#print axioms RH.WaveSystem.TrackJ2.U_symm_Hin
#print axioms RH.WaveSystem.TrackJ2.delta_zero_mem_Dp
#print axioms RH.WaveSystem.TrackJ2.delta_neg_one_mem_Hin
#print axioms RH.WaveSystem.TrackJ2.geoFun_neg
#print axioms RH.WaveSystem.TrackJ2.geoFun_nonneg
#print axioms RH.WaveSystem.TrackJ2.summable_geoFun
#print axioms RH.WaveSystem.TrackJ2.geo_apply
#print axioms RH.WaveSystem.TrackJ2.geo_neg
#print axioms RH.WaveSystem.TrackJ2.geo_mem_Hin
#print axioms RH.WaveSystem.TrackJ2.geo_ne_zero
#print axioms RH.WaveSystem.TrackJ2.U_geo
#print axioms RH.WaveSystem.TrackJ2.pair_add
#print axioms RH.WaveSystem.TrackJ2.pair_smul
#print axioms RH.WaveSystem.TrackJ2.pair_sub
#print axioms RH.WaveSystem.TrackJ2.pair_U_symm
#print axioms RH.WaveSystem.TrackJ2.pair_delta

-- Model
#print axioms RH.WaveSystem.TrackJ2.T_apply
#print axioms RH.WaveSystem.TrackJ2.clm_mul_apply
#print axioms RH.WaveSystem.TrackJ2.clm_add_apply
#print axioms RH.WaveSystem.TrackJ2.clm_sub_apply
#print axioms RH.WaveSystem.TrackJ2.opP_add
#print axioms RH.WaveSystem.TrackJ2.opP_mul
#print axioms RH.WaveSystem.TrackJ2.opP_mul_apply
#print axioms RH.WaveSystem.TrackJ2.opP_monomial
#print axioms RH.WaveSystem.TrackJ2.T_pow_Hin
#print axioms RH.WaveSystem.TrackJ2.opP_Hin
#print axioms RH.WaveSystem.TrackJ2.opP_T
#print axioms RH.WaveSystem.TrackJ2.pair_T_pow
#print axioms RH.WaveSystem.TrackJ2.pair_opP
#print axioms RH.WaveSystem.TrackJ2.opP_X_sub_C_apply
#print axioms RH.WaveSystem.TrackJ2.eq_zero_of_opP_X_sub_C
#print axioms RH.WaveSystem.TrackJ2.eq_zero_of_opP_pow
#print axioms RH.WaveSystem.TrackJ2.mem_Dm
#print axioms RH.WaveSystem.TrackJ2.model_mem_K
#print axioms RH.WaveSystem.TrackJ2.K_le_Hin
#print axioms RH.WaveSystem.TrackJ2.geo_mem_K_iff_pair
#print axioms RH.WaveSystem.TrackJ2.Z_apply_neg
#print axioms RH.WaveSystem.TrackJ2.Z_apply_nonneg
#print axioms RH.WaveSystem.TrackJ2.Z_geo
#print axioms RH.WaveSystem.TrackJ2.isEigenZ_iff
#print axioms RH.WaveSystem.TrackJ2.isEigenZ_iff_pair

-- Spectrum
#print axioms RH.WaveSystem.TrackJ2.pair_eq_zero_of_graph
#print axioms RH.WaveSystem.TrackJ2.exists_pair_ne_of_le
#print axioms RH.WaveSystem.TrackJ2.geo_mem_K_iff
#print axioms RH.WaveSystem.TrackJ2.modelSpectrum
#print axioms RH.WaveSystem.TrackJ2.constraint_of_pole
#print axioms RH.WaveSystem.TrackJ2.not_isEigenZ_of_pole
#print axioms RH.WaveSystem.TrackJ2.modelSpectrum_of_coprime
#print axioms RH.WaveSystem.TrackJ2.rootMultiplicity_neg_eq
#print axioms RH.WaveSystem.TrackJ2.modelSpectrum_neg

-- RayModel
#print axioms RH.WaveSystem.TrackJ2.ray_model_echo
#print axioms RH.WaveSystem.TrackJ2.ray_no_eigen

-- Echo
#print axioms RH.WaveSystem.TrackJ2.DopMat_map
#print axioms RH.WaveSystem.TrackJ2.eval_DopPoly
#print axioms RH.WaveSystem.TrackJ2.natDegree_DopMat_le
#print axioms RH.WaveSystem.TrackJ2.natDegree_DopMat_col_le
#print axioms RH.WaveSystem.TrackJ2.natDegree_DopPoly_le
#print axioms RH.WaveSystem.TrackJ2.eval_Pz
#print axioms RH.WaveSystem.TrackJ2.natDegree_Pz_le
#print axioms RH.WaveSystem.TrackJ2.eval_Pz_zero
#print axioms RH.WaveSystem.TrackJ2.Pz_ne_zero
#print axioms RH.WaveSystem.TrackJ2.Ps_ne_zero
#print axioms RH.WaveSystem.TrackJ2.eval_Ps
#print axioms RH.WaveSystem.TrackJ2.eval_Ps_zero
#print axioms RH.WaveSystem.TrackJ2.echo_model
#print axioms RH.WaveSystem.TrackJ2.netSpectrum
#print axioms RH.WaveSystem.TrackJ2.netModel_isEigenZ_zero
#print axioms RH.WaveSystem.TrackJ2.netModel_K_ne_bot
#print axioms RH.WaveSystem.TrackJ2.resonance_of_isEigenZ
#print axioms RH.WaveSystem.TrackJ2.isEigenZ_of_resonance

-- Cert167
#print axioms RH.WaveSystem.TrackJ2.M12_mul_N12
#print axioms RH.WaveSystem.TrackJ2.det_M12_ne_zero
#print axioms RH.WaveSystem.TrackJ2.sqrt2C_sq
#print axioms RH.WaveSystem.TrackJ2.Dop_one_ne_zero

-- Spectrum167
#print axioms RH.WaveSystem.TrackJ2.t2_ne
#print axioms RH.WaveSystem.TrackJ2.t2_sq
#print axioms RH.WaveSystem.TrackJ2.norm_t2
#print axioms RH.WaveSystem.TrackJ2.conj_t2
#print axioms RH.WaveSystem.TrackJ2.one_lt_sqrt_two
#print axioms RH.WaveSystem.TrackJ2.norm_t2_inv_lt
#print axioms RH.WaveSystem.TrackJ2.modularSpectrum_167
#print axioms RH.WaveSystem.TrackJ2.isEigenZ_zero_167
#print axioms RH.WaveSystem.TrackJ2.K_ne_bot_167
#print axioms RH.WaveSystem.TrackJ2.resonance_of_isEigenZ_167
#print axioms RH.WaveSystem.TrackJ2.isEigenZ_of_resonance_167
#print axioms RH.WaveSystem.TrackJ2.modularSpectrum_167_resonances
#print axioms RH.WaveSystem.TrackJ2.photon_root_167
#print axioms RH.WaveSystem.TrackJ2.photon_Pz_167
#print axioms RH.WaveSystem.TrackJ2.photon_Ps_ne_12
#print axioms RH.WaveSystem.TrackJ2.conj_t2_inv
#print axioms RH.WaveSystem.TrackJ2.photon_pole_167
#print axioms RH.WaveSystem.TrackJ2.photon_not_eigen_167
#print axioms RH.WaveSystem.TrackJ2.photon_constraint_167
#print axioms RH.WaveSystem.TrackJ2.photon_profile
#print axioms RH.WaveSystem.TrackJ2.golden_root_167
#print axioms RH.WaveSystem.TrackJ2.golden_norm
#print axioms RH.WaveSystem.TrackJ2.golden_points_167
#print axioms RH.WaveSystem.TrackJ2.golden_not_eigen_167
#print axioms RH.WaveSystem.TrackJ2.secular_of_isEigenZ_167

-- Surface
#print axioms RH.WaveSystem.TrackJ2.surfaceZ_K
#print axioms RH.WaveSystem.TrackJ2.surfaceZ_isEigenZ
