import Vendor.Whole.Dec30.WaveSystem.TrackL2.Statement

/-!
# Track L2 (L6b): axiom check

`#print axioms` on every main theorem of `WaveSystem/TrackL2/`. Proved means each line shows only `propext`,
`Classical.choice`, `Quot.sound`: no `sorryAx`, no new axiom.

Headline statements: **`eisTransform_ae_pairF`** (the Eisenstein transform of a bounded function of bounded height in `Hc`
is `(2π)^{−½}` times its pairing with `E(·, ½ + it)`), **`test_transform`** ((0) to (2) for the test vectors of L6a),
**`test_transform_orthonormal`** ((3)), **`mem_Hc_of_cusp_eq_bot`**.
-/

-- module 1: wave packets
#print axioms RH.WaveSystem.TrackL2.continuousOn_eL
#print axioms RH.WaveSystem.TrackL2.continuous_gE
#print axioms RH.WaveSystem.TrackL2.continuous_pk
#print axioms RH.WaveSystem.TrackL2.contDiffAt_phi_line
#print axioms RH.WaveSystem.TrackL2.integrable_norm_sq_Phi
#print axioms RH.WaveSystem.TrackL2.integral_gmul_ctl
#print axioms RH.WaveSystem.TrackL2.norm_pk_sub_ct_le
#print axioms RH.WaveSystem.TrackL2.memLp_ctAbove
#print axioms RH.WaveSystem.TrackL2.memLp_pk
-- module 2: Fubini
#print axioms RH.WaveSystem.TrackL2.pairF_pseis
#print axioms RH.WaveSystem.TrackL2.integral_mul_conj_pk
#print axioms RH.WaveSystem.TrackL2.inner_pkH
#print axioms RH.WaveSystem.TrackL2.inner_pkH_pseis
#print axioms RH.WaveSystem.TrackL2.continuousOn_pairF
-- module 3: the identification
#print axioms RH.WaveSystem.TrackL2.cTwoPi_half
#print axioms RH.WaveSystem.TrackL2.inner_pseisH_Tadj
#print axioms RH.WaveSystem.TrackL2.packet_sub_Tadj_mem_cusp
#print axioms RH.WaveSystem.TrackL2.integral_g_eisTransform
#print axioms RH.WaveSystem.TrackL2.eisTransform_ae_pairF
-- module 4: Plancherel and orthonormality for the test functions
#print axioms RH.WaveSystem.TrackL2.plancherel_pairF
#print axioms RH.WaveSystem.TrackL2.inner_pairF
#print axioms RH.WaveSystem.TrackL2.integrable_norm_sq_pairF
#print axioms RH.WaveSystem.TrackL2.pairF_add
#print axioms RH.WaveSystem.TrackL2.pairF_smul
#print axioms RH.WaveSystem.TrackL2.bdd_tfun
#print axioms RH.WaveSystem.TrackL2.testF_add
#print axioms RH.WaveSystem.TrackL2.testF_smul
#print axioms RH.WaveSystem.TrackL2.eisTransform_tvec
#print axioms RH.WaveSystem.TrackL2.plancherel_tvec
#print axioms RH.WaveSystem.TrackL2.integrable_norm_sq_testF
#print axioms RH.WaveSystem.TrackL2.inner_tvec
#print axioms RH.WaveSystem.TrackL2.orthonormal_testF
-- module 5: Green's first identity with Neumann walls
#print axioms RH.WaveSystem.TrackL2.hasDerivAt_uX
#print axioms RH.WaveSystem.TrackL2.arc_combU
#print axioms RH.WaveSystem.TrackL2.integral_eX
#print axioms RH.WaveSystem.TrackL2.integral_eY
#print axioms RH.WaveSystem.TrackL2.arc_substU
#print axioms RH.WaveSystem.TrackL2.green1_trunc
-- module 6: the pseudo-Eisenstein series against the test functions and itself
#print axioms RH.WaveSystem.TrackL2.sym_GP
#print axioms RH.WaveSystem.TrackL2.neu_GP
#print axioms RH.WaveSystem.TrackL2.pseisS_eq_zero_high
#print axioms RH.WaveSystem.TrackL2.pxx_add_pyy_GP
#print axioms RH.WaveSystem.TrackL2.green_test_GP
#print axioms RH.WaveSystem.TrackL2.dirPsi_eq
-- module 7: density of the Laplacian's range
#print axioms RH.WaveSystem.TrackL2.hasDerivAt_wfun
#print axioms RH.WaveSystem.TrackL2.mfun_high
#print axioms RH.WaveSystem.TrackL2.lap_mA_sub
#print axioms RH.WaveSystem.TrackL2.norm_QcL_lap_mA_le
#print axioms RH.WaveSystem.TrackL2.approx_lap_of_hhat_one
#print axioms RH.WaveSystem.TrackL2.exists_shift_small
#print axioms RH.WaveSystem.TrackL2.dense_lap
-- module 8: the energy bound
#print axioms RH.WaveSystem.TrackL2.re_green_le
#print axioms RH.WaveSystem.TrackL2.key_ineq
#print axioms RH.WaveSystem.TrackL2.mulL_mem_Sym
#print axioms RH.WaveSystem.TrackL2.inner_mulL_eq
#print axioms RH.WaveSystem.TrackL2.setIntegral_omega_le
#print axioms RH.WaveSystem.TrackL2.energy_eisTransform
#print axioms RH.WaveSystem.TrackL2.energy_tvec
#print axioms RH.WaveSystem.TrackL2.tail_tvec
-- module 9: the statement for the assembly
#print axioms RH.WaveSystem.TrackL2.mem_Hc_of_cusp_eq_bot
#print axioms RH.WaveSystem.TrackL2.test_transform
#print axioms RH.WaveSystem.TrackL2.test_transform_orthonormal
