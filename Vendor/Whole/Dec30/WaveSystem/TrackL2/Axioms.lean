import Vendor.Whole.Dec30.WaveSystem.TrackL2.TestPlancherel

/-!
# Track L2 (L6b): axiom check

`#print axioms` on every main theorem of `WaveSystem/TrackL2/`. Proved means each line shows only `propext`,
`Classical.choice`, `Quot.sound`: no `sorryAx`, no new axiom.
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
