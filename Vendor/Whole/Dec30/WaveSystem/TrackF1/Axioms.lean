import Vendor.Whole.Dec30.WaveSystem.TrackF1.Energy

/-!
# Track F1: the axioms of every theorem

`#print axioms` on every declaration of `Vendor/Whole/Dec30/WaveSystem/TrackF1/`. Proved means only `propext`,
`Classical.choice`, `Quot.sound`: no `sorry`, no new `axiom`.

Non-triviality: `halfWave_pi_ne` (the half-wave group is not the identity), `shift_bump_ne` (d'Alembert relates different
profiles), `dAlembert_pseis` (the constants enter with the growing factor `cosh(τ/2)`, not `cos`).
-/

-- The headline statements
#print axioms RH.WaveSystem.TrackF1.halfWave
#print axioms RH.WaveSystem.TrackF1.halfWave_add
#print axioms RH.WaveSystem.TrackF1.halfWave_zero
#print axioms RH.WaveSystem.TrackF1.continuous_halfWave
#print axioms RH.WaveSystem.TrackF1.halfWave_pi_ne
#print axioms RH.WaveSystem.TrackF1.cosWave_eq
#print axioms RH.WaveSystem.TrackF1.norm_sinWave_le
#print axioms RH.WaveSystem.TrackF1.dAlembert
#print axioms RH.WaveSystem.TrackF1.dAlembert_pseis
#print axioms RH.WaveSystem.TrackF1.hasDerivAt_cosWave
#print axioms RH.WaveSystem.TrackF1.hasDerivAt_sinWave
#print axioms RH.WaveSystem.TrackF1.hasDerivAt_wave
#print axioms RH.WaveSystem.TrackF1.hasDerivAt_waveVel
#print axioms RH.WaveSystem.TrackF1.wave_equation
#print axioms RH.WaveSystem.TrackF1.energy_conservation
#print axioms RH.WaveSystem.TrackF1.energy_norm
#print axioms RH.WaveSystem.TrackF1.eisT_shift
#print axioms RH.WaveSystem.TrackF1.cos_mul_eisT
#print axioms RH.WaveSystem.TrackF1.kappa_shift
#print axioms RH.WaveSystem.TrackF1.mulIso

-- Shift.lean
#print axioms RH.WaveSystem.TrackF1.Profile.shift
#print axioms RH.WaveSystem.TrackF1.Profile.shift_k
#print axioms RH.WaveSystem.TrackF1.Profile.shift_zero
#print axioms RH.WaveSystem.TrackF1.Profile.shift_add
#print axioms RH.WaveSystem.TrackF1.Profile.shift_padd
#print axioms RH.WaveSystem.TrackF1.Profile.shift_smul
#print axioms RH.WaveSystem.TrackF1.Profile.shiftE1_eq
#print axioms RH.WaveSystem.TrackF1.hhat_shift
#print axioms RH.WaveSystem.TrackF1.eisT_shift
#print axioms RH.WaveSystem.TrackF1.cos_mul_eisT
#print axioms RH.WaveSystem.TrackF1.cconst_shift
#print axioms RH.WaveSystem.TrackF1.shift_bump_ne
#print axioms RH.WaveSystem.TrackF1.kappa
#print axioms RH.WaveSystem.TrackF1.kappa_shift

-- MulOp.lean
#print axioms RH.WaveSystem.TrackF1.memLp_mul
#print axioms RH.WaveSystem.TrackF1.mulLin
#print axioms RH.WaveSystem.TrackF1.mulLin_ae
#print axioms RH.WaveSystem.TrackF1.norm_mulLin_le
#print axioms RH.WaveSystem.TrackF1.mulL
#print axioms RH.WaveSystem.TrackF1.mulL_apply
#print axioms RH.WaveSystem.TrackF1.mulL_ae
#print axioms RH.WaveSystem.TrackF1.norm_mulL_apply_le
#print axioms RH.WaveSystem.TrackF1.norm_mulL_le
#print axioms RH.WaveSystem.TrackF1.mulL_congr
#print axioms RH.WaveSystem.TrackF1.mulL_comp
#print axioms RH.WaveSystem.TrackF1.mulL_add
#print axioms RH.WaveSystem.TrackF1.mulL_smul
#print axioms RH.WaveSystem.TrackF1.mulL_one
#print axioms RH.WaveSystem.TrackF1.bdd_of_norm_one
#print axioms RH.WaveSystem.TrackF1.aesm_conj
#print axioms RH.WaveSystem.TrackF1.norm_conj_one
#print axioms RH.WaveSystem.TrackF1.conj_mul_one
#print axioms RH.WaveSystem.TrackF1.mul_conj_one
#print axioms RH.WaveSystem.TrackF1.mulL_conj_mulL
#print axioms RH.WaveSystem.TrackF1.mulL_mulL_conj
#print axioms RH.WaveSystem.TrackF1.mulIso
#print axioms RH.WaveSystem.TrackF1.mulIso_apply
#print axioms RH.WaveSystem.TrackF1.mulIso_ae

-- Dominated.lean
#print axioms RH.WaveSystem.TrackF1.norm_sub_sq_eq
#print axioms RH.WaveSystem.TrackF1.tendsto_zero_of_sq
#print axioms RH.WaveSystem.TrackF1.integrable_two_mul_sq
#print axioms RH.WaveSystem.TrackF1.norm_sq_le_two_mul_sq
#print axioms RH.WaveSystem.TrackF1.continuousAt_of_ae
#print axioms RH.WaveSystem.TrackF1.hasDerivAt_of_ae

-- HalfWave.lean
#print axioms RH.WaveSystem.TrackF1.phase
#print axioms RH.WaveSystem.TrackF1.norm_phase
#print axioms RH.WaveSystem.TrackF1.continuous_phase
#print axioms RH.WaveSystem.TrackF1.continuous_phase_left
#print axioms RH.WaveSystem.TrackF1.phase_add
#print axioms RH.WaveSystem.TrackF1.phase_zero
#print axioms RH.WaveSystem.TrackF1.cosS
#print axioms RH.WaveSystem.TrackF1.norm_cosS_le
#print axioms RH.WaveSystem.TrackF1.continuous_cosS
#print axioms RH.WaveSystem.TrackF1.cosS_eq
#print axioms RH.WaveSystem.TrackF1.sinS
#print axioms RH.WaveSystem.TrackF1.norm_sinS_le
#print axioms RH.WaveSystem.TrackF1.measurable_sinS
#print axioms RH.WaveSystem.TrackF1.phaseIso
#print axioms RH.WaveSystem.TrackF1.phaseIso_ae
#print axioms RH.WaveSystem.TrackF1.cosL
#print axioms RH.WaveSystem.TrackF1.cosL_ae
#print axioms RH.WaveSystem.TrackF1.sinL
#print axioms RH.WaveSystem.TrackF1.sinL_ae
#print axioms RH.WaveSystem.TrackF1.halfWave
#print axioms RH.WaveSystem.TrackF1.halfWave_apply
#print axioms RH.WaveSystem.TrackF1.eisHalf_halfWave
#print axioms RH.WaveSystem.TrackF1.halfWave_add
#print axioms RH.WaveSystem.TrackF1.halfWave_mul
#print axioms RH.WaveSystem.TrackF1.halfWave_zero
#print axioms RH.WaveSystem.TrackF1.continuous_halfWave
#print axioms RH.WaveSystem.TrackF1.halfWave_pi_ne
#print axioms RH.WaveSystem.TrackF1.cosWave
#print axioms RH.WaveSystem.TrackF1.cosWave_apply
#print axioms RH.WaveSystem.TrackF1.eisHalf_cosWave
#print axioms RH.WaveSystem.TrackF1.sinWave
#print axioms RH.WaveSystem.TrackF1.sinWave_apply
#print axioms RH.WaveSystem.TrackF1.eisHalf_sinWave
#print axioms RH.WaveSystem.TrackF1.cosWave_eq
#print axioms RH.WaveSystem.TrackF1.norm_cosWave_le
#print axioms RH.WaveSystem.TrackF1.norm_sinWave_le
#print axioms RH.WaveSystem.TrackF1.eisHalf_QcL
#print axioms RH.WaveSystem.TrackF1.dAlembert
#print axioms RH.WaveSystem.TrackF1.dAlembert_pseis

-- WaveEq.lean
#print axioms RH.WaveSystem.TrackF1.Aqc
#print axioms RH.WaveSystem.TrackF1.eisHalf_Aqc
#print axioms RH.WaveSystem.TrackF1.abs_le_one_add_sq
#print axioms RH.WaveSystem.TrackF1.memLp_abs_mul
#print axioms RH.WaveSystem.TrackF1.hasDerivAt_cosL
#print axioms RH.WaveSystem.TrackF1.hasDerivAt_sinL
#print axioms RH.WaveSystem.TrackF1.hasDerivAt_eisHalf_symm
#print axioms RH.WaveSystem.TrackF1.hasDerivAt_cosWave
#print axioms RH.WaveSystem.TrackF1.hasDerivAt_sinWave
#print axioms RH.WaveSystem.TrackF1.continuous_sinWave
#print axioms RH.WaveSystem.TrackF1.continuous_cosWave
#print axioms RH.WaveSystem.TrackF1.wave
#print axioms RH.WaveSystem.TrackF1.waveVel
#print axioms RH.WaveSystem.TrackF1.waveAcc
#print axioms RH.WaveSystem.TrackF1.cosWave_zero
#print axioms RH.WaveSystem.TrackF1.sinWave_zero
#print axioms RH.WaveSystem.TrackF1.wave_zero
#print axioms RH.WaveSystem.TrackF1.waveVel_zero
#print axioms RH.WaveSystem.TrackF1.hasDerivAt_wave
#print axioms RH.WaveSystem.TrackF1.hasDerivAt_waveVel
#print axioms RH.WaveSystem.TrackF1.wave_equation

-- Energy.lean
#print axioms RH.WaveSystem.TrackF1.energy_density
#print axioms RH.WaveSystem.TrackF1.eisHalf_wave_ae
#print axioms RH.WaveSystem.TrackF1.eisHalf_waveVel_ae
#print axioms RH.WaveSystem.TrackF1.energy_conservation
#print axioms RH.WaveSystem.TrackF1.integrable_sq_norm
#print axioms RH.WaveSystem.TrackF1.integrable_sq_mul
#print axioms RH.WaveSystem.TrackF1.integrable_sq_mul_wave
#print axioms RH.WaveSystem.TrackF1.inner_Aqc
#print axioms RH.WaveSystem.TrackF1.re_inner_Aqc
#print axioms RH.WaveSystem.TrackF1.energy_norm
