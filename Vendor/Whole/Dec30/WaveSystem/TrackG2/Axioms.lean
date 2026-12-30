import Vendor.Whole.Dec30.WaveSystem.TrackG2.Surface

/-!
# Wave system, layer L5, Track G2: axiom check

`#print axioms` on every theorem and definition of `WaveSystem/TrackG2/` (modules `Spaces`, `System`, `CuspData`, `Dense`,
`DenseIn`, `Surface`). Proved means each line shows only `propext`, `Classical.choice`, `Quot.sound`: no `sorryAx`, no new
axiom.

The headline statements: **`Dp`**, **`Dm`**, `Dp_closed`, `Dm_closed`, **`wave_mem_Dp`**, **`wave_mem_Dm`**, `shift_expL`,
`inner_expL_transl`, `isClosed_DmL2` (the spaces and their invariance); **`Dp_le_Dm_orth`**, **`surfaceLP`**, `K`, `Z`,
**`mem_K_iff`**, **`Z_add`**, **`norm_Z_le`**, **`eigen_re_nonpos`**, `rh_iff_vertical`, `rh_iff_decay` (the Lax–Phillips system
of the surface, over the hypothesis `ScatOrth`); **`outData_mem_Dp`**, **`inData_mem_Dm_iff`** (`ĥ_P(1) = 0`),
**`closure_span_outData`**, **`closure_span_inData`**, **`Dp_ne_bot`**, **`Dm_ne_bot`** (the cusp data span `D±`);
**`scatOrth`**, **`surface`**, `surface_mem_K_iff`, `surface_Z_add`, `surface_eigen_re_nonpos`, `surface_rh_iff_vertical`
(module 6: the hypothesis discharged by Track G1's `scat_orth`).

**The hypothesis `ScatOrth`** is an explicit argument of exactly these (modules 2): `Dp_le_Dm_orth`, `surfaceLP`, `surfaceLP_U`,
`surfaceLP_Dp`, `surfaceLP_Dm`, `continuous_U`, `K`, `Z`, `Z_mem_K`, `mem_K`, `mem_K_iff`, `Z_add`, `norm_Z_le`,
`eigen_re_nonpos`, `norm_eigenmode`, `rh_iff_vertical`, `rh_iff_decay`. Module 6 proves `scatOrth : ScatOrth` from
`TrackG1.scat_orth` and restates them as `surface_*` with no hypothesis. Every other declaration is unconditional.

What is not here: nothing beyond the module docstrings' "What is not here".
-/


-- Spaces.lean
#print axioms RH.WaveSystem.TrackG2.transl_mem_DmL2_orth
#print axioms RH.WaveSystem.TrackG2.DmL2_eq_orth_orth
#print axioms RH.WaveSystem.TrackG2.isClosed_DmL2
#print axioms RH.WaveSystem.TrackG2.expFun
#print axioms RH.WaveSystem.TrackG2.expFun_of_neg
#print axioms RH.WaveSystem.TrackG2.expFun_of_nonneg
#print axioms RH.WaveSystem.TrackG2.memLp_expFun
#print axioms RH.WaveSystem.TrackG2.expL
#print axioms RH.WaveSystem.TrackG2.coeFn_expL
#print axioms RH.WaveSystem.TrackG2.inner_expL
#print axioms RH.WaveSystem.TrackG2.shift_expL
#print axioms RH.WaveSystem.TrackG2.inner_expL_transl
#print axioms RH.WaveSystem.TrackG2.Dp
#print axioms RH.WaveSystem.TrackG2.Dm
#print axioms RH.WaveSystem.TrackG2.mem_Dp
#print axioms RH.WaveSystem.TrackG2.mem_Dm
#print axioms RH.WaveSystem.TrackG2.mem_Dp_iff_support
#print axioms RH.WaveSystem.TrackG2.Dp_closed
#print axioms RH.WaveSystem.TrackG2.Dm_closed
#print axioms RH.WaveSystem.TrackG2.wave_mem_Dp
#print axioms RH.WaveSystem.TrackG2.wave_mem_Dm

-- System.lean
#print axioms RH.WaveSystem.TrackG2.ScatOrth
#print axioms RH.WaveSystem.TrackG2.Dp_le_Dm_orth
#print axioms RH.WaveSystem.TrackG2.surfaceLP
#print axioms RH.WaveSystem.TrackG2.surfaceLP_U
#print axioms RH.WaveSystem.TrackG2.surfaceLP_Dp
#print axioms RH.WaveSystem.TrackG2.surfaceLP_Dm
#print axioms RH.WaveSystem.TrackG2.K
#print axioms RH.WaveSystem.TrackG2.Z
#print axioms RH.WaveSystem.TrackG2.continuous_U
#print axioms RH.WaveSystem.TrackG2.LP_Z_mem_K
#print axioms RH.WaveSystem.TrackG2.Z_mem_K
#print axioms RH.WaveSystem.TrackG2.mem_K
#print axioms RH.WaveSystem.TrackG2.comap_orthogonal
#print axioms RH.WaveSystem.TrackG2.mem_Dp_orth_iff
#print axioms RH.WaveSystem.TrackG2.mem_Dm_orth_iff
#print axioms RH.WaveSystem.TrackG2.mem_K_iff
#print axioms RH.WaveSystem.TrackG2.Z_add
#print axioms RH.WaveSystem.TrackG2.norm_Z_le
#print axioms RH.WaveSystem.TrackG2.eigen_re_nonpos
#print axioms RH.WaveSystem.TrackG2.norm_eigenmode
#print axioms RH.WaveSystem.TrackG2.rh_iff_vertical
#print axioms RH.WaveSystem.TrackG2.rh_iff_decay

-- CuspData.lean
#print axioms RH.WaveSystem.TrackG2.outData_mem_Dp
#print axioms RH.WaveSystem.TrackG2.wave_outData_mem_Dp
#print axioms RH.WaveSystem.TrackG2.velP_k_neg
#print axioms RH.WaveSystem.TrackG2.inner_expL_inData
#print axioms RH.WaveSystem.TrackG2.inData_mem_Dm_iff
#print axioms RH.WaveSystem.TrackG2.wave_inData_mem_Dm
#print axioms RH.WaveSystem.TrackG2.ofKap
#print axioms RH.WaveSystem.TrackG2.ofKap_k
#print axioms RH.WaveSystem.TrackG2.ofKap_k_eq_ofRealProfile
#print axioms RH.WaveSystem.TrackG2.ofKap_k_eq_zero
#print axioms RH.WaveSystem.TrackG2.tilt_ofKap
#print axioms RH.WaveSystem.TrackG2.hasDerivAt_ofReal_comp
#print axioms RH.WaveSystem.TrackG2.tilt_velP_ofKap
#print axioms RH.WaveSystem.TrackG2.hhat_ofKap_one
#print axioms RH.WaveSystem.TrackG2.inner_outData_ofKap
#print axioms RH.WaveSystem.TrackG2.inner_inData_ofKap

-- Dense.lean
#print axioms RH.WaveSystem.TrackG2.closure_eq_of_orth
#print axioms RH.WaveSystem.TrackG2.deriv_eq_zero_of_notMem
#print axioms RH.WaveSystem.TrackG2.ae_zero_of_weak_deriv
#print axioms RH.WaveSystem.TrackG2.eq_zero_of_mem_Dp
#print axioms RH.WaveSystem.TrackG2.outSet
#print axioms RH.WaveSystem.TrackG2.span_outSet_le
#print axioms RH.WaveSystem.TrackG2.closure_span_outData
#print axioms RH.WaveSystem.TrackG2.bump
#print axioms RH.WaveSystem.TrackG2.testFn
#print axioms RH.WaveSystem.TrackG2.testFn_smooth
#print axioms RH.WaveSystem.TrackG2.testFn_compact
#print axioms RH.WaveSystem.TrackG2.tsupport_bump
#print axioms RH.WaveSystem.TrackG2.testFn_tsupport
#print axioms RH.WaveSystem.TrackG2.testFn_one
#print axioms RH.WaveSystem.TrackG2.integral_testFn_mul_exp
#print axioms RH.WaveSystem.TrackG2.exists_deriv_ne_zero
#print axioms RH.WaveSystem.TrackG2.outData_ne_zero
#print axioms RH.WaveSystem.TrackG2.Dp_ne_bot

-- DenseIn.lean
#print axioms RH.WaveSystem.TrackG2.integral_deriv_mul_exp
#print axioms RH.WaveSystem.TrackG2.ae_eq_exp_add_const
#print axioms RH.WaveSystem.TrackG2.memLp_exp_half
#print axioms RH.WaveSystem.TrackG2.eq_zero_of_mem_Dm
#print axioms RH.WaveSystem.TrackG2.inSet
#print axioms RH.WaveSystem.TrackG2.span_inSet_le
#print axioms RH.WaveSystem.TrackG2.closure_span_inData
#print axioms RH.WaveSystem.TrackG2.inData_ne_zero
#print axioms RH.WaveSystem.TrackG2.hhat_ofKap_testFn
#print axioms RH.WaveSystem.TrackG2.inData_testFn_mem_Dm
#print axioms RH.WaveSystem.TrackG2.Dm_ne_bot

-- Surface.lean
#print axioms RH.WaveSystem.TrackG2.expL_eq_trackG1
#print axioms RH.WaveSystem.TrackG2.scatOrth
#print axioms RH.WaveSystem.TrackG2.surface
#print axioms RH.WaveSystem.TrackG2.surface_U
#print axioms RH.WaveSystem.TrackG2.surface_Dp
#print axioms RH.WaveSystem.TrackG2.surface_Dm
#print axioms RH.WaveSystem.TrackG2.surface_Dp_closure
#print axioms RH.WaveSystem.TrackG2.surface_Dm_closure
#print axioms RH.WaveSystem.TrackG2.surface_Dp_ne_bot
#print axioms RH.WaveSystem.TrackG2.surface_Dm_ne_bot
#print axioms RH.WaveSystem.TrackG2.surface_mem_K_iff
#print axioms RH.WaveSystem.TrackG2.surface_Z_add
#print axioms RH.WaveSystem.TrackG2.surface_norm_Z_le
#print axioms RH.WaveSystem.TrackG2.surface_eigen_re_nonpos
#print axioms RH.WaveSystem.TrackG2.surface_rh_iff_vertical
#print axioms RH.WaveSystem.TrackG2.surface_rh_iff_decay
