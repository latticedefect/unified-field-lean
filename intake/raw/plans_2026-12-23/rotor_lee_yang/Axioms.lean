import Vendor.Whole.Dec23.RotorLeeYang.RotorProof

-- HeckeRotor
#print axioms RH.RotorLeeYang.hecke_rotor_zeros
#print axioms RH.RotorLeeYang.flux_row_le
#print axioms RH.RotorLeeYang.hecke_rotor_decay

-- Jets
#print axioms RH.RotorLeeYang.jet1_apply
#print axioms RH.RotorLeeYang.jet2_apply
#print axioms RH.RotorLeeYang.pderiv_comm'
#print axioms RH.RotorLeeYang.jet2_symm
#print axioms RH.RotorLeeYang.exists_jet
#print axioms RH.RotorLeeYang.jet_unique
#print axioms RH.RotorLeeYang.hurwitz_param
#print axioms RH.RotorLeeYang.im_logDeriv_nonpos

-- LieBall
#print axioms RH.RotorLeeYang.Ball.cball
#print axioms RH.RotorLeeYang.continuous_qq
#print axioms RH.RotorLeeYang.continuous_nsq
#print axioms RH.RotorLeeYang.continuous_conePt
#print axioms RH.RotorLeeYang.nsq_nonneg
#print axioms RH.RotorLeeYang.norm_qq_le
#print axioms RH.RotorLeeYang.isCompact_cball
#print axioms RH.RotorLeeYang.isOpen_ball
#print axioms RH.RotorLeeYang.sum_wedge_sq
#print axioms RH.RotorLeeYang.nsq_eq
#print axioms RH.RotorLeeYang.norm_area_self
#print axioms RH.RotorLeeYang.eunorm_sq
#print axioms RH.RotorLeeYang.eunorm_nonneg
#print axioms RH.RotorLeeYang.norm_wedge_le
#print axioms RH.RotorLeeYang.norm_area_le
#print axioms RH.RotorLeeYang.cball_iff
#print axioms RH.RotorLeeYang.ball_of_lt
#print axioms RH.RotorLeeYang.ball_mix
#print axioms RH.RotorLeeYang.exists_ball_of_cone
#print axioms RH.RotorLeeYang.ball_sphere
#print axioms RH.RotorLeeYang.cone_field_ne_zero
#print axioms RH.RotorLeeYang.tube_sq
#print axioms RH.RotorLeeYang.cone_pair_ne_zero

-- FlatTube
#print axioms RH.RotorLeeYang.jet1_e0
#print axioms RH.RotorLeeYang.cone_add
#print axioms RH.RotorLeeYang.trace_ge
#print axioms RH.RotorLeeYang.tube_near
#print axioms RH.RotorLeeYang.tube_smul
#print axioms RH.RotorLeeYang.isOpen_tube
#print axioms RH.RotorLeeYang.tube_I_e0
#print axioms RH.RotorLeeYang.jet1_ne_zero
#print axioms RH.RotorLeeYang.jet1_form
#print axioms RH.RotorLeeYang.jet2_nonneg
#print axioms RH.RotorLeeYang.eval_line
#print axioms RH.RotorLeeYang.eval_derivative_line
#print axioms RH.RotorLeeYang.flat_sign

-- LorentzFrame
#print axioms RH.RotorLeeYang.eta_mul_self
#print axioms RH.RotorLeeYang.conj_eta
#print axioms RH.RotorLeeYang.LReal.dot
#print axioms RH.RotorLeeYang.LReal.dot_real
#print axioms RH.RotorLeeYang.Frame.complete
#print axioms RH.RotorLeeYang.Frame.expand
#print axioms RH.RotorLeeYang.refl_dot
#print axioms RH.RotorLeeYang.refl_real
#print axioms RH.RotorLeeYang.exists_frame
#print axioms RH.RotorLeeYang.exists_boundary_frame

-- SphereChart
#print axioms RH.RotorLeeYang.eval_euler
#print axioms RH.RotorLeeYang.jet2_eq_sum
#print axioms RH.RotorLeeYang.pderiv_euler
#print axioms RH.RotorLeeYang.eval_euler_euler
#print axioms RH.RotorLeeYang.eval_lap
#print axioms RH.RotorLeeYang.hom_eval_smul
#print axioms RH.RotorLeeYang.hom_jet1_smul
#print axioms RH.RotorLeeYang.hom_jet1_self
#print axioms RH.RotorLeeYang.hom_jet2_self
#print axioms RH.RotorLeeYang.euler_hom
#print axioms RH.RotorLeeYang.lap_hom
#print axioms RH.RotorLeeYang.eval_pull
#print axioms RH.RotorLeeYang.jets_of_curve
#print axioms RH.RotorLeeYang.jet1_pull
#print axioms RH.RotorLeeYang.hasDerivAt_eval
#print axioms RH.RotorLeeYang.hat_add
#print axioms RH.RotorLeeYang.hat_smul
#print axioms RH.RotorLeeYang.hat_single
#print axioms RH.RotorLeeYang.lor_comm
#print axioms RH.RotorLeeYang.lor_add_smul
#print axioms RH.RotorLeeYang.hat_dot
#print axioms RH.RotorLeeYang.sig_dot_hat
#print axioms RH.RotorLeeYang.chart_curve
#print axioms RH.RotorLeeYang.chart_null
#print axioms RH.RotorLeeYang.chart_eq_cone
#print axioms RH.RotorLeeYang.chart_ball
#print axioms RH.RotorLeeYang.sum_frame
#print axioms RH.RotorLeeYang.box_eq_lap
#print axioms RH.RotorLeeYang.boundary_sphere
#print axioms RH.RotorLeeYang.static_curve

-- HeatFlow
#print axioms RH.RotorLeeYang.hurwitz_simple
#print axioms RH.RotorLeeYang.exp_neg_mul_exp
#print axioms RH.RotorLeeYang.eulerL_apply
#print axioms RH.RotorLeeYang.lapL_apply
#print axioms RH.RotorLeeYang.boostL_apply
#print axioms RH.RotorLeeYang.boost_hom
#print axioms RH.RotorLeeYang.eval_boost
#print axioms RH.RotorLeeYang.opOf_apply
#print axioms RH.RotorLeeYang.poly_hom
#print axioms RH.RotorLeeYang.poly_add
#print axioms RH.RotorLeeYang.poly_sub
#print axioms RH.RotorLeeYang.poly_smul
#print axioms RH.RotorLeeYang.poly_symm
#print axioms RH.RotorLeeYang.poly_symm_apply
#print axioms RH.RotorLeeYang.poly_inj
#print axioms RH.RotorLeeYang.poly_heat
#print axioms RH.RotorLeeYang.poly_boost
#print axioms RH.RotorLeeYang.poly_expand
#print axioms RH.RotorLeeYang.continuous_ev
#print axioms RH.RotorLeeYang.isOpen_ne_on_compact
#print axioms RH.RotorLeeYang.isOpen_zeroFree
#print axioms RH.RotorLeeYang.flow_zero
#print axioms RH.RotorLeeYang.hasDerivAt_flow
#print axioms RH.RotorLeeYang.differentiable_eval_line
#print axioms RH.RotorLeeYang.hasDerivAt_eval_line
#print axioms RH.RotorLeeYang.no_first_zero
#print axioms RH.RotorLeeYang.contDiff_eval
#print axioms RH.RotorLeeYang.affP_hom
#print axioms RH.RotorLeeYang.pull_affP
#print axioms RH.RotorLeeYang.jet_affine
#print axioms RH.RotorLeeYang.generic_dense
#print axioms RH.RotorLeeYang.heat_closure

-- SphereMean
#print axioms RH.RotorLeeYang.continuous_sphereMap
#print axioms RH.RotorLeeYang.map_sphereMap
#print axioms RH.RotorLeeYang.integral_isometry
#print axioms RH.RotorLeeYang.continuous_spin
#print axioms RH.RotorLeeYang.continuous_one1
#print axioms RH.RotorLeeYang.spin_sq
#print axioms RH.RotorLeeYang.integrable_one1
#print axioms RH.RotorLeeYang.continuous_eval_one1
#print axioms RH.RotorLeeYang.exists_rotation
#print axioms RH.RotorLeeYang.jet_unique_real
#print axioms RH.RotorLeeYang.continuous_rot
#print axioms RH.RotorLeeYang.continuous_plane
#print axioms RH.RotorLeeYang.continuous_jet1
#print axioms RH.RotorLeeYang.continuous_jet2
#print axioms RH.RotorLeeYang.continuous_rB
#print axioms RH.RotorLeeYang.continuous_rD
#print axioms RH.RotorLeeYang.rotation_quadratic
#print axioms RH.RotorLeeYang.mean_quadratic
#print axioms RH.RotorLeeYang.second_order
#print axioms RH.RotorLeeYang.mean_rotation
#print axioms RH.RotorLeeYang.lap_eq_rotations
#print axioms RH.RotorLeeYang.mean_lap
#print axioms RH.RotorLeeYang.euler_mul_X0
#print axioms RH.RotorLeeYang.lap_mul_X0
#print axioms RH.RotorLeeYang.euler_add
#print axioms RH.RotorLeeYang.euler_smul
#print axioms RH.RotorLeeYang.lap_add
#print axioms RH.RotorLeeYang.lap_smul
#print axioms RH.RotorLeeYang.lap_sum
#print axioms RH.RotorLeeYang.euler_eq
#print axioms RH.RotorLeeYang.lap_eq
#print axioms RH.RotorLeeYang.spectral

-- SphereGrace
#print axioms RH.RotorLeeYang.mean_add
#print axioms RH.RotorLeeYang.mean_smul
#print axioms RH.RotorLeeYang.mean_sum
#print axioms RH.RotorLeeYang.mean_X0_mul
#print axioms RH.RotorLeeYang.exp_eigen
#print axioms RH.RotorLeeYang.flow_eigen
#print axioms RH.RotorLeeYang.exists_root
#print axioms RH.RotorLeeYang.qq_axis
#print axioms RH.RotorLeeYang.ball_axis
#print axioms RH.RotorLeeYang.grace

-- RotorWeights
#print axioms RH.RotorLeeYang.isH_const
#print axioms RH.RotorLeeYang.isH_coord
#print axioms RH.RotorLeeYang.IsH.mul
#print axioms RH.RotorLeeYang.IsH.add
#print axioms RH.RotorLeeYang.IsH.const_mul
#print axioms RH.RotorLeeYang.IsH.sum
#print axioms RH.RotorLeeYang.IsH.prod
#print axioms RH.RotorLeeYang.IsH.pow
#print axioms RH.RotorLeeYang.coord_of_values
#print axioms RH.RotorLeeYang.isH_integral
#print axioms RH.RotorLeeYang.dil_conePt
#print axioms RH.RotorLeeYang.dil_one
#print axioms RH.RotorLeeYang.isH_dil
#print axioms RH.RotorLeeYang.continuous_dil
#print axioms RH.RotorLeeYang.weight_ne_zero
#print axioms RH.RotorLeeYang.weight_isH
#print axioms RH.RotorLeeYang.continuous_pairW
#print axioms RH.RotorLeeYang.continuous_weight
#print axioms RH.RotorLeeYang.integrable_spins
#print axioms RH.RotorLeeYang.integral_update
#print axioms RH.RotorLeeYang.weight_integral_ne_zero

-- RotorProof
#print axioms RH.RotorLeeYang.differentiable_integral
#print axioms RH.RotorLeeYang.integral_pos_ne_zero
#print axioms RH.RotorLeeYang.spin_dot
#print axioms RH.RotorLeeYang.dotR_eq_inner
#print axioms RH.RotorLeeYang.abs_dotR_le
#print axioms RH.RotorLeeYang.abs_fst_le
#print axioms RH.RotorLeeYang.continuous_dotR
#print axioms RH.RotorLeeYang.continuous_fst'
#print axioms RH.RotorLeeYang.pairW_one1
#print axioms RH.RotorLeeYang.fieldW_one1
#print axioms RH.RotorLeeYang.continuous_stepW
#print axioms RH.RotorLeeYang.differentiable_stepW
#print axioms RH.RotorLeeYang.stepW_one
#print axioms RH.RotorLeeYang.norm_one_add_div_pow_le
#print axioms RH.RotorLeeYang.norm_stepW_le
#print axioms RH.RotorLeeYang.tendsto_stepW
#print axioms RH.RotorLeeYang.continuous_boltz
#print axioms RH.RotorLeeYang.continuous_stepInt
#print axioms RH.RotorLeeYang.differentiable_stepInt
#print axioms RH.RotorLeeYang.stepInt_one_ne_zero
#print axioms RH.RotorLeeYang.stepInt_ne_zero
#print axioms RH.RotorLeeYang.boltzInt_one_ne_zero
#print axioms RH.RotorLeeYang.differentiable_boltzInt
#print axioms RH.RotorLeeYang.tendsto_stepInt
#print axioms RH.RotorLeeYang.norm_stepInt_le
#print axioms RH.RotorLeeYang.boltz_ne_zero
#print axioms RH.RotorLeeYang.integral_rotate
#print axioms RH.RotorLeeYang.dotR_sphereMap
#print axioms RH.RotorLeeYang.rotorZ_ne_zero
#print axioms RH.RotorLeeYang.leeYangRotors
#print axioms RH.RotorLeeYang.hecke_rotor_zeros'
