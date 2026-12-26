import Vendor.Whole.Dec26.DiracTwistor.KerrSpinor
import Vendor.Whole.Dec26.DiracTwistor.GammaMatrices
import Vendor.Whole.Dec26.DiracTwistor.TwistorOperator
import Vendor.Whole.Dec26.DiracTwistor.RotorSpinor
import Vendor.Whole.Dec26.DiracTwistor.SpinorSheet
import Vendor.Whole.Dec26.DiracTwistor.HoleFields
import Vendor.Whole.Dec26.DiracTwistor.CarterTwistor
import Vendor.Whole.Dec26.DiracTwistor.WalkerPenrose
import Vendor.Whole.Dec26.DiracTwistor.DiracSeparation
import Vendor.Whole.Dec26.DiracTwistor.YanoCarter
import Vendor.Whole.Dec26.DiracTwistor.AngularValues
import Vendor.Whole.Dec26.DiracTwistor.ShortWaves
import Vendor.Whole.Dec26.DiracTwistor.SelfDualKerr
import Vendor.Whole.Dec26.DiracTwistor.AngularOne
import Vendor.Whole.Dec26.DiracTwistor.TwoHands
import Vendor.Whole.Dec26.DiracTwistor.SlowWaves
import Vendor.Whole.Dec26.DiracTwistor.SpinPainleve
import Vendor.Whole.Dec26.DiracTwistor.GlobalPainleve
import Vendor.Whole.Dec26.DiracTwistor.BoundPainleve
import Vendor.Whole.Dec26.DiracTwistor.BoundZero
import Vendor.Whole.Dec26.DiracTwistor.ChargedElectron
import Vendor.Whole.Dec26.DiracTwistor.HorizonBound

/-! The axioms of `RH.DiracTwistor`. -/

#print axioms RH.DiracTwistor.hasFDerivAt_field
#print axioms RH.DiracTwistor.weyl_field
#print axioms RH.DiracTwistor.every_spin
#print axioms RH.DiracTwistor.wave_field
#print axioms RH.DiracTwistor.kerr_weyl
#print axioms RH.DiracTwistor.quadric_factor
#print axioms RH.DiracTwistor.kerr_value
#print axioms RH.DiracTwistor.kerr_spinor
#print axioms RH.DiracTwistor.kerr_potential_is_spinor
#print axioms RH.DiracTwistor.gam_clifford
#print axioms RH.DiracTwistor.dirac_iff
#print axioms RH.DiracTwistor.dirac_of_twistor
#print axioms RH.DiracTwistor.fderiv_eq_zero_of_both
#print axioms RH.DiracTwistor.twistorEq_iff
#print axioms RH.DiracTwistor.diracPart_twistor
#print axioms RH.DiracTwistor.twistor_is_solution
#print axioms RH.DiracTwistor.dotR_rotorOf
#print axioms RH.DiracTwistor.dotR_eq_one_iff
#print axioms RH.DiracTwistor.turn_A
#print axioms RH.DiracTwistor.turn_B
#print axioms RH.DiracTwistor.turn_C
#print axioms RH.DiracTwistor.gam_comm
#print axioms RH.DiracTwistor.kerr_rotor_out
#print axioms RH.DiracTwistor.kerr_rotor_in
#print axioms RH.DiracTwistor.kerr_rotor_rel
#print axioms RH.DiracTwistor.kerr_two_rotors
#print axioms RH.DiracTwistor.kerr_opposite_iff
#print axioms RH.DiracTwistor.hopf_eq_rotorOf
#print axioms RH.DiracTwistor.dotR_hopf
#print axioms RH.DiracTwistor.hopf_surjective
#print axioms RH.DiracTwistor.map_hopf
#print axioms RH.DiracTwistor.sheetPt_eq
#print axioms RH.DiracTwistor.spinor_sheet_gap
#print axioms RH.DiracTwistor.maxwell_iff
#print axioms RH.DiracTwistor.holeField_weyl
#print axioms RH.DiracTwistor.con_eq
#print axioms RH.DiracTwistor.hole_only_middle
#print axioms RH.DiracTwistor.hole_strength
#print axioms RH.DiracTwistor.hole_photon
#print axioms RH.DiracTwistor.hole_graviton_is_weyl
#print axioms RH.DiracTwistor.quadric_ray
#print axioms RH.DiracTwistor.quadric_size
#print axioms RH.DiracTwistor.carter_rotors
#print axioms RH.DiracTwistor.carter_light
#print axioms RH.DiracTwistor.carter_is_twistor
#print axioms RH.DiracTwistor.carter_is_rotors
#print axioms RH.DiracTwistor.carter_zero_iff
#print axioms RH.DiracTwistor.covDeriv_two_form
#print axioms RH.DiracTwistor.coordPartial_BL
#print axioms RH.DiracTwistor.hasDerivAt_form
#print axioms RH.DiracTwistor.size_const
#print axioms RH.DiracTwistor.yano_eq
#print axioms RH.DiracTwistor.yanoDual_eq
#print axioms RH.DiracTwistor.twistor2_eq
#print axioms RH.DiracTwistor.carter_eq_size
#print axioms RH.DiracTwistor.carter_const_of_twistor
#print axioms RH.DiracTwistor.walker_penrose
#print axioms RH.DiracTwistor.twistor2_flat
#print axioms RH.DiracTwistor.gamma_parallel
#print axioms RH.DiracTwistor.spinOmega_koszul
#print axioms RH.DiracTwistor.gam4_clifford
#print axioms RH.DiracTwistor.kerrFrame_ip
#print axioms RH.DiracTwistor.twistor_eigen
#print axioms RH.DiracTwistor.spinOmega_kerr
#print axioms RH.DiracTwistor.kerr_gamma_parallel
#print axioms RH.DiracTwistor.dirac_kerr
#print axioms RH.DiracTwistor.dirac_kerrSpinor
#print axioms RH.DiracTwistor.dirac_eq_iff
#print axioms RH.DiracTwistor.dirac_separation
#print axioms RH.DiracTwistor.yanoOp_phase
#print axioms RH.DiracTwistor.yanoSymb_sq
#print axioms RH.DiracTwistor.cov_yano
#print axioms RH.DiracTwistor.fVec_kerr
#print axioms RH.DiracTwistor.holeOp_eq
#print axioms RH.DiracTwistor.holeOp_eigen
#print axioms RH.DiracTwistor.electron_constant
#print axioms RH.DiracTwistor.op1_comm
#print axioms RH.DiracTwistor.dirac_rows
#print axioms RH.DiracTwistor.hole_forms
#print axioms RH.DiracTwistor.holeOp_commutes
#print axioms RH.DiracTwistor.holeSymb_sq
#print axioms RH.DiracTwistor.eigenvalue_sq_eq_carter
#print axioms RH.DiracTwistor.constant_tends_to_carter
#print axioms RH.DiracTwistor.constant_real
#print axioms RH.DiracTwistor.polT_value
#print axioms RH.DiracTwistor.polT_exists
#print axioms RH.DiracTwistor.near_values
#print axioms RH.DiracTwistor.zero_of_moments
#print axioms RH.DiracTwistor.green
#print axioms RH.DiracTwistor.polι_dense
#print axioms RH.DiracTwistor.spin_size
#print axioms RH.DiracTwistor.constant_near
#print axioms RH.DiracTwistor.constant_exact
#print axioms RH.DiracTwistor.constant_taken
#print axioms RH.DiracTwistor.constant_away
#print axioms RH.DiracTwistor.exists_pair_ode
#print axioms RH.DiracTwistor.short_waves
#print axioms RH.DiracTwistor.bodyPhase_grad
#print axioms RH.DiracTwistor.carter_limit_attained
#print axioms RH.DiracTwistor.nutFlow_flow
#print axioms RH.DiracTwistor.taubNUT_vacuum
#print axioms RH.DiracTwistor.taubNUT_self_dual
#print axioms RH.DiracTwistor.taubNUT_strength
#print axioms RH.DiracTwistor.quad_taubNUT
#print axioms RH.DiracTwistor.kerrNUT_is_kerr
#print axioms RH.DiracTwistor.centre_moved
#print axioms RH.DiracTwistor.kerr_distance
#print axioms RH.DiracTwistor.real_distance
#print axioms RH.DiracTwistor.nutMove_change
#print axioms RH.DiracTwistor.spin_is_a_move
#print axioms RH.DiracTwistor.self_dual_hole_vacuum
#print axioms RH.DiracTwistor.self_dual_hole_curvature
#print axioms RH.DiracTwistor.exists_limit_value
#print axioms RH.DiracTwistor.poleVec_norm
#print axioms RH.DiracTwistor.limit_is_solution
#print axioms RH.DiracTwistor.value_near_each
#print axioms RH.DiracTwistor.polT_simple
#print axioms RH.DiracTwistor.no_two
#print axioms RH.DiracTwistor.exactly_one
#print axioms RH.DiracTwistor.only_one
#print axioms RH.DiracTwistor.riemM_frame
#print axioms RH.DiracTwistor.ricci_of_frame
#print axioms RH.DiracTwistor.kretschmann_of_frame
#print axioms RH.DiracTwistor.hand_frame
#print axioms RH.DiracTwistor.hands_curvature
#print axioms RH.DiracTwistor.hand_values
#print axioms RH.DiracTwistor.one_hand_iff
#print axioms RH.DiracTwistor.kerrNUT_vacuum
#print axioms RH.DiracTwistor.kretschmann_kerrNUT
#print axioms RH.DiracTwistor.slow_one_side
#print axioms RH.DiracTwistor.slow_two
#print axioms RH.DiracTwistor.amp_bound
#print axioms RH.DiracTwistor.slow_waves
#print axioms RH.DiracTwistor.OneValue.tilt
#print axioms RH.DiracTwistor.OneValue.overlap
#print axioms RH.DiracTwistor.OneValue.move
#print axioms RH.DiracTwistor.OneValue.slope
#print axioms RH.DiracTwistor.Pair.cos
#print axioms RH.DiracTwistor.Pair.sin
#print axioms RH.DiracTwistor.virial
#print axioms RH.DiracTwistor.line_law
#print axioms RH.DiracTwistor.line_law'
#print axioms RH.DiracTwistor.spinValue_spec
#print axioms RH.DiracTwistor.spinValue_unique
#print axioms RH.DiracTwistor.spinValue_deriv
#print axioms RH.DiracTwistor.spinValue_slopes
#print axioms RH.DiracTwistor.spinValue_law
#print axioms RH.DiracTwistor.spinValue_line
#print axioms RH.DiracTwistor.spinValue_line'
#print axioms RH.DiracTwistor.painleve_three
#print axioms RH.DiracTwistor.curve_exists
#print axioms RH.DiracTwistor.spinValue_painleve
#print axioms RH.DiracTwistor.weyl
#print axioms RH.DiracTwistor.one_solution
#print axioms RH.DiracTwistor.gv_lipschitz
#print axioms RH.DiracTwistor.gv_vec
#print axioms RH.DiracTwistor.gv_strictMono
#print axioms RH.DiracTwistor.gv_cover
#print axioms RH.DiracTwistor.solutions_compact
#print axioms RH.DiracTwistor.gv_deriv
#print axioms RH.DiracTwistor.allValue_zero
#print axioms RH.DiracTwistor.allValue_strictMono
#print axioms RH.DiracTwistor.allValue_lipschitz
#print axioms RH.DiracTwistor.allValue_iff
#print axioms RH.DiracTwistor.allValue_eq_spinValue
#print axioms RH.DiracTwistor.allValue_deriv
#print axioms RH.DiracTwistor.allValue_law
#print axioms RH.DiracTwistor.allValue_line
#print axioms RH.DiracTwistor.allValue_line_zero
#print axioms RH.DiracTwistor.allValue_vanishes
#print axioms RH.DiracTwistor.gap_closes
#print axioms RH.DiracTwistor.painleve_everywhere
#print axioms RH.DiracTwistor.curve_everywhere
#print axioms RH.DiracTwistor.allValue_painleve
#print axioms RH.DiracTwistor.allValue_continuous
#print axioms RH.DiracTwistor.value_rigid
#print axioms RH.DiracTwistor.allValue_turn
#print axioms RH.DiracTwistor.allValue_flip
#print axioms RH.DiracTwistor.massless_ne_zero
#print axioms RH.DiracTwistor.boundPt_sq
#print axioms RH.DiracTwistor.painleve_bound
#print axioms RH.DiracTwistor.bound_curve
#print axioms RH.DiracTwistor.bound_painleve
#print axioms RH.DiracTwistor.threshold_wave
#print axioms RH.DiracTwistor.threshold_slopes
#print axioms RH.DiracTwistor.bound_vanishes
#print axioms RH.DiracTwistor.meanA_gt
#print axioms RH.DiracTwistor.vanishing_window
#print axioms RH.DiracTwistor.vanishing_window'
#print axioms RH.DiracTwistor.frameCharge_eq
#print axioms RH.DiracTwistor.diracCharged_kerrSpinor
#print axioms RH.DiracTwistor.charged_separation
#print axioms RH.DiracTwistor.ground_radial
#print axioms RH.DiracTwistor.ground_finite
#print axioms RH.DiracTwistor.electron_bound
#print axioms RH.DiracTwistor.alpha_of_bound
#print axioms RH.DiracTwistor.alpha_is_time
#print axioms RH.DiracTwistor.swapRate_le
#print axioms RH.DiracTwistor.horizon_none
#print axioms RH.DiracTwistor.hole_holds_none
#print axioms RH.DiracTwistor.no_horizon
