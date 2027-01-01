import Vendor.Whole.Dec31.ThesisCh6.Wires3
import Vendor.Whole.Dec31.ThesisCh6.Wires2
import Vendor.Whole.Dec31.ThesisCh6.Wires
import Vendor.Whole.Dec31.ThesisCh6.FrameworkAlpha
import Vendor.Whole.Dec31.ThesisCh6.Sectors
import Vendor.Whole.Dec31.ThesisCh6.Algebraic
import Vendor.Whole.Dec31.ThesisCh6.Digits
import Vendor.Whole.Dec31.ThesisCh6.Characters

/-! # Axiom check for `Vendor/Whole/Dec31/ThesisCh6` (speculative: α work) -/

-- Tom's `Framework/Alpha`, joined
#print axioms RH.Thesis.Framework.Alpha.Ch6.nb6_from_matrix
#print axioms RH.Thesis.Framework.Alpha.Ch6.backbone_137
#print axioms RH.Thesis.Framework.Alpha.Ch6.hashimoto_discriminant_golden
#print axioms RH.Thesis.Framework.Alpha.Ch6.backbone_is_walk_minus_disc
#print axioms RH.Thesis.Framework.Alpha.Ch6.full_contraction
#print axioms RH.Thesis.Framework.Alpha.Ch6.det_A
#print axioms RH.Thesis.Framework.Alpha.Ch6.alpha_digits_eq
#print axioms RH.Thesis.Framework.Alpha.Ch6.D4_167_eq_roots_E8
#print axioms RH.Thesis.Framework.Alpha.Ch6.proton_backbone
#print axioms RH.Thesis.Framework.Alpha.Ch6.higgs_backbone
#print axioms RH.Thesis.Framework.Alpha.Ch6.saddle_shift
#print axioms RH.Thesis.Framework.Alpha.Ch6.electron_phi_depth
#print axioms RH.Thesis.Framework.Alpha.Ch6.gravity_depth
#print axioms RH.Thesis.Framework.Alpha.Cavity.cavity_shift_difference
#print axioms RH.Thesis.Framework.Alpha.constraintA_eq_cornerA
#print axioms RH.Thesis.Framework.Alpha.alphaRHS_eq
#print axioms RH.Thesis.Framework.Alpha.alpha_digits_forced
#print axioms RH.Thesis.Framework.Alpha.constraintA_left_inverse
#print axioms RH.Thesis.Framework.Alpha.alpha_digits_unique
#print axioms RH.Thesis.Framework.Alpha.det_constraintA_breached
#print axioms RH.Thesis.Framework.Alpha.pion_gminus1
#print axioms RH.Thesis.Framework.Alpha.pion_backbone_matrix
#print axioms RH.Thesis.Framework.Alpha.sigma1_eq_four
#print axioms RH.Thesis.Framework.Alpha.alpha_iteration_has_fixedPoint
#print axioms RH.Thesis.Framework.Alpha.alpha_fixedPoint_unique
#print axioms RH.Thesis.Framework.Alpha.alpha_full_fixedPoint
#print axioms RH.Thesis.Framework.Brandt.WalkCounts.nbVector_from_traces

-- The cavity and the resolvent by sector
#print axioms RH.ThesisCh6.Sectors.roots_eq_spec
#print axioms RH.ThesisCh6.Sectors.spec_sum
#print axioms RH.ThesisCh6.Sectors.cavity_by_sector
#print axioms RH.ThesisCh6.Sectors.photon_is_sigma64
#print axioms RH.ThesisCh6.Sectors.golden_p6
#print axioms RH.ThesisCh6.Sectors.golden_closed
#print axioms RH.ThesisCh6.Sectors.golden_places
#print axioms RH.ThesisCh6.Sectors.wild_logDeriv
#print axioms RH.ThesisCh6.Sectors.resolvent_sectors
#print axioms RH.ThesisCh6.Sectors.at_137
#print axioms RH.ThesisCh6.Sectors.resolvent_137

-- α⁻¹ as an algebraic number
#print axioms RH.ThesisCh6.Algebraic.charpoly_prod
#print axioms RH.ThesisCh6.Algebraic.root_of_fixed
#print axioms RH.ThesisCh6.Algebraic.alpha_is_root
#print axioms RH.ThesisCh6.Algebraic.delta_denominator
#print axioms RH.ThesisCh6.Algebraic.F0Z_eq
#print axioms RH.ThesisCh6.Algebraic.F0Z_monic
#print axioms RH.ThesisCh6.Algebraic.F0Z_natDegree
#print axioms RH.ThesisCh6.Algebraic.F0Z_coeffs
#print axioms RH.ThesisCh6.Algebraic.geometry_isIntegral

-- Why the digits are what they are
#print axioms RH.ThesisCh6.Digits.cornerA_kerVec
#print axioms RH.ThesisCh6.Digits.corner_kernel
#print axioms RH.ThesisCh6.Digits.kernel_moments
#print axioms RH.ThesisCh6.Digits.depth_closure
#print axioms RH.ThesisCh6.Digits.c8_is_depth
#print axioms RH.ThesisCh6.Digits.table_cells
#print axioms RH.ThesisCh6.Digits.rows_are_margins
#print axioms RH.ThesisCh6.Digits.margins
#print axioms RH.ThesisCh6.Digits.eta_functional

-- The rows as characters; rational Satake phases
#print axioms RH.ThesisCh6.Characters.corner_images
#print axioms RH.ThesisCh6.Characters.trivial_on_S
#print axioms RH.ThesisCh6.Characters.trivial_on_rho
#print axioms RH.ThesisCh6.Characters.centre_in_time_corner
#print axioms RH.ThesisCh6.Characters.mod3_is_character_sum
#print axioms RH.ThesisCh6.Characters.reflection_is_wick_sq
#print axioms RH.ThesisCh6.Characters.rational_satake
#print axioms RH.ThesisCh6.Characters.satake_prime
#print axioms RH.ThesisCh6.Wires.fixed_point
#print axioms RH.ThesisCh6.Wires.resolvent_shape
#print axioms RH.ThesisCh6.Wires.resolvent_walks
#print axioms RH.ThesisCh6.Wires.steps_mean
#print axioms RH.ThesisCh6.Wires.action_minimum
#print axioms RH.ThesisCh6.Wires.digit_system
#print axioms RH.ThesisCh6.Wires.cavity
#print axioms RH.ThesisCh6.Wires2.golden_b
#print axioms RH.ThesisCh6.Wires2.walk_counts
#print axioms RH.ThesisCh6.Wires2.route_two
#print axioms RH.ThesisCh6.Wires2.weyl_ricci
#print axioms RH.ThesisCh6.Wires2.golden_norms
#print axioms RH.ThesisCh6.Wires2.levels
#print axioms RH.ThesisCh6.Wires2.three_four_five
#print axioms RH.ThesisCh6.Wires3.steps_shares
#print axioms RH.ThesisCh6.Wires3.temperature
#print axioms RH.ThesisCh6.Wires3.cavity_hecke
#print axioms RH.ThesisCh6.Wires3.e8_fourth
#print axioms RH.ThesisCh6.Wires3.golden_identities
#print axioms RH.ThesisCh6.Wires3.newton_det
#print axioms RH.ThesisCh6.Wires3.golden_e8
#print axioms RH.ThesisCh6.Wires3.depth_214
