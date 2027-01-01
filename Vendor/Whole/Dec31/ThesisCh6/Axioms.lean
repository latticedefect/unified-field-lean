import Vendor.Whole.Dec31.ThesisCh6.InterlaceAlpha
import Vendor.Whole.Dec31.ThesisCh6.Degree16
import Vendor.Whole.Dec31.ThesisCh6.DigitStructure
import Vendor.Whole.Dec31.ThesisCh6.EtaCharacter
import Vendor.Whole.Dec31.ThesisCh6.Weil
import Vendor.Whole.Dec31.ThesisCh6.Resultants
import Vendor.Whole.Dec31.ThesisCh6.Occupation
import Vendor.Whole.Dec31.ThesisCh6.Quick
import Vendor.Whole.Dec31.ThesisCh6.Open
import Vendor.Whole.Dec31.ThesisCh6.Wires3
import Vendor.Whole.Dec31.ThesisCh6.Wires2
import Vendor.Whole.Dec31.ThesisCh6.Wires
import Vendor.Whole.Dec31.ThesisCh6.FrameworkAlpha
import Vendor.Whole.Dec31.ThesisCh6.Sectors
import Vendor.Whole.Dec31.ThesisCh6.Algebraic
import Vendor.Whole.Dec31.ThesisCh6.Digits
import Vendor.Whole.Dec31.ThesisCh6.Characters
import Vendor.Whole.Dec31.ThesisCh6.GoldenEnergies
import Vendor.Whole.Dec31.ThesisCh6.DegreeAlpha

/-! # Axiom check for `Vendor/Whole/Dec31/ThesisCh6` (α from the 167 network: derived, `RH.AlphaNetwork.alpha_from_network`) -/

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
#print axioms RH.ThesisCh6.Open.geometry_fixed_point
#print axioms RH.ThesisCh6.Open.shift_bounds
#print axioms RH.ThesisCh6.Open.full_minus_geometry
#print axioms RH.ThesisCh6.Open.iterate_error
#print axioms RH.ThesisCh6.Open.ricci_sum
#print axioms RH.ThesisCh6.Open.hashimoto_golden
#print axioms RH.ThesisCh6.Open.delta_pm
#print axioms RH.ThesisCh6.Open.golden_frobenius
#print axioms RH.ThesisCh6.Open.forty_one
#print axioms RH.ThesisCh6.Open.prime_orbits
#print axioms RH.ThesisCh6.Open.photon_five
#print axioms RH.ThesisCh6.Open.golden_rank
#print axioms RH.ThesisCh6.Open.zeta_minus_seven
#print axioms RH.ThesisCh6.Interlace.root_between
#print axioms RH.ThesisCh6.Interlace.root_above
#print axioms RH.ThesisCh6.InterlaceAlpha.spec_injective
#print axioms RH.ThesisCh6.InterlaceAlpha.spec_ne_zero
#print axioms RH.ThesisCh6.InterlaceAlpha.F_eval
#print axioms RH.ThesisCh6.InterlaceAlpha.alpha_interlace
#print axioms RH.ThesisCh6.InterlaceAlpha.alpha_root_above
#print axioms RH.ThesisCh6.InterlaceAlpha.no_root_below

-- degree 16 (items 170–171)
#print axioms RH.ThesisCh6.Degree16.F0Z_irreducible
#print axioms RH.ThesisCh6.Degree16.geometry_degree

-- the digit structure (items 90, 95)
#print axioms RH.ThesisCh6.DigitStructure.smith_form
#print axioms RH.ThesisCh6.DigitStructure.integer_solution_iff
#print axioms RH.ThesisCh6.DigitStructure.balanced_iff
#print axioms RH.ThesisCh6.DigitStructure.balanced_count
#print axioms RH.ThesisCh6.DigitStructure.balanced_norm_24404
#print axioms RH.ThesisCh6.DigitStructure.smaller_norm
#print axioms RH.ThesisCh6.DigitStructure.sum_kernel

-- EtaCharacter
#print axioms RH.ThesisCh6.EtaCharacter.eta2_T
#print axioms RH.ThesisCh6.EtaCharacter.eta2_S
#print axioms RH.ThesisCh6.EtaCharacter.slash_eq
#print axioms RH.ThesisCh6.EtaCharacter.etaChar_values
#print axioms RH.ThesisCh6.EtaCharacter.etaAb_injective
#print axioms RH.ThesisCh6.EtaCharacter.abelianization_SL2Z

-- Weil
#print axioms RH.ThesisCh6.Weil.W_sq
#print axioms RH.ThesisCh6.Weil.W_four
#print axioms RH.ThesisCh6.Weil.corner_rows
#print axioms RH.ThesisCh6.Weil.derivative_rows
#print axioms RH.ThesisCh6.Weil.q_splits
#print axioms RH.ThesisCh6.Weil.q'_splits
#print axioms RH.ThesisCh6.Weil.q_values
#print axioms RH.ThesisCh6.Weil.gauss_sum
#print axioms RH.ThesisCh6.Weil.gauss_sum'
#print axioms RH.ThesisCh6.Weil.eta_line
#print axioms RH.ThesisCh6.Weil.T_on_eta
#print axioms RH.ThesisCh6.Weil.W_on_eta
#print axioms RH.ThesisCh6.Weil.orbits

-- Resultants
#print axioms RH.ThesisCh6.Resultants.det_remM
#print axioms RH.ThesisCh6.Resultants.res_values
#print axioms RH.ThesisCh6.Resultants.det_is_resultants
#print axioms RH.ThesisCh6.Resultants.det_A_from_resultants

-- Occupation
#print axioms RH.ThesisCh6.Occupation.delta_not_occupation
#print axioms RH.ThesisCh6.Occupation.alpha_irrational
#print axioms RH.ThesisCh6.Occupation.delta_not_occupation_alpha

-- Quick
#print axioms RH.ThesisCh6.Quick.golden_satake
#print axioms RH.ThesisCh6.Quick.cot_seven_pi_div_12
#print axioms RH.ThesisCh6.Quick.fundamental_two_sqrt3
#print axioms RH.ThesisCh6.Quick.units_sqrt3
#print axioms RH.ThesisCh6.Quick.place_iff
#print axioms RH.ThesisCh6.Quick.place_counts
#print axioms RH.ThesisCh6.Quick.place_balanced
#print axioms RH.ThesisCh6.Quick.place_min
#print axioms RH.ThesisCh6.Quick.alt_rows_det
#print axioms RH.ThesisCh6.Quick.pfaffian_A
#print axioms RH.ThesisCh6.Quick.det_skew_A
#print axioms RH.ThesisCh6.Quick.mod_six
#print axioms RH.ThesisCh6.Quick.mod_seven

-- GoldenEnergies
#print axioms RH.ThesisCh6.GoldenEnergies.F_entries
#print axioms RH.ThesisCh6.GoldenEnergies.sqrt5_facts
#print axioms RH.ThesisCh6.GoldenEnergies.fold_op
#print axioms RH.ThesisCh6.GoldenEnergies.fold_rows
#print axioms RH.ThesisCh6.GoldenEnergies.chapter_fold
#print axioms RH.ThesisCh6.GoldenEnergies.golden_fold
#print axioms RH.ThesisCh6.GoldenEnergies.cox_eq
#print axioms RH.ThesisCh6.GoldenEnergies.cox_orthogonal
#print axioms RH.ThesisCh6.GoldenEnergies.golden_cox
#print axioms RH.ThesisCh6.GoldenEnergies.cox_conj_tree
#print axioms RH.ThesisCh6.GoldenEnergies.squares
#print axioms RH.ThesisCh6.GoldenEnergies.energy_fold_square
#print axioms RH.ThesisCh6.GoldenEnergies.energy_fold_conj
#print axioms RH.ThesisCh6.GoldenEnergies.energy_fold_ward
#print axioms RH.ThesisCh6.GoldenEnergies.energy_cox_square
#print axioms RH.ThesisCh6.GoldenEnergies.energy_cox_conj
#print axioms RH.ThesisCh6.GoldenEnergies.energy_cox_ward
#print axioms RH.ThesisCh6.GoldenEnergies.fold_square_selects
#print axioms RH.ThesisCh6.GoldenEnergies.cox_square_selects
#print axioms RH.ThesisCh6.GoldenEnergies.fold_mixed_criterion
#print axioms RH.ThesisCh6.GoldenEnergies.fold_mixed_selects
#print axioms RH.ThesisCh6.GoldenEnergies.fold_mixed_sharp
#print axioms RH.ThesisCh6.GoldenEnergies.cox_mixed_selects
#print axioms RH.ThesisCh6.GoldenEnergies.ward_selects
#print axioms RH.ThesisCh6.GoldenEnergies.corner_only_control

-- DegreeAlpha
#print axioms RH.ThesisCh6.DegreeAlpha.k1_link
#print axioms RH.ThesisCh6.DegreeAlpha.k2_link
#print axioms RH.ThesisCh6.DegreeAlpha.k3_link
#print axioms RH.ThesisCh6.DegreeAlpha.k4_link
#print axioms RH.ThesisCh6.DegreeAlpha.k5_link
#print axioms RH.ThesisCh6.DegreeAlpha.k6_link
#print axioms RH.ThesisCh6.DegreeAlpha.k7_link
#print axioms RH.ThesisCh6.DegreeAlpha.k8_link
#print axioms RH.ThesisCh6.DegreeAlpha.k9_link
#print axioms RH.ThesisCh6.DegreeAlpha.k10_link
#print axioms RH.ThesisCh6.DegreeAlpha.k11_link
#print axioms RH.ThesisCh6.DegreeAlpha.k12_link
#print axioms RH.ThesisCh6.DegreeAlpha.k13_link
#print axioms RH.ThesisCh6.DegreeAlpha.k14_link
#print axioms RH.ThesisCh6.DegreeAlpha.k15_link
#print axioms RH.ThesisCh6.DegreeAlpha.k16_link
#print axioms RH.ThesisCh6.DegreeAlpha.kchain_ok
#print axioms RH.ThesisCh6.DegreeAlpha.Ht_ok
#print axioms RH.ThesisCh6.DegreeAlpha.Hv_ok
#print axioms RH.ThesisCh6.DegreeAlpha.coeff_toPolyZ_last
#print axioms RH.ThesisCh6.DegreeAlpha.HZ_natDegree
#print axioms RH.ThesisCh6.DegreeAlpha.HZ_monic
#print axioms RH.ThesisCh6.DegreeAlpha.HZ_comp
#print axioms RH.ThesisCh6.DegreeAlpha.HZ_irreducible
#print axioms RH.ThesisCh6.DegreeAlpha.root_degree
#print axioms RH.ThesisCh6.DegreeAlpha.alpha_degree
