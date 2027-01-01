import Vendor.Whole.Dec31.ThesisCh7.Digits
import Vendor.Whole.Dec31.ThesisCh7.Backbones
import Vendor.Whole.Dec31.ThesisCh7.Spectral
import Vendor.Whole.Dec31.ThesisCh7.Golden
import Vendor.Whole.Dec31.ThesisCh7.Roots
import Vendor.Whole.Dec31.ThesisCh7.Levels
import Vendor.Whole.Dec31.ThesisCh7.Points
import Vendor.Whole.Dec31.ThesisCh7.Potential
import Vendor.Whole.Dec31.ThesisCh7.Braid
import Vendor.Whole.Dec31.ThesisCh7.GoldenPID
import Vendor.Whole.Dec31.ThesisCh7.Ollivier
import Vendor.Whole.Dec31.ThesisCh7.Remaining
import Vendor.Whole.Dec31.ThesisCh7.GoldenDet
import Vendor.Whole.Dec31.ThesisCh7.BraidKernel
import Vendor.Whole.Dec31.ThesisCh7.Kohnen
import Vendor.Whole.Dec31.ThesisCh7.H167
import Vendor.Whole.Dec31.ThesisCh7.Closing

/-! # Axiom check for `Vendor/Whole/Dec31/ThesisCh7` (thesis chapter 7, September text; the mass readings are speculative)

Proved means `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`. -/

-- Digits.lean
#print axioms RH.ThesisCh7.Particles.alpha_constraints
#print axioms RH.ThesisCh7.Particles.alpha_re_gi
#print axioms RH.ThesisCh7.Particles.pion_constraints
#print axioms RH.ThesisCh7.Particles.proton_constraints
#print axioms RH.ThesisCh7.Particles.neutron_constraints
#print axioms RH.ThesisCh7.Particles.z_constraints
#print axioms RH.ThesisCh7.Particles.higgs_constraints
#print axioms RH.ThesisCh7.Particles.lepton_constraints
#print axioms RH.ThesisCh7.Particles.digits_forced
#print axioms RH.ThesisCh7.Particles.f_arrays
#print axioms RH.ThesisCh7.Particles.total_sums
#print axioms RH.ThesisCh7.Particles.sigma2_197
#print axioms RH.ThesisCh7.Particles.cross_references
#print axioms RH.ThesisCh7.Particles.triple_link
#print axioms RH.ThesisCh7.Particles.pion_readings
#print axioms RH.ThesisCh7.Particles.proton_readings
#print axioms RH.ThesisCh7.Particles.neutron_readings
#print axioms RH.ThesisCh7.Particles.master_entries
#print axioms RH.ThesisCh7.Particles.z_readings
#print axioms RH.ThesisCh7.Particles.higgs_digits_small
#print axioms RH.ThesisCh7.Particles.sign_rules
#print axioms RH.ThesisCh7.Particles.shared_digits
#print axioms RH.ThesisCh7.Particles.odd_sums
#print axioms RH.ThesisCh7.Particles.lepton_digits
#print axioms RH.ThesisCh7.Particles.g2_leading

-- Backbones.lean
#print axioms RH.Thesis.Framework.Brandt.MassBackbones.qbPrimeAtOne_grounded
#print axioms RH.Thesis.Framework.Brandt.MassBackbones.pion_backbone
#print axioms RH.Thesis.Framework.Brandt.MassBackbones.proton_backbone
#print axioms RH.Thesis.Framework.Brandt.MassBackbones.neutron_backbone
#print axioms RH.Thesis.Framework.Brandt.MassBackbones.higgs_backbone
#print axioms RH.Thesis.Framework.Brandt.MassBackbones.z_backbone
#print axioms RH.Thesis.Framework.Brandt.MassBackbones.higgs_alpha_cavity_pairing
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.lambda_backbone
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.lambda_div144
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.sigma_backbone
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.xi_backbone
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.omega_backbone
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.omega_div144
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.kaon_backbone
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.kaon_div144
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.jpsi_backbone
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.pion_div144
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.proton_div144
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.neutron_div144
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.kaon_gminus1_is_2palpha
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.kaon_bridge_E8_E7
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.neutron_alpha_frustration_mirror
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.omega_im_is_neg_ne
#print axioms RH.Thesis.Framework.Brandt.HadronSpectrum.proton_resolvent_L8_cancellation
#print axioms RH.Thesis.Framework.Brandt.PMNSAngle.dets_grounded
#print axioms RH.Thesis.Framework.Brandt.PMNSAngle.pmns_solar_angle_ratio
#print axioms RH.Thesis.Framework.Brandt.PMNSAngle.pmns_ratio_reduced
#print axioms RH.Thesis.Framework.Brandt.PMNSAngle.pmns_gcd_eq_Z_A
#print axioms RH.Thesis.Framework.Brandt.PMNSAngle.pmns_ratio_grounded
#print axioms RH.Thesis.Framework.Brandt.WeakMixingAngles.weinberg_denominator
#print axioms RH.Thesis.Framework.Brandt.WeakMixingAngles.weinberg_denom_nc_b_squared
#print axioms RH.Thesis.Framework.Brandt.WeakMixingAngles.pmns_theta23_denominator
#print axioms RH.Thesis.Framework.Brandt.WeakMixingAngles.pmns_theta13_denominator
#print axioms RH.Thesis.Framework.Brandt.WeakMixingAngles.neutrino_hierarchy_numerator
#print axioms RH.Thesis.Framework.Brandt.WeakMixingAngles.ckm_vcb_denominator
#print axioms RH.Thesis.Framework.Brandt.WeakMixingAngles.ckm_vcb_brandt_spectral
#print axioms RH.Thesis.Framework.Brandt.WeakMixingAngles.ckm_vub_denominator
#print axioms RH.Thesis.Framework.Brandt.WeakMixingAngles.ckm_vtd_denominator
#print axioms RH.Thesis.Framework.Brandt.WeakMixingAngles.muon_phase_space
#print axioms RH.Thesis.Framework.Brandt.WeakMixingAngles.muon_phase_space_pow
#print axioms RH.Thesis.Framework.Brandt.WeakMixingAngles.muon_phase_space_fcc
#print axioms RH.Thesis.Framework.Brandt.WeakMixingAngles.grounded
#print axioms RH.Thesis.Framework.Brandt.QuarkSector.down_backbone
#print axioms RH.Thesis.Framework.Brandt.QuarkSector.strange_backbone
#print axioms RH.Thesis.Framework.Brandt.QuarkSector.charm_backbone
#print axioms RH.Thesis.Framework.Brandt.QuarkSector.e8_rep_tower_56
#print axioms RH.Thesis.Framework.Brandt.QuarkSector.confinement_cost
#print axioms RH.Thesis.Framework.Brandt.QuarkSector.up_down_frustration_sum
#print axioms RH.Thesis.Framework.Brandt.QuarkSector.frustration_down_strange
#print axioms RH.Thesis.Framework.Brandt.QuarkSector.frustration_light_total
#print axioms RH.Thesis.Framework.Brandt.QuarkSector.force_encoding_integers
#print axioms RH.Thesis.Framework.Brandt.QuarkSector.leptoquark_count
#print axioms RH.Thesis.Framework.Brandt.QuarkSector.leptoquark_gram
#print axioms RH.Thesis.Framework.Brandt.MonsterFirstIrrep.monster_first_irrep_factorization
#print axioms RH.Thesis.Framework.Brandt.MonsterFirstIrrep.mckay_plus_one
#print axioms RH.Thesis.Framework.Brandt.MonsterFirstIrrep.monster_irrep_factors_prime
#print axioms RH.Thesis.Framework.Brandt.ElectroweakBosons.z_odd_digit_sum_dim_E6
#print axioms RH.Thesis.Framework.Brandt.ElectroweakBosons.z_even_digit_sum
#print axioms RH.Thesis.Framework.Brandt.ElectroweakBosons.z_backbone_subtractive
#print axioms RH.Thesis.Framework.Brandt.ElectroweakBosons.higgs_base_conversion
#print axioms RH.Thesis.Framework.Brandt.ElectroweakBosons.w_radiative_denominator
#print axioms RH.Thesis.Framework.Brandt.ElectroweakBosons.goldstone_phonon_product
#print axioms RH.Thesis.Framework.Brandt.ElectroweakBosons.higgs_digits_within_ZB
#print axioms RH.Thesis.Framework.Brandt.LeptonDegreeLadder.classnums_grounded
#print axioms RH.Thesis.Framework.Brandt.LeptonDegreeLadder.deg_electron
#print axioms RH.Thesis.Framework.Brandt.LeptonDegreeLadder.deg_muon
#print axioms RH.Thesis.Framework.Brandt.LeptonDegreeLadder.deg_tau
#print axioms RH.Thesis.Framework.Brandt.LeptonDegreeLadder.degree_increment
#print axioms RH.Thesis.Framework.Brandt.LeptonDegreeLadder.increment_from_ranks
#print axioms RH.Thesis.Framework.Brandt.LeptonDegreeLadder.classnum_sum
#print axioms RH.Thesis.Framework.Brandt.LeptonDegreeLadder.classnum_sum_factors
#print axioms RH.Thesis.Framework.Brandt.LeptonDegreeLadder.schwinger_numerator
#print axioms RH.Thesis.Framework.Brandt.LeptonDegreeLadder.schwinger_from_za
#print axioms RH.Thesis.Framework.Brandt.LeptonDegreeLadder.schwinger_prime_factors
#print axioms RH.ThesisCh7.Backbones.walk_counts
#print axioms RH.ThesisCh7.Backbones.orbit_b_values
#print axioms RH.ThesisCh7.Backbones.strange_ratio
#print axioms RH.ThesisCh7.Backbones.log_derivative_at_one
#print axioms RH.ThesisCh7.Backbones.lucas_fib
#print axioms RH.ThesisCh7.Backbones.sums_and_family
#print axioms RH.ThesisCh7.Backbones.subtracted_primes
#print axioms RH.ThesisCh7.Backbones.pentagonal
#print axioms RH.ThesisCh7.Backbones.genera_and_counts
#print axioms RH.ThesisCh7.Backbones.class_numbers
#print axioms RH.ThesisCh7.Backbones.w_odd
#print axioms RH.ThesisCh7.Backbones.lepton_integers
#print axioms RH.ThesisCh7.Backbones.degree_ladder
#print axioms RH.ThesisCh7.Backbones.lepton_fields
#print axioms RH.ThesisCh7.Backbones.quark_integers
#print axioms RH.ThesisCh7.Backbones.curvature_periods
#print axioms RH.ThesisCh7.Backbones.misc
#print axioms RH.ThesisCh7.Backbones.za_from_roots

-- Spectral.lean
#print axioms RH.ThesisCh7.Spectral.G_golden
#print axioms RH.ThesisCh7.Spectral.aeval_cp
#print axioms RH.ThesisCh7.Spectral.rem_of_aeval
#print axioms RH.ThesisCh7.Spectral.golden_remainders
#print axioms RH.ThesisCh7.Spectral.remainder_norms
#print axioms RH.ThesisCh7.Spectral.electron_anchor
#print axioms RH.ThesisCh7.Spectral.heegner_symbols
#print axioms RH.ThesisCh7.Spectral.plane_matrix
#print axioms RH.ThesisCh7.Spectral.plane_spectrum
#print axioms RH.ThesisCh7.Spectral.printed_plane_matrix
#print axioms RH.ThesisCh7.Spectral.walk_matrices
#print axioms RH.ThesisCh7.Spectral.strong_planes
#print axioms RH.ThesisCh7.Spectral.transition_traces
#print axioms RH.ThesisCh7.Spectral.transition_planes
#print axioms RH.ThesisCh7.Spectral.transition_golden
#print axioms RH.ThesisCh7.Spectral.two_phi_sub_one
#print axioms RH.ThesisCh7.Spectral.photon_closed
#print axioms RH.ThesisCh7.Spectral.Ncert_mul
#print axioms RH.ThesisCh7.Spectral.kernel_is_photon
#print axioms RH.ThesisCh7.Spectral.clifford_blocks

-- Golden.lean
#print axioms RH.ThesisCh7.Golden.golden_units
#print axioms RH.ThesisCh7.Golden.lucas_rec
#print axioms RH.ThesisCh7.Golden.golden_traces
#print axioms RH.ThesisCh7.Golden.gram_shape
#print axioms RH.ThesisCh7.Golden.trace_form_gram
#print axioms RH.ThesisCh7.Golden.full_height_below
#print axioms RH.ThesisCh7.Golden.height_cosh
#print axioms RH.ThesisCh7.Golden.abs_one
#print axioms RH.ThesisCh7.Golden.product_second_derivative
#print axioms RH.ThesisCh7.Golden.resolvent_mode
#print axioms RH.ThesisCh7.Golden.partition_mode
#print axioms RH.ThesisCh7.Golden.change_of_variables
#print axioms RH.ThesisCh7.Golden.temperature
#print axioms RH.ThesisCh7.Golden.critical_line
#print axioms RH.ThesisCh7.Golden.electron_anchor_cos
#print axioms RH.ThesisCh7.Golden.occupation
#print axioms RH.ThesisCh7.Golden.occupation_form
#print axioms RH.ThesisCh7.Golden.twist
#print axioms RH.ThesisCh7.Golden.gauss_fixed
#print axioms RH.ThesisCh7.Golden.fib_matrix
#print axioms RH.ThesisCh7.Golden.automorphy
#print axioms RH.ThesisCh7.Golden.mobius_jacobian
#print axioms RH.ThesisCh7.Golden.g2_polynomial
#print axioms RH.ThesisCh7.Golden.baryon_roots
#print axioms RH.ThesisCh7.Golden.baryon_ratio_not_sqrt_pi
#print axioms RH.ThesisCh7.Golden.chebyshev
#print axioms RH.ThesisCh7.Golden.seven_not_sqrt_int
#print axioms RH.ThesisCh7.Golden.phase_closes_somewhere
#print axioms RH.ThesisCh7.Golden.phase_closes_iff
#print axioms RH.ThesisCh7.Golden.golden_power_irrational
#print axioms RH.ThesisCh7.Golden.misc
#print axioms RH.ThesisCh7.Golden.zeta_neg_one

-- Roots.lean
#print axioms RH.ThesisCh7.Roots.bridge_formula
#print axioms RH.ThesisCh7.Roots.leptoquark_count_gram

-- Levels.lean
#print axioms RH.ThesisCh7.Levels.nb6_levels
#print axioms RH.ThesisCh7.Levels.factorisations
#print axioms RH.ThesisCh7.Levels.reflection_table
#print axioms RH.ThesisCh7.Levels.compression_ladder
#print axioms RH.ThesisCh7.Levels.compression_numbers

-- Points.lean
#print axioms RH.ThesisCh7.Points.points_263
#print axioms RH.ThesisCh7.Points.points_349
#print axioms RH.ThesisCh7.Points.traces

-- Potential.lean
#print axioms RH.ThesisCh7.Potential.x_pos
#print axioms RH.ThesisCh7.Potential.log_term_deriv
#print axioms RH.ThesisCh7.Potential.potential_deriv
#print axioms RH.ThesisCh7.Potential.mode_deriv
#print axioms RH.ThesisCh7.Potential.F_deriv
#print axioms RH.ThesisCh7.Potential.phase_deriv
#print axioms RH.ThesisCh7.Potential.implicit_step
#print axioms RH.ThesisCh7.Potential.ward_tangent_rows
#print axioms RH.ThesisCh7.Potential.s_deriv
#print axioms RH.ThesisCh7.Potential.s_deriv_form

-- Braid.lean
#print axioms RH.ThesisCh7.Braid.braid_square
#print axioms RH.ThesisCh7.Braid.braid_central
#print axioms RH.ThesisCh7.Braid.images_braid
#print axioms RH.ThesisCh7.Braid.images_S
#print axioms RH.ThesisCh7.Braid.toSL2_surjective
#print axioms RH.ThesisCh7.Braid.centre_image
#print axioms RH.ThesisCh7.Braid.B3_braid

-- GoldenPID.lean
#print axioms RH.ThesisCh7.GoldenPID.norm_apply
#print axioms RH.ThesisCh7.GoldenPID.norm_eq_zero
#print axioms RH.ThesisCh7.GoldenPID.round_bound
#print axioms RH.ThesisCh7.GoldenPID.exists_small_remainder
#print axioms RH.ThesisCh7.GoldenPID.isPrincipalIdealRing

-- Ollivier.lean
#print axioms RH.ThesisCh7.Ollivier.bellB_spec
#print axioms RH.ThesisCh7.Ollivier.bellman_unique
#print axioms RH.ThesisCh7.Ollivier.dual_bound
#print axioms RH.ThesisCh7.Ollivier.good_spec
#print axioms RH.ThesisCh7.Ollivier.bellman_2
#print axioms RH.ThesisCh7.Ollivier.bellman_3
#print axioms RH.ThesisCh7.Ollivier.bellman_5
#print axioms RH.ThesisCh7.Ollivier.bellman_7
#print axioms RH.ThesisCh7.Ollivier.good_2
#print axioms RH.ThesisCh7.Ollivier.good_3
#print axioms RH.ThesisCh7.Ollivier.good_5
#print axioms RH.ThesisCh7.Ollivier.good_7
#print axioms RH.ThesisCh7.Ollivier.edges_all
#print axioms RH.ThesisCh7.Ollivier.certified
#print axioms RH.ThesisCh7.Ollivier.means
#print axioms RH.ThesisCh7.Ollivier.chapter_edges

-- Remaining.lean
#print axioms RH.ThesisCh7.Remaining.orbitb_sigma2
#print axioms RH.ThesisCh7.Remaining.cpCore_cp
#print axioms RH.ThesisCh7.Remaining.grid_core
#print axioms RH.ThesisCh7.Remaining.core_signature
#print axioms RH.ThesisCh7.Remaining.flip_orbits
#print axioms RH.ThesisCh7.Remaining.orbit_occupation
#print axioms RH.ThesisCh7.Remaining.hy_zero
#print axioms RH.ThesisCh7.Remaining.hy_deriv
#print axioms RH.ThesisCh7.Remaining.hy_first
#print axioms RH.ThesisCh7.Remaining.mode_deriv
#print axioms RH.ThesisCh7.Remaining.frac_deriv
#print axioms RH.ThesisCh7.Remaining.hy_second
#print axioms RH.ThesisCh7.Remaining.hy_167
#print axioms RH.ThesisCh7.Remaining.scale_step
#print axioms RH.ThesisCh7.Remaining.era_limit
#print axioms RH.ThesisCh7.Remaining.stationarity
#print axioms RH.ThesisCh7.Remaining.reversal
#print axioms RH.ThesisCh7.Remaining.atkin_lehner

-- GoldenDet.lean
#print axioms RH.ThesisCh7.GoldenDet.golden_det
#print axioms RH.ThesisCh7.GoldenDet.lepton_dets

-- BraidKernel.lean
#print axioms RH.ThesisCh7.BraidKernel.braid_ab
#print axioms RH.ThesisCh7.BraidKernel.x_sq
#print axioms RH.ThesisCh7.BraidKernel.c_central
#print axioms RH.ThesisCh7.BraidKernel.pull
#print axioms RH.ThesisCh7.BraidKernel.y_cube
#print axioms RH.ThesisCh7.BraidKernel.hy3
#print axioms RH.ThesisCh7.BraidKernel.hx2
#print axioms RH.ThesisCh7.BraidKernel.x_inv
#print axioms RH.ThesisCh7.BraidKernel.y_inv
#print axioms RH.ThesisCh7.BraidKernel.nf_c_inv
#print axioms RH.ThesisCh7.BraidKernel.nf_y
#print axioms RH.ThesisCh7.BraidKernel.nf_x
#print axioms RH.ThesisCh7.BraidKernel.closure_xy
#print axioms RH.ThesisCh7.BraidKernel.nf_exists
#print axioms RH.ThesisCh7.BraidKernel.Φ_mul
#print axioms RH.ThesisCh7.BraidKernel.Φ_one
#print axioms RH.ThesisCh7.BraidKernel.Φ_a
#print axioms RH.ThesisCh7.BraidKernel.Φ_b
#print axioms RH.ThesisCh7.BraidKernel.Φ_x
#print axioms RH.ThesisCh7.BraidKernel.Φ_y
#print axioms RH.ThesisCh7.BraidKernel.Φ_c
#print axioms RH.ThesisCh7.BraidKernel.Φ_ypow
#print axioms RH.ThesisCh7.BraidKernel.Φ_c_zpow
#print axioms RH.ThesisCh7.BraidKernel.hD
#print axioms RH.ThesisCh7.BraidKernel.hDD
#print axioms RH.ThesisCh7.BraidKernel.Φ_blocks
#print axioms RH.ThesisCh7.BraidKernel.good_prod
#print axioms RH.ThesisCh7.BraidKernel.bad_not_good
#print axioms RH.ThesisCh7.BraidKernel.solve
#print axioms RH.ThesisCh7.BraidKernel.Φ_det
#print axioms RH.ThesisCh7.BraidKernel.nontrivial
#print axioms RH.ThesisCh7.BraidKernel.kernel_iff_centre
#print axioms RH.ThesisCh7.BraidKernel.centre_iff
#print axioms RH.ThesisCh7.Kohnen.hecke_3
#print axioms RH.ThesisCh7.Kohnen.hecke_5
#print axioms RH.ThesisCh7.Kohnen.hecke_7
#print axioms RH.ThesisCh7.Kohnen.hecke_11
#print axioms RH.ThesisCh7.Kohnen.hecke_13
#print axioms RH.ThesisCh7.Kohnen.plus_space
#print axioms RH.ThesisCh7.Kohnen.inert_zero
#print axioms RH.ThesisCh7.Kohnen.chapter_pairs
#print axioms RH.ThesisCh7.Kohnen.chapter_values
#print axioms RH.ThesisCh7.Kohnen.c67_correction
#print axioms RH.ThesisCh7.Kohnen.φ_sq
#print axioms RH.ThesisCh7.Kohnen.golden_values_conj
#print axioms RH.ThesisCh7.Kohnen.lam1_theta_below_p
#print axioms RH.ThesisCh7.Kohnen.lam1_values_inert
#print axioms RH.ThesisCh7.H167.frob_odd
#print axioms RH.ThesisCh7.H167.h167
#print axioms RH.ThesisCh7.Closing.ihara_det
#print axioms RH.ThesisCh7.Closing.one_sub_three_u
#print axioms RH.ThesisCh7.Closing.ihara_167
#print axioms RH.ThesisCh7.Closing.poles_outside
#print axioms RH.ThesisCh7.Closing.tW_every_level
#print axioms RH.ThesisCh7.Closing.sixteen
#print axioms RH.ThesisCh7.Closing.heegner_rows
#print axioms RH.ThesisCh7.Closing.heegner_values
#print axioms RH.ThesisCh7.Kohnen.norms_below_200
#print axioms RH.ThesisCh7.Kohnen.c571
