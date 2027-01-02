#!/usr/bin/env python3
"""scripts/dec25view.py — write dag/viewer/dec25.html: the Lean of 25 December as pictures.

The 4D SU(2) gap up to β = 2/5 (PatchGap), the blocked theory that confines from every coupling (WeakCoupling, ToricCode), the
magnetic path (MagneticPath), the running in Root II (RootIILimit/Run*), the zeta function of an elliptic curve (CurveZeta),
congruent numbers through Tunnell's genus (CongruentNumbers), the boost and the rotation as cyclotomic products
(BoostCyclotomic), the glue codes and the kissing number (PackingJoins/NiemeierGlue), and abc over imaginary quadratic fields
(NumberFieldAbc).

Read on every run: the theorems and their docstrings from the Lean files in FILES; every number the page takes from a statement
(the losses 1395/10000 and 18/100, the budget 2δt + 4δs < 1, sheetBase = 576, the threshold 13/15 of `Entered`, the code counts
A₄ and A₈), and the generator stops if one is missing; each status from dag/viewer/dec25.axioms.out, which
`--axioms` rewrites by running `#print axioms` on every listed theorem (one Lean process, under scripts/memguard.sh). The zeros of
ζ and of four L(E, s), the a_p and the point counts are computed by Sage on every run (/usr/local/bin/sage). The congruent-number
grid, the block flow and the cyclotomic factors are computed in the browser from the definitions: pictures, not receipts.
No library, no network. Run from the repo root with /usr/bin/python3."""
import html, json, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
OUT = P('dag', 'viewer', 'dec25.html')
AXF = P('dag', 'viewer', 'dec25.axioms.out')
SAGE = '/usr/local/bin/sage'
STD = {'propext', 'Classical.choice', 'Quot.sound'}

D25 = 'Vendor/Whole/Dec25/'
FILES = [D25 + f + '.lean' for f in [
    'PatchGap/PatchCriterion', 'PatchGap/FourLinks', 'PatchGap/PatchRatio', 'PatchGap/SlabSU2', 'PatchGap/LastDoubling',
    'SpectralWeight/SlabRatio', 'SpectralWeight/WilsonInfluence', 'SpectralWeight/DoublingDefect', 'SpectralWeight/SmallBoxTwo',
    'WeakCoupling/BlockFlow', 'WeakCoupling/BlockGap', 'WeakCoupling/TorusBlock', 'WeakCoupling/SignedBlock',
    'WeakCoupling/SignedTorus', 'WeakCoupling/BlockedArea', 'WeakCoupling/BlockedCharges', 'ToricCode/SpanSheets',
    'ToricCode/SlabFlux', 'MagneticPath/SplitStep', 'MagneticPath/MagneticGap', 'MagneticPath/BondPath',
    'YmChainJoins/BlockedLength', 'RootIILimit/RunGap', 'RootIILimit/RunPhysical', 'RootIILimit/RunCover', 'RootIILimit/RunTests',
    'CurveZeta/PointCounts', 'CurveZeta/LocalZeta', 'CurveZeta/HasseWeil',
    'CongruentNumbers/Tunnell', 'CongruentNumbers/TunnellClasses', 'CongruentNumbers/TunnellGenus',
    'CongruentNumbers/TunnellGenusCount', 'CongruentNumbers/TunnellOrders', 'CongruentNumbers/TunnellPrimeCount',
    'CongruentNumbers/TernaryEichler', 'CongruentNumbers/SixModEight', 'CongruentNumbers/Genocchi',
    'CongruentNumbers/Triangle', 'CongruentNumbers/Two', 'CongruentNumbers/Three', 'CongruentNumbers/Ten',
    'BoostCyclotomic/BoostCyclotomic',
    'NumberFieldAbc/QuadraticNorm', 'NumberFieldAbc/TripleNF', 'NumberFieldAbc/IdealFactors', 'NumberFieldAbc/QuadCoords',
    'NumberFieldAbc/ArchNF', 'NumberFieldAbc/SavingIdeal', 'NumberFieldAbc/ReplacementNF', 'NumberFieldAbc/DimensionsNF',
    'AlpogeP05Bridge/LogMax', 'InputJoins/MordellWeilInputOrder', 'RootIILimit/SplitStatement', 'RootIILimit/SplitGap',
    'RootIILimit/SplitHeat', 'FixedBox/ClauseGaps', 'FixedBox/OneStepRange', 'FixedBox/TwoDDoubling', 'FixedBox/BestRate',
    'FixedBox/MassLaw', 'WeakCoupling/PathRate', 'WeakCoupling/TwoPoint', 'WeakCoupling/FirstOrder', 'WeakCoupling/RateSlope',
    'WeakCoupling/MoveJoin', 'GaussianFrobenius/GaussianFrobenius', 'GaussianFrobenius/FrobeniusSign',
    'NumberFieldAbc/OnePlaceProbes', 'TwoClassGenus/TwoClassGenus', 'TwoClassGenus/TunnellThree', 'AeonCurve/Crossover',
    'AeonCurve/Epochs', 'PenroseTwistor/KerrTwistor', 'PenroseTiles/PenroseTiles', 'VortexJoins/FluxArea',
    'PenroseFocusing/Focusing',
    'PenroseFocusing/Lens',
    'PenroseFocusing/RicciFocus',
    'AeonCurve/Length',
    'ThresholdJoins/AreaGap',
    'ThresholdJoins/BrandtGap',
    'ThresholdJoins/BrandtGrowth',
    'ThresholdJoins/HeightGap',
    'ThresholdJoins/IntegralityAcross',
    'PictureJoins/Arrhenius',
    'PictureJoins/PricePerTransfer',
    'RungPrice/RungPrice',
    'RootIILimit/SplitFloor',
    'RootIILimit/SplitTied',
    'RootIILimit/ThermalCollapse',
    'VortexJoins/FrobeniusMass',
    'VortexJoins/FluxSpin',
    'VortexJoins/SupersingularPair',
    'VortexJoins/VortexStretch',
    'VortexJoins/RicciHomothety',
    'VortexJoins/RoundThree',
    'VortexJoins/RicciLambda',
    'PositiveGeometry/AssociahedronHecke',
    'PositiveGeometry/HurwitzCount',
    'PositiveGeometry/Amplituhedron',
    'PositiveGeometry/Wavefunction',
    'PositiveGeometry/Cosmohedron',
    'PositiveGeometry/PenroseLightCone',
    'PositiveGeometry/PenroseLenses',
    'HalphenFlow/ClosedUniverse',
    'HalphenFlow/UniverseLife',
    'HalphenFlow/Halphen',
    'HalphenFlow/ModularUniverse',
    'HalphenFlow/ImaginaryTime',
    'HalphenFlow/EveryUniverse',
    'HalphenFlow/WholeLife',
    'HalphenFlow/Instanton',
    'HalphenFlow/UniverseCurve',
    'HoleQuasicrystal/HoleQuasicrystal',
    'AbcStacking/Stacking',
    'AbcStacking/TimeCrystal',
    'ShellTwoAdic/Series',
    'ShellTwoAdic/Sheets',
    'ShellTwoAdic/Tower',
    'ShellTwoAdic/TetradTau',
    'TwoClassGenus/TunnellPrimes',
    'WeakCoupling/ScaleSplit',
    'HoleComplexTime/Temperature',
    'HoleComplexTime/ComplexTime',
    'HoleComplexTime/TwoHorizons',
    'WeakCoupling/SharedLink',
    'WeakCoupling/TwoPlaquettes',
    'WeakCoupling/TwoPlaquettesU1',
    'WeakCoupling/DoubleGluing',
    'WeakCoupling/RowDoubling',
    'WeakCoupling/RowDoublingU1',
    'WeakCoupling/StarMoments',
    'WeakCoupling/StarGluing',
    'WeakCoupling/StarGluingU1',
    'WeakCoupling/StarLimit',
    'RootIILimit/SpeedExact',
    'RootIILimit/KickSign',
    'RootIILimit/DirQuiet',
    'RootIILimit/HeatShort',
    'RootIILimit/HeatHecke',
    'RootIILimit/HeatDrop',
    'HoleComplexTime/HeatAndSpin',
    'HoleComplexTime/DoublingHole',
    'PositiveGeometry/LensFrobenius',
    'RootIILimit/TouchHeat',
    'RootIILimit/KickMoves',
    'RootIILimit/HeatBench',
    'WeakCoupling/LinkMove',
    'WeakCoupling/LinkTurn',
    'WeakCoupling/MeanPlaquette',
    'WeakCoupling/FullLink',
    'WeakCoupling/BlockTwist',
    'PictureJoins/LehmerTurn',
    'PositiveGeometry/LensIndex',
    'HoleComplexTime/GaussMean',
    'HoleComplexTime/PenroseMean',
    'ZetaDirac/ScalarSpectrum',
    'ZetaDirac/HilbertPolya',
    'ZetaDirac/OnRH',
    'ZetaDirac/SimpleZeros',
    'ZetaDirac/DiracKrein',
    'ZetaDirac/KreinGram',
    'ZetaDirac/DiracEigen',
    'ZetaDirac/EigenL2',
    'ZetaDirac/MetricNotL2',
    'ZetaDirac/XiDecay',
    'ZetaDirac/WeightExact',
    'ZetaDirac/MertensResidue',
    'WeakCoupling/CleanAgain',
    'RootIILimit/MadeAmplitude',
    'WeakCoupling/GluedHole',
    'PositiveGeometry/LensDet',
    'HalphenFlow/Graviton',
    'PenroseSky/Sky',
    'AbcStacking/ColourStack',
    'WeakCoupling/DropSquare',
    'ColeyProblems/Gravity',
    'ColeyProblems/YangMills',
    'ColeyProblems/Statements',
    'ColeyProblems/Families',
    'ColeyProblems/Ergodic',
    'ColeyProblems/HorizonArea',
    'ColeyProblems/KerrMetric',
    'ColeyProblems/Joins',
    'ColeyProblems/Spikes',
    'ColeyProblems/RamanujanBianchi',
    'ColeyProblems/Magnons',
    'WeakCoupling/SharedFrame',
    'WeakCoupling/SharedColumn',
    'AbcStacking/ColourCode',
    'AbcStacking/ColourFlip',
    'AbcStacking/ColourHole',
    'WeakCoupling/LinkAdd',
    'PositiveGeometry/LensSturm',
    'PositiveGeometry/LensCM',
    'AbcStacking/ColourHand',
    'AbcStacking/TwelveCrystals',
    'AbcStacking/ColourClock',
    'AbcStacking/HolePrimon',
    'PenroseFocusing/HorizonCollapse',
    'WeakCoupling/WallTwist',
    'WeakCoupling/TwoDefects',
    'AbcStacking/CornerWave',
    'AbcStacking/TwistedNode',
    'AbcStacking/SpinPrime',
    'WeakCoupling/TwoTurns',
    'WeakCoupling/OnePrinciple',
    'WeakCoupling/FrameNoise',
]] + ['Vendor/Whole/Dec26/' + f + '.lean' for f in ['GeneratorSquare/Square', 'GeneratorSquare/Walls', 'GeneratorSquare/WheelerDeWitt', 'GeneratorSquare/AnyFamily',
                                              'TwinNode/TwinNode', 'TwinNode/Pascal', 'TwinNode/Shadows', 'TwinNode/TwoSigns',
                                              'TwinNode/ThreePerms', 'TwinNode/SpinCorner',
                                              'GrassmannCluster/GrassmannE8', 'GrassmannCluster/Triality', 'GrassmannCluster/Seam', 'GrassmannCluster/Ladder',
                                              'GrassmannCluster/LadderLattice', 'GrassmannCluster/SurfaceMap', 'GrassmannCluster/Milnor', 'GrassmannCluster/GompfNucleus',
                                              'QUE/HeckeTree', 'QUE/HeckeSpheres', 'QUE/TwistedPretrace', 'QUE/LocalKernel',
                                              'DiracTwistor/DiracTwistor', 'DiracTwistor/GammaMatrices', 'DiracTwistor/KerrSpinor', 'DiracTwistor/TwistorOperator',
                                              'DiracTwistor/RotorSpinor', 'DiracTwistor/SpinorSheet', 'LightCoupling/DressedLight']] + ['Vendor/Whole/Dec24/PackingJoins/NiemeierGlue.lean', 'Vendor/Whole/Dec24/FourRows/FourRows.lean'] + \
    ['Vendor/Whole/Dec24/' + f + '.lean' for f in ['LehmerClasses/TauKolbergC', 'LehmerClasses/TauKolberg', 'LehmerClasses/ClassesKolberg', 'LehmerClasses/ClassesThreeSeven', 'LehmerClasses/Classes', 'LehmerClasses/ClassesFortyNine', 'LehmerClasses/ClassesTwoAdic', 'LehmerClasses/ClassesEightyOne', 'LehmerClasses/ClassesTwoEleven']]

# every theorem a section of the page names, by its last component; the generator stops if one is missing or not proved
CITED = ['kinv_zero_spec', 'hh_csq', 'tuned_lower', 'weyl_size', 'norm_kvec_sq', 'local_weyl_table', 'amplified_tuned', 'twisted_pretrace', 'amplified', 'amplified_returns', 'amplified_BL', 'sphere_energy', 'pair_spread', 'wave_sphere', 'wave_pair_spread', 'wave_ball_spread', 'milnor_frame_all', 'gompf_split', 'gompf_det', 'gompf_one', 'nucleus_det', 'ladder_step', 'frame_step', 'gr38_is_frame', 'plucker_roots', 'milnor_ladder', 'milnor_base', 'milnor_step', 'milnor_det', 'milnor_icosian', 'milnor_E8_det', 'klein_relation', 'klein_order_five', 'gr38_typeE8', 'gr38_lattice', 'gr47_typeE6', 'gr48_elliptic_E7', 'gr39_elliptic_E8', 'gr36_star', 'lisi_tri_eq_rot2', 'halves_D4', 'A38_E8', 'glueClass_tri', 'glue_root_counts', 'penta_eq', 'det_penta_periodic', 'ladder_periodic', 'ladder_det_mod6', 'weyl_field', 'every_spin', 'dirac_iff', 'dirac_of_twistor', 'kerr_spinor', 'kerr_potential_is_spinor', 'twistorEq_iff', 'diracPart_twistor', 'dotR_rotorOf', 'gam_comm', 'kerr_two_rotors', 'kerr_opposite_iff', 'dotR_hopf', 'spinor_sheet_gap', 'residue_rho', 'residue_zero', 'rect_explicit', 'inv_norm_rho_deriv_le', 'hpForm_lower_of_weakMertens', 'mertens_omega_of_zero', 'mertens_not_littleO', 'steps_is_mean', 'every_coupling', 'light_at_167', 'not_measured', 'avg_closer', 'clean_again',
         'same_shadow_iff', 'times_over_shadow', 'mirror_shadow', 'five_classes', 'three_classes', 'rot_is_ST', 'no_sign_on_ST', 'two_signs', 'hand_perm', 'face_moves', 'same_turn_two_perms', 'sturn_is_S', 'spin_sturn', 'two_corners', 'integral_shift', 'norm_xiLine_le', 'norm_deriv_xiLine_le', 'krein_weight_le', 'krein_weight_eq', 'norm_Gammaℝ_mul', 'log_norm_Gammaℝ_sq', 'hpForm_span_arith', 'hpForm_span_zeta',
         'lattice_sees_hand', 'leech_sees_hand', 'twelve_good', 'twelve_roots', 'twelve_see_hand', 'colours_make_disc', 'never_balanced', 'hand_from_colours',
         'clock_bijOn', 'clock_rate', 'rate_is_hand', 'spin_is_colour', 'gas', 'time_reversal', 'silent', 'colour_gas', 'crystal_wave', 'hole_mass', 'mass_primon',
         'waves_silent', 'spin_is_charge', 'colour_is_charge', 'hole_spin', 'charge_gas', 'spin_gas', 'one_kind_iff', 'tint_rot', 'five_swaps', 'node_colours_iff',
         'edge_colours_iff', 'gap', 'two_skies', 'node_gas', 'five_is_twin', 'mirror_is_twin', 'twelve_pentagons', 'truncated_sky', 'pascal', 'hexagon_at_infinity',
         'shell_det', 'time_in_shell_iff', 'collapse_iff', 'horizon_projects', 'one_number', 'generator_sq', 'evolution_generator', 'generator_sq_all', 'walls_resolvent',
         'RootI_quantised', 'wheelerDeWitt_every', 'wheelerDeWitt_all', 'flux_passes', 'wall_after_blocking', 'shrink_eq_half_turn_sq', 'slip_le', 'loop_is_wilson',
         'loop_open_of_box', 'box_side_ge', 'two_turns_third', 'two_turn_floor', 'frame_blind', 'action_is_square', 'self_force', 'decode_free', 'undecoded_cost',
         'heckeOp_real_nonneg', 'waves_ferromagnet', 'ferromagnet_without_ramanujan', 'tempered_iff', 'rp_iff_no_bound_magnon', 'uniformGap_two_fifths', 'two_fifths_hasRatio', 'loss_space', 'loss_time', 'uniformGapW_of_slabLoss', 'four_links',
         'last_doubling', 'uniformGap_fourteenth', 'uniformGap_two_eighth', 'smallBox_fourteenth', 'smallBox_two_eighth',
         'mk_reaches', 'mk_uniformGapW', 'wilson_le_mkIter', 'decimation_sign', 'wordZ_le_mkIter', 'blocked_flux_area',
         'blocked_charges', 'torusS_deficit_area', 'chargePair_area', 'exists_span', 'area_le_card', 'sum_spanSheets_le',
         'obs_deletion', 'flux_slab_of_smallBox', 'wilsonSplit_hasRatio', 'uniformGap_of_magnetic', 'doubled_gap',
         'blocked_length_unbounded', 'gap_le_scale', 'rate_gap_bounded', 'Z_zero_normalised', 'renWindow_iff_of_limits',
         'not_hasFields_scaled', 'covariant_iff_one', 'count_eq', 'localZeta_eq', 'hasProd_zetaFactor', 'zeros_on_lines',
         'poles_on_line', 'pole_one', 'pole_two', 'isCongruent_iff_curveL_eq_zero', 'isCongruent_of_mod_eight',
         'not_isCongruent_one', 'not_isCongruent_two', 'not_isCongruent_three', 'not_isCongruent_ten', 'not_isCongruent_prime',
         'not_isCongruent_two_mul_prime', 'not_isCongruent_mul_primes', 'isCongruent_iff_tunnellCondition_of_mod_eight',
         'isCongruent_iff_tunnellCondition_of_prime', 'tunnellVanishing_iff', 'tunnellVanishing_iff_classes',
         'two_mul_coeff_tunnellSeries_genus', 'sum_nbrCount', 'isCongruent_iff_tunnellCondition_of_genusRatio',
         'cChar_cyclotomic', 'boostChar_rapidity_cyclotomic', 'su2Char_cyclotomic', 'su2Char_eq_zero_iff',
         'kissingNumber_eq_code', 'octads_add_four_tetrads', 'codeG_tetrads', 'codeG_octads', 'golay_tetrads', 'golay_octads',
         'abs_discr_add_trace_sq_le', 'exists_triple_small', 'exists_factors_ideal', 'exists_frame', 'place_S_le',
         'saves_of_idealDivisors', 'exists_replacement', 'frame_fits',
         'uniformImpl', 'logMaxCondition_2', 'relativeAbc_degree_two', 'integralPoints_le_of_abc', 'integralPoints_le_order_bsd',
         'clauses_iff_gaps', 'one_coupling_iff_gaps', 'oneStep_upto_two_fifths', 'moveRate_upto_two_fifths',
         'moveRateAbove_iff_masses', 'ownLaw_iff', 'doubling2D_iff', 'chain2D_iff', 'sum_moveE_one',
         'first_order_and_convexity_do_not_suffice', 'moveBoundAbove_iff_pathRate', 'moveRateAbove_of_moveBound',
         'not_adm_constTest', 'split_Z_zero', 'split_root_gap_bound', 'split_no_small_heat',
         'exists_gaussian_frobenius', 'frobenius_in_rung_one', 'eight_dvd_card', 'frobenius_pinned', 'trace_thirteen', 'two_sq_unique',
         'probesOnePlace_201', 'relativeAbc_imagQuadratic_201', 'two_class_eigen', 'rank16_difference', 'tunnell_difference',
         'tunnell_eigen_three', 'epochPoint_crossover', 'bang_add_bang', 'epochPoint_sheet', 'crossover_universe', 'dust_iff',
         'curveL_one_eq_zero_iff_infinite', 'flat_epochs', 'kerr_theorem', 'complex_distance', 'kerr_dt_eq_re',
         'ramanujan_iff_outside_ring', 'inflation_is_ladder', 'loop_golden', 'golden_prime', 'torus_flux_eq', 'torus_deficit_eq'] + \
    'penrose_focusing focus_iff_axis odd_always_focuses trapped_iff band_iff_no_trapped unit_bench invariant_iff_bench beam_bounded waves_focus_as_matter aeon_length einstein_flow_is_ray ricci_life sphere_life ricci_on_null forever_iff isRicciFlow_still_iff aniso_antitone universe_life halphen_of_force ramanujan_of_halphen modular_universe every_universe_modular ricci_flow_whole_life order_kept flow_ricci_flat modular_ricci_flat delta_eq_frey theta_delta flow_mixmasterAt gowdyTarget_ricciFlow target_expands_sphere_contracts kasner_lambda_scaled e4_eq_factor factor_cube handedness_kept hand_flips_S time_crystal time_quasicrystal spin_stacks stands_still clock_stops every_spiral_occurs golden_every_scale prime_hole not_rootIISplitTied split_heat_floor split_heat_square thermal_collapse thermal_weight_tendsto_one canon_threshold groupArea_ge_klein degree_le_84 identityKernel_ge endo_disc_ge_three brandt_energy_gap_every_level card_ssPlaces_ge brandt_excludes_continuum gap_excludes_continuum price_of_ratio ratio_iff_price uniformGap_iff_price brandt_arrhenius_every_level price_at_every_rung sqrt_price_at_every_rung kolberg705 tau_zero_mod16384 tauZ_kolberg_mod tau_octad_mod2048 golayShell_sheets tau_tetrad kolberg705_iff_shells frob_mass_eq_sq frob_mass_dichotomy frob_mass_thirteen frob_vortex two_fluxFrac_le_boxDefect boxDefect_bracket frobenius_vortex su2_pair_of_anticomm not_above_of_stretch cost_split trial_le_drop genusHeckeEigen_le_seventeen faces_weight_eq_moment sum_nrm_sub_one_pow sum_nrm_sub_one_pow_six_form finrank_of_mem bracket_four_nonneg residue_tendsto cosmohedron_eq_convexHull cosmohedron_faces bracket_eq_interval amp_eq_interval tri_bench exists_unique_tri regular_bench inflate_focal lehmer_lt_6529949 lehmer_lt_74627999 lehmer_lt_5970239999 lehmer_lt_40299119999 lehmer_lt_1117628927999 lehmer_lt_113740236287999 lehmer_lt_396156469247999'.split() + \
    'temperature_from_metric kap_kerr one_shift_all_planes kerr_complex_period period_no_spin period_full_spin spin_heat_dual equal_rates_iff prime_ratio every_point hole_of_universe flip_swaps_horizons horizons_meet_iff entropy_point temps_from_horizons fricke_fixes_inner_iff rung_fricke horizon_quadratic_iff temp_quadratic_iff golden_split rung_forms same_curve shape_eq_half_iff corner_j universe_meets_hole horizon_wall rp_iff_circle two_mul_sq_le_gluedDrop gluedDrop_le tendsto_gluedDrop half_le_gluedDrop meanPlaq_ge starDrop_ge starDrop_le tendsto_starDrop tendsto_starDrop_dim tendsto_linkDrop4 half_le_linkDrop4 rowDrop_ge rowDrop_uniform tendsto_rowDrop two_mul_sq_le_doubleDrop pump_le_cosh occ_le_sinh occ_isLUB pump_ge_uniform survival_ge_wick flip_ratio_le al_le_heckePair heat_le_long heat_short log_point long_dead comm_exact still_of_dirQuiet core_dir_moves split_dir_moves enN_kick_sign split_insertion_free heat_ceiling concaveOn_lowest kick_floor_void'.split() + \
    'linkDrop_ge linkDrop_pos_uniform meanPlaquette_ge half_le_meanPlaquette linkDrop_add gibbs_stein heat_add_spin heat_share spin_share mass_is_distance horizons_dist rung_dist wave_distance zeta_is_heat all_primes_cold wave_heat law_is_heat doubling hole_time time_doubles time_flip time_one_iff corner_two steps_end gauss_agm scale_is_agm universe_hole_flow universe_hole_time frob_root frob_golden_of_rule matrix_frob sl2_frob corner_frob tri_bench_trace amplituhedron_frob lucas_frob fib_frob conj_root corners_turn_167 corners_scale_167 touch_heat touch_flips_isLUB boost_vacuum rp_iff_no_boost enN_kick_eq kick_comm kick_speed_heat kick_moves exists_moves det_modeBench occ_eq_zero_iff_rotation boost_le_occ bench_chain boost_trace_isLUB exists_scale mode_focuses'.split() + \
    'condExp_plaquette_zero seen_variance_le flat_drop_le flat_drop_unit_flux carried_seen three_inert_iff three_corners_turn isSquare_neg_three_iff boost_eq_neg_one_iff sq_eq_neg_one_iff_trace band_ne_zero_iff_rapidity lehmerTau_iff_boost lehmerTau_iff_no_quarter_turn no_quarter_turn_lt deligne_lehmer_iff_rapidity dvd_step_energy boost_line_eq_neg_one_iff bench_quarter_turn_iff'.split() + \
    'tri_index_one picone weights_sum row_form_ge row_form_ground row_form_pos tri_plucker_le_fib fib_attained fib_sharp gauss_mean gauss_circle aeon_life ergo_mean ergo_mean_step time_formula time_from_ergo penrose_process_time weyl_mean meridian_shapes irreducible_is_mean aeon_is_hole flat_aeon aeon_flip exists_eigenfunction_iff ell_eig spectrum_real ell_chain exists_chain_iff real_and_simple hilbertPolya deriv_xiLine_zOf zeroMult_eq_one_iff simple_iff_no_chain third_chainFree krein_eq integral_WD krein_at_zero krein_eq_zero_iff kreinPair_eq_zero kreinForm_span krein_first_pos krein_signs_alternate hpForm_span_pos dirac_first dirac_second dirac_span hpForm_dirac_symm tailF_le norm_WD_le_tail memLp_vD eigenfunction_memL2 memLp_vD_iff integral_norm_hD_sq tendsto_deriv_xiLine_atTop hpMetric_not_bounded_below integral_two_site response_equation psi_le_madeAmp madeAmp_le heat_ge_defect madeAmp_pair temperature_is_plaquettes area_is_plaquettes rate_is_plaquette glue_plane every_glue_is_a_hole area_is_action drop_limit_is_hole hole_is_blind'.split() + \
    'sky_moebius ball_stays_round boost_sky boost_trace vacuum_sky rp_iff_sky_turns hole_sky_turn hole_sky_returns self_dual strength_sum flat_iff_round modular_graviton colour_eq_height over_iff twelve_neighbours baryon_steps confinement word_steps drop_ge_square still_only_if_commuting linkDrop_ge_sq linkDrop_uniform det_triMat row_det lap_det ringstrom p13_iff penrose_kerr penrose_kerr_eq_iff no_overspin kerr_mode_stability newtonian_limit bs14B_of_jointExistence h6i kerr_censorship kerr_trapped_iff_J mp_penrose bkl_locality_gowdy h6i_full bs3_mixmaster horizonArea_eq kretschmann_invariant kerr_kretschmann_weyl penrose_kerr_komar gap_and_area_law bs5_rotors bs2B_gauss ernst_equations exists_ernstPotential speedSq_mob spike_isVacuum spike_velocity spikeVel_discontinuous spike_true false_spike spike_not_uniform spike_profile spike_decoupling_time periodic_spike periodic_spike_true lam_lt satake_lt_wave norm_Hop_lt vacuum_excluded vacuum_every_rung_iff vacuum_every_rung_not_ramanujan symPowBorn_one symTrivial_of_symPowBorn rp_of_symPowBorn ramanujanExponent_of_symPowBorn ramanujanExponent_quarter'.split() + \
    'many_links quad_form edgeCost_aligned col_cost column_fraction columnDrop_ge columnDrop_uniform weight_le_size gap_is_distance card_lightest tetracode_gap golay_weights golay_gap golay_count heals tetracode_perfect'.split() + \
    'flip_zero flip_one balanced_share cold_confines hot_frees tetracode_flip golay_flip glue_bijOn crystals_are_E8 hole_is_four_crystals every_hole_is_four_crystals universe_is_four_crystals drops_add framed_link_ge columnDrop_grows columnDrop_grows_uniform chain_ldl chain_index shift_antitone lap_index_moves mode_index sqrt_frob sqrt_neg_two_split fib_ranks_of_rule hum167_of_rule'.split()

sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import viewer_nav   # the one list of pages, and the menus of the other pages


def src(f):
    with open(P(f), encoding='utf-8') as h:
        return h.read()


def need(f, *pieces):
    s = re.sub(r'\s+', ' ', src(f))
    for x in pieces:
        if re.sub(r'\s+', ' ', x) not in s:
            sys.exit(f'dec25: {f} no longer states {x!r}; the page draws it, so check the page before regenerating')


def theorems(files=None):
    """Every `theorem` of FILES with its full name (namespaces and sections tracked line by line) and its docstring.
    Block comments that are not docstrings are blanked first, keeping the line count."""
    out = []
    for f in files or FILES:
        s = re.sub(r'/-(?!-)(?:.|\n)*?-/', lambda m: '\n' * m.group(0).count('\n'), src(f))
        lines = s.split('\n')
        stack, doc, i = [], None, 0
        while i < len(lines):
            ln = lines[i]
            st = ln.strip()
            top = not ln.startswith((' ', '\t'))
            m = re.match(r'(namespace|section|noncomputable section)(?:\s+(\S+))?\s*$', st)
            if m and top:
                stack.append(('ns' if m.group(1) == 'namespace' else 'sec', m.group(2) or ''))
                doc = None
            elif top and st == 'mutual':
                stack.append(('mut', ''))
                doc = None
            elif top and re.match(r'end(\s|$)', st):
                if stack:
                    stack.pop()
                doc = None
            elif top and st.startswith('/--'):
                acc, j = st[3:], i
                while '-/' not in acc:
                    j += 1
                    acc += ' ' + lines[j]
                doc = re.sub(r'\s+', ' ', acc[:acc.index('-/')]).strip()
                i = j
            elif top and re.match(r'(protected |private )?theorem ', st):
                if not st.startswith('private'):
                    name = re.match(r"(?:protected )?theorem ([^\s({\[:]+)", st).group(1)
                    ns = '.'.join(n for k, n in stack if k == 'ns' and n)
                    full = name[len('_root_.'):] if name.startswith('_root_.') else (ns + '.' if ns else '') + name
                    out.append({'n': full, 's': name.split('.')[-1], 'f': f,
                                'm': f[:-len('.lean')].replace('/', '.'), 'd': doc or ''})
                doc = None
            elif top and st and not st.startswith(('@[', '--')) and not (st.startswith('open ') and st.endswith(' in')):
                doc = None
            i += 1
    return out


AXLINE = re.compile(r"'(\S+)' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)", re.S)
AXKEY = re.compile(r'^-- module (\S+) (\S+)$', re.M)


def dep_hash(f):
    """Lake's depHash for the module of the file f, from its .trace: it changes when the file changes or anything it imports does, and
    with the options and the Lean version. None when the module is not built."""
    try:
        with open(P('.lake', 'build', 'lib', 'lean', f[:-len('.lean')] + '.trace'), encoding='utf-8') as h:
            return json.load(h)['depHash']
    except (OSError, ValueError, KeyError):
        return None


def run_axioms(thms, files=None, out=None):
    """`#print axioms` on the theorems whose line in `out` is missing or was made from another build of their module; the other lines are
    kept. Each module's depHash is written at the top of `out` (`-- module <file> <hash>`), and a line is reused only while that hash is
    the module's current one. A file with no such header (written before 2026-12-28) counts a line as current while the module's olean is
    older than the file. `files` is no longer needed: only the modules of the theorems that are run are imported."""
    out = out or AXF
    old = open(out, encoding='utf-8').read() if os.path.exists(out) else ''
    seen, lines = dict(AXKEY.findall(old)), {m.group(1): m.group(0) for m in AXLINE.finditer(old)}
    hashes = {t['f']: dep_hash(t['f']) for t in thms}
    unbuilt = sorted(f for f, h in hashes.items() if h is None)
    if unbuilt:
        sys.exit('run_axioms: not built: ' + ', '.join(unbuilt) + '; lake build ' + ' '.join(f[:-len('.lean')].replace('/', '.') for f in unbuilt))
    stale = sorted(f for f in hashes if os.path.getmtime(P('.lake', 'build', 'lib', 'lean', f[:-len('.lean')] + '.olean')) < os.path.getmtime(P(f)))
    if stale:
        print('run_axioms: these oleans are older than their source, so the lines describe the last build: ' + ', '.join(stale))
    then = os.path.getmtime(out) if old else 0

    def current(t):
        if t['n'] not in lines:
            return False
        if seen:
            return seen.get(t['f']) == hashes[t['f']]
        return os.path.getmtime(P('.lake', 'build', 'lib', 'lean', t['f'][:-len('.lean')] + '.olean')) < then
    todo = [t for t in thms if not current(t)]
    raw, code = '', 0
    if todo:
        imports = '\n'.join('import ' + m for m in sorted({t['f'][:-len('.lean')].replace('/', '.') for t in todo}))
        body = '\n'.join('#print axioms ' + t['n'] for t in todo)
        cmd = ['sh', P('scripts', 'memguard.sh'), '1500', '0', '1800', 'lake', 'env', 'lean', '--stdin']
        r = subprocess.run(cmd, input=imports + '\n' + body + '\n', capture_output=True, text=True, cwd=ROOT)
        raw, code = r.stdout + r.stderr, r.returncode
        lines.update({m.group(1): m.group(0) for m in AXLINE.finditer(raw)})
    done = {f for f in hashes if all(t['n'] in lines for t in thms if t['f'] == f)}
    head = ''.join(f'-- module {f} {hashes[f]}\n' for f in sorted(done))
    with open(out, 'w', encoding='utf-8') as h:
        h.write(head + ''.join(lines[t['n']] + '\n' for t in thms if t['n'] in lines) + re.sub(r'\n{2,}', '\n', AXLINE.sub('', raw)).lstrip('\n'))
    print(f'#print axioms: {len(thms) - len(todo)} kept (their modules unchanged), {len(todo)} run, exit {code}; wrote {os.path.relpath(out, ROOT)}')


def read_axioms(path=None):
    path = path or AXF
    if not os.path.exists(path):
        sys.exit(f'no {os.path.relpath(path, ROOT)}; run with --axioms first')
    ax = {}
    for m in re.finditer(r"'(\S+)' depends on axioms: \[([^\]]*)\]", open(path, encoding='utf-8').read(), re.S):
        ax[m.group(1)] = sorted(a.strip() for a in m.group(2).replace('\n', ' ').split(',') if a.strip())
    for m in re.finditer(r"'(\S+)' does not depend on any axioms", open(path, encoding='utf-8').read()):
        ax[m.group(1)] = []
    return ax


SAGE_SRC = r'''
import json
out = {'zeta': [float(x) for x in pari('lfunzeros(1, 30)')], 'curves': []}
for lab in ['11a1', '37a1', '389a1', '5077a1']:
    E = EllipticCurve(lab)
    a = E.a_invariants()
    out['curves'].append({'label': lab, 'a': [int(x) for x in a], 'N': int(E.conductor()), 'rank': int(E.rank()),
        'zeros': [float(x) for x in pari(E).lfuncreate().lfunzeros(30)],
        'ap': {int(p): int(E.ap(p)) for p in primes(60)},
        'cnt': {int(p): [int(E.reduction(p).change_ring(GF(p ** n, 'a')).cardinality()) for n in range(1, 6)]
                for p in primes(20) if E.conductor() % p}})
print('SAGEJSON' + json.dumps(out))
'''


def sage_data():
    r = subprocess.run([SAGE, '-c', SAGE_SRC], capture_output=True, text=True, timeout=600)
    m = re.search(r'SAGEJSON(.*)', r.stdout)
    if not m:
        sys.exit('dec25: Sage gave no data:\n' + r.stderr[-2000:])
    d = json.loads(m.group(1))
    for c in d['curves']:   # the point counts are Weil's formula, the statement of count_eq: check before drawing it
        for p, cs in c['cnt'].items():
            ap = c['ap'][p]
            p = int(p)
            pw = [2, ap]
            for n in range(2, 6):
                pw.append(ap * pw[-1] - p * pw[-2])
            for n in range(1, 6):
                if cs[n - 1] != p ** n + 1 - pw[n]:
                    sys.exit(f"dec25: Sage's count for {c['label']} at {p}^{n} is not p^n + 1 - (α^n + β^n)")
    return d


def congruent_check(N=1000):
    """Each n that a Lean theorem decides must agree with Tunnell's count: a check of the page's two encodings."""
    def rep(t, c, m):
        k = 0
        for x in range(-int(m ** .5) - 1, int(m ** .5) + 2):
            for y in range(-int((m / t) ** .5) - 1, int((m / t) ** .5) + 2):
                r = m - x * x - t * y * y
                if r < 0 or r % c:
                    continue
                z2 = r // c
                z = int(round(z2 ** .5))
                if z * z == z2:
                    k += 1 if z == 0 else 2
        return k
    bad = []
    for n in range(1, N + 1):
        st = cstatus(n)
        if st is None or st == 'open':
            continue
        tun = rep(2, 8, n) == 2 * rep(2, 32, n) if n % 2 else rep(4, 8, n // 2) == 2 * rep(4, 32, n // 2)
        if tun != (st == 'yes'):
            bad.append(n)
    if bad:
        sys.exit(f'dec25: Lean status and Tunnell count disagree at {bad[:10]}')


def isprime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))


def cstatus(n):
    """What the Lean says of a squarefree n: 'yes' (congruent), 'no' (not), 'open'; None if n is not squarefree."""
    if any(n % (d * d) == 0 for d in range(2, int(n ** .5) + 1)):
        return None
    if n % 8 in (5, 6, 7):
        return 'yes'
    if n in (1, 2, 3, 10) or isprime(n) and n % 8 == 3:
        return 'no'
    if n % 2 == 0 and isprime(n // 2) and (n // 2) % 8 == 5:
        return 'no'
    for p in range(3, int(n ** .5) + 1):
        if n % p == 0 and isprime(p) and isprime(n // p) and p != n // p and p % 8 == 3 and (n // p) % 8 == 3:
            return 'no'
    return 'open'


def main():
    thms = theorems()
    if '--axioms' in sys.argv:
        run_axioms(thms)
    ax = read_axioms()
    for t in thms:
        t['ax'] = ax.get(t['n'])
    by = {}
    for t in thms:
        by.setdefault(t['s'], []).append(t)
    for c in CITED:
        if c not in by:
            sys.exit(f'dec25: no theorem {c} in FILES')
        if not any(t['ax'] is not None and set(t['ax']) <= STD for t in by[c]):
            sys.exit(f'dec25: {c} has no standard axiom line in {os.path.relpath(AXF, ROOT)}; run with --axioms')
    # the numbers the page draws, as the Lean states them
    need(D25 + 'PatchGap/SlabSU2.lean', 'SlabLoss (wilson 2 hβ) L (1395 / 10000) (18 / 100)', 'theorem uniformGap_two_fifths {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 2 / 5)')
    need(D25 + 'PatchGap/PatchRatio.lean', '(h1 : 2 * δt + 4 * δs < 1)', 'def patchR (δt δs : ℝ) : ℝ := Real.sqrt ((24 : ℕ) ^ 2 / ((24 : ℕ) ^ 2 + (1 - (2 * δt + 4 * δs))))')
    need(D25 + 'PatchGap/LastDoubling.lean', '1 / 14 ≤ β → β ≤ 2 / 5 → Doubles (wilson 2 hβ) (mkStep (wilson 2 hβ)) f 4')
    need(D25 + 'SpectralWeight/SlabRatio.lean', 'theorem uniformGap_fourteenth (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 14) : UniformGap N β')
    need(D25 + 'SpectralWeight/WilsonInfluence.lean', 'theorem uniformGap_two_eighth {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 8) : UniformGap 2 β')
    need(D25 + 'SpectralWeight/DoublingDefect.lean', 'theorem smallBox_fourteenth (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 14)')
    need(D25 + 'SpectralWeight/SmallBoxTwo.lean', 'theorem smallBox_two_eighth {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 8)')
    need(D25 + 'MagneticPath/SplitStep.lean', '(h : 512 * s ≤ Real.exp (-(4 * β)))', 'HasRatio (wilsonSplit N L hs hβ) (1 - Real.exp (-(4 * β)) / 2)')
    need(D25 + 'ToricCode/OddSheets.lean', 'def sheetBase : ℕ := 576')
    need(D25 + 'WeakCoupling/BlockGap.lean', 'def Entered (ω : PlaqWeight 2) : Prop := 14 * ((1 - (renorm ω).c) / (1 + (renorm ω).c)) < 1')
    need(D25 + 'WeakCoupling/BlockFlow.lean', 'def mkStep (ω : PlaqWeight 2) : PlaqWeight 2 := convW (convW (powW ω))', 'w g := ω.w g ^ 4',
         'w x := ∫ g, ω.w g * ω.w (g⁻¹ * x) ∂sunHaar 2')
    need(D25 + 'WeakCoupling/BlockedArea.lean', 'torusW (mkIter k (wilson 2 hβ)) L * x ^ (L ^ 2)')
    need(D25 + 'WeakCoupling/BlockedCharges.lean', 'torusW (mkIter k (wilson 2 hβ)) L * y ^ (min R (L - R) * L)')
    need(D25 + 'CongruentNumbers/TunnellCounts.lean', 'if n % 2 = 1 then repCount 2 8 n = 2 * repCount 2 32 n else repCount 4 8 (n / 2) = 2 * repCount 4 32 (n / 2)')
    # the new cards draw these definitions and bounds
    need(D25 + 'HoleComplexTime/ComplexTime.lean', 'def kerrPeriod (M a : ℝ) : ℂ := 4 * π * rp M a * ((a : ℂ) / M + Complex.I * ((D M a : ℂ) / M))')
    need('Vendor/Whole/Nov07/KerrComplexTime.lean', 'noncomputable def rp : ℝ := M + D M a', 'noncomputable def kp : ℝ := (rp M a - rm M a) / (2 * (rp M a ^ 2 + a ^ 2))',
         'noncomputable def omp : ℝ := a / (rp M a ^ 2 + a ^ 2)')
    need(D25 + 'HoleComplexTime/TwoHorizons.lean', 'def HorizonPt (M a : ℝ) (z : ℂ) : Prop := z ^ 2 - Complex.I * (2 * M / a : ℝ) * z - 1 = 0',
         'def fricke (N : ℝ) (z : ℂ) : ℂ := -1 / (N * z)', 'def shape (y : ℝ) : ℝ := ax H₂ y / ax H₃ y', 'HorizonPt ((lam p).re / 4) (√(p : ℝ) / 2) z')
    need('Vendor/Whole/Dec14/CMCorners/CMCorners.lean', 'def jLegendre (m : K) : K := 256 * (m ^ 2 - m + 1) ^ 3 / (m ^ 2 * (m - 1) ^ 2)')
    need(D25 + 'WeakCoupling/SharedLink.lean', 'def meanPlaq (β : ℝ) : ℝ := K β / Zβ β', 'def K (β : ℝ) : ℝ := I β C0', 'toFun f := ∫ U, f U * plaqWeight β U ∂(sunHaar 2)',
         'theorem meanPlaq_ge {β : ℝ} (hβ : 0 < β) : 1 - 3 / (2 * β) ≤ meanPlaq β')
    need('Vendor/Whole/Dec18/SethWilsonNotes/Seth/YMCentre/Toy2D/HaarJunction.lean', 'def plaqWeight (β : ℝ) (U : SUN 2) : ℝ := Real.exp (β * halfReTr U)')
    need(D25 + 'WeakCoupling/TwoPlaquettes.lean', 'theorem two_mul_sq_le_gluedDrop (β : ℝ) : 2 * meanPlaq β ^ 2 ≤ gluedDrop ρ a b β',
         'gluedDrop ρ a b β ≤ 6 * meanPlaq β - 4 * meanPlaq β ^ 2', 'Tendsto (fun β => gluedDrop ρ a b β) atTop (𝓝 2)')
    need(D25 + 'WeakCoupling/TwoPlaquettesU1.lean', 'theorem gluedDrop_le {β : ℝ} (hβ : 0 < β) : gluedDrop ρ a b β ≤ 64 / β')
    need(D25 + 'WeakCoupling/StarGluing.lean', '2 * (∑ j, t j ^ 2) * meanPlaq β / (k * meanPlaq β + 2 / β) ≤ starDrop ρ A β t')
    need(D25 + 'WeakCoupling/StarLimit.lean', 'starDrop ρ A β t ≤ (∑ j, t j ^ 2) * (2 / k + (18 / k + 9 / 2) / β)', 'def planeTwist : Fin 6 → ℝ := ![1, -1, 0, 0, 0, 0]',
         'Tendsto linkDrop4 atTop (𝓝 (2 / 3))', '(𝓝 (2 / ((d : ℝ) - 1)))')
    need(D25 + 'RootIILimit/SpeedFree.lean', 'def freq (ω τ : ℝ) : ℝ := ω * Real.exp (-τ)', 'a0 : a 0 = 1 / √(2 * ω)', 'q0 : q 0 = -ω * a 0',
         'dp : ∀ t, HasDerivAt p (-(freq ω t) ^ 2 * a t) t')
    need(D25 + 'RootIILimit/HeatHecke.lean', 'theorem pump_eq (t : ℝ) : 1 + 2 * occ ω a b p q t = (p t ^ 2 + q t ^ 2 + freq ω t ^ 2 * (a t ^ 2 + b t ^ 2)) / freq ω t',
         'theorem pump_le_cosh {t : ℝ} (ht : 0 ≤ t) : 1 + 2 * occ ω a b p q t ≤ Real.cosh t',
         'theorem pump_ge_uniform {t : ℝ} (ht : 0 ≤ t) : (1 - ω ^ 2) * Real.cosh t ≤ 1 + 2 * occ ω a b p q t')
    need(D25 + 'WeakCoupling/FullLink.lean', 'meanFull L β x ρ σ ^ 3 / (36 + 27 * meanFull L β x ρ σ + 6 * meanFull L β x ρ σ / β) ≤ linkDrop β x ρ σ',
         'theorem linkDrop_pos_uniform (hL : 2 ≤ L) (hσ : σ ≠ ρ) (hβ : 256 ≤ β) : 1 / 400 ≤ linkDrop β x ρ σ')
    need(D25 + 'WeakCoupling/MeanPlaquette.lean', '1 - 8 / Real.sqrt β ≤ meanFull L β x μ ν')
    need(D25 + 'PositiveGeometry/LensFrobenius.lean', 'def corner (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![t - 1, 1; t - 2, 1]')
    need(D25 + 'HoleComplexTime/DoublingHole.lean', 'def massT (τ : UpperHalfPlane) : ℂ := Θ₃ τ ^ 2', 'def spinT (τ : UpperHalfPlane) : ℂ := Θ₂ τ ^ 2',
         'HasTime M a y ↔ (a / M) ^ 2 = shape y', 'def step (h : ℝ × ℝ) : ℝ × ℝ := (rp h.1 h.2 / 2, rm h.1 h.2 / 2)')
    need(D25 + 'HoleComplexTime/HeatAndSpin.lean', '4 * M * kp M a + (2 * M * omp M a) ^ 2 = 1', 'def heatC (x : ℂ) : ℂ := 1 - x⁻¹')
    need(D25 + 'RootIILimit/TouchHeat.lean', 'def boost (l q : ℝ) : ℝ := l ^ 2 / (4 * q) - 1')
    need(D25 + 'RootIILimit/HeatBench.lean', '!![√2 * (√(freq ω t) * a t), -(√2 * (√(freq ω t) * b t)); √2 * (p t / √(freq ω t)), -(√2 * (q t / √(freq ω t)))]')
    need(D25 + 'WeakCoupling/BlockTwist.lean', '(flatTwist β ρ σ fun _ => A / (L : ℝ) ^ 2) k ≤ (β * A) ^ 2 / 16 ^ k')
    need(D25 + 'PictureJoins/LehmerTurn.lean', 'def deltaStep (p : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := !![(tau p : ℝ) / √((p : ℝ) ^ 11), -1; 1, 0]',
         'theorem dvd_step_energy {p : ℕ} (hp : p.Prime) : (691 : ℤ) ∣ ((p : ℤ) ^ 11 + 1) - tau p')
    need(D25 + 'PositiveGeometry/LensFrobenius.lean', 'theorem three_corners_turn (h60 : p % 60 = 23 ∨ p % 60 = 47)')
    need(D25 + 'PositiveGeometry/LensIndex.lean', '∑ j ∈ range (T.sides + 1), (T.count j : ℝ) * x j ^ 2 - 2 * ∑ j ∈ range T.sides, x j * x (j + 1)',
         'ground T j + ground T (j + 2) = T.count (j + 1) * ground T (j + 1)', 'theorem tri_index_one (T : Tri) : HasNeg (rowOp T) 1 ∧ ¬ HasNeg (rowOp T) 2')
    need(D25 + 'AeonCurve/Length.lean', 'def clock (K x : ℝ) : ℝ := 1 / √(x ^ 4 - K * x ^ 2 + 1)')
    need(D25 + 'HoleComplexTime/GaussMean.lean', 'theorem aeon_life {K : ℝ} (hK : K < 2) : ∫ t in Ioi 0, RH.AeonCurve.clock K t = π / mean 2 (√(2 - K))')
    need('Vendor/Whole/Dec23/QueensKerr/ErgoMetric.lean', 'def ergoR (M a θ : ℝ) : ℝ := M + √(M ^ 2 - a ^ 2 * cos θ ^ 2)')
    need(D25 + 'HoleComplexTime/PenroseMean.lean', 'y = mean (RH.KerrComplexTime.D M a) M / mean a M',
         '∫ θ in (0 : ℝ)..π, 1 / (ergoR M a θ - M) = π / mean (RH.KerrComplexTime.D M a) M')
    need(D25 + 'WeakCoupling/GluedHole.lean', 'kap μ a r * r + 1 / 2 = ∑ i, c0 (plane r hr (a i)) ^ 2')
    glue = src('Vendor/Whole/Dec24/PackingJoins/NiemeierGlue.lean')
    a4 = [int(x) for x in re.search(r'theorem codeG_tetrads[^!]*!\[([\d, ]+)\]', glue).group(1).split(',')]
    a8 = [int(x) for x in re.search(r'theorem codeG_octads[^!]*!\[([\d, ]+)\]', glue).group(1).split(',')]
    need('Vendor/Whole/Dec24/PackingJoins/NiemeierGlue.lean', '((2256 + 1024 * RH.CodeLadder.wcount gen 4 + 256 * RH.CodeLadder.wcount gen 8 : ℕ) : ℕ∞)',
         'theorem golay_tetrads : RH.CodeLadder.wcount RH.LeechLattice.golayLeech 4 = 0', 'theorem golay_octads : RH.CodeLadder.wcount RH.LeechLattice.golayLeech 8 = 759')
    for x, y in zip(a4, a8):
        if 2256 + 1024 * x + 256 * y != 196560:
            sys.exit('dec25: a code of NiemeierGlue does not sum to 196560')
    congruent_check()
    sage = sage_data()
    data = {'thms': thms, 'cited': CITED, 'a4': a4 + [0], 'a8': a8 + [759],
            'codes': ['D₂₄', 'D₁₆E₈', 'E₈³', 'D₁₂²', 'D₁₀E₇²', 'D₈³', 'D₆⁴', 'D₄⁶', 'A₁²⁴ (Golay)'], 'sage': sage}
    nav = viewer_nav.nav_for('dec25.html')
    css = src('scripts/towerbenchview.py')
    css = css[css.index('<style>'):css.index('</style>') + len('</style>')]
    blob = json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    page = HTML.replace('__CSS__', css).replace('__NAV__', nav).replace('__DATA__', blob)
    with open(OUT, 'w', encoding='utf-8') as h:
        h.write(page)
    ok = sum(1 for t in thms if t['ax'] is not None and set(t['ax']) <= STD)
    noax = [t['n'] for t in thms if t['ax'] is None]
    other = [t['n'] for t in thms if t['ax'] is not None and not set(t['ax']) <= STD]
    print(f'dec25: {len(thms)} theorems in {len(FILES)} files; {ok} on the standard axioms, {len(other)} on others {other[:5]}, '
          f'{len(noax)} with no axiom line; {len(CITED)} cited, all standard; wrote dag/viewer/dec25.html ({os.path.getsize(OUT) // 1024} KB)')
    viewer_nav.main()


HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>New in Lean: 25 December</title>
__CSS__
<style>
:root{--s1:#257de0;--s2:#f47230;--s3:#00b894;--surf:#ffffff;--on1:#ffffff;--on2:#ffffff}
@media (prefers-color-scheme: dark){:root:where(:not([data-theme="light"])){--s1:#338ced;--s2:#e76624;--s3:#00a888;--surf:#1d2024}}
:root[data-theme="dark"]{--s1:#338ced;--s2:#e76624;--s3:#00a888;--surf:#1d2024}
#tip{position:fixed;z-index:20;display:none;max-width:440px;background:var(--panel);border:1px solid var(--line);border-radius:8px;
  padding:8px 10px;font-size:13px;box-shadow:0 6px 24px rgba(0,0,0,.18);pointer-events:none}
code{font-family:var(--mono);font-size:12.5px}
.ok{color:#2f7d4f} .bad{color:var(--hi)} .opn{color:var(--muted)}
.ctl{display:flex;gap:14px;flex-wrap:wrap;align-items:center;margin:8px 0;font-size:13px}
input[type=range]{width:180px} input[type=number]{width:70px;font:13px var(--mono)}
.ax line,.ax path{stroke:var(--grid)} .ax text,.tk{fill:var(--muted);font:11px var(--sans)}
.lab{fill:var(--ink);font:12.5px var(--sans)} .lab2{fill:var(--muted);font:11.5px var(--sans)}
.ref{stroke:var(--muted);stroke-width:1.5;stroke-dasharray:6 4;fill:none}
.cell{cursor:default} .cell:hover rect{stroke:var(--ink);stroke-width:1.5}
.st td,.st th{text-align:left;vertical-align:top} .st td:last-child{white-space:nowrap}
.steps{counter-reset:s;list-style:none;padding:0;margin:0}
.steps li{counter-increment:s;padding:6px 0 6px 34px;position:relative;border-bottom:1px solid var(--line)}
.steps li::before{content:counter(s);position:absolute;left:0;top:6px;width:22px;height:22px;border-radius:11px;background:var(--soft);
  text-align:center;font:12px/22px var(--sans)}
.big{font-size:16px} .lede{font-size:15.5px}
h3{font-size:15px;margin:0 0 6px}
</style>
</head>
<body>
<header>
  <h1>New in Lean: 25 December</h1>
  <nav class="sec"><a href="#summary">Summary</a><a href="#range">The gap's range</a><a href="#block">Blocking</a><a href="#charges">Two charges</a><a href="#curve">A curve's zeta</a><a href="#zetaop">ζ's zeros</a><a href="#congruent">Congruent numbers</a><a href="#cyclo">Boost and rotation</a><a href="#codes">Codes</a><a href="#abc">abc</a><a href="#penrose">Penrose</a><a href="#universe">Ricci flow</a><a href="#thresholds">Thresholds</a><a href="#lehmer">Lehmer</a><a href="#vortex">Vortices</a><a href="#positive">Positive geometry</a><a href="#running">The running</a><a href="#coley">Coley's problems</a><a href="#night26">The 26th</a><a href="#later26">Later</a><a href="#statements">Statements</a></nav>
  <details><summary>Pages ▾</summary><nav>__NAV__</nav></details>
</header>
<div id="tip"></div>
<main>
<section id="summary"><h2>What the day's Lean says</h2>
<div class="card lede">
<p style="margin-top:0"><b>On the gauge side, both open targets wait for one comparison.</b> Wilson's SU(2) lattice theory in four dimensions now has
a gap uniform in the volume up to <span class="mono">β = 2/5</span>, where this morning it stopped at <span class="mono">1/8</span>, because each
plaquette is charged as one unit (<a href="#range">below</a>). From <i>every</i> coupling, doubling the spacing often enough gives a coarse theory that has the gap, an area law for
the electric flux and an area law between two static charges (<a href="#block">blocking</a>, <a href="#charges">two charges</a>). What is missing is
the way back: the tree bounds both of Wilson's partition functions, with the flux and without it, by the coarse ones, and the flux is
their ratio.</p>
<p><b>On the arithmetic side, three proofs land on three lines, and one hard problem becomes a difference of two lattices.</b> The zeta
function of an elliptic curve, built from its point counts, has its zeros on <span class="mono">Re s = ½</span> and <span class="mono">3/2</span>
(Alpöge's Riemann hypothesis, twice) and its poles right of <span class="mono">0</span> on <span class="mono">Re s = 1</span> (OpenAI's), the one at <span class="mono">s = 1</span> of order rank + 1, but for a simple pole at <span class="mono">s = 2</span>. Whether <i>n</i> is the area of a rational right triangle is <span class="mono">L(E_n, 1) = 0</span>, a theorem, and Tunnell's
count reads it off two lattices of one genus, as the gap at rank 16 is read off <span class="mono">E₈ ⊕ E₈</span> and <span class="mono">D₁₆⁺</span>.</p>
<p><b>And abc holds over every number field.</b> Alpöge's proof, his project 05, compiles here whole, 2,254 modules: abc over number fields of
every degree, uniform in the discriminant (<code>uniformImpl</code>). With it every minimal elliptic curve <span class="mono">y² = x³ + Ax + B</span>
over <span class="mono">ℚ</span> has at most <span class="mono">C^{1 + rank}</span> integral points, one <span class="mono">C</span> for all of them, with
no hypothesis left (<a href="#abc">below</a>).</p>
<p><b>At weak coupling SU(2) keeps a drop that U(1) loses.</b> Integrating out one link of a four-dimensional lattice, with its six
plaquettes, removes from the cost of a twist an amount that tends to <span class="mono">2/3</span> as <span class="mono">β → ∞</span> for SU(2), and to
<span class="mono">0</span> for U(1) (<a href="#block">below</a>). That is the shape of the open input of the gap at weak coupling, a drop worth a fixed amount at
every scale, at its first scale, with the outer links free; and with every plaquette of the lattice in the weight the drop at one link
stays above <span class="mono">1/400</span> from <span class="mono">β = 256</span> on, on every size of lattice.</p>
<p><b>A spinning hole's two horizons are one point of the modular curve.</b> On the imaginary axis the modular flip exchanges them, both carry the
same <span class="mono">j</span>, and for the hole of a prime <span class="mono">q</span> the inner one is the fixed point <span class="mono">i/√q</span> of
Fricke's involution of level <span class="mono">q</span>; past full spin the points leave the axis for the circle <span class="mono">|z| = 1</span>, where
Ramanujan's bound puts every wave (<a href="#universe">below</a>).</p>
<p><b>Gluing plaquettes builds a black hole.</b> Read each SU(2) plaquette on a link as one plane of a Myers–Perry hole: its temperature is
<span class="mono">κr + ½ = Σ(½tr Uᵢ)²</span>, its area <span class="mono">∏(½tr Uᵢ)⁻²</span>, and the drop limit <span class="mono">2/(d − 1)</span> of a link of the
<span class="mono">d</span>-dimensional lattice is <span class="mono">2/(κr + ½)</span> of the hole with <span class="mono">d − 1</span> planes, in <span class="mono">2d</span>
dimensions. The hole forgets how the plaquettes lie to each other, and that is exactly what the drop is made of: the hole is the glued plaquettes at rest, and
the flipping is what is added to it (<a href="#block">below</a>).</p>
<p style="margin-bottom:0"><b>And the boost and the rotation are one product.</b> The photon's count
<span class="mono">1 + q + … + q^k</span> and the spin-<i>k</i>/2 character of a Hecke angle are the same product of cyclotomic polynomials,
at <span class="mono">q</span> and on the unit circle: light can never vanish, matter vanishes exactly at roots of unity.</p>
</div></section>

<section id="range"><h2>The gap's range</h2>
<div class="card">
<p style="margin-top:0">Each bar is a theorem: the couplings at which it holds. Blue bars are Wilson's own theory; amber bars are a theory beside it
(two couplings, or the blocked weight), proved at every <span class="mono">β</span>. Hover a bar for its statement.</p>
<svg id="rangesvg" viewBox="0 0 1000 330"></svg>
<div class="legend"><span><i class="sw" style="background:var(--s1)"></i>Wilson's theory</span><span><i class="sw" style="background:var(--s2)"></i>a theory beside it, every β</span><span>dashed: where the link-by-link method stopped, β = 1/8</span></div>
</div>
<div class="row" style="margin-top:14px">
<div class="card grow"><h3>Why <span class="mono">2/5</span>: the budget of one site</h3>
<svg id="budgetsvg" viewBox="0 0 600 150"></svg>
<div class="legend"><span><i class="sw" style="background:var(--s1)"></i>2 time plaquettes × 0.1395</span><span><i class="sw" style="background:var(--s2)"></i>4 space plaquettes × 0.18</span></div>
</div>
<div class="card grow"><p class="note" style="margin-top:0">A plaquette's four links pull on one another with no fixed sign. Charged link by link, through the
influence of each single link, the method stopped at <span class="mono">β = 1/8</span>. Averaged over the other links of the plaquette first, a spatial plaquette loses
<span class="mono">0.18</span> and a time plaquette <span class="mono">0.1395</span> (<code>loss_space</code>, <code>loss_time</code>), and the
gap needs only <span class="mono">2 δt + 4 δs &lt; 1</span> (<code>uniformGapW_of_slabLoss</code>). At <span class="mono">β = 2/5</span> the sum is
<span class="mono">0.999</span>: the ratio of the transfer operator is <span class="mono">√(576/576.001)</span>, the same at every side
(<code>two_fifths_hasRatio</code>). The margin is one thousandth, and that is where the theorem stops. The idea, average a term with no sign before the
diffusion absorbs it, is from Alpöge and Buckmaster's Navier–Stokes paper; none of their code is used.</p></div>
</div></section>

<section id="block"><h2>Blocking: from every coupling the coarse theory is strong</h2>
<div class="row">
<div class="card grow" style="min-width:420px">
<svg id="flowsvg" viewBox="0 0 640 330"></svg>
<div class="ctl"><label>Wilson coupling β <input id="beta" type="range" min="0.2" max="6" step="0.1" value="2.5"></label><span class="mono" id="betaout"></span>
<label>area-law base y <input id="yy" type="range" min="0.05" max="0.95" step="0.05" value="0.5"></label><span class="mono" id="yout"></span></div>
<div class="legend"><span><i class="sw" style="background:var(--s1)"></i>least over largest value of the blocked weight, after k doublings</span><span>dashed: the two thresholds</span></div>
</div>
<div class="card grow"><div class="kv" id="flowkv"></div>
<p class="note">One block step doubles the spacing: the weight to the fourth power, then two convolutions with itself
(<code>mkStep = convW ∘ convW ∘ powW</code>). It flattens the weight. The gap's criterion asks its floor to be above <span class="mono">13/15</span> of its peak
(<code>Entered</code>; then a gap uniform in the volume, <code>mk_uniformGapW</code>); once the least value is above <span class="mono">1 − y/1152</span>
a wrapped plane of flux costs <span class="mono">y^{L²}</span> on every side (<code>blocked_flux_area</code>, with <span class="mono">sheetBase = 576</span>).
Lean proves that both happen from every <span class="mono">β</span> (<code>mk_reaches</code>); since 28 December also that for <span class="mono">β ≥ 1</span> at most <span class="mono">4β + 8 log β + 36</span> steps reach the region of the gap (<code>steps_sharp</code>). The curve here is computed in your browser from the definition, by the character expansion of <span class="mono">SU(2)</span>
on 400 angles and 60 spins: an illustration, not a receipt. It needs about <span class="mono">4β</span> doublings, which is
<span class="mono">32β/C</span> with <span class="mono">C = 8</span>, the count <code>blocked_length_unbounded</code> compares with asymptotic freedom: there
<span class="mono">a · 2^{32β/C} → ∞</span>, so a comparison that loses a bounded amount over these doublings gives a gap of the lattice at each
coupling and still not the gap of the continuum.</p></div>
</div>
<div class="card" style="margin-top:14px"><h3>The way back to Wilson's theory</h3>
<p class="note" style="margin:0">Proved: the signs of the centre pass through a block step exactly (<code>decimation_sign</code>); Wilson's partition function on the
side <span class="mono">2^k m</span> is at most the blocked one on the side <span class="mono">m</span>, with a wrapped plane of flux
(<code>wordZ_le_mkIter</code>) and without (<code>wilson_le_mkIter</code>). Open: a bound on their ratio, which is the flux. For the spectrum
the same gap is one inequality per doubling, that moving the bonds back costs a state at the threshold at least what it costs the vacuum, less a
set margin (<code>MoveBound</code>, open; with it <code>doubled_gap</code>). Beside it, for every SU(N) and every <span class="mono">β</span>,
the step with a small magnetic coupling <span class="mono">512 s ≤ e^{−4β}</span> has the ratio <span class="mono">1 − e^{−4β}/2</span>
(<code>wilsonSplit_hasRatio</code>), and the path up to <span class="mono">s = β</span> keeps the gap if no state at the threshold has
magnetic energy below the vacuum's by more than a set margin (<code>uniformGap_of_magnetic</code>; the inequality is open).</p></div>
<div class="card" style="margin-top:14px"><h3>The one doubling is no easier than the gap</h3>
<p class="note" style="margin:0">At one coupling, one doubling with some factor at every step down to strong coupling holds exactly when Wilson's
theory and every blocked theory on the way have a gap uniform in the volume (<code>clauses_iff_gaps</code>, <code>one_coupling_iff_gaps</code>): what
<code>OneStepAbove</code> and <code>MoveRateAbove</code> add is one constant for all couplings. Up to <span class="mono">β = 2/5</span> these two hold (<code>oneStep_upto_two_fifths</code>, <code>moveRate_upto_two_fifths</code>). <code>MoveBoundAbove</code> asks more, the linear bound at every point of every path. Where the masses of the blocked
theories exist, <code>MoveRateAbove</code> is the law <span class="mono">f μ_{i+1} ≤ 2 μ_i</span> with factors shared by all couplings
(<code>moveRateAbove_iff_masses</code>); with factors allowed to depend on the coupling it is exactly a lower bound <span class="mono">c 2^{−K}</span> on Wilson's mass together with positive masses for the blocked theories in between (<code>ownLaw_iff</code>). In two dimensions every doubling is exact with factor one (<code>doubling2D_iff</code>, <code>chain2D_iff</code>): the
middle link of a coarse bond lies on two plaquettes, so integrating it out is a convolution; in four it lies on six. At the uniform end the vacuum pays
nothing at first order (<code>sum_moveE_one</code>), and first order with convexity does not bound the ratio (<code>first_order_and_convexity_do_not_suffice</code>,
two-point kernels).</p></div>
<div class="row" style="margin-top:14px"><div class="card grow" style="min-width:460px"><h3>One link at weak coupling: SU(2) keeps a drop, U(1) loses it</h3>
<svg id="gluesvg" viewBox="0 0 640 330"></svg>
<div class="legend"><span><i class="sw" style="background:var(--s1)"></i>SU(2), two plaquettes on a link: between the floor and the ceiling Lean proves</span>
<span><i class="sw" style="background:var(--s3)"></i>SU(2), the six plaquettes on a link in four dimensions</span><span><i class="sw" style="background:var(--s2)"></i>U(1), two plaquettes: the ceiling 64/β</span></div>
<div style="overflow-x:auto"><table class="st" id="gluetab"></table></div></div>
<div class="card grow"><p class="note" style="margin-top:0">The cost of a twist is its starting value less one drop per block scale (<code>cost_split</code>), and the
open input of the gap at weak coupling is a drop worth a fixed amount at every scale. This is its first scale, one link. Two plaquettes glued along a link
lose, when the link is integrated, between <span class="mono">2m²</span> and <span class="mono">6m − 4m²</span> of the twist's variance, <span class="mono">m</span>
the mean plaquette, so for SU(2) the drop tends to <span class="mono">2</span> (<code>two_mul_sq_le_gluedDrop</code>, <code>gluedDrop_le</code>,
<code>tendsto_gluedDrop</code>); for U(1) it is at most <span class="mono">64/β</span>. The <span class="mono">2(d − 1)</span> plaquettes on one link of a
<span class="mono">d</span>-dimensional lattice lose at least <span class="mono">2|t|²m/(km + 2/β)</span> and in the limit <span class="mono">2/(d − 1)</span>: 2 in a
sheet, 1 in three dimensions, 2/3 in four, and at least ½ there from <span class="mono">β = 3</span>; for U(1) the limit is 0 in every dimension
(<code>starDrop_ge</code>, <code>starDrop_le</code>, <code>tendsto_starDrop_dim</code>, <code>tendsto_linkDrop4</code>, <code>half_le_linkDrop4</code>,
<code>tendsto_starDrop</code>). A row of <span class="mono">2ⁿ</span> plaquettes loses at least <span class="mono">2 · 4ⁿ · m^(2ⁿ⁺¹)</span> at each doubling,
and U(1) a drop that tends to 0 (<code>rowDrop_ge</code>, <code>rowDrop_uniform</code>, <code>tendsto_rowDrop</code>).</p>
<p class="note">The reason is one move. Integrating the shared link conjugates one plaquette by the other, <span class="mono">(P, Q) ↦ (PQP⁻¹, P)</span>, so
the trial function vanishes when the plaquettes commute (<code>two_mul_sq_le_doubleDrop</code>). That is what a non-abelian group keeps at weak coupling and
U(1), whose four-dimensional theory has massless photons, cannot. The outer links are free here; the open input is the same drop with every plaquette of
the lattice in the weight, at every scale (ym_gap's <code>ShellDropAt</code>). The curves are computed in your browser from the definitions:
<span class="mono">m(β)</span> by quadrature over the class angle of SU(2) under Wilson's weight.</p>
<p class="note"><b>With every plaquette in the weight.</b> On <span class="mono">(ℤ/L)⁴</span> with all of Wilson's plaquettes, the drop at one link, all other links
held, is at least <span class="mono">m³/(36 + 27m + 6m/β)</span>, with <span class="mono">m</span> now the mean plaquette of the whole lattice, and that is at least
<span class="mono">1 − 8/√β</span> on every size of lattice (<code>linkDrop_ge</code>, <code>meanPlaquette_ge</code>). So from <span class="mono">β = 256</span> the drop is at
least <span class="mono">1/400</span> on every side <span class="mono">L ≥ 2</span>, however weak the coupling (<code>linkDrop_pos_uniform</code>): a floor that depends neither
on the size of the lattice nor on <span class="mono">β</span>. The proof turns the link (integration by parts along a flow that keeps Haar measure,
<code>gibbs_stein</code>), turns the next link of the plaquette to bound the current from below, and uses only the mean of a plaquette, never its size; terms of a
current that do not contain the link change nothing (<code>linkDrop_add</code>). The table's last column is that floor with <span class="mono">m</span> replaced by its
bound. It is far below the free-link limit 2/3 and not sharp.</p>
<p class="note"><b>The block is where the twist has to be chosen.</b> Written in one fixed colour, as ym_gap's <code>unitTwist</code> is, a twist averages to zero on
every plaquette whose corner is off the coarse lattice, because the frame at that corner can be turned and nothing on the coarse lattice notices; so at most
<span class="mono">1/r⁴</span> of its variance is seen at the spacing <span class="mono">r</span>, and the doubling from <span class="mono">2ᵏ</span> to
<span class="mono">2ᵏ⁺¹</span> drops it by at most <span class="mono">(βA)²/16ᵏ</span> for the same total twist <span class="mono">A</span>, on every size of lattice
(<code>condExp_plaquette_zero</code>, <code>seen_variance_le</code>, <code>flat_drop_le</code>, <code>flat_drop_unit_flux</code>). For that twist <code>ShellDropAt</code> is the wrong
question. A coarse plaquette, whose sides are whole lines, is seen with nothing lost (<code>carried_seen</code>), so the open input is a drop at every scale for a twist
carried to the coarse lattice or put on the walls of the block.</p>
<p class="note"><b>The glued plaquettes are a hole.</b> A Myers–Perry hole in <span class="mono">2n + 2</span> dimensions turns in <span class="mono">n</span> planes; read the plane
<span class="mono">i</span> at the horizon <span class="mono">r</span> as the SU(2) plaquette <span class="mono">Uᵢ = (r + i aᵢ)/√(r² + aᵢ²)</span>. Then, for any spins, the metric's
own surface gravity is <span class="mono">κr + ½ = Σ(½tr Uᵢ)²</span>, the area over that of the round sphere of radius <span class="mono">r</span> is <span class="mono">∏(½tr Uᵢ)⁻²</span>, and each plane turns at
<span class="mono">rΩᵢ = −(½tr Uᵢ)c₁(Uᵢ)</span> (<code>temperature_is_plaquettes</code>, <code>area_is_plaquettes</code>, <code>rate_is_plaquette</code>). Gluing on one more
plaquette adds two dimensions; any <span class="mono">n</span> plaquettes of positive trace are such a hole; the logarithm of the area is Wilson's action to leading
order (<code>glue_plane</code>, <code>every_glue_is_a_hole</code>, <code>area_is_action</code>). At a link of the <span class="mono">d</span>-dimensional lattice
<span class="mono">d − 1</span> planes meet, and the limit <span class="mono">2/(d − 1)</span> of the drop is <span class="mono">2/(κr + ½)</span> of the hole without spin with those
planes: the four-dimensional link is the eight-dimensional hole with three planes (<code>drop_limit_is_hole</code>). The hole is blind to turning each plaquette by its
own rotation (<code>hole_is_blind</code>); it keeps the traces and forgets how the plaquettes lie to each other, and the drop's test function is a commutator of two
plaquettes. So the hole is the glued plaquettes at rest, standing still under the Ricci flow, and the flipping is what is added to it. Two counts of planes are
compared; no dynamics carries the lattice state to a hole.</p>
<p class="note"><b>What a step removes is at least a square.</b> For any current and any coupling, on the full four-dimensional lattice, what one step removes is at least
the square of the turned current that is still seen, over <span class="mono">6β</span>: Bogoliubov's inequality, conditional on what is seen (<code>drop_ge_square</code>).
If nothing is removed, the turned current averages to zero at every unseen link (<code>still_only_if_commuting</code>). At one link the inequality closes on itself, so the
drop is at least <span class="mono">m²/(18 + 6/β)</span>, <span class="mono">1/73</span> from <span class="mono">β = 256</span> on every lattice, up from
<span class="mono">1/400</span> (<code>linkDrop_ge_sq</code>, <code>linkDrop_uniform</code>). At larger spacings a move of many links needs the colour frames of its sites to agree,
which in a gauge field they do not. Since 27 December a twist on the wall of a block loses a fixed amount at each of the first <span class="mono">½ log₂ β</span> doublings (<code>one_twist</code>, <code>slip_every</code>); open is a floor that lasts for of the size <span class="mono">β</span> of them.</p>
<p class="note"><b>Many links in one colour.</b> Turning all links of one direction together, with colour frames taken from what is seen, removes at least the square of the
turned current over <span class="mono">β</span> times the move's cost, and a plaquette pays only for the mismatch of the colours on its two turned links
(<code>many_links</code>, <code>quad_form</code>, <code>edgeCost_aligned</code>). Along one line the frames agree exactly: a column of <span class="mono">n</span> links costs
<span class="mono">4n + 2</span> plaquettes, not <span class="mono">6n</span>, and its drop is at least <span class="mono">m²n²/((4n + 2)(2n + 1 + 1/β))</span>, rising with
<span class="mono">n</span> toward <span class="mono">m²/8</span> (<code>col_cost</code>, <code>columnDrop_ge</code>, <code>columnDrop_uniform</code>). In a sheet or a cube the frames
disagree by the flux around loops: the obstruction is the field strength itself, small at weak coupling (at most <span class="mono">(12 + log β)/β</span> for a plaquette, <code>mean_sharp</code>; the value, about <span class="mono">1.6/β</span> per plane, is computed).</p>
<p class="note"><b>Drops add.</b> Two links that share no plaquette, averaged with the others held, do not feel each other: their drops add exactly (<code>drops_add</code>). In a colour frame
the other links carry, each link drops at least <span class="mono">m²/(18 + 6/β)</span> (<code>framed_link_ge</code>), so a column of <span class="mono">n</span> links drops at least
<span class="mono">⌈n/2⌉</span> times that, growing without bound where one common turn levels off at <span class="mono">m²/8</span> (<code>columnDrop_grows</code>,
<code>columnDrop_grows_uniform</code>: <span class="mono">⌈n/2⌉/73</span> from <span class="mono">β = 256</span>). The drop at the first scale is extensive.</p>
<div class="stl" data-names="two_mul_sq_le_gluedDrop gluedDrop_le tendsto_gluedDrop half_le_gluedDrop meanPlaq_ge starDrop_ge starDrop_le tendsto_starDrop tendsto_starDrop_dim tendsto_linkDrop4 half_le_linkDrop4 rowDrop_ge rowDrop_uniform tendsto_rowDrop two_mul_sq_le_doubleDrop linkDrop_ge meanPlaquette_ge half_le_meanPlaquette linkDrop_pos_uniform linkDrop_add gibbs_stein condExp_plaquette_zero seen_variance_le flat_drop_le flat_drop_unit_flux carried_seen temperature_is_plaquettes area_is_plaquettes rate_is_plaquette glue_plane every_glue_is_a_hole area_is_action drop_limit_is_hole hole_is_blind drop_ge_square still_only_if_commuting linkDrop_ge_sq linkDrop_uniform many_links quad_form edgeCost_aligned col_cost column_fraction columnDrop_ge columnDrop_uniform drops_add framed_link_ge columnDrop_grows columnDrop_grows_uniform"></div></div></div>
</section>

<section id="charges"><h2>Two static charges and the sheet between them</h2>
<div class="row">
<div class="card grow"><svg id="chargesvg" viewBox="0 0 420 420"></svg>
<div class="ctl"><label>side L <input id="cl" type="range" min="4" max="24" step="1" value="12"></label><label>distance R <input id="cr" type="range" min="1" max="11" step="1" value="4"></label>
<label>y <input id="cy" type="range" min="0.05" max="0.95" step="0.05" value="0.5"></label></div>
<div class="legend"><span><i class="sw" style="background:var(--s1)"></i>the two lines of the charges</span><span><i class="sw" style="background:var(--s3);opacity:.35"></i>a sheet that spans them</span></div></div>
<div class="card grow"><div class="kv" id="chargekv"></div>
<p class="note">The plane of the two directions of one face of the 4D torus: the charges are lines round the torus in the second direction, a distance
<span class="mono">R</span> apart in the first. Near a flat weight the pair averages to zero unless the marked faces contain a sheet whose boundary is the
two lines. Such a sheet exists by the duality of the lattice's code (<code>exists_span</code>), it has at least
<span class="mono">min(R, L − R) · L</span> faces (<code>area_le_card</code>), and there are few of them (<code>sum_spanSheets_le</code>), so the pair averages
to at most <span class="mono">y^{min(R, L−R) L}</span> in the blocked theory (<code>blocked_charges</code>). The energy of the pair grows at least like
<span class="mono">−log y</span> per unit of distance: confinement, for the coarse theory, from every coupling.</p></div>
</div></section>

<section id="curve"><h2>The zeta function of an elliptic curve</h2>
<div class="row">
<div class="card grow" style="min-width:420px">
<div class="ctl"><label>curve <select id="curvesel"></select></label><span class="mono" id="curveeq"></span></div>
<svg id="curvesvg" viewBox="0 0 640 440"></svg>
<div class="legend"><span><i class="sw" style="background:var(--s1);border-radius:6px"></i>zero</span><span><i class="sw" style="background:var(--s2)"></i>pole (×)</span><span>the lower half plane is the mirror image</span></div>
</div>
<div class="card grow"><p class="note" style="margin-top:0"><span class="mono">Z(E, s) = ζ(s) ζ(s − 1) / L(E, s)</span>, the Euler product of the
point counts over every <span class="mono">𝔽_{pⁿ}</span> (<code>hasProd_zetaFactor</code>). Its three factors are the curve's
<span class="mono">H⁰</span>, <span class="mono">H²</span> and <span class="mono">H¹</span>, and each line is placed by a different proof: Alpöge's Riemann
hypothesis puts the zeros of <span class="mono">ζ(s)</span> on <span class="mono">½</span> and, shifted by one, those of <span class="mono">ζ(s − 1)</span> on
<span class="mono">3/2</span> (<code>zeros_on_lines</code>); OpenAI's puts the poles on <span class="mono">1</span> (<code>poles_on_line</code>). The rank
statement makes the pole at <span class="mono">s = 1</span> of order rank + 1 (<code>pole_one</code>), and <span class="mono">s = 2</span> is a simple pole
(<code>pole_two</code>). The zeros and the rank drawn here are Sage's numbers for four curves of rank 0 to 3; the theorems hold for every
elliptic curve over <span class="mono">ℚ</span>.</p>
<h3 style="margin-top:10px">The counts, from one Frobenius</h3>
<div style="overflow-x:auto"><table class="st" id="counttab"></table></div>
<p class="note">Sage's counts of <span class="mono">E(𝔽_{pⁿ})</span> against <span class="mono">pⁿ + 1 − αⁿ − βⁿ</span>, with
<span class="mono">α + β = a_p</span>, <span class="mono">αβ = p</span>, computed here from <span class="mono">a_p</span> alone: Weil's formula,
<code>count_eq</code>, proved on the Fermat tree's Tate module.</p></div>
</div></section>

<section id="zetaop"><h2>The zeros of ζ as eigenvalues</h2>
<div class="card"><p class="note" style="margin-top:0">Laugesen's scalar operator (arXiv:2612.37040) is momentum dressed by Pólya's kernel,
<span class="mono">T = Φ ∘ (−i d/dt) ∘ Φ⁻¹</span>, with the tree's <span class="mono">Φ</span>. Momentum has every <span class="mono">e^{izt}</span> as an eigenfunction and the
kernel makes each one integrable, with <span class="mono">∫ Φ e^{izt} = Ξ(z)/2</span>, Riemann's Fourier formula; so on the hyperplane <span class="mono">∫ w = 0</span>,
<span class="mono">T</span> has an eigenfunction at <span class="mono">z</span> exactly when <span class="mono">Ξ(z) = 0</span>, and with the tree's Riemann hypothesis every eigenvalue is real
(<code>ell_eig</code>, <code>exists_eigenfunction_iff</code>, <code>spectrum_real</code>). The first Jordan-chain function has <span class="mono">∫ = Ξ′(z)/2</span>, so a chain exists
at a zero exactly when <span class="mono">Ξ′</span> vanishes there, and <span class="mono">Ξ′ = ρ(ρ − 1)/2 · Γℝ(ρ) · ζ′(ρ) · i</span>: a Jordan block of
<span class="mono">T</span> is <span class="mono">ζ′(ρ) = 0</span>, and a zero is simple exactly when there is no chain (<code>ell_chain</code>, <code>exists_chain_iff</code>,
<code>deriv_xiLine_zOf</code>, <code>zeroMult_eq_one_iff</code>, <code>simple_iff_no_chain</code>).</p>
<p class="note">Hilbert and Pólya asked for an inner product in which such an operator is self-adjoint. Here the answer is exact at the level of eigenvalues: any
Hermitian form, positive or indefinite, that makes <span class="mono">T</span> symmetric with no neutral eigenvector forces every zero real <i>and simple</i>, because a
Jordan chain makes its eigenvector neutral (<code>real_and_simple</code>, <code>hilbertPolya</code>). With the Riemann hypothesis proved, the Hilbert–Pólya question for this
operator is the question of simple zeros, and that is the arithmetic question of <span class="mono">ζ′(ρ) ≠ 0</span>; with the count of distinct zeros on the line, for every <span class="mono">ε &gt; 0</span> and all large <span class="mono">T</span> at least the share <span class="mono">1/3 − ε</span> of the zeros with <span class="mono">T &lt; γ ≤ 2T</span> are eigenvalues with no Jordan chain (<code>third_chainFree</code>). The analytic content of
Laugesen's paper (closedness, compact resolvent, completeness) is in the domain and is not in Lean.</p>
<p class="note">His Dirac operator is self-adjoint for an indefinite form, <span class="mono">[Y, Z]_J = ⟪J Y, Z⟫</span> with <span class="mono">J Y(x) = (v(−x), u(−x))</span>, and
his eigenfunction <span class="mono">u = √F e^{iλx}</span>, <span class="mono">v = (i/u) ∫_{−∞}^x u²</span> has <span class="mono">[Y_λ, Y_λ]_J = −Ξ′(λ)</span> at every real zero: the integrand is
<span class="mono">i W(−x) + conj(i W(x))</span> because <span class="mono">F</span> is even, and one integration by parts gives <span class="mono">∫ W = −∫ x u² = (i/2) Ξ′(λ)</span>
(<code>krein_eq</code>, <code>integral_WD</code>). On the tree's Riemann hypothesis that is <span class="mono">−ρ(ρ − 1)/2 · Γℝ(ρ) · ζ′(ρ) · i</span>, zero exactly at a multiple zero
(<code>krein_at_zero</code>, <code>krein_eq_zero_iff</code>). The Krein norm of the eigenfunction, the integral that decides a Jordan chain, and the order of the zero are one
number, so Laugesen's own form is of the kind <code>real_and_simple</code> needs exactly when the zeros are simple. His selection of eigenvalues by square integrability is a theorem: the log-concavity of Pólya's kernel
(<code>phi_logConcave</code>) gives <span class="mono">∫_x^∞ F ≤ F(x)/(2κ)</span>, so <span class="mono">|W| ≲ F</span> and <span class="mono">Y ∈ L²(ℝ; ℂ²)</span> at every real zero (<code>tailF_le</code>, <code>memLp_vD</code>,
<code>eigenfunction_memL2</code>), and for real <span class="mono">λ</span>, <span class="mono">v_λ ∈ L²</span> exactly when <span class="mono">Ξ(λ) = 0</span> (<code>memLp_vD_iff</code>).</p>
<p class="note">On the eigenfunctions the form is diagonal: at distinct real zeros <span class="mono">[Y_λ, Y_μ]_J = (Ξ(c) − conj Ξ(c))/(λ − μ)</span> with
<span class="mono">c = (λ + μ)/2</span>, zero because <span class="mono">Ξ</span> is real on the line (<code>kreinPair_eq_zero</code>, <code>kreinForm_span</code>). The diagonal <span class="mono">−Ξ′(γ)</span> is positive at
the first zero and changes sign at each next simple zero (<code>krein_first_pos</code>, <code>krein_signs_alternate</code>), so the sign that makes it positive is the parity of the
zero count, Bender's <span class="mono">C</span> for this operator, and <span class="mono">[C Y, Z]_J = ∑ |a_γ|² |Ξ′(γ)|</span> is a positive metric on every finite span of simple zeros
(<code>hpForm_span_pos</code>): the Hilbert–Pólya metric for Laugesen's operator is his own form times the parity of <span class="mono">N</span>. His eigenfunction solves his
equation, <span class="mono">−i(u′ + qu) = λu</span> and <span class="mono">u + i(v′ − qv) = λv</span> with <span class="mono">q = −F′/(2F)</span> and <span class="mono">F′</span> from Hardy's continuation of Pólya's kernel
(<code>dirac_first</code>, <code>dirac_second</code>), and <span class="mono">D</span> is symmetric for that metric on every finite span (<code>dirac_span</code>, <code>hpForm_dirac_symm</code>): on any finite piece
of the spectrum where the zeros are simple, Laugesen's operator is a Hilbert–Pólya operator. The passage to all zeros at once cannot stay in <span class="mono">L²</span>:
every eigenfunction has <span class="mono">∫ |u_γ|² = Ξ(0)</span> while its weight <span class="mono">|Ξ′(γ)| → 0</span> along Hardy's zeros (Riemann–Lebesgue for <span class="mono">sΦ(s)</span>), so no
<span class="mono">c &gt; 0</span> has <span class="mono">c ‖Y_γ‖² ≤ B(Y_γ, Y_γ)</span> (<code>integral_norm_hD_sq</code>, <code>tendsto_deriv_xiLine_atTop</code>, <code>hpMetric_not_bounded_below</code>): the Hilbert–Pólya space is a
weighted <span class="mono">ℓ²</span> over the zeros with decaying weights, Laugesen's non-normality in his own metric.</p>
<p class="note"><b>The rate, and the weights exactly.</b> Hardy's contour shift of Pólya's kernel to the line <span class="mono">Im w = ±y</span>, <span class="mono">|y| &lt; π/4</span>, gives
<span class="mono">|Ξ(z)| ≤ C e^{−y|Re z|}</span> on the strip <span class="mono">|Im z| ≤ ½</span>, and Cauchy's estimate <span class="mono">|Ξ′(t)| ≤ C e^{−y|t|}</span>: the weights of the metric vanish at every rate
below <span class="mono">π/4</span>, the half-width of the strip where the kernel is analytic (<code>integral_shift</code>, <code>norm_xiLine_le</code>, <code>norm_deriv_xiLine_le</code>,
<code>krein_weight_le</code>). Exactly, at a real zero <span class="mono">γ</span> the weight is <span class="mono">|Ξ′(γ)| = (γ² + ¼)/2 · |Γℝ(½ + iγ)| · |ζ′(½ + iγ)|</span>, with
<span class="mono">|Γℝ(½ + iγ)| · |Γℝ(3/2 + iγ)| = √2/√cosh(πγ)</span> and Stirling's size of <span class="mono">|Γℝ(½ + iγ)|²</span> to <span class="mono">12/γ²</span> (<code>krein_weight_eq</code>,
<code>norm_Gammaℝ_mul</code>, <code>log_norm_Gammaℝ_sq</code>); the archimedean factor attains the rate, and divided out it leaves a metric <span class="mono">Σ |b_γ|² |ζ′(ρ_γ)|</span>, only the
arithmetic factor (<code>hpForm_span_arith</code>, <code>hpForm_span_zeta</code>).</p>
<div class="stl" data-names="integral_shift norm_xiLine_le norm_deriv_xiLine_le krein_weight_le krein_weight_eq norm_Gammaℝ_mul log_norm_Gammaℝ_sq hpForm_span_arith hpForm_span_zeta ell_eig exists_eigenfunction_iff spectrum_real ell_chain exists_chain_iff deriv_xiLine_zOf zeroMult_eq_one_iff simple_iff_no_chain real_and_simple hilbertPolya third_chainFree krein_eq integral_WD krein_at_zero krein_eq_zero_iff kreinPair_eq_zero kreinForm_span krein_first_pos krein_signs_alternate hpForm_span_pos dirac_first dirac_second dirac_span hpForm_dirac_symm tailF_le norm_WD_le_tail memLp_vD eigenfunction_memL2 memLp_vD_iff integral_norm_hD_sq tendsto_deriv_xiLine_atTop hpMetric_not_bounded_below"></div></div></section>

<section id="congruent"><h2>Congruent numbers</h2>
<div class="card">
<p style="margin-top:0">Each square is a squarefree <span class="mono">n</span>. <span class="mono">n</span> is the area of a right triangle with rational
sides exactly when <span class="mono">L(y² = x³ − n²x, 1) = 0</span> (<code>isCongruent_iff_curveL_eq_zero</code>). Filled squares are decided by a
theorem; outlined squares are open in Lean, and their dot is Tunnell's count, computed in your browser: for odd <span class="mono">n</span>,
whether <span class="mono">x² + 2y² + 8z² = n</span> has exactly twice as many solutions as <span class="mono">x² + 2y² + 32z² = n</span>. That count
decides every <span class="mono">n</span> once the vanishing half of Tunnell's formula is proved (<code>tunnellVanishing_iff</code>).</p>
<div class="ctl"><label>up to <select id="cmax"><option>200</option><option selected>400</option><option>800</option></select></label><span class="muted" id="csum"></span></div>
<svg id="cgrid" viewBox="0 0 1000 400"></svg>
<div class="legend"><span><i class="sw" style="background:var(--s1)"></i>congruent, a theorem</span><span><i class="sw" style="background:var(--s2)"></i>not congruent, a theorem</span>
<span><i class="sw" style="border:1.5px solid var(--edge);background:none"></i>open in Lean; dot: Tunnell's count says congruent (blue) or not (orange)</span></div>
<div style="overflow-x:auto;margin-top:10px"><table class="st" id="ctab"></table></div>
<p class="note">The theorems: <span class="mono">n ≡ 5, 6, 7 mod 8</span> is congruent (<code>isCongruent_of_mod_eight</code>, from the rank statement, modularity
and the sign of the functional equation); <span class="mono">1, 2, 3, 10</span>, every prime <span class="mono">p ≡ 3 mod 8</span>, every
<span class="mono">2p</span> with <span class="mono">p ≡ 5 mod 8</span> and every <span class="mono">pq</span> with <span class="mono">p ≠ q ≡ 3 mod 8</span>
are not (Fermat's and Genocchi's descents). Tunnell's coefficient is half the difference of the counts of the two classes of the genus of
<span class="mono">x² + 2y² + 32z²</span> (<code>two_mul_coeff_tunnellSeries_genus</code>), and Kneser's step on such a lattice is Hecke's operator at
half-integral weight (<code>sum_nbrCount</code>). The difference of the two classes is an eigenvector of that step, with eigenvalue the row
sum less the two cross counts (<code>two_class_eigen</code>): at rank 16 it is <span class="mono">N − 691 t(p)</span> (<code>rank16_difference</code>), and at
rank 3 it is an eigenvector of <span class="mono">T(9)</span> with eigenvalue <span class="mono">0 = a₃</span> of <span class="mono">y² = x³ − x</span>, with nothing
assumed (<code>tunnell_eigen_three</code>); at the other odd primes it is one finite check of the neighbours (<code>tunnell_difference</code>), done by certificate at every odd prime up to 17, so
<code>GenusHeckeEigen</code> holds there with nothing assumed (<code>genusHeckeEigen_le_seventeen</code>). The generator checks, for every <span class="mono">n ≤ 1000</span>, that each theorem agrees with
Tunnell's count.</p>
</div>
<div class="row" style="margin-top:14px">
<div class="card grow"><h3>The Frobenius is a Gaussian integer</h3><svg id="gausssvg" viewBox="0 0 420 420"></svg>
<div class="ctl"><label>primes up to <select id="gmax"><option>200</option><option selected>1000</option><option>5000</option></select></label><span class="muted" id="gsum"></span></div>
<div class="legend"><span><i class="sw" style="background:var(--s1);border-radius:6px"></i>π/√p and its conjugate, for each prime p ≡ 1 mod 4</span><span>circle: |π| = √p</span></div></div>
<div class="card grow"><p class="note" style="margin-top:0">For <span class="mono">y² = x³ − x</span> over <span class="mono">𝔽_p</span>, <span class="mono">p ≡ 1 mod 4</span>, the trace
is <span class="mono">a = 2 Re π</span> for a Gaussian integer <span class="mono">π</span> of norm <span class="mono">p</span>, so
<span class="mono">1 − aX + pX² = (1 − πX)(1 − π̄X)</span> (<code>exists_gaussian_frobenius</code>): <span class="mono">π</span> is a vector of norm
<span class="mono">p</span> in <span class="mono">ℤ²</span>, the first rung of the code tower (<code>frobenius_in_rung_one</code>). Eight divides the number of points
(<code>eight_dvd_card</code>), and that fixes the leg and the sign: <span class="mono">a = 2A</span> with <span class="mono">A</span> odd,
<span class="mono">A² + B² = p</span> and <span class="mono">2A ≡ p + 1 mod 8</span> (<code>frobenius_pinned</code>); a prime is a sum of two squares in one way
(<code>two_sq_unique</code>). For <span class="mono">p ≡ 3 mod 4</span> the trace is 0. Drawn here: <span class="mono">π/√p</span> for every such prime,
with <span class="mono">A</span> from the rule and checked in your browser against a count of the points of the curve. The angles spread round the circle;
that they equidistribute is Hecke's theorem for this curve, not in the tree.</p><div class="kv" id="gausskv"></div></div>
</div></section>

<section id="cyclo"><h2>The boost and the rotation are one product</h2>
<div class="row">
<div class="card grow" style="min-width:420px"><svg id="cyclosvg" viewBox="0 0 640 300"></svg>
<div class="ctl"><label>spin k/2, k = <input id="ck" type="range" min="1" max="30" step="1" value="11"></label><span class="mono" id="ckout"></span>
<label>q <input id="cq" type="number" min="2" max="997" value="5"></label></div>
<div class="legend"><span><i class="sw" style="background:var(--s1)"></i>the rotation: su2Char k θ = Σ cos((k − 2j)θ)</span><span>dots: its zeros, at e^{2iθ} a primitive d-th root of unity</span></div></div>
<div class="card grow"><div id="cyclokv" class="mono" style="font-size:13px;line-height:1.7"></div>
<p class="note">For every complex <span class="mono">z</span>, <span class="mono">e^{kz} Σ_j cosh((k − 2j)z) = ∏ Φ_d(e^{2z})</span> over the divisors
<span class="mono">d ≠ 1</span> of <span class="mono">k + 1</span> (<code>cChar_cyclotomic</code>). At the rapidity <span class="mono">z = ½ log q</span> it is
the photon's count, the top line, never zero (<code>boostChar_rapidity_cyclotomic</code>). At <span class="mono">z = iθ</span> it is the rotation drawn
at left, which vanishes exactly at those roots of unity (<code>su2Char_eq_zero_iff</code>). Values computed here exactly, in integers.</p></div>
</div></section>

<section id="codes"><h2>Every code reaches 196560</h2>
<div class="card"><svg id="codesvg" viewBox="0 0 1000 340"></svg>
<div class="legend"><span><i class="sw" style="background:var(--edge)"></i>the frame, 2256</span><span><i class="sw" style="background:var(--s1)"></i>1024 per word of weight 4</span><span><i class="sw" style="background:var(--s2)"></i>256 per word of weight 8</span></div>
<p class="note">The nine Niemeier lattices built from a binary code, Construction A. For every doubly-even self-dual code of length 24 the kissing
number of dimension 24 is <span class="mono">2256 + 1024 A₄ + 256 A₈</span> (<code>kissingNumber_eq_code</code>), so <span class="mono">A₈ + 4A₄ = 759</span>
(<code>octads_add_four_tetrads</code>); Golay's 759 octads are the code with no word of weight 4 (<code>golay_octads</code>). The counts are read from
<code>codeG_tetrads</code> and <code>codeG_octads</code>, which take them from the contact numbers of the lattices.</p></div></section>

<section id="abc"><h2>abc over every number field</h2>
<div class="row">
<div class="card grow"><h3>Alpöge's proof, whole</h3>
<p class="note" style="margin-top:0">For every <span class="mono">ε > 0</span> and every degree <span class="mono">d</span> there is one <span class="mono">A</span> with
<span class="mono">ht x ≤ (1 + ε) · logarithmicRadical x + A (1 + log |disc F|)</span> for every <span class="mono">x ≠ 0, 1</span> in every number field of degree
<span class="mono">d</span>: <code>uniformImpl</code>, his project 05, all 2,254 modules compiled here; it is the tree's own <code>UniformImpl</code> by unfolding.
It gives his Hall–Lang bound (<code>logMaxCondition_2</code>), and so one <span class="mono">C</span> bounds the integral points of every scaling-minimal
<span class="mono">y² = x³ + Ax + B</span> by <span class="mono">C^{1 + rank}</span>, and with OpenAI's rank statement by <span class="mono">C^{1 + r}</span>,
<span class="mono">r</span> the order of <span class="mono">L(E, s)</span> at 1 (<code>integralPoints_le_of_abc</code>, <code>integralPoints_le_order_bsd</code>), with no
hypothesis. At degree 2 it is linear in <span class="mono">log |disc F|</span> (<code>relativeAbc_degree_two</code>).</p><div id="abcmain"></div></div>
<div class="card grow"><h3>OpenAI's construction, a second route</h3><ol class="steps" id="abcsteps"></ol>
<p class="note">At an imaginary quadratic field, with the discriminant to the power 201. The seven steps compile and assemble:
<code>probesOnePlace_201</code> proves <code>NFProbesOnePlace 201</code>, so OpenAI's method alone gives abc over every imaginary quadratic field with
<span class="mono">(1 + log |disc F|)^201</span> (<code>relativeAbc_imagQuadratic_201</code>), a second proof there, independent of Alpöge's. The power is set by one size fact: an integer <span class="mono">β</span> of the field outside
<span class="mono">ℤ</span> has <span class="mono">|disc F| + Tr(β)² ≤ 4 N(β)</span> (<code>abs_discr_add_trace_sq_le</code>), and OpenAI's multipliers then cost a power above
200, an argument on paper. Over <span class="mono">ℚ</span> the construction is OpenAI's own and closes.</p></div>
</div></section>

<section id="penrose"><h2>Penrose, three times</h2>
<div class="card"><p class="note" style="margin-top:0"><b>Conformal cyclic cosmology.</b> With radiation and a cosmological constant in units where the two agree,
Friedmann's equation <span class="mono">a′² = a⁴ − K a² + 1</span> is the Frey curve of <span class="mono">(2 − K) + (2 + K) = 4</span>, and the crossover to the
next aeon, <span class="mono">a ↦ −1/a</span>, is the translation by the big bang, a point of order two (<code>epochPoint_crossover</code>,
<code>bang_add_bang</code>); Boyle and Turok's <span class="mono">a ↦ −a</span> is the translation by the other infinity (<code>epochPoint_sheet</code>). The next
aeon solves the same equations; a dust term breaks the symmetry unless it is zero (<code>crossover_universe</code>, <code>dust_iff</code>). A universe of
rational curvature has infinitely many rational epochs exactly when its curve's <span class="mono">L(E, 1) = 0</span>
(<code>curveL_one_eq_zero_iff_infinite</code>); the flat one has only the big bang, by Fermat (<code>flat_epochs</code>).
<b>Twistors.</b> The easy half of the Kerr theorem (<code>kerr_theorem</code>); Kerr's quadric has discriminant <span class="mono">(r − i a cos θ)²</span>, a point
mass at a complex distance, and <span class="mono">g_tt = Re(2M/(r − i a cos θ)) − 1</span> (<code>complex_distance</code>, <code>kerr_dt_eq_re</code>); on a prime's
hole Ramanujan's bound puts the equator's point outside the ring (<code>ramanujan_iff_outside_ring</code>). <b>Tilings.</b> The tiles inflate by
<span class="mono">φ² = 4 cos²(π/5)</span> (<code>inflation_is_ladder</code>), spin networks at the loop value <span class="mono">φ</span> keep four spins
(<code>loop_golden</code>), and <span class="mono">λ² = p φ²</span> in <span class="mono">ℚ(√5)</span> forces <span class="mono">p = 5</span> (<code>golden_prime</code>). The files
say how thin each join is: the crossover's rational point is new content; the twistor dictionary and <span class="mono">φ²</span> are identities.</p>
<div id="penrosekv"></div></div>
<div class="card" style="margin-top:14px"><h3>Focusing, lenses, and the Ricci flow as focusing</h3><p class="note" style="margin-top:0">With Raychaudhuri's equation as a hypothesis, light that starts to converge cannot be followed for <span class="mono">2/|θ(0)|</span> (<code>penrose_focusing</code>);
a rotation stops the focus exactly when it leaves no direction unrotated, never in an odd number of space dimensions (<code>focus_iff_axis</code>,
<code>odd_always_focuses</code>); Kerr traps light exactly where <span class="mono">Δ &lt; 0</span>, and Ramanujan's bound is that a prime's hole traps none
(<code>trapped_iff</code>, <code>band_iff_no_trapped</code>). A lens is a projective map of the half-plane; unit lenses with unit gaps generate
<span class="mono">SL(2, ℤ)</span>, so modular invariance is invariance under one gap and one lens (<code>unit_bench</code>, <code>invariant_iff_bench</code>); a wave of
finite width has no focus (<code>beam_bounded</code>); crossed pulses of gravitational waves focus as matter does (<code>waves_focus_as_matter</code>). An aeon lasts
twice the time from the bang to the size 1 (<code>aeon_length</code>). Along the Ricci flow of an Einstein metric twice the curvature solves the equation of a
bundle of light, one proof bounds the life of both, the three-sphere attains it, the flow keeps every light cone, and a steady source lasts for ever exactly
at Ramanujan's discriminant <span class="mono">4q ≤ λ²</span> (<code>einstein_flow_is_ray</code>, <code>ricci_life</code>, <code>sphere_life</code>, <code>ricci_on_null</code>,
<code>forever_iff</code>).</p><div class="stl" data-names="penrose_focusing focus_iff_axis odd_always_focuses trapped_iff band_iff_no_trapped unit_bench invariant_iff_bench beam_bounded waves_focus_as_matter aeon_length einstein_flow_is_ray ricci_life sphere_life ricci_on_null forever_iff"></div></div>
<div class="card" style="margin-top:14px"><h3>A moving ball still looks round, and the waves only turn the sky</h3><p class="note" style="margin-top:0">An event is a Hermitian
matrix of determinant <span class="mono">t² − x² − y² − z²</span>, and a change of observer moves the points of the sky by a Möbius map, which takes circles to circles: the
outline of a moving ball stays a circle (<code>sky_moebius</code>, <code>ball_stays_round</code>; Penrose and Terrell, 1959). One complex speed <span class="mono">z</span>
zooms the sky by <span class="mono">e^{Re z}</span> and turns it by <span class="mono">Im z</span>, with trace <span class="mono">2cosh(z/2)</span> (<code>boost_sky</code>,
<code>boost_trace</code>). The vacuum's value <span class="mono">q + 1</span> is <span class="mono">√q</span> times the trace of the boost of rapidity <span class="mono">log q</span>
(<code>vacuum_sky</code>), and Ramanujan–Petersson says the waves only turn the sky, never zoom it (<code>rp_iff_sky_turns</code>, the band in other words). Near a
spinning hole the sky after one turn is the same sky zoomed by <span class="mono">e^{2πκ/Ω}</span>, coming back after the multiples of the hole's complex period
(<code>hole_sky_turn</code>, <code>hole_sky_returns</code>).</p><div class="stl" data-names="sky_moebius ball_stays_round boost_sky boost_trace vacuum_sky rp_iff_sky_turns hole_sky_turn hole_sky_returns"></div></div></section>

<section id="universe"><h2>The Ricci flow of a closed universe</h2>
<div class="card" style="margin-top:14px"><h3>Einstein in imaginary time, Halphen, and a universe made of modular forms</h3><p class="note" style="margin-top:0">Take a closed universe with three sides. The force that accelerates the sides in Einstein's vacuum equations is their velocity in the Ricci
flow, and along the flow the universe never becomes less round (<code>isRicciFlow_still_iff</code>, <code>aniso_antitone</code>); positive curvature
lasts less than <span class="mono">3/2R(0)</span> (<code>universe_life</code>). On its faces the flow is the Darboux–Halphen system, and the faces give
<span class="mono">e₂, e₄, e₆, δ</span> with Ramanujan's identities: <span class="mono">e₄ = 0</span> exactly when the universe is round,
<span class="mono">δ = 0</span> exactly when two sides are equal (<code>halphen_of_force</code>, <code>ramanujan_of_halphen</code>). Every universe with three different sides is, for its whole life, the universe of the theta functions read through one Möbius map of the time; the order of its sides never changes
(<code>every_universe_modular</code>, <code>ricci_flow_whole_life</code>, <code>order_kept</code>). Its faces make a triple <span class="mono">A + B = C</span>
whose Frey curve has discriminant <span class="mono">δ/64</span>, and for the theta universe <span class="mono">δ</span> is Ramanujan's <span class="mono">Δ</span> (<code>delta_eq_frey</code>,
<code>theta_delta</code>); with the time as a fourth direction the space is Ricci-flat (<code>flow_ricci_flat</code>, <code>modular_ricci_flat</code>); and the
squared sides solve Einstein's equations with the force reversed, the flow as Einstein in imaginary time (<code>flow_mixmasterAt</code>). Known in the
literature: Halphen's system and its theta solution; new here, the joins to the tree's metric, its Frey curve and its Δ.</p><div class="stl" data-names="isRicciFlow_still_iff aniso_antitone universe_life halphen_of_force ramanujan_of_halphen modular_universe every_universe_modular ricci_flow_whole_life order_kept flow_ricci_flat modular_ricci_flat delta_eq_frey theta_delta flow_mixmasterAt gowdyTarget_ricciFlow target_expands_sphere_contracts kasner_lambda_scaled"></div></div><div class="card" style="margin-top:14px"><h3>Three layers, and a hole that is a time crystal</h3><p class="note" style="margin-top:0">With the faces <span class="mono">p, q, r</span> as the three layers of a stack, <span class="mono">F = p + ωq + ω²r</span>, the structure factor:
<span class="mono">E₄ = 64|F|²</span> and <span class="mono">F³ = −E₆/512 − i(3√3/2)h</span> with the handedness <span class="mono">h = (p − q)(q − r)(r − p)</span>
(<code>e4_eq_factor</code>, <code>factor_cube</code>). The Ricci flow keeps the sign of <span class="mono">h</span> for the whole life of a universe, so ABC never
becomes ACB (<code>handedness_kept</code>); each generator of the modular group exchanges two layers (<code>hand_flips_S</code>). A Myers–Perry hole stands still
under the Ricci flow and the clock on its horizon stops (<code>stands_still</code>, <code>clock_stops</code>); every spiral of rates is a hole's
(<code>every_spiral_occurs</code>); one rate gives a time crystal, two incommensurate rates a time quasicrystal (<code>time_crystal</code>,
<code>time_quasicrystal</code>), at the golden ratio the same at every scale (<code>golden_every_scale</code>), and a hole turning at the logarithms of the
primes never closes (<code>prime_hole</code>). Looked at three times a turn a hole runs through the layers ABC, its mirror through ACB (<code>spin_stacks</code>).
Not here: least energy in Wilczek's sense, a crystal in space.</p><div class="stl" data-names="e4_eq_factor factor_cube handedness_kept hand_flips_S time_crystal time_quasicrystal spin_stacks stands_still clock_stops every_spiral_occurs golden_every_scale prime_hole"></div></div>
<div class="row" style="margin-top:14px"><div class="card grow"><h3>The complex time of a spinning hole</h3><svg id="ctsvg" viewBox="0 0 460 420"></svg>
<div class="ctl"><label>spin a/M <input id="ctspin" type="range" min="0.02" max="0.98" step="0.01" value="0.6"></label><span class="mono" id="ctout"></span></div>
<div class="legend"><span><i class="sw" style="background:var(--edge);border-radius:6px"></i>the lattice of spin and heat periods</span><span><i class="sw" style="background:var(--s2)"></i>the one complex period</span></div>
<div class="kv" id="ctkv"></div></div>
<div class="card grow"><p class="note" style="margin-top:0">A Kerr hole has two rates at its horizon: it turns at <span class="mono">Ω</span>, and light leaves it at
<span class="mono">κ</span>, its temperature, which comes from the metric for any spins in any number of planes, the same at every latitude
(<code>temperature_from_metric</code>, <code>kap_kerr</code>). In complex time the turning repeats along the real axis, every <span class="mono">2π/Ω</span>, and the
heat along the imaginary axis, every <span class="mono">2π/κ</span>; one imaginary step serves all planes at once (<code>one_shift_all_planes</code>). The two periods
span a lattice, <span class="mono">(2π/Ω)(ℤ + ℤτ)</span> with <span class="mono">τ = iΩ/κ</span>, and <span class="mono">τ ↦ −1/τ</span> exchanges spin and heat
(<code>spin_heat_dual</code>). Outgoing light follows one spiral with one complex period, <span class="mono">4πr₊(a/M + i√(M² − a²)/M)</span>: imaginary with no spin,
the period of heat, and real at full spin, a period of time (<code>kerr_complex_period</code>, <code>period_no_spin</code>, <code>period_full_spin</code>). The two
rates are equal, <span class="mono">τ = i</span>, exactly at <span class="mono">M² = 2a²</span> (<code>equal_rates_iff</code>); for a prime's hole
<span class="mono">Ω/κ = 1/sinh(½ log q)</span> (<code>prime_ratio</code>); every point of the imaginary axis is some hole's <span class="mono">τ</span>
(<code>every_point</code>), which the file calls an analogy with the modular universe until a map that respects the dynamics exists (<code>hole_of_universe</code>).</p>
<div class="stl" data-names="temperature_from_metric kap_kerr one_shift_all_planes kerr_complex_period period_no_spin period_full_spin spin_heat_dual equal_rates_iff prime_ratio every_point hole_of_universe"></div></div></div>
<div class="row" style="margin-top:14px"><div class="card grow"><h3>The two horizons on the modular axis</h3><svg id="hzsvg" viewBox="0 0 460 450"></svg>
<div class="ctl"><label>a/M <input id="hzspin" type="range" min="0.45" max="1.6" step="any" value="0.745"></label><span class="mono" id="hzout"></span>
<label>the hole of a prime <select id="hzq"><option value="">none</option><option>2</option><option>3</option><option selected>5</option><option>7</option><option>11</option><option>13</option></select></label></div>
<div class="legend"><span><i class="sw" style="background:var(--s2)"></i>the horizons, or past full spin the two points</span><span><i class="sw" style="background:var(--s1)"></i>the wall Re z = 0</span>
<span><i class="sw" style="background:var(--s3)"></i>the wall |z| = 1</span><span>hollow: 2πT_L and 2πT_R</span></div>
<div class="kv" id="hzkv"></div></div>
<div class="card grow"><p class="note" style="margin-top:0">Put a hole's two horizons on the imaginary axis of the upper half-plane, at <span class="mono">i r₊/a</span> and
<span class="mono">i r₋/a</span>. Their product is 1, so the modular flip <span class="mono">S: τ ↦ −1/τ</span> exchanges them, and they meet at the corner
<span class="mono">i</span> exactly at full spin (<code>flip_swaps_horizons</code>, <code>horizons_meet_iff</code>); the outer point is the entropy over the spin,
<span class="mono">S₊/2πJ</span>, and <span class="mono">2πT_L</span>, <span class="mono">2πT_R</span> are half their sum and half their difference
(<code>entropy_point</code>, <code>temps_from_horizons</code>). Fricke's involution of level <span class="mono">N</span>, <span class="mono">τ ↦ −1/(Nτ)</span>, fixes the
inner horizon exactly when the outer horizon has <span class="mono">N</span> times its area. For the hole of a prime <span class="mono">q</span>, mass
<span class="mono">(q + 1)/4</span> and spin <span class="mono">√q/2</span>, the horizons are <span class="mono">i√q</span> and the fixed point <span class="mono">i/√q</span>
of level <span class="mono">q</span>, and with <span class="mono">q = 2n + 1</span> the two temperatures are <span class="mono">n</span> and <span class="mono">n + 1</span> times
<span class="mono">i/√q</span> (<code>fricke_fixes_inner_iff</code>, <code>rung_fricke</code>, <code>rung_forms</code>). The horizons are imaginary quadratic points exactly
when the ratio of the areas is rational, the temperatures exactly when <span class="mono">(M/a)²</span> is; the golden hole has the second and not the first
(<code>horizon_quadratic_iff</code>, <code>temp_quadratic_iff</code>, <code>golden_split</code>).</p>
<p class="note">Both horizons carry one curve: Legendre's <span class="mono">λ = H₂/H₃</span> is <span class="mono">λ</span> at one and <span class="mono">1 − λ</span> at the
other, so the same <span class="mono">j</span>, and <span class="mono">λ = ½</span>, <span class="mono">j = 1728</span>, only at <span class="mono">i</span>
(<code>same_curve</code>, <code>shape_eq_half_iff</code>, <code>corner_j</code>). A closed universe of the Ricci flow that comes low enough passes the outer horizon, the
corner and the inner horizon, in this order, its shape at the inner one the outer one mirrored (<code>universe_meets_hole</code>). Past full spin the two points
leave the axis for the circle <span class="mono">|z| = 1</span>, the other wall of the billiard; the hole of a wave of value <span class="mono">λ_p</span> at the prime
<span class="mono">p</span> has <span class="mono">a/M = 2√p/λ_p</span>, so Ramanujan's bound is that every wave's points are on the circle (<code>horizon_wall</code>,
<code>rp_iff_circle</code>: an equivalent form of the bound, not a proof). <span class="mono">λ</span> and <span class="mono">j</span> are computed in your browser from
the theta series.</p>
<div class="stl" data-names="flip_swaps_horizons horizons_meet_iff entropy_point temps_from_horizons fricke_fixes_inner_iff rung_fricke rung_forms horizon_quadratic_iff temp_quadratic_iff golden_split same_curve shape_eq_half_iff corner_j universe_meets_hole horizon_wall rp_iff_circle"></div></div></div>
<div class="row" style="margin-top:14px"><div class="card grow"><h3>Heat and spin add to one, and every hole has one complex time</h3>
<p class="note" style="margin-top:0">For every hole <span class="mono">4Mκ₊ + (2MΩ₊)² = 1</span>: the heat's part is <span class="mono">1 − A₋/A₊</span> and the spin's part
<span class="mono">A₋/A₊</span>, read on the areas of the two horizons (<code>heat_add_spin</code>, <code>heat_share</code>, <code>spin_share</code>). On the modular axis the mass over the
spin is <span class="mono">cosh</span> of the hyperbolic distance from the outer horizon to <span class="mono">i</span>, <span class="mono">2πT_R</span> its <span class="mono">sinh</span>, and
the two horizons are <span class="mono">log(A₊/A₋)</span> apart, <span class="mono">log q</span> for a prime's hole; past full spin <span class="mono">a/M</span> is that
<span class="mono">cosh</span> (<code>mass_is_distance</code>, <code>horizons_dist</code>, <code>rung_dist</code>, <code>wave_distance</code>). At a complex ratio
<span class="mono">x = r₊/r₋</span> the heat is <span class="mono">1 − 1/x</span>. At <span class="mono">x = pˢ</span> that is Euler's factor, so for <span class="mono">Re s &gt; 1</span>
<span class="mono">ζ(s)</span> is the product of the inverse heats of the prime holes, and at <span class="mono">s = 1</span> the product of the heats is 0
(<code>zeta_is_heat</code>, <code>all_primes_cold</code>: Euler's product read as a surface gravity, nothing about <span class="mono">ζ</span> follows); at
<span class="mono">x = e^{2iθ}</span> its square is <span class="mono">4 sin²θ</span>, <span class="mono">2π</span> times Haar's density on SU(2), the Sato–Tate weight; in between it
is the law of the angles at one prime (<code>wave_heat</code>, <code>law_is_heat</code>).</p>
<p class="note">Jacobi's <span class="mono">θ₂⁴ + θ₄⁴ = θ₃⁴</span> has the form <span class="mono">a² + D² = M²</span>, <span class="mono">D = √(M² − a²)</span>. So a point
<span class="mono">τ</span> of the upper half-plane is a hole, <span class="mono">M = θ₃²</span>, <span class="mono">a = θ₂²</span>, <span class="mono">D = θ₄²</span>, and doubling
<span class="mono">τ</span> turns mass and spin into the two horizons: <span class="mono">M ± D</span> at <span class="mono">τ</span> are twice the mass and the spin at
<span class="mono">2τ</span> (<code>doubling</code>). Every spinning hole below extremality has exactly one time <span class="mono">iy</span>, up to its size; the hole of mass
<span class="mono">r₊</span> and spin <span class="mono">r₋</span> has the time <span class="mono">2y</span>, the hole of spin <span class="mono">D</span> the time
<span class="mono">1/y</span>; the time is 1 exactly where heat and spin turn at one rate, and at the time 2, <span class="mono">j = 66³</span> (<code>hole_time</code>,
<code>time_doubles</code>, <code>time_flip</code>, <code>time_one_iff</code>, <code>corner_two</code>). Repeated, the step to half the two horizons takes the spin to 0 and the mass
to the arithmetic–geometric mean of <span class="mono">M</span> and <span class="mono">D</span>, which is the hole's size (<code>steps_end</code>, <code>gauss_agm</code>,
<code>scale_is_agm</code>). The faces of a closed universe make a hole whose <span class="mono">a/M</span> rises along the Ricci flow, and for the modular universes its time
is the universe's height (<code>universe_hole_flow</code>, <code>universe_hole_time</code>). Jacobi, Landen and Gauss are classical; new is that their numbers are Kerr's
mass, spin and horizons. The spin slider above drives the numbers here.</p>
<div class="kv" id="hz2kv"></div>
<div class="stl" data-names="heat_add_spin heat_share spin_share mass_is_distance horizons_dist rung_dist wave_distance zeta_is_heat all_primes_cold wave_heat law_is_heat doubling hole_time time_doubles time_flip time_one_iff corner_two steps_end gauss_agm scale_is_agm universe_hole_flow universe_hole_time"></div></div></div>
<div class="row" style="margin-top:14px"><div class="card grow"><h3>One integral of Gauss: the ergosurface, the Weyl curvature, and the aeon</h3>
<div class="ctl"><label>aeon curvature K <input id="aeK" type="range" min="-1.95" max="1.95" step="0.01" value="0"></label><span class="mono" id="aeKout"></span></div>
<div class="kv" id="aekv"></div>
<p class="note">The spin slider of the two horizons drives these:</p><div class="kv" id="gmkv"></div></div>
<div class="card grow"><p class="note" style="margin-top:0">Gauss's integral of 1799: <span class="mono">∫ dt/√((t² + α²)(t² + β²))</span> over the line is
<span class="mono">π/agm(α, β)</span>, and the same over the circle (<code>gauss_mean</code>, <code>gauss_circle</code>), proved by the step to the two means that leaves the
integral alone. It is the reason in physics that the complex time of a hole lacked. Over the latitudes, <span class="mono">∫₀^π dθ/(r_E − M)</span> on the ergosurface,
inside which Penrose's process takes energy from the hole, is <span class="mono">π/agm(√(M² − a²), M)</span>, unchanged by the step to the two horizons, and the time
of the hole is a ratio of two such integrals, <span class="mono">y = agm(D, M)/agm(a, M)</span> (<code>ergo_mean</code>, <code>ergo_mean_step</code>, <code>time_formula</code>,
<code>time_from_ergo</code>). Penrose's process runs that time up: of two holes with one irreducible mass, the one with less spin has the later time
(<code>penrose_process_time</code>). The cube root of the Weyl curvature over each horizon is such a mean, the two horizons' shapes add to one, and twice the irreducible mass is the harmonic mean over the latitudes of Penrose's complex distance <span class="mono">r₊ − i a cos θ</span> (<code>weyl_mean</code>, <code>meridian_shapes</code>,
<code>irreducible_is_mean</code>). An aeon of conformal cyclic cosmology with curvature <span class="mono">K &lt; 2</span> lasts the conformal time
<span class="mono">π/agm(2, √(2 − K))</span>, which for <span class="mono">−2 &lt; K &lt; 2</span> is exactly the ergosurface integral of the hole of mass 2 and spin
<span class="mono">√(2 + K)</span>; the flat aeon is the hole at the time 1, and <span class="mono">−K</span> has the time <span class="mono">1/y</span> (<code>aeon_life</code>,
<code>aeon_is_hole</code>, <code>flat_aeon</code>, <code>aeon_flip</code>). These are equal numbers, not a map between the space-times; <span class="mono">Ψ₂</span> is Newman and
Penrose's formula, put in. The integrals here are computed in your browser by quadrature.</p>
<div class="stl" data-names="gauss_mean gauss_circle ergo_mean ergo_mean_step time_formula time_from_ergo penrose_process_time weyl_mean meridian_shapes irreducible_is_mean aeon_life aeon_is_hole flat_aeon aeon_flip"></div></div></div>
<div class="row" style="margin-top:14px"><div class="card grow"><h3>The universe's Ricci flow is one of Penrose's nonlinear gravitons</h3><p class="note" style="margin-top:0">With the
flow time as a fourth direction the Ricci flow of a closed universe is a four-dimensional vacuum, and it has curvature of one hand only: one half of its connection is the
constant <span class="mono">−1</span> along the flow (<code>self_dual</code>). The other half has three strengths that add to zero over the areas
(<code>strength_sum</code>) and vanish exactly when the three sides are equal (<code>flat_iff_round</code>): the curvature measures how uneven the universe is. The universe
of <span class="mono">E₂</span> and the theta functions is such a graviton (<code>modular_graviton</code>). Known (Atiyah–Hitchin), new in the tree; no twistor space, and the
flow has no direction of time of its own.</p><div class="stl" data-names="self_dual strength_sum flat_iff_round modular_graviton"></div></div>
<div class="card grow"><h3>The layers of a close-packed crystal are the three colours</h3><p class="note" style="margin-top:0">With <span class="mono">(1, 1, 1)</span> as time
the three positions <span class="mono">A, B, C</span> of the layers are the trialities of SU(3) (<code>colour_eq_height</code>, <code>over_iff</code>). Of the twelve nearest
steps six stay in a layer, colourless; three go up, one colour triplet; three go down, the other (<code>twelve_neighbours</code>); three different steps up make a pure step in time
(<code>baryon_steps</code>); a fault line costs a bounded amount exactly when its colours add to zero (<code>confinement</code>, the cost per length put in); and the tetracode's
words, as steps in four crystals, are the roots of <span class="mono">E₈</span> with those charges (<code>word_steps</code>). No quarks or electrons of physics: the electron has
no colour.</p><div class="stl" data-names="colour_eq_height over_iff twelve_neighbours baryon_steps confinement word_steps"></div></div></div>
<div class="card" style="margin-top:14px"><h3>The distance of a code is the gap of its colours</h3><p class="note" style="margin-top:0">Glue close-packed crystals and let a code over
<span class="mono">ℤ/3</span> say which colours appear together: a state's size is at least its number of coloured crystals, so the code's distance is the gap
(<code>weight_le_size</code>, <code>gap_is_distance</code>). The tetracode's gap is 3, its lightest states the coloured roots of <span class="mono">E₈</span>
(<code>tetracode_gap</code>); the ternary Golay code has <span class="mono">264, 440, 24</span> words of weights <span class="mono">6, 9, 12</span> and gap 6
(<code>golay_weights</code>, <code>golay_gap</code>), with <span class="mono">194832 = 196560 − 24 · 72</span> (<code>golay_count</code>). A code heals faults (<code>heals</code>), and
the tetracode is perfect: every word is one fault from exactly one codeword (<code>tetracode_perfect</code>). Conway and Sloane's construction, known; not a mass gap of a
field.</p><div class="stl" data-names="weight_le_size gap_is_distance card_lightest tetracode_gap golay_weights golay_gap golay_count heals tetracode_perfect"></div></div>
<div class="card" style="margin-top:14px"><h3>At a hole's complex time the flip is the Fourier transform of the colours, and four crystals are E₈</h3><p class="note" style="margin-top:0">Weight
the places of a layer by <span class="mono">e^{−πy|v|²}</span>, <span class="mono">y</span> a height on the modular axis as a hole's time is: the flip <span class="mono">y ↦ 1/y</span>
acts on the three colour shares by the Fourier transform of <span class="mono">ℤ/3</span> (<code>flip_zero</code>, <code>flip_one</code>); cold freezes colour out, heat makes the colours
alike (<code>cold_confines</code>, <code>hot_frees</code>), and the corner <span class="mono">i</span> is the balance, a colour carrying <span class="mono">(√3 − 1)/2</span> of the share of no
colour (<code>balanced_share</code>); the tetracode and the Golay code are what the flip does not see (<code>tetracode_flip</code>, <code>golay_flip</code>). Four crystals glued by the
tetracode are <span class="mono">E₈</span> state for state (<code>glue_bijOn</code>, <code>crystals_are_E8</code>), and for the hole of time <span class="mono">y</span>,
<span class="mono">M⁴ − M²a² + a⁴</span> is <span class="mono">E₈</span>'s theta function times the fourth power of the hole's size (<code>hole_is_four_crystals</code>,
<code>every_hole_is_four_crystals</code>), the height of the stacking peak of the universe of that time (<code>universe_is_four_crystals</code>). Known identities, a new statement about a hole;
not the deconfinement of quarks.</p><div class="stl" data-names="flip_zero flip_one balanced_share cold_confines hot_frees tetracode_flip golay_flip glue_bijOn crystals_are_E8 hole_is_four_crystals every_hole_is_four_crystals universe_is_four_crystals"></div></div></section>

<section id="thresholds"><h2>Thresholds, and one lemma for three bodies</h2>
<div class="card" style="margin-top:14px"><h3>A gap above zero, in five places</h3><p class="note" style="margin-top:0">A rational point of a scaling-minimal elliptic curve has height <span class="mono">0</span> or at least <span class="mono">c log H(E)</span>, one
<span class="mono">c</span> for every curve (<code>canon_threshold</code>). A hyperbolic triangle group has area at least <span class="mono">π/21</span>, sharp at Klein's
<span class="mono">(2, 3, 7)</span> (<code>groupArea_ge_klein</code>), and the same <span class="mono">1/42</span> gives Hurwitz's <span class="mono">84(g − 1)</span> and a floor on Selberg's identity term (<code>degree_le_84</code>, <code>identityKernel_ge</code>). Another integrality, a whole trace and a degree that is not a square, gives <span class="mono">4p − t² ≥ 3</span> for an endomorphism of prime degree (<code>endo_disc_ge_three</code>). The supersingular Hecke step has the energy gap <span class="mono">(√ℓ − 1)²/(ℓ + 1)</span> at every prime level, its graphs have
at least <span class="mono">(p − 1)/12</span> vertices, and a gap fixed per step leaves no continuum limit with anything but the vacuum
(<code>brandt_energy_gap_every_level</code>, <code>card_ssPlaces_ge</code>, <code>brandt_excludes_continuum</code>, <code>gap_excludes_continuum</code>). One lemma serves
the Brandt walk, the gravity lattice and Yang–Mills: the gap times the weight off the vacuum is at most the loss in one step, and for a positive step that
is the ratio itself (<code>price_of_ratio</code>, <code>ratio_iff_price</code>, <code>uniformGap_iff_price</code>); with it the Arrhenius bound at every prime level
(<code>brandt_arrhenius_every_level</code>). And the price at every rung of the Riemann hypothesis is positive, at least <span class="mono">2 log 2 √n</span>
(<code>price_at_every_rung</code>, <code>sqrt_price_at_every_rung</code>; its content is the Riemann hypothesis, which is proved). The lemma transports a gap and
creates none.</p><div class="stl" data-names="canon_threshold groupArea_ge_klein degree_le_84 identityKernel_ge endo_disc_ge_three brandt_energy_gap_every_level card_ssPlaces_ge brandt_excludes_continuum gap_excludes_continuum price_of_ratio ratio_iff_price uniformGap_iff_price brandt_arrhenius_every_level price_at_every_rung sqrt_price_at_every_rung"></div></div></section>

<section id="lehmer"><h2>Lehmer's τ(p) ≠ 0, prime by prime</h2>
<div class="card"><svg id="lehmersvg" viewBox="0 0 1000 300"></svg>
<p class="note">Each bar is a theorem <code>lehmer_lt_N</code>: <span class="mono">τ(p) ≠ 0</span> for every prime <span class="mono">p &lt; N</span>, from Ramanujan's
congruences alone, with no value of <span class="mono">τ</span> computed; each step adds one modulus to the classes where a zero could hide. The bounds are read
from the theorems' names; hover a bar for its statement.</p></div>
<div class="card" style="margin-top:14px"><h3>Kolberg's congruence, and τ from the Leech lattice's shells</h3><p class="note" style="margin-top:0">Kolberg's congruence is proved: <span class="mono">τ(n) ≡ 705σ₁₁(n) mod 2¹⁴</span> on <span class="mono">n ≡ 7 mod 8</span> (<code>kolberg705</code>), so a zero of
<span class="mono">τ</span> at a prime forces <span class="mono">p ≡ −1 mod 2¹⁴</span> (<code>tau_zero_mod16384</code>); it comes from
<span class="mono">2¹⁹ ∣ M(n)(τ(n) − F(n))</span> (<code>tauZ_kolberg_mod</code>). The same powers of 2 come from the Leech lattice: its shells split into the
octad count and two sheets (<code>golayShell_sheets</code>), <span class="mono">τ(n) ≡ σ₁₁(n) − 600 C(n) mod 2¹¹</span> at odd <span class="mono">n</span>
(<code>tau_octad_mod2048</code>), <span class="mono">τ(m)</span> is a signed count of tetrad vectors (<code>tau_tetrad</code>), and Kolberg's congruence is a statement about
the shells (<code>kolberg705_iff_shells</code>).</p><div class="stl" data-names="kolberg705 tau_zero_mod16384 tauZ_kolberg_mod tau_octad_mod2048 golayShell_sheets tau_tetrad kolberg705_iff_shells"></div></div>
<div class="row" style="margin-top:14px"><div class="card grow" style="min-width:420px"><h3>Lehmer is the centre of the band</h3><svg id="lturnsvg" viewBox="0 0 640 330"></svg>
<div class="legend"><span><i class="sw" style="background:var(--s1)"></i>the trace τ(p)/p^{11/2} of Δ's step at the prime p</span><span>dashed: the centre, a quarter turn, where τ(p) = 0</span>
<span>solid: the edges ±2 of the band, Deligne's bound</span></div><p class="note" id="lturnchk"></p></div>
<div class="card grow"><p class="note" style="margin-top:0">A step of <span class="mono">SL(2, ℝ)</span> has three marked traces: the edge <span class="mono">±2</span> between turning
and scaling, the vacuum's value beyond it, and <span class="mono">0</span>, the centre of the band, where the step is a quarter turn: a real matrix of determinant 1
squares to <span class="mono">−1</span> exactly when its trace is 0 (<code>sq_eq_neg_one_iff_trace</code>). With <span class="mono">q = p¹¹</span> the step of
<span class="mono">Δ</span> at <span class="mono">p</span> has the trace <span class="mono">τ(p)/√q</span>, so Lehmer's statement is that no prime step of <span class="mono">Δ</span> is a
quarter turn, and that the boost <span class="mono">τ(p)²/(4q) − 1</span> never takes its least value <span class="mono">−1</span> (<code>lehmerTau_iff_no_quarter_turn</code>,
<code>lehmerTau_iff_boost</code>, <code>boost_eq_neg_one_iff</code>); below <span class="mono">396156469247999</span> none is (<code>no_quarter_turn_lt</code>, the bars above).
With Deligne's bound as a hypothesis, the two together say <span class="mono">|τ(p)| = 2p^{11/2}/cosh u</span> for a finite real rapidity <span class="mono">u</span>
(<code>deligne_lehmer_iff_rapidity</code>, <code>band_ne_zero_iff_rapidity</code>), and 691 divides the vacuum's value less Δ's, <span class="mono">(p¹¹ + 1) − τ(p)</span>
(<code>dvd_step_energy</code>). On the critical line the boost of <span class="mono">q^ρ + q^{1−ρ}</span> is <span class="mono">−1</span> exactly when <span class="mono">t log q</span> is
an odd multiple of <span class="mono">π/2</span> (<code>boost_line_eq_neg_one_iff</code>), and the modes of the linear lattice pass through quarter turns as the time runs
(<code>bench_quarter_turn_iff</code>), so Lehmer's statement is no law of the lattice: it is about which turns the primes pick. The file says its equivalences are
Lehmer's statement in other words, not a step toward it; what is new is the placement, at the least value of the one function <code>boost</code> that measures the
waves' and the lattice's steps. The traces are computed in your browser from <span class="mono">q∏(1 − qⁿ)²⁴</span> in exact integers.</p>
<div class="stl" data-names="sq_eq_neg_one_iff_trace lehmerTau_iff_no_quarter_turn lehmerTau_iff_boost boost_eq_neg_one_iff no_quarter_turn_lt deligne_lehmer_iff_rapidity band_ne_zero_iff_rapidity dvd_step_energy boost_line_eq_neg_one_iff bench_quarter_turn_iff"></div></div></div></section>

<section id="vortex"><h2>Vortices</h2>
<div class="card" style="margin-top:14px"><h3>Frobenius as a vortex, the flux weight, stretching, and the cost split over scales</h3><p class="note" style="margin-top:0">On the <span class="mono">SU(2)</span> torus the Frobenius of <span class="mono">y² = x³ − x</span> has the Higgs mass <span class="mono">4B²/q</span>, zero or at
least <span class="mono">16/q</span>, never zero at a prime, the floor <span class="mono">16/13</span> at 13, and for <span class="mono">q ≡ 3 mod 4</span> the turn is the vortex,
mass 4 (<code>frob_mass_eq_sq</code>, <code>frob_mass_dichotomy</code>, <code>frob_mass_thirteen</code>, <code>frob_vortex</code>). At a supersingular prime the CM unit and
the Frobenius relations <span class="mono">ι² = −1</span>, <span class="mono">π² = −p</span>, <span class="mono">πι = −ιπ</span> give a vortex pair in <span class="mono">SU(2)</span>
(<code>su2_pair_of_anticomm</code>, <code>frobenius_vortex</code>; the statement asserts the relations, not that π is Frobenius). On the 4D box the defect is
at least twice the flux weight times the no-flux weight (<code>two_fluxFrac_le_boxDefect</code>, <code>boxDefect_bracket</code>). Stretching: the number of lines
stretched past a threshold cannot grow while the strain there is below the threshold's growth (<code>not_above_of_stretch</code>; about matrices, not about
Navier–Stokes). And the cost of a twist splits exactly over the scales of a block flow, each scale's drop bounded below by any trial function
(<code>cost_split</code>, <code>trial_le_drop</code>).</p><div class="stl" data-names="frob_mass_eq_sq frob_mass_dichotomy frob_mass_thirteen frob_vortex two_fluxFrac_le_boxDefect boxDefect_bracket frobenius_vortex su2_pair_of_anticomm not_above_of_stretch cost_split trial_le_drop"></div></div></section>

<section id="positive"><h2>Positive geometry</h2>
<div class="row"><div class="card grow"><h3>The associahedron's faces against the Hecke moment</h3>
<div class="ctl"><label>q <input id="aq" type="number" min="0" max="200" step="0.5" value="7" style="width:80px"></label></div>
<div style="overflow-x:auto"><table class="st" id="assoctab"></table></div>
<p class="note">Left, <span class="mono">Σ_F (q − 1)^{dim F}</span> over the faces of the associahedron of the <span class="mono">(n + 3)</span>-gon, from Kirkman's count of
dissections; right, <span class="mono">∫ (q + 1 − 2√q cos θ)ⁿ</span> under Sato and Tate's measure, by quadrature. <code>faces_weight_eq_moment</code> says they are equal,
for every real <span class="mono">q ≥ 0</span>.</p></div>
<div class="card grow"><h3>…and on the Hurwitz quaternions</h3>
<div class="ctl"><label>prime p <select id="hp"><option>3</option><option>5</option><option selected>7</option><option>11</option><option>13</option><option>17</option><option>19</option></select></label></div>
<div style="overflow-x:auto"><table class="st" id="hurtab"></table></div>
<p class="note">Counted here: the <span class="mono">24(p + 1)</span> Hurwitz quaternions of norm <span class="mono">p</span> and <span class="mono">Σ N(x − 1)ⁿ</span> over them,
against <span class="mono">24(p + 1)</span> times the faces' sum at <span class="mono">q = p</span>. Equal for <span class="mono">n ≤ 5</span> (<code>sum_nrm_sub_one_pow</code>); at
<span class="mono">n = 6</span> the difference is <span class="mono">24 a(p)</span>, <span class="mono">a</span> the coefficients of an eigenform of weight 8 on
<span class="mono">Γ₀(2)</span> (<code>sum_nrm_sub_one_pow_six_form</code>).</p></div></div>
<div class="card" style="margin-top:14px"><h3>The amplituhedron, the wavefunction, the cosmohedron, and Penrose</h3><p class="note" style="margin-top:0">The tree amplituhedron as a definition: a set of <span class="mono">k</span>-planes from the positivity of the maximal minors alone, with the brackets
<span class="mono">⟨Y i i+1 j j+1⟩</span> nonnegative on it (<code>finrank_of_mem</code>, <code>bracket_four_nonneg</code>). For every tree diagram the cosmological
wavefunction's residue at zero total energy is the product of the propagators (<code>residue_tendsto</code>). The cosmohedron is a polytope and its faces are
the Matryoshkas (<code>cosmohedron_eq_convexHull</code>, <code>cosmohedron_faces</code>). The boundary bracket at <span class="mono">k = 0</span> is the interval between two
points of space-time, so the poles are Penrose's light cone, and the propagator is one over twice it (<code>bracket_eq_interval</code>, <code>amp_eq_interval</code>).
Every tree diagram is a bench of Penrose's lenses that turns every ray upside down, the triangulations are the whole points of the positive
<span class="mono">Gr(2, n)</span> with unit boundary minors (Conway and Coxeter's friezes), and <span class="mono">n</span> equal lenses have power
<span class="mono">2 − 2cos(π/n)</span>, at <span class="mono">n = 5</span> the power <span class="mono">1/φ²</span>, so that the focal length is the tiles' <span class="mono">φ²</span> (<code>tri_bench</code>, <code>exists_unique_tri</code>,
<code>regular_bench</code>, <code>inflate_focal</code>).</p><div class="stl" data-names="faces_weight_eq_moment sum_nrm_sub_one_pow sum_nrm_sub_one_pow_six_form finrank_of_mem bracket_four_nonneg residue_tendsto cosmohedron_eq_convexHull cosmohedron_faces bracket_eq_interval amp_eq_interval tri_bench exists_unique_tri regular_bench inflate_focal"></div></div>
<div class="row" style="margin-top:14px"><div class="card grow"><h3>Frobenius turns or scales every lens</h3>
<div class="ctl"><label>prime p <select id="lp"><option>3</option><option>5</option><option>7</option><option>11</option><option>13</option><option>17</option><option>19</option><option>23</option><option>29</option><option>41</option><option>47</option><option>83</option><option selected>167</option></select></label></div>
<div style="overflow-x:auto"><table class="st" id="lenstab"></table></div></div>
<div class="card grow"><p class="note" style="margin-top:0">A triangulation of a polygon is a bench of Penrose's lenses, and its corner with <span class="mono">t</span> triangles is the
whole matrix <span class="mono">[[t − 1, 1], [t − 2, 1]]</span>, trace <span class="mono">t</span>, determinant 1. Over the reals it turns the light when
<span class="mono">t² &lt; 4</span> and scales it when <span class="mono">t² &gt; 4</span>. Mod <span class="mono">p</span> the Legendre symbol of <span class="mono">t² − 4</span> makes
the same choice: the corner's order divides <span class="mono">p + 1</span> when <span class="mono">t² − 4</span> is not a square, <span class="mono">p − 1</span> when it is
(<code>frob_root</code>, <code>corner_frob</code>; in any ring of characteristic <span class="mono">p</span>, for the matrix itself, <code>matrix_frob</code>, <code>sl2_frob</code>). The trace of a
partial bench is a difference of two Plücker coordinates of the triangulation's point of <span class="mono">Gr(2, n)</span>, so the amplituhedron point decides the
choice at every prime (<code>tri_bench_trace</code>, <code>amplituhedron_frob</code>). Through the companion matrix the rule is Lucas's congruences of 1878,
<span class="mono">p ∣ F(p − 1)</span> or <span class="mono">F(p + 1)</span> (<code>lucas_frob</code>, <code>fib_frob</code>); the tree's golden case is one instance
(<code>frob_golden_of_rule</code>), and complex conjugation makes the choice at the real place by the sign of <span class="mono">t² − 4</span> (<code>conj_root</code>). The
corners with 0, 1 and 3 triangles all turn at <span class="mono">p</span> exactly when <span class="mono">p ≡ 23</span> or <span class="mono">47 (mod 60)</span>, by quadratic
reciprocity (<code>three_inert_iff</code>, <code>three_corners_turn</code>, <code>isSquare_neg_three_iff</code>); 23, 47, 83 and 167 in the list are such primes, and at 167 the
corners with 4, 5 and 6 triangles scale (<code>corners_turn_167</code>, <code>corners_scale_167</code>). Euler's criterion and Lucas's
theorem are classical; new is where they are put, on the lens and on the amplituhedron point. The orders in the table are computed in your browser.</p>
<div class="stl" data-names="frob_root frob_golden_of_rule matrix_frob sl2_frob corner_frob tri_bench_trace amplituhedron_frob lucas_frob fib_frob conj_root corners_turn_167 corners_scale_167 three_inert_iff three_corners_turn isSquare_neg_three_iff"></div></div></div>
<div class="row" style="margin-top:14px"><div class="card grow"><h3>One negative square per focus, and Fibonacci's bound</h3><svg id="trisvg" viewBox="0 0 360 340"></svg>
<div class="ctl"><label>n-gon <input id="trin" type="range" min="4" max="16" step="1" value="9"></label><span class="mono" id="trinout"></span>
<button id="trinew">another triangulation</button><label><input type="checkbox" id="trizig"> the zigzag</label></div>
<div class="kv" id="trikv"></div></div>
<div class="card grow"><p class="note" style="margin-top:0">Put the lenses of a triangulation in a row and take the row's quadratic form,
<span class="mono">Σ c_j x_j² − 2 Σ x_j x_{j+1}</span>, <span class="mono">c_j</span> the triangles at the vertex <span class="mono">j</span>. It has exactly one negative square
(<code>tri_index_one</code>): the light of the bench focuses once (<code>tri_focus</code>), and the row has one negative direction. The proof is a discrete ground-state
identity: the frieze's ray <span class="mono">g</span>, positive and 1 at both ends, has weights <span class="mono">Σ 1/(g_k g_{k+1}) = 1</span> because neighbouring minors are
1, so the form is at least <span class="mono">−2x₀x_N</span>: the row closed into a ring with the bench's sign <span class="mono">−1</span> is positive semidefinite, with the
ground ray as its null vector, and on <span class="mono">x₀ + x_N = 0</span> it is positive definite (<code>picone</code>, <code>weights_sum</code>, <code>row_form_ge</code>,
<code>row_form_ground</code>, <code>row_form_pos</code>). And every Plücker coordinate of the triangulation's point of the positive <span class="mono">Gr(2, n)</span> is at most
<span class="mono">F(n − 1)</span>, attained by the zigzags (<code>tri_plucker_le_fib</code>, <code>fib_sharp</code>, <code>fib_attained</code>; known for friezes, proved here
with its sharpness). One positive or negative direction, the rest of one sign: the same count as the Hodge index the tree puts on Weil's form, where the
Riemann hypothesis is one positive direction, the photon; a reading, not a theorem. The counts here are computed in your browser: the inertia by the signs of the
pivots, the minors by the frieze's recursion.</p>
<div class="stl" data-names="tri_index_one picone weights_sum row_form_ge row_form_ground row_form_pos tri_plucker_le_fib fib_sharp fib_attained"></div></div></div>
<div class="card" style="margin-top:14px"><p class="note" style="margin:0">And its determinant: the tridiagonal matrix with <span class="mono">a</span> on the diagonal and
<span class="mono">−1</span> beside it has the continuant as determinant (<code>det_triMat</code>), the row of a triangulation has determinant <span class="mono">−1</span>, the sign
of its bench (<code>row_det</code>), and taken <span class="mono">m</span> times around <span class="mono">(−1)^m</span>, with <span class="mono">m</span> negative squares
(<code>lap_det</code>).</p><div class="stl" data-names="det_triMat row_det lap_det"></div></div>
<div class="card" style="margin-top:14px"><p class="note" style="margin:0">For every chain of lenses whose ray never sits on the axis, the number of negative squares is the number of
times the ray crosses the axis (<code>chain_index</code>, by Lagrange's completion of squares, <code>chain_ldl</code>; Jacobi and Sturm, the discrete Morse index, the Gouy phase); weakening every lens by the same amount can only lower it (<code>shift_antitone</code>), and on the row taken <span class="mono">m</span> times around it falls from <span class="mono">m</span> to <span class="mono">0</span>
(<code>lap_index_moves</code>). The tree's five Frobenius lemmas are one rule (<code>sqrt_frob</code>, <code>fib_ranks_of_rule</code>, <code>hum167_of_rule</code>), with
<span class="mono">√−2</span> split at <span class="mono">p ≡ 1, 3 (mod 8)</span> the statement it lacked (<code>sqrt_neg_two_split</code>).</p>
<div class="stl" data-names="chain_ldl chain_index shift_antitone lap_index_moves mode_index sqrt_frob sqrt_neg_two_split fib_ranks_of_rule hum167_of_rule"></div></div></section>

<section id="running"><h2>The running of the coupling in Root II</h2>
<div class="card"><p style="margin-top:0" class="note">For the quantised metric the coupling runs to zero at every time. If the lattices have limit fields and the
insertions are as steep as the window allows, the gap of the evolution is bounded in the number of points (<code>gap_le_scale</code>,
<code>rate_gap_bounded</code>), and <span class="mono">Z → 0</span> follows from the rest of the statement (<code>Z_zero_normalised</code>,
<code>renWindow_iff_of_limits</code>). The price: an observable bounded below by a positive constant, scaled that way, leaves no limit field
(<code>not_hasFields_scaled</code>), so the part of the field that is constant round the circle has to be treated apart from the waves. A
renormalisation of <span class="mono">(ħ, n)</span> alone that tends to 1 in the classical limit and serves a cover is 1 (<code>covariant_iff_one</code>).
All of these are necessary conditions; no limit field is known.</p>
<p class="note">Treating the circle's average apart is a statement of its own, <code>RootIISplit</code>: fields of bounded slope against any test function carry
the average and the classical limit; steeper fields are tested only against functions of mean zero round the circle, so a constant test function never
meets them (<code>not_adm_constTest</code>). It still forces <span class="mono">Z → 0</span> and a bounded gap (<code>split_Z_zero</code>,
<code>split_root_gap_bound</code>), and it moves the difficulty to one quantity: the fields of bounded slope follow a solution that moves only if the heat of the
made states grows at least like <span class="mono">1/(ħZ)</span> (<code>split_no_small_heat</code>). The picture of the object, with its quantum states
animated, is on <a href="roots.html">Root I and Root II, in 3D</a>.</p></div>
<div class="card" style="margin-top:14px"><h3>Two choices of the split, settled</h3><p class="note" style="margin-top:0">Tying the steep fields to the plain ones by exactly <span class="mono">1/√Z</span> leaves no data, with no hypothesis (<code>not_rootIISplitTied</code>), so the steep
fields have to be a family of their own. The heat floor holds at one of finitely many small <span class="mono">ħ</span> for all large <span class="mono">n</span>
(<code>split_heat_floor</code>), and from above the heat is at most of the size <span class="mono">(n + 1)²</span> (<code>split_heat_square</code>). With <span class="mono">Z</span> bounded below, so not in Root II's window, at late times thermal states fall onto the lowest state below a fixed temperature, exponentially in the number of points; at a fixed inverse temperature and weak coupling the entropy wins
(<code>thermal_collapse</code>, <code>thermal_weight_tendsto_one</code>).</p><div class="stl" data-names="not_rootIISplitTied split_heat_floor split_heat_square thermal_collapse thermal_weight_tendsto_one"></div></div>
<div class="row" style="margin-top:14px"><div class="card grow" style="min-width:440px"><h3>Where the heat of the Gowdy lattice sits, and what a kick costs</h3>
<svg id="sqsvg" viewBox="0 0 640 330"></svg>
<div class="ctl"><label>frequency ω <input id="sqw" type="range" min="0" max="1" step="0.005" value="0.74"></label><span class="mono" id="sqout"></span></div>
<div class="legend"><span><i class="sw" style="background:var(--s1)"></i>1 + 2·occ of one wave, by its equation</span><span>dashed: cosh t, the bound for every wave</span>
<span>dotted: (1 − ω²) cosh t, the floor for ω &lt; 1</span></div>
<div class="kv" id="sqkv"></div></div>
<div class="card grow"><p class="note" style="margin-top:0">A wave of the linear Gowdy lattice of frequency <span class="mono">ω</span> starts in its lowest state; the
expansion lowers its frequency like <span class="mono">ωe^{−t}</span> and pumps it. Over the time <span class="mono">t</span> no wave is pumped by more than
<span class="mono">1 + 2·occ ≤ cosh t</span>, so its flip number is at most <span class="mono">sinh²(t/2) = (Q − 1)²/(4Q)</span> with <span class="mono">Q = e^t</span>, the
least bound with no frequency in it; a long wave comes as close as one likes, <span class="mono">(1 − ω²) cosh t ≤ 1 + 2·occ</span> (<code>pump_le_cosh</code>,
<code>occ_le_sinh</code>, <code>occ_isLUB</code>, <code>pump_ge_uniform</code>). Read with the Hecke step at <span class="mono">Q</span>: the survival amplitude is at least
<span class="mono">cos(wickAngle Q) = 2√Q/(Q + 1)</span>, the factor of detailed balance at most <span class="mono">sin²(wickAngle Q)</span>, and at the time
<span class="mono">2(ρ − ½) log Q</span> the bound reads <span class="mono">2√Q‖α‖ ≤ |Q^ρ + Q^{1−ρ}|</span> (<code>survival_ge_wick</code>, <code>flip_ratio_le</code>,
<code>al_le_heckePair</code>). The readings are identities of hyperbolic functions on top of two facts about the mode; no Hecke operator acts on a mode. A fast
wave turns and hardly flips, and the heat of a slow one is at most <span class="mono">(ω/4)(1 − e^{−t})²</span> (<code>heat_le_long</code>).</p>
<p class="note">Summed over the lattice the heat is of the size <span class="mono">log n</span>, all of it in waves shorter than any fixed wave. At
<span class="mono">ħZ</span> of the size <span class="mono">1/log n</span> the heat floor holds, and still a field smeared with bounded weights neither moves nor
fluctuates (<code>heat_short</code>, <code>log_point</code>, <code>long_dead</code>): on this analogue the floor on the whole heat is not enough. On the interacting
lattice the commutator of the Hamiltonian with an insertion is exact, with one derivative of the phase and no coupling (<code>comm_exact</code>); an insertion
stands still when the gradient of the made states along it vanishes, with no energy in the hypothesis, so a limit field needs that gradient somewhere
(<code>still_of_dirQuiet</code>, <code>core_dir_moves</code>, <code>split_dir_moves</code>). Both signs of a kick cost the lowest state the same (<code>enN_kick_sign</code>);
an insertion adds no classical energy to states whose classical energy is bounded (<code>split_insertion_free</code>); the evolution alone gives at most the drop of
the lowest energy, which is concave in the coupling (<code>heat_ceiling</code>, <code>concaveOn_lowest</code>), and inside the window that floor is void for a kick
(<code>kick_floor_void</code>: a limit of the method, not a loss of the kick's energy). Together they leave the evolution between the insertions as the place a
moving field's energy would have to come from: a reading, not a theorem. No input of Root II is discharged, and <code>RootIISplit</code> is neither proved nor
refuted.</p>
<p class="note">One touch at a prime <span class="mono">p</span> is the time <span class="mono">log p</span>, marked on the top axis. Over it no wave flips more than
<span class="mono">(p − 1)²/(4p) = sinh²(½ log p)</span>, the least upper bound over all frequencies, and that number is the boost <span class="mono">l²/(4p) − 1</span> of
the vacuum's Hecke value <span class="mono">p + 1</span>, which bounds the boost of every wave; Ramanujan's bound is that every wave's boost is at most zero
(<code>touch_heat</code>, <code>touch_flips_isLUB</code>, <code>boost_vacuum</code>, <code>rp_iff_no_boost</code>: the last is the definition rewritten). The mode over the time
<span class="mono">t</span> is also one of Penrose's benches, a matrix of <span class="mono">SL(2, ℝ)</span>: its flips are its distance from a rotation, zero exactly when it is
one, and they lie between the boost of its trace and the vacuum's boost (<code>det_modeBench</code>, <code>occ_eq_zero_iff_rotation</code>, <code>bench_chain</code>,
<code>boost_trace_isLUB</code>); at every <span class="mono">t &gt; 0</span> some mode is out of the band (<code>exists_scale</code>), and a ray that starts to converge
focuses (<code>mode_focuses</code>). On the lowest state the energy of a kick and the speed it gives an insertion are exact, and an insertion on the table moves at every
number of points (<code>enN_kick_eq</code>, <code>kick_comm</code>, <code>kick_speed_heat</code>, <code>kick_moves</code>, <code>exists_moves</code>). Nothing is uniform in
<span class="mono">n</span>: the open input this exposes is a lower bound, uniform in <span class="mono">n</span> and as <span class="mono">Z → 0</span>, of the mean square
gradient of an observable in the lowest state.</p>
<p class="note">The amplitude work's wavefunction meets the made states too. Its one-site factor <span class="mono">1/x</span> is a time integral in imaginary time, and its
two-site wavefunction is one insertion read against the response of a mode to the other: the edge of the diagram is a mode, its energy the mode's frequency
(<code>integral_two_site</code>, <code>response_equation</code>). For a made state with the weights <span class="mono">P_k</span> on the levels, the amplitude
<span class="mono">Σ P_k/(h_k + X)</span> lies between the one-site wavefunctions at <span class="mono">X + heat</span> and at <span class="mono">X</span>, and
<span class="mono">X²</span> times the gap below <span class="mono">1/X</span> is at most the heat (<code>psi_le_madeAmp</code>, <code>madeAmp_le</code>, <code>heat_ge_defect</code>):
the heat stands where the recursion adds an edge's energy to a site. With two injected energies each level is an edge of energy <span class="mono">h_k</span>
(<code>madeAmp_pair</code>). That the amplitude is a time integral of the state's return amplitude is not proved; no diagram with two or more edges is joined to the
lattice.</p>
<div class="stl" data-names="pump_le_cosh occ_le_sinh occ_isLUB pump_ge_uniform survival_ge_wick flip_ratio_le al_le_heckePair heat_le_long heat_short log_point long_dead comm_exact still_of_dirQuiet core_dir_moves split_dir_moves enN_kick_sign split_insertion_free heat_ceiling concaveOn_lowest kick_floor_void touch_heat touch_flips_isLUB boost_vacuum rp_iff_no_boost det_modeBench occ_eq_zero_iff_rotation boost_le_occ bench_chain boost_trace_isLUB exists_scale mode_focuses enN_kick_eq kick_comm kick_speed_heat kick_moves exists_moves integral_two_site response_equation psi_le_madeAmp madeAmp_le heat_ge_defect madeAmp_pair"></div></div></div></section>

<section id="coley"><h2>Coley's open problems, against the tree</h2>
<div class="card"><p class="note" style="margin-top:0">A. A. Coley's survey of open problems in mathematical physics (arXiv:1710.02105), stated where the tree has the objects.
<b>P13, the Bianchi IX attractor:</b> the past attractor lies in the Mixmaster attractor for every generic vacuum Bianchi IX universe, with no hypothesis of expansion,
because the tree also has Lin and Wald's recollapse (<code>ringstrom</code>); Coley's P13 is exactly the other inclusion (<code>p13_iff</code>). <b>The Penrose inequality on
the Kerr family:</b> <span class="mono">8πM² ≤ A ≤ 16πM²</span>, equality at the top only without spin (<code>penrose_kerr</code>, <code>penrose_kerr_eq_iff</code>). No overspinning
by scalar waves at first order (<code>no_overspin</code>), real-axis mode stability (<code>kerr_mode_stability</code>), the Newtonian limit to first order
(<code>newtonian_limit</code>). <b>Yang–Mills:</b> Coley's M2 is the tree's <code>JointExistenceWithGap</code>, and OpenAI's existence theorem gives Simon's BS14(B), a
four-dimensional theory with logarithmic running, Wightman's axioms and a trace test that excludes finite free fields (<code>bs14B_of_jointExistence</code>; OpenAI's proof
enters as a hypothesis, since it is not compiled in this build). Stated without proof: Fefferman's Navier–Stokes (A), the Newtonian N-body problems, P versus NP on Mathlib's
machines, and Y117, which the literature answers in the negative; Hilbert's sixth problem's probability part is Mathlib's strong law (<code>h6i</code>). Not stated: cosmic
censorship and the general Penrose inequality, which need Cauchy developments the tree does not have.</p>
<p class="note"><b>Searched again, problem by problem, with the DAG as map.</b> Kerr's one metric gives its curvature invariant (invariant for every metric,
<code>kretschmann_invariant</code>), its Weyl scalar (<span class="mono">K = 48 Re Ψ₂²</span>, <code>kerr_kretschmann_weyl</code>), its Komar mass and its integrated horizon area,
with the Penrose inequality between the last two (<code>penrose_kerr_komar</code>). Censorship on the Kerr family holds exactly up to <span class="mono">J = M²</span>: light is
trapped iff <span class="mono">a² &lt; M²</span>, past the bound the principal rays are complete through <span class="mono">r = 0</span>, and the extremal hole is not overspun
(<code>kerr_censorship</code>). The Penrose inequality on equal-spin Myers–Perry (<code>mp_penrose</code>); locality on Gowdy universes (<code>bkl_locality_gowdy</code>); the
Mixmaster billiard ergodic, and the Gauss map of its eras exponentially mixing (<code>bs3_mixmaster</code>); Hilbert's sixth (i) with the central limit theorem and Birkhoff (<code>h6i_full</code>); the lattice gap and
Wilson's area law on one range for every SU(N) (<code>gap_and_area_law</code>); Simon's BS5, two-dimensional rotors of three or more components decaying at every coupling (<code>bs5_rotors</code>); approach to
equilibrium for the Gauss map (<code>bs2B_gauss</code>). One part of each of two of the 42 is settled, H6(i), and BS14(B) given OpenAI's theorem, and about a dozen more on a named class.</p>
<p class="note"><b>P15, spikes exist.</b> From Kasner, two exchanges of the torus cycles and two Gowdy-to-Ernst steps (<code>ernst_equations</code>) give a vacuum
solution whose velocity tends to <span class="mono">v</span> at every point but one, and to <span class="mono">2 − v</span> there, the value before Taub's bounce
(<code>spike_velocity</code>); the jump is in the hyperbolic speed, unchanged by every isometry and every relabelling (<code>speedSq_mob</code>, <code>spike_true</code>), while
the false spike is only a relabelling (<code>false_spike</code>). On the circle the same chain gives a T³ Gowdy solution with a discontinuous velocity, to which the tree's
locality theorem applies (<code>periodic_spike</code>). The spike narrows like <span class="mono">e^{−(1−v)τ}</span> (<code>spike_profile</code>) and the convergence is not uniform
(<code>spike_not_uniform</code>).</p>
<p class="note"><b>Ramanujan for the waves, against the unitarity of Bianchi IX.</b> Unitarity with the walls gives the strict first rung of Langlands' tower,
<span class="mono">‖λ_p‖ &lt; p + 1</span>: the value <span class="mono">p + 1</span> is the vacuum's, and the Dirichlet walls exclude it (<code>lam_lt</code>, <code>vacuum_excluded</code>).
Unitarity cannot climb: for <span class="mono">q ≥ 3</span>, <span class="mono">λ = q + ½</span> passes the cover bound of every rung and breaks Ramanujan (<code>vacuum_every_rung_not_ramanujan</code>). Born positivity at every rung is Ramanujan itself, restated (<code>rp_of_symPowBorn</code>, <code>rp_iff_symPowBorn</code>); the first rung is proved (<code>symPowBorn_one</code>). Ramanujan itself is not proved.</p>
<p class="note"><b>The waves as a ferromagnet.</b> The Hecke step joins each lattice to its <span class="mono">p + 1</span> sublattices with weight <span class="mono">+1</span>, so it keeps
every positive function positive and puts the vacuum on top at <span class="mono">p + 1</span>, every wave strictly below (<code>heckeOp_real_nonneg</code>, <code>waves_ferromagnet</code>): the
kind of coupling for which Lee–Yang puts the zeros on the circle. Alignment does not give <span class="mono">2√p</span>: two disjoint <span class="mono">K₄</span> are a ferromagnet with every
Lee–Yang zero on the circle and a second eigenvalue <span class="mono">3 &gt; 2√2</span> (<code>ferromagnet_without_ramanujan</code>). Along the tree of <span class="mono">p</span>-adic lattices a
wave's profile stays in the band of spin waves, <span class="mono">|a_k| ≤ C(k + 1)p^{k/2}</span>, exactly when <span class="mono">λ² ≤ 4p</span> (<code>tempered_iff</code>), so Ramanujan for the
waves is the statement that none is a bound magnon (<code>rp_iff_no_bound_magnon</code>): an equivalence, not a proof.</p>
<div class="stl" data-names="ringstrom p13_iff penrose_kerr penrose_kerr_eq_iff no_overspin kerr_mode_stability newtonian_limit bs14B_of_jointExistence h6i kerr_censorship kerr_trapped_iff_J mp_penrose bkl_locality_gowdy h6i_full bs3_mixmaster horizonArea_eq kretschmann_invariant kerr_kretschmann_weyl penrose_kerr_komar gap_and_area_law bs5_rotors bs2B_gauss ernst_equations exists_ernstPotential speedSq_mob spike_isVacuum spike_velocity spikeVel_discontinuous spike_true false_spike spike_not_uniform spike_profile spike_decoupling_time periodic_spike periodic_spike_true lam_lt satake_lt_wave norm_Hop_lt vacuum_excluded vacuum_every_rung_iff vacuum_every_rung_not_ramanujan symPowBorn_one symTrivial_of_symPowBorn rp_of_symPowBorn ramanujanExponent_of_symPowBorn ramanujanExponent_quarter heckeOp_real_nonneg waves_ferromagnet ferromagnet_without_ramanujan tempered_iff rp_iff_no_bound_magnon"></div></div></section>

<section id="night26"><h2>The night of the 26th: one crystal's colours, a horizon, Root I's evolution, the weak coupling</h2>
<div class="card"><h3>One crystal's three colours carry a universe's hand, its time, its gas and a hole's spin</h3>
<p class="note" style="margin-top:0"><b>The hand.</b> For every even self-dual lattice of dimension 24 with <span class="mono">N</span> roots, at the time of a universe's hole,
<span class="mono">c¹² θ_L = Re(F³)² + (7/12 + N/1728) Im(F³)²</span>, <span class="mono">F = p + ωq + ω²r</span> the stacking peak of its faces: the lattices agree on the part
without hand and weigh the handed part by their roots, the Leech lattice least, <span class="mono">7/12</span>, three <span class="mono">E₈</span> not at all (<code>lattice_sees_hand</code>,
<code>leech_sees_hand</code>). Twelve crystals glued by the ternary Golay code are such a lattice, with 72 roots and the weight <span class="mono">5/8</span> (<code>twelve_good</code>,
<code>twelve_roots</code>, <code>twelve_see_hand</code>). One crystal is enough: with <span class="mono">a</span>, <span class="mono">b</span> the shares of no colour and of a colour,
<span class="mono">(b(a³ − b³))³ = 27Δ</span>, <span class="mono">0 &lt; b &lt; a</span> at every time, and <span class="mono">27 hand² = 256 (c⁴ b(a³ − b³))³</span> (<code>colours_make_disc</code>,
<code>never_balanced</code>, <code>hand_from_colours</code>): a universe is handed because its crystal is neither frozen nor balanced.
<b>The time.</b> The clock <span class="mono">b/a</span> falls strictly from 1 to 0 and takes each value once; its rate is <span class="mono">−(2π/3) b(a³ − b³)/a²</span>, the hand; for Kerr holes
more spin for the mass is more colour (<code>clock_bijOn</code>, <code>clock_rate</code>, <code>rate_is_hand</code>, <code>spin_is_colour</code>).
<b>The gas.</b> Over all the times of the holes the share of no colour is, for <span class="mono">Re s &gt; 1</span>, <span class="mono">6Γ(s)(2π/√3)^{−s}ζ_{ℚ(ω)}(s)</span>, the partition function of the primes of <span class="mono">ℤ[ω]</span>;
the flip is <span class="mono">s ↦ 1 − s</span>, a silent tone between the walls has <span class="mono">Re s = ½</span>, and the colour enters only as <span class="mono">(3^s − 1)/2</span> (<code>gas</code>,
<code>time_reversal</code>, <code>silent</code>, <code>colour_gas</code>). <b>Two corners.</b> That gas is the wave from the cusp, <span class="mono">E*(z, s)</span>, at the corner <span class="mono">ρ</span>, and the
mass of the holes is the same wave at <span class="mono">i</span>, <span class="mono">4π^{−s}Γ(s)ζ(s)L(χ₄, s)</span>, the gas of <span class="mono">ℤ[i]</span>; Hartnoll and Yang's odd waves vanish at both
corners (<code>crystal_wave</code>, <code>hole_mass</code>, <code>mass_primon</code>, <code>waves_silent</code>). <b>Two primes.</b> A hole's spin is the charge of 2 in its mass,
<span class="mono">θ₂² = θ₃(iy/2)² − θ₃(iy)²</span>, and a crystal's colour the charge of 3 in its share of no colour; each charge has the gas of what it is a charge of times
<span class="mono">(p^s − 1)/(p − 1)</span>, and 2 and 3 are the only primes with one kind of charge (<code>spin_is_charge</code>, <code>colour_is_charge</code>, <code>hole_spin</code>,
<code>charge_gas</code>, <code>spin_gas</code>, <code>one_kind_iff</code>).</p>
<p class="note"><b>The node.</b> A sixth of a turn takes each colour to its anticolour, so round a node of five sectors a colour comes back as its anticolour; <span class="mono">n</span>
triangles round a point, or <span class="mono">n</span> tetrahedra round an edge, carry all the colours each exactly when <span class="mono">n</span> is even; five tetrahedra leave
<span class="mono">2π − 5 arccos(1/3) = 7.356°</span>; a sky of nodes of six or five has exactly twelve of five; a node of <span class="mono">k</span> sectors has the gas of
<span class="mono">ℤ[ω]</span> with <span class="mono">k</span> in the place of 6 (<code>tint_rot</code>, <code>five_swaps</code>, <code>node_colours_iff</code>, <code>edge_colours_iff</code>, <code>gap</code>,
<code>two_skies</code>, <code>node_gas</code>). Seen down <span class="mono">(111)</span>, round a five-fold node the time crystal comes back as its own time reversal, <span class="mono">ABC</span> read as
<span class="mono">ACB</span>, its twin, as a mirror of the layer does; the soccer ball's twelve pentagons are twelve such nodes, the corners cut off a sky of fives (<code>five_is_twin</code>,
<code>mirror_is_twin</code>, <code>twelve_pentagons</code>, <code>truncated_sky</code>); and Pascal's line of the hexagon of a node's six neighbours is at infinity (<code>pascal</code>,
<code>hexagon_at_infinity</code>). That the node is where light is trapped into mass is a reading, with no energy given to it.</p>
<p class="note"><b>Shadows, and the two signs.</b> The layer is the shadow of the cubic crystal along <span class="mono">(111)</span>, as Penrose's tilings are the shadow of the cubic lattice of
five dimensions along its diagonal: in every dimension two points cast the same shadow exactly when one is the other moved along the diagonal, over each shadow the times are one
class modulo <span class="mono">n + 1</span>, the crystal's colour at three coordinates and de Bruijn's index of the pentagrid at five, and the mirror takes a class to its negative, the twin
(<code>same_shadow_iff</code>, <code>times_over_shadow</code>, <code>mirror_shadow</code>, <code>five_classes</code>, <code>three_classes</code>). The thread's sign flips are not one sign: the turn of the layer
is <span class="mono">ST</span>, the element of the modular group that fixes the corner <span class="mono">ρ</span>, and since <span class="mono">(ST)³ = S²</span> every sign of the whole group is
<span class="mono">1</span> there, while the universe's handedness is a sign of the group, <span class="mono">−1</span> at <span class="mono">S</span> and <span class="mono">T</span> and <span class="mono">1</span> at
<span class="mono">ST</span>, and the colour flips exactly at <span class="mono">ST</span> (<code>rot_is_ST</code>, <code>no_sign_on_ST</code>, <code>two_signs</code>). Both are signs of permutations of three, of two
actions of one turn: on the universe's three faces <span class="mono">ST</span> is a three-cycle, even, and the hand is kept; on the crystal's three colours it fixes the colourless layer and swaps the
other two, odd, and the colour and the time are reversed (<code>hand_perm</code>, <code>face_moves</code>, <code>same_turn_two_perms</code>). At the other corner the quarter turn of the square lattice is
<span class="mono">S</span>, which fixes <span class="mono">i</span>, and it keeps the charge of the prime two at every number of turns: no node of the square lattice twists the spin, every odd node
of the layer twists the colour, because <span class="mono">−1 = 1</span> modulo two and not modulo three (<code>sturn_is_S</code>, <code>spin_sturn</code>, <code>two_corners</code>).</p></div>
<div class="card" style="margin-top:14px"><h3>At the horizon one number flips, collapses and breaks the lens</h3>
<p class="note" style="margin-top:0">In ingoing Kerr coordinates, which cross the horizon, the surface of one radius has the determinant <span class="mono">−ΔΣ sin²θ</span>: it holds a time
exactly where <span class="mono">Δ &gt; 0</span>; exactly at a horizon it has a step at right angles to all of it, and the metric sees only the shadow
<span class="mono">(dθ, dφ − Ω dv)</span> on a two-dimensional sky; and the outgoing light opens, stands still and closes with the sign of <span class="mono">Δ</span> (<code>shell_det</code>,
<code>time_in_shell_iff</code>, <code>collapse_iff</code>, <code>horizon_projects</code>, <code>one_number</code>). What collapses is the surface that stays at the horizon, not the space
around it.</p></div>
<div class="card" style="margin-top:14px"><h3>Root I: the quantised universe evolves by its walls</h3>
<p class="note" style="margin-top:0">Items 3 and 4 of what stood between the tree and Root I. The closed Laplacian of the table is the square of the generator of the evolution
plus a quarter, as operators and with the natural domain of the square, for every complete family of waves (<code>generator_sq</code>, <code>evolution_generator</code>,
<code>generator_sq_all</code>); the walls of the quantised Bianchi IX universe give its resolvent, <span class="mono">(energy² + 5/4 + η) u = f</span>, and the 45 clauses of
<code>RootI</code> with <code>quantum_walls</code> are one statement (<code>walls_resolvent</code>, <code>RootI_quantised</code>); and every state of finite energy evolves by
the Wheeler–DeWitt equation <span class="mono">(∂_τ² + Δ − ¼) Φ = 0</span>, not only finite sums of waves (<code>wheelerDeWitt_every</code>, <code>wheelerDeWitt_all</code>). Left:
that a solution of the whole equation in <span class="mono">s</span>, with the walls' potential, follows this evolution at late times (row B3).</p></div>
<div class="card" style="margin-top:14px"><h3>The weak coupling: where a wall twist goes after blocking</h3>
<p class="note" style="margin-top:0">With the links inside a block averaged, the mean current of a twist on a wall is the flux at any depth plus what leaked on the way, and
from the coarse lattice it is the same (<code>flux_passes</code>, <code>wall_after_blocking</code>); what leaks is a commutator, nothing for U(1), and what a flux loses along its colour
is exactly half the square of what it turns, so the shrink lags the turn (<code>slip_le</code>, <code>shrink_eq_half_turn_sq</code>). The loop that opens is a Wilson loop, and a box that
passes the gap's test has opened its loops, so <span class="mono">β &lt; 256 L₀⁸</span> (<code>loop_is_wilson</code>, <code>loop_open_of_box</code>, <code>box_side_ge</code>). Two turns of different
colour turn the third colour's flux into <span class="mono">½tr P</span> exactly, and averaging two links removes a share of the cost that does not fall as the coupling weakens, for one pair
of links (<code>two_turns_third</code>, <code>two_turn_floor</code>). Turok's principle for the four-derivative scalar, read on Wilson's lattice: blind to the frame, the action is one square,
and it acts on itself only through what does not commute (<code>frame_blind</code>, <code>action_is_square</code>, <code>self_force</code>). The noise of the frames is free to undo, and
costs the whole cell when it is not (<code>decode_free</code>, <code>undecoded_cost</code>); the measured bites after decoding are in <code>FrameNoise.lean</code>, computed, not proved. None of this
is the gap at weak coupling: step 6 of <code>OnePrinciple.lean</code>, strong at long distance, is open.</p></div>
<div class="stl" data-names="lattice_sees_hand leech_sees_hand twelve_see_hand colours_make_disc never_balanced hand_from_colours clock_rate rate_is_hand spin_is_colour gas silent colour_gas crystal_wave hole_mass mass_primon waves_silent spin_is_charge colour_is_charge charge_gas one_kind_iff tint_rot five_swaps node_colours_iff edge_colours_iff gap two_skies five_is_twin twelve_pentagons pascal same_shadow_iff times_over_shadow mirror_shadow rot_is_ST no_sign_on_ST two_signs hand_perm face_moves same_turn_two_perms sturn_is_S spin_sturn two_corners shell_det collapse_iff horizon_projects one_number generator_sq_all walls_resolvent RootI_quantised wheelerDeWitt_all wall_after_blocking shrink_eq_half_turn_sq box_side_ge two_turns_third two_turn_floor decode_free undecoded_cost"></div>
</section>

<section id="later26"><h2>Later on the 26th: the amplituhedron's Grassmannians are lattices, Dirac on twistor space, Mertens' residues</h2>
<div class="card"><h3>The Grassmannians of the amplituhedron, as lattices</h3>
<p class="note" style="margin-top:0">The coordinate ring of <span class="mono">Gr(k, n)</span> is a cluster algebra, with the grid of rectangle Plücker coordinates as its first seed. Six
Fomin–Zelevinsky mutations take the seed of <span class="mono">Gr(3, 8)</span> to one whose Cartan companion is Mathlib's <span class="mono">E₈</span>, and that companion is the <span class="mono">E₈</span>
lattice, determinant 1 and 240 roots; <span class="mono">Gr(4, 7)</span>, the seven-particle amplitudes, is <span class="mono">E₆</span>; <span class="mono">Gr(4, 8)</span> and <span class="mono">Gr(3, 9)</span>, the first of
infinite type, have the elliptic forms <span class="mono">E₇^(1,1)</span> and <span class="mono">E₈^(1,1)</span>, a root lattice and two null directions (<code>gr38_typeE8</code>, <code>gr38_lattice</code>,
<code>gr47_typeE6</code>, <code>gr48_elliptic_E7</code>, <code>gr39_elliptic_E8</code>; all by the kernel's <code>decide</code>). Triality is the shift by two of the six columns of <span class="mono">Gr(3, 6)</span>,
which fixes the centre of its <span class="mono">D₄</span> star and turns the legs, and Lisi's triality of <span class="mono">E₈</span> is that shift on each <span class="mono">D₄</span> (<code>gr36_star</code>,
<code>lisi_tri_eq_rot2</code>). The seed of <span class="mono">Gr(3, 8)</span> is two seeds of <span class="mono">Gr(3, 6)</span> and a seam of three arrows: <span class="mono">E₈</span> is two <span class="mono">D₄</span> glued,
and triality turns the three glue classes, <span class="mono">240 = 48 + 3 · 64</span> (<code>halves_D4</code>, <code>A38_E8</code>, <code>glueClass_tri</code>, <code>glue_root_counts</code>). Up the ladder
<span class="mono">Gr(3, b + 4)</span> the all-plus form is pentadiagonal, its symbol <span class="mono">(1 + z + z²)(1 + z⁻²)</span>, and its determinant repeats with period 6,
<span class="mono">1, 3, 4, 3, 1, 0</span>: <span class="mono">A₂, D₄, E₆, E₈</span>, the elliptic one, and round again (<code>penta_eq</code>, <code>det_penta_periodic</code>, <code>ladder_periodic</code>,
<code>ladder_det_mod6</code>). Six more columns add <span class="mono">E₈ ⊕ U ⊕ U</span> orthogonally, and the rungs <span class="mono">Gr(3, 6χ + 2)</span> are the frame
lattices of elliptic surfaces (<code>ladder_step</code>, <code>frame_step</code>); for <span class="mono">χ = 1</span> eight points of the plane give the rational elliptic surface, whose
frame is the <span class="mono">Gr(3, 8)</span> lattice (<code>gr38_is_frame</code>, <code>plucker_roots</code>).</p></div>
<div class="card" style="margin-top:14px"><h3>The ladder is a ladder of singularities</h3>
<p class="note" style="margin-top:0">The surface singularity <span class="mono">z² + x³ + y^(b+1) = 0</span> has <span class="mono">2b</span> vanishing cycles, and by Sebastiani and
Thom its Seifert form is the tensor product of those of <span class="mono">x³</span> and <span class="mono">y^(b+1)</span>, the chains <span class="mono">A₂</span> and <span class="mono">A_b</span>. With
the cycles signed by <span class="mono">(−1)^(i+j)</span> its Milnor lattice is, entry by entry and for every <span class="mono">b</span>, the all-plus form of the seed of
<span class="mono">Gr(3, b + 4)</span> (<code>milnor_ladder</code>). So <span class="mono">x³ + y², x³ + y³, x³ + y⁴, x³ + y⁵</span> are <span class="mono">A₂, D₄, E₆, E₈</span>,
<span class="mono">x³ + y⁶</span> is the simple elliptic <span class="mono">E₈ ⊕ 0²</span>, <span class="mono">x³ + y⁷</span> is Arnold's <span class="mono">E₁₂</span>, six more powers of
<span class="mono">y</span> add <span class="mono">E₈ ⊕ U ⊕ U</span>, and the determinant runs <span class="mono">1, 3, 4, 3, 1, 0</span> (<code>milnor_base</code>, <code>milnor_step</code>,
<code>milnor_det</code>). The <span class="mono">E₈</span> singularity's lattice is the lattice of the 120 unit icosians, unimodular, its link Poincaré's sphere
(<code>milnor_icosian</code>, <code>milnor_E8_det</code>), and Klein's invariants of the icosahedral group, of degrees 12, 20 and 30, satisfy its equation
<span class="mono">T² + H³ = 1728 f⁵</span> (<code>klein_relation</code>, <code>klein_order_five</code>). The Milnor lattice is defined by Sebastiani and Thom's formula:
Mathlib has no Milnor fibres. Gompf's nucleus decomposition <span class="mono">E(n) = N(n) ∪ M(2, 3, 6n − 1)</span>, read on second homology, for every <span class="mono">n</span>: the nucleus
<span class="mono">[[0, 1], [1, −n]]</span> (<code>nucleus_det</code>) and the Milnor lattice of <span class="mono">Σ(2, 3, 6n − 1)</span>, <span class="mono">E₈ ⊕ (E₈ ⊕ U ⊕ U)^(n−1)</span>
(<code>milnor_frame_all</code>), glue to a unimodular form of rank <span class="mono">12n − 2</span>, the form of <span class="mono">E(n)</span> (<code>gompf_split</code>, <code>gompf_det</code>), and for
<span class="mono">n = 1</span> to the lattice of <span class="mono">Bl₉ℙ²</span> (<code>gompf_one</code>).</p></div>
<div class="card" style="margin-top:14px"><h3>Quantum unique ergodicity: the Hecke recurrence estimate</h3>
<p class="note" style="margin-top:0">The first pieces of Lindenstrauss's route. On the <span class="mono">(q + 1)</span>-regular tree the sums of an eigenfunction over the spheres
around a vertex conserve <span class="mono">q s_k² − λ s_k s_{k+1} + s_{k+1}² = q^{k−1}((q + 1)² − λ²) s₀²</span> (<code>sphere_energy</code>), so every pair of consecutive spheres
holds a fixed share of the mass at the vertex (<code>pair_spread</code>). On the modular surface the Hecke sphere through <span class="mono">z</span> is the primitive sublattices of index
<span class="mono">pᵏ</span>, a Hecke wave's sum over it is <span class="mono">(U_{k+1} − U_{k−1})(λ_p) ψ(z)</span> (<code>wave_sphere</code>), and two consecutive spheres hold at least a
fixed share of <span class="mono">|ψ(z)|²</span>, positive for every <span class="mono">|λ_p| &lt; p + 1</span> (<code>wave_pair_spread</code>, <code>wave_ball_spread</code>). Not in Lean: the
microlocal lift, the entropy bound, the classification of measures. The pretrace formula twisted by Hecke operators: the kernel vectors of
<code>pretrace_point</code> summed over the Hecke points of <span class="mono">z</span> give <span class="mono">Σ_j |h(s_j)|² U_{m+1}(λ_j(p)) |ψ_j(z)|²</span> as a sum over Hecke
points (<code>twisted_pretrace</code>), Iwaniec and Sarnak's amplified inequality (<code>amplified</code>), and with the Bourgain–Lindenstrauss amplifier
<span class="mono">|h(s_j)|² (Σ_{p∈P} p/4)² |ψ_j(z)|² ≤ ‖A‖²</span>, the right side a sum over Hecke returns (<code>amplified_BL</code>, <code>amplified_returns</code>). The kernel tuned to a wave: the tree's kernel at the origin is
<span class="mono">k(0) = (1/4π) ∫ h(r) r tanh(πr) dr</span> (<code>kinv_zero_spec</code>); for <span class="mono">g_T = cos(T·) φ</span> the kernel of <span class="mono">g_T ∗ g_T</span>
is <span class="mono">‖v_a‖²</span> away from the walls and at most <span class="mono">A + B|T|</span> (<code>norm_kvec_sq</code>, <code>weyl_size</code>), so
<span class="mono">|ψ_j(a)|² ≤ C |Im s_j|</span> there (<code>local_weyl_table</code>, the local Weyl bound), and on the band the amplified inequality holds with
<span class="mono">|h| ≥ (∫ φ)/8</span> (<code>tuned_lower</code>, <code>amplified_tuned</code>). Left: the count of Hecke returns.</p></div>
<div class="card" style="margin-top:14px"><h3>Dirac's equation on Penrose's twistor space</h3>
<p class="note" style="margin-top:0">Every function of the twistor, integrated over the light directions through a point, is a massless field of every spin, and each component solves the
wave equation; Dirac's equation without mass for four components is the equation of one hand and its mirror image (<code>weyl_field</code>, <code>every_spin</code>, <code>dirac_iff</code>,
<code>dirac_of_twistor</code>). For Kerr's quadric the residue of <span class="mono">1/Φ</span> is the spinor <span class="mono">(1, Y₁)/(r − i a cos θ)</span> along the hole's light, and its first
component is the hole's potential, <span class="mono">g_tt + 1</span> (<code>kerr_spinor</code>, <code>kerr_potential_is_spinor</code>). Twistors are the spinors with no twistor part in their derivative,
and Dirac's operator reads off their light direction (<code>twistorEq_iff</code>, <code>diracPart_twistor</code>). A rotor is the direction of a spinor: the energy of two rotors is the square of the bracket
of their spinors, the turns are <span class="mono">SU(2)</span> at the half angle, and a hole's two light directions are two rotors, <span class="mono">s₁ · s₂ = −1 + 2a² sin²θ/(r² + a²)</span>, opposite
exactly when it does not spin (<code>dotR_rotorOf</code>, <code>gam_comm</code>, <code>kerr_two_rotors</code>, <code>kerr_opposite_iff</code>); glued on a sheet by <span class="mono">|⟨ψ, ψ′⟩|²</span>, which does
not see the phase, spinors are the rotor model and have its gap at every coupling (<code>dotR_hopf</code>, <code>spinor_sheet_gap</code>). Flat space throughout.</p></div>
<div class="card" style="margin-top:14px"><h3>Mertens' residues, light at level 167, and cleaning again</h3>
<p class="note" style="margin-top:0">The Hilbert–Pólya weights are residues: <span class="mono">x^s/(sζ(s))</span> has residue <span class="mono">x^ρ/(ρ ζ′(ρ))</span> at a simple zero and <span class="mono">−2</span> at
<span class="mono">0</span>, and on every finite rectangle the contour integral is their sum (<code>residue_rho</code>, <code>residue_zero</code>, <code>rect_explicit</code>). Read with the tree's
<span class="mono">1/ζ(s) = s∫M(t)t^{−s−1}dt</span>: if <span class="mono">|M(x)| ≤ A√x</span> then <span class="mono">1/|ρ ζ′(ρ)| ≤ A</span> and the zeros are simple, and the normalised metric is bounded below; read backwards, every
zero's wave survives, and <span class="mono">M(x)</span> is not <span class="mono">o(√x)</span> (<code>inv_norm_rho_deriv_le</code>, <code>hpForm_lower_of_weakMertens</code>, <code>mertens_omega_of_zero</code>,
<code>mertens_not_littleO</code>). The equation of the thesis's chapter 6, <span class="mono">β = 137 + Tr[B(β − B)⁻¹] + 1/240</span> at level 167, says the inverse coupling is a bare value plus the mean
number of steps of walkers who pay the coupling at every step; it has one solution, <span class="mono">137.036032 &lt; β &lt; 137.036033</span>, which is not the measured <span class="mono">137.035999177(21)</span>
(with the last term from matter’s filled sea on the roots of E₈ in place of <span class="mono">1/240</span>, <span class="mono">1/α = 137.0359991494…</span> is derived: <a href="runaway.html">chapter 6</a>),
and every <span class="mono">β &gt; 3</span> is the dressed value of exactly one bare value (<code>steps_is_mean</code>, <code>light_at_167</code>, <code>not_measured</code>, <code>every_coupling</code>). Averaging the
links and cleaning them again never adds jitter (<code>avg_closer</code>, <code>clean_again</code>); computed, not proved, the bite of two turns after cleaning is 0.04 to 0.05 of the twist at every side and coupling
measured.</p></div>
<div class="stl" data-names="gr38_typeE8 gr38_lattice gr47_typeE6 gr48_elliptic_E7 gr39_elliptic_E8 lisi_tri_eq_rot2 glue_root_counts ladder_periodic ladder_det_mod6 weyl_field every_spin dirac_iff kerr_spinor kerr_potential_is_spinor twistorEq_iff kerr_two_rotors kerr_opposite_iff spinor_sheet_gap residue_rho rect_explicit inv_norm_rho_deriv_le mertens_not_littleO light_at_167 not_measured every_coupling clean_again"></div>
</section>

<section id="statements"><h2>Statements</h2>
<div class="card"><div class="ctl"><input id="stq" type="search" placeholder="Filter by name or words…" style="flex:1;min-width:220px;font:13px var(--sans);padding:5px 8px;border:1px solid var(--line);border-radius:6px;background:var(--soft);color:var(--ink)">
<label><input type="checkbox" id="stcited" checked> only the theorems named on this page</label></div>
<p class="note" id="stnote"></p>
<div style="overflow-x:auto"><table class="st" id="sttab"></table></div></div></section>
<footer class="note" style="margin:20px 0">Generated by <code>scripts/dec25view.py</code> from the Lean source, its <code>#print axioms</code> output
(<code>dag/viewer/dec25.axioms.out</code>) and Sage. Numbers drawn in the browser are computed from the definitions: pictures, not receipts.</footer>
</main>
<script>
const D = __DATA__;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
const code = s => esc(s).replace(/\*\*([^*]+)\*\*/g, '<b>$1</b>').replace(/`([^`]+)`/g, '<code>$1</code>');
const STD = ['propext', 'Classical.choice', 'Quot.sound'];
const BY = {}; D.thms.forEach(t => (BY[t.s] = BY[t.s] || []).push(t));
const NS = 'http://www.w3.org/2000/svg';
function el(tag, at, parent) { const e = document.createElementNS(NS, tag); for (const k in at) e.setAttribute(k, at[k]); if (parent) parent.appendChild(e); return e; }
function txt(parent, x, y, s, cls, anchor) { const t = el('text', {x, y, class: cls || 'lab', 'text-anchor': anchor || 'start'}, parent); t.textContent = s; return t; }
const tip = $('tip');
function hover(node, html) {
  node.addEventListener('mousemove', e => { tip.innerHTML = typeof html === 'function' ? html() : html; tip.style.display = 'block';
    const w = tip.offsetWidth, h = tip.offsetHeight; let x = e.clientX + 14, y = e.clientY + 14;
    if (x + w > innerWidth - 8) x = e.clientX - w - 14; if (y + h > innerHeight - 8) y = e.clientY - h - 14; tip.style.left = x + 'px'; tip.style.top = y + 'px'; });
  node.addEventListener('mouseleave', () => tip.style.display = 'none');
}
function stat(t) {
  if (!t) return '<span class="bad">not found</span>';
  if (!t.ax) return '<span class="bad">no axiom line</span>';
  return t.ax.every(a => STD.includes(a)) ? '<span class="ok">✓ standard axioms</span>' : '<span class="bad">' + esc(t.ax.join(', ')) + '</span>';
}
function thm(s) { const t = (BY[s] || [])[0]; return t ? `<code>${esc(t.n)}</code> ${stat(t)}` + (t.d ? '<br>' + code(t.d) : '') : '<code>' + esc(s) + '</code>'; }

/* ---------- the gap's range ---------- */
(function () {
  const sv = $('rangesvg'), X0 = 330, X1 = 960, BMAX = 0.5, X = b => X0 + (X1 - X0) * Math.min(b, BMAX) / BMAX;
  const rows = [
    {t: 'SU(2): one ratio at every side', a: 0, b: 2 / 5, c: 1, L: ['uniformGap_two_fifths', 'two_fifths_hasRatio'], tag: '2/5'},
    {t: 'SU(2): the last doubling', a: 1 / 14, b: 2 / 5, c: 1, L: ['last_doubling'], tag: '1/14 to 2/5'},
    {t: 'SU(N): one ratio at every side', a: 0, b: 1 / 14, c: 1, L: ['uniformGap_fourteenth'], tag: '1/14'},
    {t: 'SU(2): the one-box inequality', a: 0, b: 1 / 8, c: 1, L: ['smallBox_two_eighth'], tag: '1/8'},
    {t: 'SU(N): the one-box inequality', a: 0, b: 1 / 14, c: 1, L: ['smallBox_fourteenth'], tag: '1/14'},
    {t: 'SU(N), magnetic coupling ≤ e^{−4β}/512', a: 0, b: 9, c: 2, L: ['wilsonSplit_hasRatio'], tag: 'every β'},
    {t: 'SU(2), blocked weight: gap, area laws', a: 0, b: 9, c: 2, L: ['mk_uniformGapW', 'blocked_flux_area', 'blocked_charges'], tag: 'every β'},
  ];
  const ax = el('g', {class: 'ax'}, sv);
  [0, 0.1, 0.2, 0.3, 0.4, 0.5].forEach(b => { el('line', {x1: X(b), x2: X(b), y1: 20, y2: 300}, ax); txt(ax, X(b), 318, b.toFixed(1), 'tk', 'middle'); });
  txt(sv, X1, 14, 'β →', 'lab2', 'end');
  el('line', {x1: X(1 / 8), x2: X(1 / 8), y1: 20, y2: 300, class: 'ref'}, sv);
  txt(sv, X(1 / 8) + 4, 32, 'link by link: 1/8', 'lab2');
  rows.forEach((r, i) => {
    const y = 46 + i * 38, g = el('g', {class: 'cell'}, sv);
    txt(g, X0 - 12, y + 15, r.t, 'lab', 'end');
    const x1 = X(r.a), x2 = r.b > BMAX ? X1 : X(r.b), w = Math.max(x2 - x1, 3);
    el('rect', {x: x1, y: y + 2, width: w, height: 20, rx: 4, fill: r.c === 1 ? 'var(--s1)' : 'var(--s2)'}, g);
    el('rect', {x: X0 - 320, y: y - 4, width: X1 - X0 + 330, height: 32, fill: 'transparent'}, g);
    if (r.b > BMAX) txt(g, x2 - 8, y + 16, '→ every β', 'lab', 'end').setAttribute('style', 'fill:#fff');
    else txt(g, x2 + 6, y + 16, r.tag, 'lab2');
    hover(g, () => '<b>' + esc(r.t) + '</b><br>' + r.L.map(thm).join('<br><br>'));
  });
})();
(function () {
  const sv = $('budgetsvg'), X0 = 40, X1 = 560, X = v => X0 + (X1 - X0) * v, dt = 0.1395, ds = 0.18;
  const ax = el('g', {class: 'ax'}, sv);
  [0, 0.25, 0.5, 0.75, 1].forEach(v => { el('line', {x1: X(v), x2: X(v), y1: 30, y2: 100}, ax); txt(ax, X(v), 118, v, 'tk', 'middle'); });
  const a = 2 * dt, b = 4 * ds;
  const g1 = el('g', {class: 'cell'}, sv), g2 = el('g', {class: 'cell'}, sv);
  el('rect', {x: X(0), y: 44, width: X(a) - X(0) - 1, height: 24, rx: 4, fill: 'var(--s1)'}, g1);
  el('rect', {x: X(a) + 1, y: 44, width: X(a + b) - X(a) - 1, height: 24, rx: 4, fill: 'var(--s2)'}, g2);
  txt(g1, (X(0) + X(a)) / 2, 61, '0.279', 'lab', 'middle').setAttribute('style', 'fill:#fff');
  txt(g2, (X(a) + X(a + b)) / 2, 61, '0.720', 'lab', 'middle').setAttribute('style', 'fill:#fff');
  hover(g1, () => '<b>2 δt = 2 × 0.1395 = 0.279</b><br>' + thm('loss_time'));
  hover(g2, () => '<b>4 δs = 4 × 0.18 = 0.72</b><br>' + thm('loss_space'));
  el('line', {x1: X(1), x2: X(1), y1: 30, y2: 100, class: 'ref'}, sv);
  txt(sv, X(1), 24, 'budget 1: sum 0.999', 'lab2', 'end');
  txt(sv, X0, 142, 'one site: its 2 time and 4 space plaquettes, each charged as a unit (uniformGapW_of_slabLoss)', 'lab2');
})();

/* ---------- the block flow, computed from the definition ---------- */
const M = 400, J = 60, TH = Array.from({length: M + 1}, (_, i) => Math.PI * i / M);
function chi(j, i) { const t = TH[i]; return i === 0 ? j + 1 : i === M ? (j % 2 ? -(j + 1) : j + 1) : Math.sin((j + 1) * t) / Math.sin(t); }
function blockFlow(beta, K) {
  let w = TH.map(t => Math.exp(-beta * (1 - Math.cos(t)))); const out = [];
  for (let k = 0; k <= K; k++) {
    const mx = Math.max(...w), mn = Math.min(...w); out.push(mn / mx);
    const w4 = w.map(x => Math.pow(x / mx, 4)), cf = [];
    for (let j = 0; j < J; j++) { let s = 0; for (let i = 0; i <= M; i++) s += (i === 0 || i === M ? 0.5 : 1) * w4[i] * Math.sin((j + 1) * TH[i]) * Math.sin(TH[i]); cf.push(s * 2 / M / (j + 1)); }
    const a = cf.map((c, j) => (j + 1) * Math.pow(c / cf[0], 4));
    w = TH.map((_, i) => { let s = 0; for (let j = 0; j < J; j++) s += a[j] * chi(j, i); return Math.max(s, 1e-300); });
  }
  return out;
}
function drawFlow() {
  const beta = +$('beta').value, y = +$('yy').value; $('betaout').textContent = beta.toFixed(1); $('yout').textContent = y.toFixed(2);
  const K = Math.ceil(4 * beta) + 4, r = blockFlow(beta, K), sv = $('flowsvg'); sv.innerHTML = '';
  const X0 = 56, X1 = 620, Y0 = 290, Y1 = 20, X = k => X0 + (X1 - X0) * k / K, Y = v => Y0 - (Y0 - Y1) * v;
  const ax = el('g', {class: 'ax'}, sv);
  [0, 0.25, 0.5, 0.75, 1].forEach(v => { el('line', {x1: X0, x2: X1, y1: Y(v), y2: Y(v)}, ax); txt(ax, X0 - 8, Y(v) + 4, v, 'tk', 'end'); });
  for (let k = 0; k <= K; k += Math.max(1, Math.round(K / 10))) txt(ax, X(k), Y0 + 18, k, 'tk', 'middle');
  txt(sv, (X0 + X1) / 2, Y0 + 36, 'doublings k', 'lab2', 'middle');
  const tEnt = 13 / 15, tArea = 1 - y / 1152;
  [[tEnt, 'criterion of the gap: 13/15'], [tArea, 'area law y^{L²}: 1 − y/1152']].forEach(([v, s], i) => {
    el('line', {x1: X0, x2: X1, y1: Y(v), y2: Y(v), class: 'ref'}, sv); txt(sv, X0 + 6, Y(v) + (i ? -6 : 14), s, 'lab2'); });
  el('path', {d: r.map((v, k) => (k ? 'L' : 'M') + X(k) + ' ' + Y(v)).join(''), stroke: 'var(--s1)', 'stroke-width': 2, fill: 'none', 'stroke-linejoin': 'round'}, sv);
  r.forEach((v, k) => { const g = el('g', {}, sv); el('circle', {cx: X(k), cy: Y(v), r: 4, fill: 'var(--s1)', stroke: 'var(--panel)', 'stroke-width': 2}, g);
    el('circle', {cx: X(k), cy: Y(v), r: 10, fill: 'transparent'}, g); hover(g, `after ${k} doubling${k === 1 ? '' : 's'}: least/largest = <b>${v.toPrecision(5)}</b>`); });
  const kE = r.findIndex(v => v > tEnt), kA = r.findIndex(v => v >= tArea);
  $('flowkv').innerHTML = `<span>gap of the coarse theory from</span><b>${kE < 0 ? '—' : kE + ' doublings'}</b><span>area law with y = ${y.toFixed(2)} from</span><b>${kA < 0 ? '—' : kA + ' doublings'}</b><span>4β − 1</span><b>${(4 * beta - 1).toFixed(1)}</b><span>the spacing grows by</span><b>2^${kA < 0 ? '?' : kA}</b>`;
}
['beta', 'yy'].forEach(id => $(id).addEventListener('input', drawFlow));

/* ---------- two charges ---------- */
function drawCharges() {
  const L = +$('cl').value; const cr = $('cr'); cr.max = L - 1; if (+cr.value > L - 1) cr.value = L - 1; const R = +cr.value, y = +$('cy').value;
  const sv = $('chargesvg'); sv.innerHTML = ''; const S = 380 / L, O = 20, A = Math.min(R, L - R) * L;
  for (let i = 0; i <= L; i++) { el('line', {x1: O + i * S, x2: O + i * S, y1: O, y2: O + L * S, stroke: 'var(--grid)'}, sv); el('line', {y1: O + i * S, y2: O + i * S, x1: O, x2: O + L * S, stroke: 'var(--grid)'}, sv); }
  const x1 = Math.floor(L / 4), x2 = (x1 + R) % L;
  if (R <= L - R) el('rect', {x: O + x1 * S, y: O, width: R * S, height: L * S, fill: 'var(--s3)', 'fill-opacity': 0.3}, sv);
  else { el('rect', {x: O + x2 * S, y: O, width: (L - x2) * S, height: L * S, fill: 'var(--s3)', 'fill-opacity': 0.3}, sv); el('rect', {x: O, y: O, width: x1 * S, height: L * S, fill: 'var(--s3)', 'fill-opacity': 0.3}, sv); }
  [x1, x2].forEach(x => el('line', {x1: O + x * S, x2: O + x * S, y1: O, y2: O + L * S, stroke: 'var(--s1)', 'stroke-width': 3}, sv));
  el('rect', {x: O, y: O, width: L * S, height: L * S, fill: 'none', stroke: 'var(--line)'}, sv);
  $('chargekv').innerHTML = `<span>side L, distance R</span><b>${L}, ${R}</b><span>least area of a spanning sheet</span><b>min(R, L − R) · L = ${A}</b><span>bound on the pair's average</span><b>y^${A} = ${Math.pow(y, A).toExponential(3)}</b><span>energy per unit of distance, at least</span><b>−log y = ${(-Math.log(y)).toFixed(3)}</b>`;
}
['cl', 'cr', 'cy'].forEach(id => $(id).addEventListener('input', drawCharges));

/* ---------- a curve's zeta ---------- */
function weier(a) { const [a1, a2, a3, a4, a6] = a, t = (c, s) => c === 0 ? '' : (c > 0 ? ' + ' : ' − ') + (Math.abs(c) === 1 && s ? '' : Math.abs(c)) + s;
  return 'y²' + t(a1, 'xy') + t(a3, 'y') + ' = x³' + t(a2, 'x²') + t(a4, 'x') + t(a6, ''); }
const sel = $('curvesel'); D.sage.curves.forEach((c, i) => { const o = document.createElement('option'); o.value = i; o.textContent = `${c.label}, rank ${c.rank}`; sel.appendChild(o); });
function drawCurve() {
  const c = D.sage.curves[+sel.value]; $('curveeq').textContent = `${weier(c.a)}, conductor ${c.N}`;
  const sv = $('curvesvg'); sv.innerHTML = ''; const X0 = 50, X1 = 620, Y0 = 400, Y1 = 16, X = x => X0 + (X1 - X0) * x / 2.5, Y = t => Y0 - (Y0 - Y1) * t / 30;
  const ax = el('g', {class: 'ax'}, sv);
  [0, 10, 20, 30].forEach(t => { el('line', {x1: X0, x2: X1, y1: Y(t), y2: Y(t)}, ax); txt(ax, X0 - 8, Y(t) + 4, t, 'tk', 'end'); });
  [0, 0.5, 1, 1.5, 2, 2.5].forEach(x => txt(ax, X(x), Y0 + 18, x, 'tk', 'middle'));
  txt(sv, X1, Y0 + 30, 'Re s', 'lab2', 'end'); txt(sv, X0 + 4, Y1 + 12, 'Im s', 'lab2');
  [[0.5, 'H⁰: ζ(s)'], [1, 'H¹: L(E, s)'], [1.5, 'H²: ζ(s − 1)']].forEach(([x, s]) => { el('line', {x1: X(x), x2: X(x), y1: Y0, y2: Y1, class: 'ref'}, sv); txt(sv, X(x) + 4, Y1 + 28, s, 'lab2'); });
  const rk = c.zeros.filter(t => Math.abs(t) < 1e-6).length;
  const zero = (x, t, why) => { const g = el('g', {}, sv); el('circle', {cx: X(x), cy: Y(t), r: 5, fill: 'var(--s1)', stroke: 'var(--panel)', 'stroke-width': 2}, g); el('circle', {cx: X(x), cy: Y(t), r: 11, fill: 'transparent'}, g); hover(g, why); };
  const pole = (x, t, ord, why) => { const g = el('g', {}, sv), s = 6; el('path', {d: `M${X(x) - s} ${Y(t) - s}L${X(x) + s} ${Y(t) + s}M${X(x) - s} ${Y(t) + s}L${X(x) + s} ${Y(t) - s}`, stroke: 'var(--s2)', 'stroke-width': 2.5, 'stroke-linecap': 'round'}, g);
    if (ord > 1) txt(g, X(x) + 9, Y(t) - 6, 'order ' + ord, 'lab'); el('circle', {cx: X(x), cy: Y(t), r: 12, fill: 'transparent'}, g); hover(g, why); };
  D.sage.zeta.forEach(t => { zero(0.5, t, `zero at ½ + ${t.toFixed(4)}i: a zero of ζ(s)<br>${thm('zeros_on_lines')}`); zero(1.5, t, `zero at 3/2 + ${t.toFixed(4)}i: a zero of ζ(s − 1)<br>${thm('zeros_on_lines')}`); });
  c.zeros.filter(t => t > 1e-6).forEach(t => pole(1, t, 1, `pole at 1 + ${t.toFixed(4)}i: a zero of L(E, s)<br>${thm('poles_on_line')}`));
  pole(1, 0, rk + 1, `pole at s = 1 of order ${rk} + 1: the pole of ζ(s) and the zeros of L(E, s); Sage's rank ${c.rank}<br>${thm('pole_one')}`);
  pole(2, 0, 1, `simple pole at s = 2, the pole of ζ(s − 1)<br>${thm('pole_two')}`);
  const rows = ['<tr><th>p</th><th>a_p</th>' + ['', '²', '³', '⁴', '⁵'].map(e => `<th>#E(𝔽<sub>p${e}</sub>)</th>`).join('') + '<th></th></tr>'];
  Object.keys(c.cnt).forEach(p => { const P = +p, ap = c.ap[p]; const pw = [2, ap]; for (let n = 2; n <= 5; n++) pw.push(ap * pw[n - 1] - P * pw[n - 2]);
    let ok = true; const cells = c.cnt[p].map((v, i) => { const f = Math.pow(P, i + 1) + 1 - pw[i + 1]; if (f !== v) ok = false; return `<td class="mono">${v}</td>`; });
    rows.push(`<tr><td>${P}</td><td>${ap}</td>${cells.join('')}<td>${ok ? '<span class="ok" title="every count is pⁿ + 1 − αⁿ − βⁿ">✓</span>' : '<span class="bad">differs</span>'}</td></tr>`); });
  $('counttab').innerHTML = rows.join('');
}
sel.addEventListener('change', drawCurve);

/* ---------- congruent numbers ---------- */
function isprime(n) { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; }
function sqfree(n) { for (let d = 2; d * d <= n; d++) if (n % (d * d) === 0) return false; return true; }
function cstatus(n) {
  if (n % 8 === 5 || n % 8 === 6 || n % 8 === 7) return ['yes', 'n ≡ ' + n % 8 + ' mod 8', 'isCongruent_of_mod_eight'];
  if (n === 1) return ['no', 'Fermat', 'not_isCongruent_one']; if (n === 2) return ['no', '2', 'not_isCongruent_two'];
  if (n === 3) return ['no', '3', 'not_isCongruent_three']; if (n === 10) return ['no', '10', 'not_isCongruent_ten'];
  if (isprime(n) && n % 8 === 3) return ['no', 'a prime ≡ 3 mod 8', 'not_isCongruent_prime'];
  if (n % 2 === 0 && isprime(n / 2) && (n / 2) % 8 === 5) return ['no', '2p, p ≡ 5 mod 8', 'not_isCongruent_two_mul_prime'];
  for (let p = 3; p * p <= n; p++) if (n % p === 0 && isprime(p) && isprime(n / p) && p !== n / p && p % 8 === 3 && (n / p) % 8 === 3) return ['no', 'pq, p, q ≡ 3 mod 8', 'not_isCongruent_mul_primes'];
  return ['open', '', 'tunnellVanishing_iff_classes'];
}
function rep(t, c, m) { let k = 0; const B = Math.floor(Math.sqrt(m)); for (let x = -B; x <= B; x++) { const r0 = m - x * x; if (r0 < 0) continue; const By = Math.floor(Math.sqrt(r0 / t));
  for (let y = -By; y <= By; y++) { const r = r0 - t * y * y; if (r < 0) continue; if (r % c) continue; const z2 = r / c, z = Math.round(Math.sqrt(z2)); if (z * z === z2) k += z === 0 ? 1 : 2; } } return k; }
function tunnell(n) { if (n % 2) { const a = rep(2, 8, n), b = rep(2, 32, n); return [a === 2 * b, `x² + 2y² + 8z² = ${n}: ${a}; x² + 2y² + 32z² = ${n}: ${b}`]; }
  const m = n / 2, a = rep(4, 8, m), b = rep(4, 32, m); return [a === 2 * b, `x² + 4y² + 8z² = ${m}: ${a}; x² + 4y² + 32z² = ${m}: ${b}`]; }
function drawCongruent() {
  const N = +$('cmax').value, ns = []; for (let n = 1; n <= N; n++) if (sqfree(n)) ns.push(n);
  const cols = 25, S = 38, rowsN = Math.ceil(ns.length / cols), sv = $('cgrid'); sv.setAttribute('viewBox', `0 0 ${cols * S + 4} ${rowsN * S + 4}`); sv.innerHTML = '';
  const tally = {}; for (let r = 1; r < 8; r++) tally[r] = {yes: 0, no: 0, oy: 0, on: 0};
  ns.forEach((n, i) => { const [st, why, th] = cstatus(n), [tc, cnt] = tunnell(n), x = (i % cols) * S + 2, y = Math.floor(i / cols) * S + 2, g = el('g', {class: 'cell'}, sv);
    const T = tally[n % 8]; if (st === 'yes') T.yes++; else if (st === 'no') T.no++; else if (tc) T.oy++; else T.on++;
    if (st === 'open') { el('rect', {x: x + 1, y: y + 1, width: S - 4, height: S - 4, rx: 4, fill: 'none', stroke: 'var(--edge)', 'stroke-width': 1.5}, g);
      el('circle', {cx: x + S - 9, cy: y + 8, r: 4, fill: tc ? 'var(--s1)' : 'var(--s2)'}, g); txt(g, x + S / 2 - 1, y + S / 2 + 5, n, 'lab', 'middle'); }
    else { el('rect', {x: x + 1, y: y + 1, width: S - 4, height: S - 4, rx: 4, fill: st === 'yes' ? 'var(--s1)' : 'var(--s2)'}, g);
      txt(g, x + S / 2 - 1, y + S / 2 + 5, n, 'lab', 'middle').setAttribute('style', 'fill:#fff'); }
    hover(g, () => `<b>n = ${n}</b>, ${n % 8} mod 8<br>${st === 'yes' ? 'congruent, a theorem (' + why + ')' : st === 'no' ? 'not congruent, a theorem (' + why + ')' : 'open in Lean'}<br><span class="mono">${cnt}</span><br>Tunnell's count: ${tc ? 'congruent' : 'not congruent'}<br><br>${thm(th)}`); });
  const rows = ['<tr><th>n mod 8</th><th>congruent, a theorem</th><th>not congruent, a theorem</th><th>open: Tunnell says congruent</th><th>open: Tunnell says not</th></tr>'];
  [1, 2, 3, 5, 6, 7].forEach(r => { const T = tally[r]; rows.push(`<tr><td>${r}</td><td>${T.yes}</td><td>${T.no}</td><td>${T.oy}</td><td>${T.on}</td></tr>`); });
  $('ctab').innerHTML = rows.join('');
  const dec = ns.filter(n => cstatus(n)[0] !== 'open').length; $('csum').textContent = `${ns.length} squarefree n; ${dec} decided by a theorem, ${ns.length - dec} open`;
}
$('cmax').addEventListener('change', drawCongruent);

/* ---------- cyclotomic ---------- */
function gcd(a, b) { while (b) [a, b] = [b, a % b]; return a; }
const PHI = {}; function phi(d, q) { const key = d + ',' + q; if (PHI[key] !== undefined) return PHI[key]; let v = BigInt(q) ** BigInt(d) - 1n;
  for (let e = 1; e < d; e++) if (d % e === 0) v /= phi(e, q); return PHI[key] = v; }
function drawCyclo() {
  const k = +$('ck').value, q = Math.max(2, Math.min(997, Math.round(+$('cq').value || 2))); $('ckout').textContent = k + '/2';
  const sv = $('cyclosvg'); sv.innerHTML = ''; const X0 = 50, X1 = 620, Y0 = 270, Y1 = 14, X = t => X0 + (X1 - X0) * t / Math.PI, Y = v => (Y0 + Y1) / 2 - (Y0 - Y1) / 2 * v / (k + 1);
  const ax = el('g', {class: 'ax'}, sv); el('line', {x1: X0, x2: X1, y1: Y(0), y2: Y(0)}, ax); el('line', {x1: X0, x2: X0, y1: Y1, y2: Y0}, ax);
  txt(ax, X0 - 6, Y(k + 1) + 4, k + 1, 'tk', 'end'); txt(ax, X0 - 6, Y(-(k + 1)) + 4, -(k + 1), 'tk', 'end'); txt(ax, X0 - 6, Y(0) + 4, 0, 'tk', 'end');
  [[0, '0'], [Math.PI / 2, 'π/2'], [Math.PI, 'π']].forEach(([t, s]) => txt(ax, X(t), Y0 + 18, s, 'tk', 'middle')); txt(sv, X1 - 24, Y0 + 18, 'θ', 'lab2', 'end');
  const pts = []; for (let i = 0; i <= 600; i++) { const t = Math.PI * i / 600; let s = 0; for (let j = 0; j <= k; j++) s += Math.cos((k - 2 * j) * t); pts.push([X(t), Y(s)]); }
  el('path', {d: pts.map((p, i) => (i ? 'L' : 'M') + p[0].toFixed(1) + ' ' + p[1].toFixed(1)).join(''), stroke: 'var(--s1)', 'stroke-width': 2, fill: 'none'}, sv);
  for (let m = 1; m <= k; m++) { const t = Math.PI * m / (k + 1), d = (k + 1) / gcd(m, k + 1), g = el('g', {}, sv);
    el('circle', {cx: X(t), cy: Y(0), r: 4, fill: 'var(--s1)', stroke: 'var(--panel)', 'stroke-width': 2}, g); el('circle', {cx: X(t), cy: Y(0), r: 10, fill: 'transparent'}, g);
    if (k <= 12) txt(g, X(t), Y(0) - 10, 'd=' + d, 'lab2', 'middle');
    hover(g, `θ = ${m}π/${k + 1}: e^{2iθ} is a primitive ${d}-th root of unity, and Φ_${d} vanishes there<br>${thm('su2Char_eq_zero_iff')}`); }
  const ds = []; for (let d = 2; d <= k + 1; d++) if ((k + 1) % d === 0) ds.push(d);
  let tot = 0n; for (let j = 0; j <= k; j++) tot += BigInt(q) ** BigInt(j); let prod = 1n; ds.forEach(d => prod *= phi(d, q));
  $('cyclokv').innerHTML = `1 + ${q} + … + ${q}^${k} = ${tot}<br>= ${ds.map(d => `Φ_${d}(${q})`).join(' · ')}<br>= ${ds.map(d => phi(d, q).toString()).join(' · ')}` + (prod === tot ? ' <span class="ok">✓</span>' : ' <span class="bad">≠</span>') +
    `<br><span class="muted">√${q}^${k} · boostChar(${k}, ½ log ${q}) is this number; su2Char(${k}, θ) has the ${k} zeros drawn.</span>`;
}
['ck', 'cq'].forEach(id => $(id).addEventListener('input', drawCyclo));

/* ---------- codes ---------- */
(function () {
  const sv = $('codesvg'), X0 = 150, X1 = 900, T = 196560, X = v => X0 + (X1 - X0) * v / T, ax = el('g', {class: 'ax'}, sv);
  [0, 50000, 100000, 150000, T].forEach(v => { el('line', {x1: X(v), x2: X(v), y1: 10, y2: 318}, ax); txt(ax, X(v), 334, v === T ? '196560' : (v / 1000) + 'K', 'tk', 'middle'); });
  D.codes.forEach((nm, i) => { const y = 14 + i * 34, a4 = D.a4[i], a8 = D.a8[i], segs = [[2256, 'var(--edge)', 'frame ±2eᵢ and the code: 2256'], [1024 * a4, 'var(--s1)', `1024 × A₄ = 1024 × ${a4} = ${1024 * a4}`], [256 * a8, 'var(--s2)', `256 × A₈ = 256 × ${a8} = ${256 * a8}`]];
    txt(sv, X0 - 10, y + 15, nm, 'lab', 'end'); let x = 0;
    segs.forEach(([v, c, s]) => { if (!v) return; const g = el('g', {class: 'cell'}, sv); el('rect', {x: X(x) + (x ? 1 : 0), y, width: Math.max(X(x + v) - X(x) - (x ? 2 : 1), 1), height: 22, rx: 3, fill: c}, g);
      hover(g, `<b>${esc(nm)}</b>: A₄ = ${a4}, A₈ = ${a8}<br>${s}<br>2256 + 1024 A₄ + 256 A₈ = ${2256 + 1024 * a4 + 256 * a8}<br><br>${thm('kissingNumber_eq_code')}`); x += v; });
    txt(sv, X(T) + 8, y + 15, `A₄ ${a4}, A₈ ${a8}`, 'lab2'); });
  el('line', {x1: X(T), x2: X(T), y1: 6, y2: 318, class: 'ref'}, sv);
})();

/* ---------- abc steps ---------- */
(function () {
  const S = [['the triple, with its ideals', 'exists_triple_small'], ['the factors, OpenAI\u2019s group_powers on ideals', 'exists_factors_ideal'],
    ['coordinates in an integral basis 1, ω', 'exists_frame'], ['the bounds at the one infinite place', 'place_S_le'],
    ['the saving, with ideals in place of elements', 'saves_of_idealDivisors'], ['the cheap replacements', 'exists_replacement'], ['the dimensions', 'frame_fits'], ['assembled: NFProbesOnePlace 201', 'probesOnePlace_201']];
  $('abcsteps').innerHTML = S.map(([w, s]) => { const t = (BY[s] || [])[0]; return `<li>${esc(w)}<br><code>${esc(t ? t.n : s)}</code> ${stat(t)}</li>`; }).join('');
})();

(function () {
  $('penrosekv').innerHTML = ['epochPoint_crossover', 'curveL_one_eq_zero_iff_infinite', 'flat_epochs', 'kerr_theorem', 'complex_distance', 'inflation_is_ladder', 'golden_prime'].map(s => { const t = (BY[s] || [])[0];
    return `<div style="margin:3px 0"><code>${esc(t ? t.n : s)}</code> ${stat(t)}</div>`; }).join('');
  $('abcmain').innerHTML = ['uniformImpl', 'logMaxCondition_2', 'integralPoints_le_of_abc', 'integralPoints_le_order_bsd'].map(s => { const t = (BY[s] || [])[0];
    return `<div style="margin:4px 0"><code>${esc(t ? t.n : s)}</code> ${stat(t)}</div>`; }).join('');
})();
function drawGauss() {
  const P = +$('gmax').value, sv = $('gausssvg'); sv.innerHTML = ''; const C = 210, R = 180;
  el('circle', {cx: C, cy: C, r: R, fill: 'none', stroke: 'var(--grid)', 'stroke-width': 1}, sv);
  el('line', {x1: C - R - 10, x2: C + R + 10, y1: C, y2: C, stroke: 'var(--grid)'}, sv); el('line', {y1: C - R - 10, y2: C + R + 10, x1: C, x2: C, stroke: 'var(--grid)'}, sv);
  txt(sv, C + R + 4, C - 4, 'Re', 'lab2'); txt(sv, C + 4, C - R - 4, 'Im', 'lab2');
  let n = 0, ok = 0;
  for (let p = 5; p <= P; p += 4) { if (!isprime(p)) continue;
    let A = 0, B = 0; for (let b = 1; b * b < p; b++) { const a2 = p - b * b, a = Math.round(Math.sqrt(a2)); if (a * a === a2 && a % 2 === 1) { A = a; B = b; break; } }
    if (((2 * A - p - 1) % 8 + 8) % 8 !== 0) A = -A;
    let cnt = 1; if (p <= 5000) { const sq = new Uint8Array(p); for (let y = 0; y < p; y++) sq[(y * y) % p] = 1; for (let x = 0; x < p; x++) { const r = ((x * x % p) * x - x + p * p) % p; cnt += r === 0 ? 1 : (sq[r] ? 2 : 0); } }
    const a = p + 1 - cnt; n++; if (a === 2 * A) ok++;
    [B, -B].forEach(bb => { const g = el('g', {}, sv), x = C + R * A / Math.sqrt(p), y = C - R * bb / Math.sqrt(p);
      el('circle', {cx: x, cy: y, r: 4, fill: 'var(--s1)', stroke: 'var(--panel)', 'stroke-width': 1.5}, g); el('circle', {cx: x, cy: y, r: 9, fill: 'transparent'}, g);
      hover(g, `p = ${p} = ${A}² + ${bb}²<br>π = ${A} ${bb < 0 ? '−' : '+'} ${Math.abs(bb)}i, a = 2A = ${2 * A}<br>#E(𝔽_p) counted here: ${cnt}, so a = ${a} ${a === 2 * A ? '<span class="ok">✓</span>' : '<span class="bad">≠</span>'}`); }); }
  $('gsum').textContent = `${n} primes p ≡ 1 mod 4`;
  $('gausskv').innerHTML = `<span>primes drawn</span><b>${n}</b><span>trace = 2A, A from the rule, against the count</span><b>${ok} of ${n}</b>`;
}
$('gmax').addEventListener('change', drawGauss);

/* ---------- the batch's statement lists, the Lehmer bounds, the associahedron ---------- */
document.querySelectorAll('.stl').forEach(d => { d.innerHTML = d.dataset.names.split(' ').map(s => { const t = (BY[s] || [])[0];
  return `<div style="margin:2px 0" title="${esc(t ? t.d : '')}"><code>${esc(t ? t.n : s)}</code> ${stat(t)}</div>`; }).join(''); d.style.columns = '2 340px'; d.style.fontSize = '13px'; });
(function () {
  const L = D.thms.filter(t => /^lehmer_lt_\d+$/.test(t.s)).map(t => ({t, N: +t.s.slice(10)})).sort((a, b) => a.N - b.N);
  const seen = new Set(), rows = L.filter(r => !seen.has(r.N) && seen.add(r.N));
  const sv = $('lehmersvg'), X0 = 230, X1 = 820, lo = 6, hi = 15, X = v => X0 + (X1 - X0) * (Math.log10(v) - lo) / (hi - lo), ax = el('g', {class: 'ax'}, sv);
  for (let e = lo; e <= hi; e++) { el('line', {x1: X(10 ** e), x2: X(10 ** e), y1: 8, y2: 34 * rows.length + 10}, ax); txt(ax, X(10 ** e), 34 * rows.length + 26, '10^' + e, 'tk', 'middle'); }
  rows.forEach((r, i) => { const y = 12 + i * 34, g = el('g', {class: 'cell'}, sv); txt(g, X0 - 10, y + 15, r.t.m.split('.').pop(), 'lab', 'end');
    el('rect', {x: X0, y, width: X(r.N) - X0, height: 20, rx: 4, fill: 'var(--s1)'}, g); txt(g, X(r.N) + 6, y + 15, r.N.toLocaleString('en'), 'lab2');
    hover(g, `<b>τ(p) ≠ 0 for every prime p &lt; ${r.N.toLocaleString('en')}</b><br>${thm(r.t.s)}`); });
  sv.setAttribute('viewBox', `0 0 1000 ${34 * rows.length + 36}`);
})();
function binom(n, k) { if (k < 0 || k > n) return 0; let r = 1; for (let i = 1; i <= k; i++) r = r * (n - k + i) / i; return Math.round(r); }
function facesSum(n, q) { let s = 0; for (let k = 0; k <= n; k++) s += binom(n, k) * binom(n + k + 2, k) / (k + 1) * Math.pow(q - 1, n - k); return s; }
function stMoment(n, q) { const M = 4000; let s = 0; for (let i = 0; i <= M; i++) { const th = Math.PI * i / M, w = (i === 0 || i === M) ? 1 : (i % 2 ? 4 : 2);
  s += w * Math.pow(q + 1 - 2 * Math.sqrt(q) * Math.cos(th), n) * Math.sin(th) ** 2; } return s * Math.PI / M / 3 * 2 / Math.PI; }
function drawAssoc() {
  const q = Math.max(0, +$('aq').value || 0), rows = ['<tr><th>n</th><th>faces of the (n+3)-gon</th><th>Σ (q − 1)^dim</th><th>Sato–Tate moment</th><th></th></tr>'];
  for (let n = 1; n <= 8; n++) { let nf = 0; for (let k = 0; k <= n; k++) nf += binom(n, k) * binom(n + k + 2, k) / (k + 1); const a = facesSum(n, q), b = stMoment(n, q);
    rows.push(`<tr><td>${n}</td><td>${Math.round(nf)}</td><td class="mono">${a.toPrecision(10)}</td><td class="mono">${b.toPrecision(10)}</td><td>${Math.abs(a - b) <= 1e-7 * Math.max(1, Math.abs(a)) ? '<span class="ok">✓</span>' : '<span class="bad">differs</span>'}</td></tr>`); }
  $('assoctab').innerHTML = rows.join('');
}
function hurwitz(p) { const out = []; const B = Math.floor(Math.sqrt(p)) + 1;
  for (let a = -2 * B; a <= 2 * B; a++) for (let b = -2 * B; b <= 2 * B; b++) for (let c = -2 * B; c <= 2 * B; c++) for (let d = -2 * B; d <= 2 * B; d++) {
    const par = ((a % 2) + 2) % 2; if ([b, c, d].some(x => ((x % 2) + 2) % 2 !== par)) continue;   // all integers (doubled even) or all halves (doubled odd)
    if (a * a + b * b + c * c + d * d === 4 * p) out.push([a / 2, b / 2, c / 2, d / 2]); }
  return out; }
function drawHur() {
  const p = +$('hp').value, H = hurwitz(p), rows = [`<tr><th>n</th><th>Σ N(x − 1)ⁿ over ${H.length} quaternions</th><th>24(p + 1) · faces' sum</th><th>difference / 24</th></tr>`];
  for (let n = 1; n <= 6; n++) { let s = 0; H.forEach(([a, b, c, d]) => { s += Math.pow((a - 1) ** 2 + b * b + c * c + d * d, n); }); const f = 24 * (p + 1) * facesSum(n, p), df = (s - f) / 24;
    rows.push(`<tr><td>${n}</td><td class="mono">${s}</td><td class="mono">${Math.round(f)}</td><td class="mono">${Math.round(df)}${n <= 5 ? (Math.round(df) === 0 ? ' <span class="ok">✓</span>' : ' <span class="bad">≠ 0</span>') : ' = a(p)'}</td></tr>`); }
  $('hurtab').innerHTML = rows.join('');
}
$('aq').addEventListener('input', drawAssoc); $('hp').addEventListener('change', drawHur); drawAssoc(); drawHur();

/* ---------- the complex time of a spinning hole ---------- */
function drawCT() {
  const a = +$('ctspin').value, M = 1, sq = Math.sqrt(M * M - a * a), rp = M + sq, kap = sq / (2 * M * rp), Om = a / (2 * M * rp);
  const Ps = 2 * Math.PI / Om, Ph = 2 * Math.PI / kap, P = [4 * Math.PI * rp * a / M, 4 * Math.PI * rp * sq / M];
  const sv = $('ctsvg'); sv.innerHTML = ''; const C = [40, 380], R = Math.max(Math.hypot(P[0], P[1]), Math.min(Ps, Ph)) * 1.25, sc = 330 / R, X = x => C[0] + x * sc, Y = y => C[1] - y * sc;
  el('line', {x1: X(0), x2: X(R), y1: Y(0), y2: Y(0), stroke: 'var(--grid)'}, sv); el('line', {x1: X(0), x2: X(0), y1: Y(0), y2: Y(R), stroke: 'var(--grid)'}, sv);
  txt(sv, X(R), Y(0) + 16, 'real time', 'lab2', 'end'); txt(sv, X(0) + 6, Y(R) + 4, 'imaginary time', 'lab2');
  for (let m = 0; m * Ps <= R; m++) for (let k = 0; k * Ph <= R; k++) el('circle', {cx: X(m * Ps), cy: Y(k * Ph), r: 3.5, fill: 'var(--edge)'}, sv);
  if (Ps <= R) txt(sv, X(Ps), Y(0) + 16, '2π/Ω', 'lab2', 'middle');
  if (Ph <= R) txt(sv, X(0) - 6, Y(Ph) + 4, '2π/κ', 'lab2', 'end');
  el('line', {x1: X(0), y1: Y(0), x2: X(P[0]), y2: Y(P[1]), stroke: 'var(--s2)', 'stroke-width': 2.5}, sv);
  el('circle', {cx: X(P[0]), cy: Y(P[1]), r: 5, fill: 'var(--s2)', stroke: 'var(--panel)', 'stroke-width': 2}, sv);
  txt(sv, Math.min(X(P[0]) + 8, 300), Y(P[1]) - 8, '4πr₊(a/M + i√(M²−a²)/M)', 'lab');
  $('ctout').textContent = a.toFixed(2);
  $('ctkv').innerHTML = `<span>Ω, κ (M = 1)</span><b>${Om.toFixed(4)}, ${kap.toFixed(4)}</b><span>τ = iΩ/κ</span><b>${(Om / kap).toFixed(4)} i</b>` +
    `<span>angle of the complex period</span><b>${(Math.atan2(P[1], P[0]) * 180 / Math.PI).toFixed(1)}° from real time</b><span>its length, 4πr₊</span><b>${Math.hypot(P[0], P[1]).toFixed(3)} = ${(4 * Math.PI * rp).toFixed(3)}</b>` +
    `<span>the rates are equal (τ = i) at</span><b>a/M = 1/√2 = 0.7071</b>`;
}
$('ctspin').addEventListener('input', drawCT); drawCT();

/* ---------- the two horizons on the modular axis ---------- */
function legendreLam(y) {
  const q = Math.exp(-Math.PI * y); let t2 = 0, t3 = 1;
  for (let n = 0; n < 80; n++) { t2 += 2 * Math.pow(q, (n + 0.5) * (n + 0.5)); if (n > 0) t3 += 2 * Math.pow(q, n * n); }
  return Math.pow(t2 / t3, 4);
}
const jLeg = m => 256 * Math.pow(m * m - m + 1, 3) / (m * m * (m - 1) * (m - 1));
function drawHorizons() {
  const r = +$('hzspin').value, M = 1, a = r; $('hzout').textContent = r.toFixed(3);
  const sv = $('hzsvg'); sv.innerHTML = ''; const S = 95, O = [230, 435], X = x => O[0] + S * x, Y = y => O[1] - S * y;
  el('line', {x1: X(-2.3), x2: X(2.3), y1: Y(0), y2: Y(0), stroke: 'var(--grid)'}, sv);
  el('line', {x1: X(0), x2: X(0), y1: Y(0), y2: Y(4.5), stroke: 'var(--s1)', 'stroke-width': 2}, sv);
  el('path', {d: `M ${X(-1)} ${Y(0)} A ${S} ${S} 0 0 1 ${X(1)} ${Y(0)}`, fill: 'none', stroke: 'var(--s3)', 'stroke-width': 2}, sv);
  txt(sv, X(0) + 6, Y(4.45), 'Re z = 0', 'lab2'); txt(sv, X(1) + 4, Y(0) - 6, '|z| = 1', 'lab2');
  txt(sv, X(-2.25), Y(0) - 6, 'the upper half-plane', 'lab2');
  el('circle', {cx: X(0), cy: Y(1), r: 3, fill: 'var(--ink)'}, sv); txt(sv, X(0) + 8, Y(1) + 4, 'i', 'lab');
  let kv = '';
  if (a < M) {
    const D = Math.sqrt(M * M - a * a), yp = (M + D) / a, ym = (M - D) / a, tl = M / a, tr = D / a;
    el('path', {d: `M ${X(0.08)} ${Y(yp)} Q ${X(1.1)} ${Y((yp + ym) / 2)} ${X(0.08)} ${Y(ym)}`, fill: 'none', stroke: 'var(--muted)', 'stroke-dasharray': '5 4', 'stroke-width': 1.3}, sv);
    txt(sv, X(0.62) + 6, Y((yp + ym) / 2) + 4, 'S: τ ↦ −1/τ', 'lab2');
    [[tl, '2πT_L'], [tr, '2πT_R']].forEach(([y, s]) => { el('circle', {cx: X(0), cy: Y(y), r: 4.5, fill: 'var(--panel)', stroke: 'var(--muted)', 'stroke-width': 1.5}, sv); txt(sv, X(0) - 10, Y(y) + 4, s, 'lab2', 'end'); });
    [[yp, 'outer horizon i r₊/a'], [ym, 'inner horizon i r₋/a']].forEach(([y, s]) => { el('circle', {cx: X(0), cy: Y(y), r: 6, fill: 'var(--s2)', stroke: 'var(--panel)', 'stroke-width': 2}, sv); txt(sv, X(0) - 12, Y(y) - 8, s, 'lab', 'end'); });
    const lp = legendreLam(yp), lm = legendreLam(ym), N = yp * yp;
    kv += `<span>i r₊/a, i r₋/a</span><b>${yp.toFixed(4)} i, ${ym.toFixed(4)} i (product ${(yp * ym).toFixed(6)})</b>` +
      `<span>ratio of the areas N = r₊/r₋</span><b>${N.toFixed(4)}; Fricke's fixed point i/√N = ${(1 / Math.sqrt(N)).toFixed(4)} i</b>` +
      `<span>2πT_L, 2πT_R</span><b>${tl.toFixed(4)}, ${tr.toFixed(4)} = (sum, difference)/2 of the two</b>` +
      `<span>λ at the two horizons</span><b>${lp.toFixed(6)} + ${lm.toFixed(6)} = ${(lp + lm).toFixed(6)}</b>` +
      `<span>j at the two horizons</span><b>${jLeg(lp).toPrecision(7)}, ${jLeg(lm).toPrecision(7)}</b>`;
    const q = +$('hzq').value;
    if (q && Math.abs(r - 2 * Math.sqrt(q) / (q + 1)) < 1e-9) {
      const n = (q - 1) / 2, w = 1 / Math.sqrt(q);
      kv += `<span>the hole of q = ${q}: M = (q + 1)/4, a = √q/2</span><b>horizons i√q = ${Math.sqrt(q).toFixed(4)} i and i/√q = ${w.toFixed(4)} i, N = ${q}</b>` +
        (q % 2 ? `<span>q = 2n + 1, n = ${n}: 2πT_R, 2πT_L</span><b>${n}·(1/√q) = ${(n * w).toFixed(4)}, ${n + 1}·(1/√q) = ${((n + 1) * w).toFixed(4)}</b>` : '');
    }
  } else {
    const c = M / a, s = Math.sqrt(Math.max(0, 1 - c * c));
    [[s, 1], [-s, -1]].forEach(([x]) => el('circle', {cx: X(x), cy: Y(c), r: 6, fill: 'var(--s2)', stroke: 'var(--panel)', 'stroke-width': 2}, sv));
    txt(sv, X(s) + 10, Y(c) - 8, 'no horizon: both points on |z| = 1', 'lab');
    kv += `<span>the roots of z² − i(2M/a)z − 1</span><b>±${s.toFixed(4)} + ${c.toFixed(4)} i, |z| = ${Math.hypot(s, c).toFixed(6)}</b>` +
      `<span>for the wave of value λ_p at p: λ_p/(2√p) = M/a</span><b>${c.toFixed(4)} = cos θ, θ = ${(Math.acos(Math.min(1, c)) * 180 / Math.PI).toFixed(2)}°: within Ramanujan's bound</b>`;
  }
  $('hzkv').innerHTML = kv;
  let k2 = '';
  if (a < M) {
    const D = Math.sqrt(M * M - a * a), rp = M + D, rm = M - D, heat = 2 * D / rp, spin = (a / rp) ** 2;
    let lo = 0.02, hi = 40; for (let i = 0; i < 80; i++) { const mid = Math.sqrt(lo * hi); if (legendreLam(mid) > (a / M) ** 2) lo = mid; else hi = mid; }
    const y = Math.sqrt(lo * hi), th3 = yy => { const q = Math.exp(-Math.PI * yy); let s = 1; for (let n = 1; n < 80; n++) s += 2 * Math.pow(q, n * n); return s; };
    let x = M, g = D; for (let i = 0; i < 30; i++) { const ax = (x + g) / 2; g = Math.sqrt(x * g); x = ax; }
    k2 = `<span>4Mκ₊ + (2MΩ₊)²</span><b>${heat.toFixed(5)} + ${spin.toFixed(5)} = ${(heat + spin).toFixed(6)}; A₋/A₊ = ${(rm / rp).toFixed(5)}</b>` +
      `<span>distance from i r₊/a to i</span><b>${Math.log(rp / a).toFixed(5)}: cosh = ${Math.cosh(Math.log(rp / a)).toFixed(5)} = M/a, sinh = ${Math.sinh(Math.log(rp / a)).toFixed(5)} = 2πT_R</b>` +
      `<span>the two horizons apart by</span><b>${Math.log(rp / rm).toFixed(5)} = log(A₊/A₋)</b>` +
      `<span>the hole's time iy, λ(y) = (a/M)²</span><b>y = ${y.toFixed(6)}; λ(2y) = ${legendreLam(2 * y).toFixed(6)} against (r₋/r₊)² = ${((rm / rp) ** 2).toFixed(6)}</b>` +
      `<span>its size: M/θ₃(iy)², and the AGM of M and D</span><b>${(M / th3(y) ** 2).toFixed(6)}, ${x.toFixed(6)}</b>`;
  } else {
    const c = M / a, s = Math.sqrt(Math.max(0, 1 - c * c));
    k2 = `<span>past full spin: cosh of the distance from the point to i</span><b>${(1 + (s * s + (c - 1) ** 2) / (2 * c)).toFixed(6)} = a/M = ${(a / M).toFixed(6)}</b>`;
  }
  $('hz2kv').innerHTML = k2;
  let g2 = '';
  if (a < M) {
    const D = Math.sqrt(M * M - a * a), rp = M + D, N = 4000;
    const simp = f => { let s = 0; for (let i = 0; i <= N; i++) { const th = Math.PI * i / N; s += (i === 0 || i === N ? 1 : (i % 2 ? 4 : 2)) * f(th); } return s * Math.PI / N / 3; };
    const ergo = simp(th => 1 / Math.sqrt(M * M - a * a * Math.cos(th) ** 2)), irr = simp(th => rp / (rp * rp + a * a * Math.cos(th) ** 2));
    let lo = 0.02, hi = 40; for (let i = 0; i < 80; i++) { const mid = Math.sqrt(lo * hi); if (legendreLam(mid) > (a / M) ** 2) lo = mid; else hi = mid; }
    g2 = `<span>∫₀^π dθ/(r_E − M) on the ergosurface</span><b>${ergo.toFixed(6)} = π/agm(D, M) = ${(Math.PI / agm(D, M)).toFixed(6)}</b>` +
      `<span>the time: agm(D, M)/agm(a, M)</span><b>${(agm(D, M) / agm(a, M)).toFixed(6)}, against y from λ: ${Math.sqrt(lo * hi).toFixed(6)}</b>` +
      `<span>Re ∫₀^π dθ/(r₊ − i a cos θ)</span><b>${irr.toFixed(6)} = π/(2M_irr) = ${(Math.PI / Math.sqrt(rp * rp + a * a)).toFixed(6)}</b>`;
  } else g2 = '<span>past full spin</span><b>no ergosurface integral of this kind</b>';
  $('gmkv').innerHTML = g2;
}
function agm(x, y) { for (let i = 0; i < 40; i++) { const m = (x + y) / 2; y = Math.sqrt(x * y); x = m; } return x; }
function drawAeon() {
  const K = +$('aeK').value, N = 4000; $('aeKout').textContent = K.toFixed(2);
  let s = 0; for (let i = 0; i <= N; i++) { const x = i / N; s += (i === 0 || i === N ? 1 : (i % 2 ? 4 : 2)) / Math.sqrt(x ** 4 - K * x * x + 1); } const life = 2 * s / N / 3;
  let e = 0; for (let i = 0; i <= N; i++) { const th = Math.PI * i / N; e += (i === 0 || i === N ? 1 : (i % 2 ? 4 : 2)) / Math.sqrt(4 - (2 + K) * Math.cos(th) ** 2); } const ergo = e * Math.PI / N / 3;
  $('aekv').innerHTML = `<span>the aeon a′² = a⁴ − Ka² + 1 lasts ∫₀^∞ da/√(a⁴ − Ka² + 1)</span><b>${life.toFixed(6)}</b>` +
    `<span>π/agm(2, √(2 − K))</span><b>${(Math.PI / agm(2, Math.sqrt(2 - K))).toFixed(6)}</b>` +
    `<span>the ergosurface integral of the hole (2, √(2 + K))</span><b>${ergo.toFixed(6)}</b>` +
    `<span>that hole's spin over mass</span><b>${(Math.sqrt(2 + K) / 2).toFixed(4)}${Math.abs(K) < 0.005 ? ': the flat aeon is the hole at the time 1, M² = 2a²' : ''}</b>`;
}
$('aeK').addEventListener('input', drawAeon);
$('hzspin').addEventListener('input', () => { $('hzq').value = ''; drawHorizons(); });
$('hzq').addEventListener('change', () => { const q = +$('hzq').value; if (q) $('hzspin').value = 2 * Math.sqrt(q) / (q + 1); drawHorizons(); });
$('hzspin').value = 2 * Math.sqrt(5) / 6; drawHorizons(); drawAeon();

/* ---------- one link at weak coupling ---------- */
function fullFloor(b) { if (b <= 64) return '—'; const m = 1 - 8 / Math.sqrt(b); return (m ** 3 / (36 + 27 * m + 6 * m / b)).toFixed(5) + (b >= 256 ? ' ≥ 1/400' : ''); }
function meanPlaq(b) {
  const N = 4000; let num = 0, den = 0;
  for (let i = 0; i <= N; i++) { const t = Math.PI * i / N, c = Math.cos(t), w = (i === 0 || i === N ? 1 : (i % 2 ? 4 : 2)) * Math.sin(t) ** 2 * Math.exp(b * (c - 1)); num += w * c; den += w; }
  return num / den;
}
(function () {
  const sv = $('gluesvg'), X0 = 56, X1 = 560, Y0 = 290, Y1 = 20, B0 = 0.5, B1 = 1000, YM = 2.4;
  const X = b => X0 + (X1 - X0) * Math.log(b / B0) / Math.log(B1 / B0), Y = v => Y0 - (Y0 - Y1) * Math.min(v, YM) / YM;
  const bs = Array.from({length: 161}, (_, i) => B0 * Math.pow(B1 / B0, i / 160)), ms = bs.map(meanPlaq);
  const two = ms.map(m => [2 * m * m, 6 * m - 4 * m * m]), link = bs.map((b, i) => [4 * ms[i] / (6 * ms[i] + 2 / b), 2 / 3 + 15 / b]);
  const ax = el('g', {class: 'ax'}, sv);
  [0, 0.5, 1, 1.5, 2].forEach(v => { el('line', {x1: X0, x2: X1, y1: Y(v), y2: Y(v)}, ax); txt(ax, X0 - 8, Y(v) + 4, v, 'tk', 'end'); });
  [0.5, 1, 3, 10, 30, 100, 300, 1000].forEach(b => { el('line', {x1: X(b), x2: X(b), y1: Y0, y2: Y0 + 5}, ax); txt(ax, X(b), Y0 + 18, b, 'tk', 'middle'); });
  txt(sv, X1, Y0 + 34, 'Wilson coupling β (log scale) →', 'lab2', 'end'); txt(sv, X0 - 40, Y1 - 6, 'drop of the twist cost', 'lab2');
  const band = (L, col) => {
    const up = L.map((v, i) => `${X(bs[i])},${Y(v[1])}`).join(' '), lo = L.map((v, i) => `${X(bs[i])},${Y(v[0])}`).reverse().join(' ');
    el('polygon', {points: up + ' ' + lo, fill: col, 'fill-opacity': 0.16, stroke: 'none'}, sv);
    el('polyline', {points: L.map((v, i) => `${X(bs[i])},${Y(v[0])}`).join(' '), fill: 'none', stroke: col, 'stroke-width': 2}, sv);
    el('polyline', {points: L.map((v, i) => `${X(bs[i])},${Y(v[1])}`).join(' '), fill: 'none', stroke: col, 'stroke-width': 2}, sv);
  };
  band(two, 'var(--s1)'); band(link, 'var(--s3)');
  const u1 = bs.map((b, i) => [b, 64 / b]).filter(([b, v]) => v <= YM);
  el('polyline', {points: u1.map(([b, v]) => `${X(b)},${Y(v)}`).join(' '), fill: 'none', stroke: 'var(--s2)', 'stroke-width': 2}, sv);
  [[2, '→ 2'], [2 / 3, '→ 2/3'], [0, '→ 0 (U(1))']].forEach(([v, s]) => txt(sv, X1 + 8, Y(v) + 4, s, 'lab'));
  el('line', {x1: X0, x2: X1, y1: Y(2 / 3), y2: Y(2 / 3), class: 'ref'}, sv);
  const cross = el('line', {x1: 0, x2: 0, y1: Y1, y2: Y0, stroke: 'var(--muted)', 'stroke-width': 1, visibility: 'hidden'}, sv);
  const hit = el('rect', {x: X0, y: Y1, width: X1 - X0, height: Y0 - Y1, fill: 'transparent'}, sv);
  let cur = 10;
  hit.addEventListener('mousemove', e => { const pt = sv.createSVGPoint(); pt.x = e.clientX; pt.y = e.clientY; const q = pt.matrixTransform(sv.getScreenCTM().inverse());
    cur = B0 * Math.pow(B1 / B0, (q.x - X0) / (X1 - X0)); cross.setAttribute('x1', q.x); cross.setAttribute('x2', q.x); cross.setAttribute('visibility', 'visible'); });
  hit.addEventListener('mouseleave', () => cross.setAttribute('visibility', 'hidden'));
  hover(hit, () => { const m = meanPlaq(cur);
    return `<b>β = ${cur.toFixed(2)}</b>, mean plaquette m = ${m.toFixed(5)}<br>SU(2), two plaquettes: ${(2 * m * m).toFixed(4)} ≤ drop ≤ ${(6 * m - 4 * m * m).toFixed(4)}` +
      `<br>SU(2), a link in 4D: ${(4 * m / (6 * m + 2 / cur)).toFixed(4)} ≤ drop ≤ ${(2 / 3 + 15 / cur).toFixed(4)}<br>U(1), two plaquettes: drop ≤ ${(64 / cur).toFixed(4)}`; });
  let bad = 0; bs.forEach((b, i) => { if (ms[i] < 1 - 3 / (2 * b) - 1e-9 || ms[i] > 1 + 1e-12) bad++; });
  const rows = [3, 4, 16, 64, 256, 1000].map(b => { const m = meanPlaq(b);
    return `<tr><td class="mono">${b}</td><td class="mono">${m.toFixed(5)}</td><td class="mono">${(2 * m * m).toFixed(4)} – ${(6 * m - 4 * m * m).toFixed(4)}</td><td class="mono">${(4 * m / (6 * m + 2 / b)).toFixed(4)}</td><td class="mono">${(64 / b).toFixed(4)}</td><td class="mono">${fullFloor(b)}</td></tr>`; });
  $('gluetab').innerHTML = '<tr><th>β</th><th>m(β)</th><th>SU(2), two plaquettes</th><th>SU(2), 4D link, floor</th><th>U(1) ceiling</th><th>full 4D lattice, floor</th></tr>' + rows.join('') +
    `<tr><td colspan="6" class="note">check: 1 − 3/(2β) ≤ m(β) ≤ 1 at all ${bs.length} couplings drawn (<code>meanPlaq_ge</code>): ${bad ? '<span class="bad">' + bad + ' failures</span>' : '<span class="ok">✓</span>'}; at β = 3 the 4D floor is above ½ (<code>half_le_linkDrop4</code>)</td></tr>`;
})();

/* ---------- the squeeze of one Gowdy wave ---------- */
function modePump(w, T, h) {
  const f = (t, s) => { const W = w * Math.exp(-t), W2 = W * W; return [s[2], s[3], -W2 * s[0], -W2 * s[1]]; };
  let s = [1 / Math.sqrt(2 * w), 0, 0, -w / Math.sqrt(2 * w)]; const ts = [0], ps = [1], ss = [s.slice()], n = Math.round(T / h);
  for (let i = 0; i < n; i++) {
    const t = i * h, k1 = f(t, s), k2 = f(t + h / 2, s.map((x, j) => x + h / 2 * k1[j])), k3 = f(t + h / 2, s.map((x, j) => x + h / 2 * k2[j])), k4 = f(t + h, s.map((x, j) => x + h * k3[j]));
    s = s.map((x, j) => x + h / 6 * (k1[j] + 2 * k2[j] + 2 * k3[j] + k4[j]));
    if ((i + 1) % 10 === 0) { const tt = (i + 1) * h, W = w * Math.exp(-tt); ts.push(tt); ps.push((s[2] ** 2 + s[3] ** 2 + W * W * (s[0] ** 2 + s[1] ** 2)) / W); ss.push(s.slice()); }
  }
  return [ts, ps, ss];
}
function drawSqueeze() {
  const u = +$('sqw').value, w = 0.02 * Math.pow(150, u); $('sqout').textContent = w.toFixed(3);
  const T = 5, [ts, ps, ss] = modePump(w, T, 0.001), sv = $('sqsvg'); sv.innerHTML = '';
  const X0 = 56, X1 = 600, Y0 = 290, Y1 = 30, VM = Math.cosh(T) * 1.1, X = t => X0 + (X1 - X0) * t / T, Y = v => Y0 - (Y0 - Y1) * Math.log(Math.max(v, 1)) / Math.log(VM);
  const ax = el('g', {class: 'ax'}, sv);
  [1, 2, 5, 10, 20, 50].forEach(v => { el('line', {x1: X0, x2: X1, y1: Y(v), y2: Y(v)}, ax); txt(ax, X0 - 8, Y(v) + 4, v, 'tk', 'end'); });
  [0, 1, 2, 3, 4, 5].forEach(t => { el('line', {x1: X(t), x2: X(t), y1: Y0, y2: Y0 + 5}, ax); txt(ax, X(t), Y0 + 18, t, 'tk', 'middle'); });
  [2, 3, 5, 7, 11, 23, 47, 97].forEach(Q => { const t = Math.log(Q); el('line', {x1: X(t), x2: X(t), y1: Y1 - 5, y2: Y1}, ax); txt(ax, X(t), Y1 - 9, Q, 'tk', 'middle'); });
  txt(sv, X1, Y0 + 34, 'time t →', 'lab2', 'end'); txt(sv, X1 + 4, Y1 - 9, 'Q = eᵗ', 'lab2'); txt(sv, X0 - 40, 14, '1 + 2·occ (log scale)', 'lab2');
  const grid = Array.from({length: 201}, (_, i) => T * i / 200);
  el('polyline', {points: grid.map(t => `${X(t)},${Y(Math.cosh(t))}`).join(' '), class: 'ref'}, sv);
  if (w < 1) el('polyline', {points: grid.map(t => `${X(t)},${Y((1 - w * w) * Math.cosh(t))}`).join(' '), fill: 'none', stroke: 'var(--muted)', 'stroke-width': 1.5, 'stroke-dasharray': '2 3'}, sv);
  el('polyline', {points: ts.map((t, i) => `${X(t)},${Y(ps[i])}`).join(' '), fill: 'none', stroke: 'var(--s1)', 'stroke-width': 2}, sv);
  txt(sv, X(T) - 4, Y(Math.cosh(T)) - 8, 'cosh t', 'lab2', 'end');
  let worst = 0, low = Infinity; ts.forEach((t, i) => { worst = Math.max(worst, ps[i] / Math.cosh(t)); if (w < 1) low = Math.min(low, ps[i] / ((1 - w * w) * Math.cosh(t))); });
  const P = ps[ps.length - 1], occ = (P - 1) / 2, Q = Math.exp(T), W = w * Math.exp(-T);
  const trace = (t, st) => { const Wt = w * Math.exp(-t); return Math.SQRT2 * (Math.sqrt(Wt) * st[0] - st[3] / Math.sqrt(Wt)); };
  let chain = 0; ts.forEach((t, i) => { const b = (trace(t, ss[i]) / 2) ** 2 - 1, o = (ps[i] - 1) / 2; if (b > o + 1e-6 || o > Math.sinh(t / 2) ** 2 + 1e-6) chain++; });
  const touches = [2, 3, 5, 7, 11, 13, 47, 97].map(p => { const x = Math.log(p) / 0.01, i = Math.floor(x), f = x - i, o = ((ps[i] - 1) / 2) * (1 - f) + ((ps[i + 1] - 1) / 2) * f; return `${p}: ${o.toFixed(4)} ≤ ${((p - 1) ** 2 / (4 * p)).toFixed(4)}`; }).join(', ');
  const trT = trace(T, ss[ss.length - 1]);
  $('sqkv').innerHTML = `<span>at t = 5 (Q = e⁵): occ</span><b>${occ.toFixed(4)} ≤ sinh²(t/2) = (Q − 1)²/(4Q) = ${(Math.sinh(T / 2) ** 2).toFixed(4)}</b>` +
    `<span>survival 1/‖α‖ = 1/√(1 + occ)</span><b>${(1 / Math.sqrt(1 + occ)).toFixed(4)} ≥ 2√Q/(Q + 1) = ${(2 * Math.sqrt(Q) / (Q + 1)).toFixed(4)}</b>` +
    `<span>flip ratio occ/(1 + occ)</span><b>${(occ / (1 + occ)).toFixed(4)} ≤ tanh²(t/2) = ${(Math.tanh(T / 2) ** 2).toFixed(4)}</b>` +
    `<span>heat W·occ</span><b>${(W * occ).toFixed(5)} ≤ (ω/4)(1 − e^{−t})² = ${(w / 4 * (1 - Math.exp(-T)) ** 2).toFixed(5)}</b>` +
    `<span>flips over one touch at p (t = log p)</span><b>${touches}</b>` +
    `<span>the bench at t = 5: (tr/2)² − 1, the boost of its trace</span><b>${((trT / 2) ** 2 - 1).toFixed(4)} ≤ occ ≤ sinh²(t/2); chain ${chain ? '<span class="bad">failed ' + chain + '</span>' : '<span class="ok">held at every step</span>'}</b>` +
    `<span>check over the run</span><b>${worst <= 1 + 1e-6 ? '<span class="ok">max (1 + 2occ)/cosh t = ' + worst.toFixed(6) + ' ≤ 1</span>' : '<span class="bad">' + worst + '</span>'}` +
    (w < 1 ? `; ${low >= 1 - 1e-6 ? '<span class="ok">floor (1 − ω²) cosh t held</span>' : '<span class="bad">floor failed</span>'}` : '') + ` (RK4, step 0.001)</b>`;
}
$('sqw').addEventListener('input', drawSqueeze); drawSqueeze();

/* ---------- Lehmer: the steps of Δ ---------- */
(function () {
  const N = 100, c = Array(N).fill(0n); c[0] = 1n;
  for (let n = 1; n < N; n++) for (let r = 0; r < 24; r++) for (let k = N - 1; k >= n; k--) c[k] -= c[k - n];
  const tau = m => c[m - 1], ps = []; for (let m = 2; m < N; m++) { let pr = true; for (let d = 2; d * d <= m; d++) if (m % d === 0) pr = false; if (pr) ps.push(m); }
  const known = tau(2) === -24n && tau(3) === 252n && tau(5) === 4830n && tau(7) === -16744n && tau(11) === 534612n;
  const sv = $('lturnsvg'), X0 = 70, X1 = 600, Y0 = 290, Y1 = 30, X = v => X0 + (X1 - X0) * (v + 2) / 4, Y = i => Y1 + (Y0 - Y1) * i / (ps.length - 1);
  const ax = el('g', {class: 'ax'}, sv);
  [-2, -1, 0, 1, 2].forEach(v => txt(ax, X(v), Y0 + 20, v, 'tk', 'middle'));
  txt(sv, X1, Y0 + 36, 'τ(p)/p^{11/2} →', 'lab2', 'end');
  [-2, 2].forEach(v => el('line', {x1: X(v), x2: X(v), y1: Y1 - 10, y2: Y0 + 6, stroke: 'var(--muted)', 'stroke-width': 1.5}, sv));
  el('line', {x1: X(0), x2: X(0), y1: Y1 - 10, y2: Y0 + 6, class: 'ref'}, sv);
  txt(sv, X(0), Y1 - 14, 'quarter turn: τ(p) = 0', 'lab2', 'middle');
  let d691 = 0, inband = 0, minAbs = 9, minP = 0;
  ps.forEach((p, i) => {
    const tp = tau(p), x = Number(tp) / Math.pow(p, 5.5), P = BigInt(p);
    if ((P ** 11n + 1n - tp) % 691n === 0n) d691++; if (Math.abs(x) <= 2) inband++; if (Math.abs(x) < minAbs) { minAbs = Math.abs(x); minP = p; }
    if (i % 3 === 0) txt(ax, X0 - 10, Y(i) + 4, p, 'tk', 'end');
    const g = el('g', {class: 'cell'}, sv);
    el('circle', {cx: X(x), cy: Y(i), r: 4.5, fill: 'var(--s1)', stroke: 'var(--panel)', 'stroke-width': 1.5}, g);
    el('rect', {x: X(x) - 8, y: Y(i) - 6, width: 16, height: 12, fill: 'transparent'}, g);
    hover(g, () => `<b>p = ${p}</b><br>τ(p) = ${tp}<br>trace τ(p)/p^{11/2} = ${x.toFixed(5)}<br>691 ∣ (p¹¹ + 1) − τ(p): ${(P ** 11n + 1n - tp) % 691n === 0n ? '✓' : '✗'}`);
  });
  txt(sv, X0 - 10, Y1 - 14, 'prime p', 'lab2', 'end');
  $('lturnchk').innerHTML = `τ(2), τ(3), τ(5), τ(7), τ(11) = −24, 252, 4830, −16744, 534612: ${known ? '<span class="ok">✓</span>' : '<span class="bad">✗</span>'}. ` +
    `All ${ps.length} primes below 100: in the band ${inband}/${ps.length}; 691 divides (p¹¹ + 1) − τ(p) at ${d691}/${ps.length}; the nearest to the centre is p = ${minP}, at ${minAbs.toFixed(4)}.`;
})();

/* ---------- Frobenius on the lenses ---------- */
function drawLens() {
  const p = +$('lp').value, md = x => ((x % p) + p) % p, pw = (b, e) => { let r = 1; b = md(b); while (e > 0) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; } return r; };
  const mul = (A, B) => [md(A[0] * B[0] + A[1] * B[2]), md(A[0] * B[1] + A[1] * B[3]), md(A[2] * B[0] + A[3] * B[2]), md(A[2] * B[1] + A[3] * B[3])];
  const rows = [];
  for (let t = 0; t <= 6; t++) {
    const D = md(t * t - 4), C = [md(t - 1), 1, md(t - 2), 1];
    let X = C.slice(), k = 1; while (!(X[0] === 1 && X[1] === 0 && X[2] === 0 && X[3] === 1) && k <= 2 * p + 2) { X = mul(X, C); k++; }
    if (D === 0) { rows.push(`<tr><td class="mono">${t}</td><td class="mono">${t * t - 4}</td><td colspan="4" class="note">p ∣ t² − 4: the corner is parabolic mod p, left out</td></tr>`); continue; }
    const leg = pw(D, (p - 1) / 2) === 1 ? 1 : -1, N = leg === 1 ? p - 1 : p + 1, ok = N % k === 0;
    rows.push(`<tr><td class="mono">${t}</td><td class="mono">${t * t - 4}</td><td class="mono">${leg > 0 ? '+1' : '−1'}</td><td class="mono">${k}</td>` +
      `<td class="mono">${k} ∣ ${N} ${ok ? '<span class="ok">✓</span>' : '<span class="bad">✗</span>'}</td><td>${leg > 0 ? 'scales' : 'turns'}</td></tr>`);
  }
  const basic = [0, 1, 3].every(t => md(t * t - 4) !== 0 && pw(md(t * t - 4), (p - 1) / 2) !== 1), r60 = p % 60, pred = r60 === 23 || r60 === 47;
  rows.push(p > 5 ? `<tr><td colspan="6" class="note">the corners with 0, 1, 3 triangles all turn: ${basic ? 'yes' : 'no'}; p ≡ ${r60} (mod 60), ${pred ? 'in' : 'not in'} {23, 47}: ` +
    `${basic === pred ? '<span class="ok">agrees with <code>three_inert_iff</code></span>' : '<span class="bad">disagrees</span>'}</td></tr>` : '');
  let f0 = 0, f1 = 1; const e = p === 5 ? 0 : (pw(5, (p - 1) / 2) === 1 ? p - 1 : p + 1); for (let i = 0; i < e; i++) { const f2 = (f0 + f1) % p; f0 = f1; f1 = f2; }
  $('lenstab').innerHTML = '<tr><th>t, triangles</th><th>t² − 4</th><th>Legendre symbol</th><th>order mod p</th><th>divides</th><th>the corner</th></tr>' + rows.join('') +
    (p === 5 ? '' : `<tr><td colspan="6" class="note">Lucas: F(${e}) ≡ ${f0} mod ${p}, so p ∣ F(p ${e === p - 1 ? '− 1' : '+ 1'}) (<code>fib_frob</code>)</td></tr>`);
}
$('lp').addEventListener('change', drawLens); drawLens();

/* ---------- the row of lenses ---------- */
let triSeed = 11;
function triRand() { triSeed = (triSeed * 16807) % 2147483647; return triSeed / 2147483647; }
function triangulate(n, zig) {
  const tris = [];
  if (zig) { let lo = 0, hi = n - 1, t = 0; while (hi - lo >= 2) { if (t % 2 === 0) { tris.push([lo, lo + 1, hi]); lo++; } else { tris.push([lo, hi - 1, hi]); hi--; } t++; } return tris; }
  (function split(v) { if (v.length < 3) return; if (v.length === 3) { tris.push(v); return; } const k = 1 + Math.floor(triRand() * (v.length - 2)); tris.push([v[0], v[k], v[v.length - 1]]); split(v.slice(0, k + 1)); split(v.slice(k)); })([...Array(n).keys()]);
  return tris;
}
let triCur = null;
function drawTri(fresh) {
  const n = +$('trin').value, zig = $('trizig').checked; $('trinout').textContent = n;
  if (fresh || !triCur || triCur.n !== n || triCur.zig !== zig) triCur = {n, zig, tris: triangulate(n, zig)};
  const tris = triCur.tris, c = Array(n).fill(0); tris.forEach(t => t.forEach(v => c[v]++));
  const sv = $('trisvg'); sv.innerHTML = ''; const P = j => [180 + 140 * Math.cos(2 * Math.PI * j / n - Math.PI / 2), 170 + 140 * Math.sin(2 * Math.PI * j / n - Math.PI / 2)];
  tris.forEach(t => el('polygon', {points: t.map(j => P(j).join(',')).join(' '), fill: 'var(--s1)', 'fill-opacity': 0.12, stroke: 'var(--s1)', 'stroke-width': 1.5}, sv));
  for (let j = 0; j < n; j++) { const [x, y] = P(j), [lx, ly] = [180 + 158 * Math.cos(2 * Math.PI * j / n - Math.PI / 2), 170 + 158 * Math.sin(2 * Math.PI * j / n - Math.PI / 2)];
    el('circle', {cx: x, cy: y, r: 3.5, fill: 'var(--ink)'}, sv); txt(sv, lx, ly + 4, c[j], 'lab', 'middle'); }
  let neg = 0, q = 0; for (let j = 0; j < n; j++) { q = j === 0 ? c[0] : c[j] - 1 / q; if (q === 0) q = 1e-300; if (q < 0) neg++; }
  const g = [1, c[0] + 1]; for (let j = 0; j + 2 < n; j++) g.push(c[j + 1] * g[j + 1] - g[j]); let wsum = 0; for (let k = 0; k + 1 < n; k++) wsum += 1 / (g[k] * g[k + 1]);
  let form = 0; for (let j = 0; j < n; j++) form += c[j] * g[j] * g[j]; for (let j = 0; j + 1 < n; j++) form -= 2 * g[j] * g[j + 1];
  let mx = 0; for (let i = 0; i < n; i++) { let a = 0, b = 1; for (let j = i + 1; j < n; j++) { mx = Math.max(mx, b); const nb = c[j] * b - a; a = b; b = nb; } }
  let f1 = 1, f2 = 1; for (let i = 3; i <= n - 1; i++) [f1, f2] = [f2, f1 + f2]; const F = n - 1 <= 2 ? 1 : f2;
  $('trikv').innerHTML = `<span>triangles at the vertices</span><b>${c.join(', ')}</b><span>negative squares of the row's form</span><b>${neg} ${neg === 1 ? '<span class="ok">✓ one</span>' : '<span class="bad">✗</span>'}</b>` +
    `<span>the ground ray g</span><b>${g.join(', ')}; ends ${g[0]}, ${g[n - 1]}</b><span>Σ 1/(g_k g_{k+1}), and the form at g</span><b>${wsum.toFixed(9)}, ${form}</b>` +
    `<span>largest Plücker coordinate against F(n − 1)</span><b>${mx} ≤ ${F} ${mx <= F ? '<span class="ok">✓</span>' : '<span class="bad">✗</span>'}${mx === F ? ', attained' : ''}</b>`;
}
$('trin').addEventListener('input', () => drawTri(true)); $('trizig').addEventListener('change', () => drawTri(true)); $('trinew').addEventListener('click', () => drawTri(true)); drawTri(true);

/* ---------- statements ---------- */
function drawStatements() {
  const q = $('stq').value.toLowerCase(), only = $('stcited').checked, C = new Set(D.cited); let mod = '', n = 0; const rows = ['<tr><th>statement</th><th>what it says</th><th>status</th></tr>'];
  D.thms.forEach(t => { if (only && !C.has(t.s)) return; if (q && !(t.n.toLowerCase().includes(q) || t.d.toLowerCase().includes(q))) return; n++;
    if (t.m !== mod) { mod = t.m; rows.push(`<tr><td colspan="3" class="muted" style="padding-top:12px"><a href="../../${esc(t.f)}">${esc(t.m)}</a></td></tr>`); }
    rows.push(`<tr><td><code>${esc(t.n)}</code></td><td>${code(t.d)}</td><td>${stat(t)}</td></tr>`); });
  $('sttab').innerHTML = rows.join('');
  const ok = D.thms.filter(t => t.ax && t.ax.every(a => STD.includes(a))).length;
  $('stnote').textContent = `${n} shown. ${D.thms.length} theorems in ${new Set(D.thms.map(t => t.m)).size} modules; ${ok} print only the three standard axioms, read from #print axioms.`;
}
$('stq').addEventListener('input', drawStatements); $('stcited').addEventListener('change', drawStatements);
drawFlow(); drawCharges(); drawCurve(); drawCongruent(); drawCyclo(); drawGauss(); drawStatements();
</script>
</body>
</html>
"""

if __name__ == '__main__':
    main()
