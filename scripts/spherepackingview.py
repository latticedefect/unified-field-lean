#!/usr/bin/env python3
"""scripts/spherepackingview.py — write dag/viewer/spherepacking.html: the sphere-packing proof in the tree, what it holds and how it joins the rest.

Tom 2026-12-30: "you should make a page in the viewer as well covering the sphere packing and whats in there and how it connects". The proof is Math Inc's
Lean (Viazovska in dimension 8; Cohn, Kumar, Miller, Radchenko and Viazovska in 24), ported into Vendor/Whole/Dec14/LeechLattice/SP. The joins are the
session's of 30 December: HermiteJoin (joins 430, 439, 442), LeechDesigns (join 460), EnergyLP (join 496) and KissingSlope (join 511 and the
dilation join after it).

Every picture is computed in the page from data read out of the Lean files on every run: the Golay generator `golayLeech` (the 196560 minimal vectors are
built from it in the browser), the port's LP polynomial `f24` and its constant Gegenbauer coefficient, and the port's table of Δ² coefficients. Each picture
carries a check. The frame and the axiom check are scripts/notepage.py; `--axioms` rewrites dag/viewer/spherepacking.axioms.out.
Run from the repo root with /usr/bin/python3 (standard library only)."""
import json, re
import notepage as N
import dec25view
from dec25view import need, src

# Every file of the port opens `namespace SPPort  -- PORT: …`; the shared parser (dec25view.theorems) reads a namespace line only without a trailing
# comment, so it drops the prefix and `#print axioms` would name another constant (the root `LinearProgrammingBound` is OpenAI's). Put it back here.
_theorems = dec25view.theorems


def _theorems_sp(files=None):
    out = _theorems(files)
    for x in out:
        if x['f'].startswith('Vendor/Whole/Dec14/LeechLattice/SP/') and not x['n'].startswith('SPPort.'):
            x['n'] = 'SPPort.' + x['n']
    return out


dec25view.theorems = _theorems_sp

SP, HJ, LD = 'Dec14/LeechLattice/SP/', 'Dec30/HermiteJoin/', 'Dec30/LeechDesigns/'
CITED = [
    (SP + 'CohnElkies/LPBound', ['LinearProgrammingBound']),
    (SP + 'CohnElkies/EqualityCaseVanishing', ['tight_forces_of_sub_re_eq_zero']),
    (SP + 'Dim8/MainTheorem', ['MainTheorem']),
    (SP + 'Dim24/MainTheorem', ['SpherePackingConstant_eq_leech_density']),
    (SP + 'Dim24/Uniqueness/Rigidity/Classify/CE/Rigidity', ['leech_unique_optimal_periodic']),
    (SP + 'Dim24/Uniqueness/BS81/KissingUniqueness', ['kissing_configuration_unique_24_bs81']),
    (SP + 'Dim24/Uniqueness/BS81/LP/Thm13Certificate', ['isDelsarteDual24_f24']),
    (SP + 'Dim24/Uniqueness/BS81/Thm14/Design/FromSharpness', ['design11_of_optimal']),
    ('Dec24/PackingJoins/Viazovska', ['spherePackingConstant_eight']), ('Dec24/PackingJoins/LeechOptimal', ['spherePackingConstant_twentyFour']),
    ('Dec24/PackingJoins/KissingEight', ['kissingNumber_eight']), ('Dec24/PackingJoins/KissingTwentyFour', ['kissingNumber_twentyFour']),
    ('Dec24/PackingJoins/DesignsGegenbauer', ['isDesign_iff_isDesignDelsarte', 'e8_isDesign_iff']),
    (HJ + 'Hermite', ['hermite_eight', 'hermite_twentyFour', 'min_two_iff_leech', 'optimal_centers_lattice']),
    (HJ + 'E8Unique', ['e8_even', 'e8_extremal_iff', 'twin_extremal_four', 'e8_coldest_iff']),
    (HJ + 'Twin', ['twin_gap_four', 'twin_gap_twelve', 'twin_extremal_twelve', 'twinZ_leech_crossing']),
    (HJ + 'Cold', ['leech_coldest_iff']), (HJ + 'Throat', ['leech_throat_cold_iff']),
    (HJ + 'MellinBridge', ['twinZ_e8_eq_E4', 'e8_spectrum', 'twinZ_e8_crossing', 'twinZ_e8_mellin_zeta']),
    ('Nov17/LeechLock', ['leech_identity']),
    (LD + 'IsoTheta', ['exists_isoForm']), (LD + 'Venkov', ['leech_harmonic_eq_zero', 'leech_harmonic_twelve']),
    (LD + 'MinShell', ['minF_eq_leechShortest']), (LD + 'Count', ['re_sum_minF', 're_sum_shell_two']),
    (LD + 'Design', ['kiss_gegenbauerDesign', 'minQ_isDesign_iff']),
    (LD + 'Lehmer', ['isIsoDesign_twelve_iff', 'heckeT_two_eq', 'sub_eq_smul_deltaSq', 'd2_eq_eigen', 'lehmerDeltaSq_iff_eigen', 'd2_eq_coeffDeltaSq',
                     'lehmerDeltaSq_lt_fifty', 'not_isIsoDesign_twelve_lt_fifty']),
    ('Dec29/DimensionVelocity/LehmerDesigns', ['lehmerTau_iff_no_design']),
    (LD + 'Lehmer', ['tauZ_zmod_two', 'odd_d2Z_iff', 'd2_two_mul_sq_ne_zero', 'not_isIsoDesign_twelve_two_mul_sq', 'd2Z_mod23', 'd2Z_golden_lt_fifty',
                     'hecke_two_poly_golden_mod23', 'brandt23_weight24_mod23']),
    (HJ + 'Genus', ['leech_twinZ_le_genus', 'twinZ_eq_leech_iff_isometric']),
    # every lattice, every potential (EnergyLP); compression and dilation (KissingSlope)
    ('Dec30/EnergyLP/Energy', ['energy_ge', 'pair_eq_of_energy_eq']),
    ('Dec30/EnergyLP/Universal', ['latEnergy_eq_of_sharp', 'riesz_eq_mixture', 'leech_energy_le', 'leech_energy_unique', 'leech_energy_mixture_le',
                                  'leech_energy_riesz_le', 'leech_epstein_le', 'latEnergy_gauss_eq_twinZ', 'twinZ_leech_le', 'twinZ_eq_leech_iff']),
    ('Dec30/KissingSlope/EulerPoisson', ['fourier_euler_apply', 'euler_poisson']),
    ('Dec30/KissingSlope/DilationCharge', ['covolume_eq_one_of_dual', 'dilation_charge_zero', 'fourier_gaussianS', 'quarter_law', 'e8_dual', 'quarter_law_e8',
                                           'quarter_law_leech', 'a_dilation_charge', 'aRadial_slope', 'slope_via_even_part', 'aRadial_slope_value',
                                           'bRadial_slope_value']),
    ('Dec30/KissingSlope/Leech', ['euler_radial', 'fhatRadial_deriv_two', 'leech_euler', 'slope_from_kissing', 'kissing_from_slope', 'phantom_eq_of',
                                  'tau_two_relation_of', 'tau_two_from_magic']),
    ('Dec30/KissingSlope/KissingLaw', ['euler_eq_zero_of_isLocalExtr', 'tight_vanish', 'tight_euler_vanish', 'kissing_law', 'kissing_law_profile']),
    ('Dec30/KissingSlope/LeechShells', ['leech_shell_exists']),
    ('Dec30/KissingSlope/SlopeArithmetic', ['e8_slope_zeta', 'e8_kissing_zeta', 'leech_kissing_zeta', 'leech_slope_zeta', 'leech_slope_zeta_u',
                                            'rungTemp_twentyfour_sigma']),
    ('Dec14/ZetaLadder/ZetaLadder', ['two_forty', 'leech_two_ladder']),
    ('Dec30/KissingSlope/FlipLemma', ['odd_unseen', 'anticomm_fixed_odd', 'flip_unbiased', 'flip_unbiased_inner', 'definite_unbiased_from_flip',
                                      'golden_definite', 'golden_energy_unbiased_from_flip', 'gauss_dilate', 'fourier_gauss_S', 'fourier_gauss_I',
                                      'fourier_reverses_flow', 'packing_modular_dictionary']),
    ('Dec30/KissingSlope/FlipDilation', ['fourier_dil', 'lattice_sum_flip', 'dilation_unbiased', 'tsum_dil_split', 'dilation_charge_zero_from_flip',
                                         'gaussianS_eq_gauss_I', 'fourier_gaussianS_from_S']),
    ('Vendor/Oct31/FixedOdd', ['inner_fixed_odd_vendored']),
    ('Vendor/Nov02/BKModular', ['dilation_is_geodesic_translation_vendored', 'S_smul_diagMat_smul', 'S_smul_I', 'neumann_at_I']),
    ('Vendor/Nov02/BKHeisenberg', ['fhat_dilate']),
    ('Dec24/ThetaEveryRank/HarmFourierN', ['fourier_kernel']),
    ('Dec30/ThesisDirac/RestClock', ['mean_of_anticomm']),
    ('Dec30/MeasurementFrobenius/GoldenBell', ['Z_anticomm_X']),
    ('Dec30/MeasurementFrobenius/Uncertainty', ['definite_unbiased']),
    ('Dec30/MeasurementFrobenius/HeckeGalois', ['T4_eq_conj', 'golden_resonance']),
    ('Dec30/KissingSlope/E8Slope', ['fourier_g_e8_zero', 'e8_euler', 'gRadial_slope', 'euler_g_contact', 'kissing_slope_eight',
                                    'aRadial8_slope_value', 'bRadial8_slope_value']),
    (SP + 'Dim24/MagicFunction/A/Zeros/DoubleZeros', ['aRadial_hasDerivAt_zero_of_two_lt']),
    (SP + 'Dim24/MagicFunction/B/Zeros', ['bRadial_hasDerivAt_zero_of_two_lt']),
    (SP + 'Dim24/MagicFunction/F/SpecialValues', ['fRadial_sqrtTwo', 'fRadial_hasDerivAt_two']),
    # dimension 8, inside
    (SP + 'Dim8/MagicFunction/g/Basic', ['g_zero', 'fourier_g_zero', 'fourier_g_eq']),
    (SP + 'ModularForms/PhiTransform', ['φ₀_S_transform']),
    (SP + 'Dim8/MagicFunction/a/Eigenfunction/FourierPermutations', ['eig_a']), (SP + 'Dim8/MagicFunction/b/Eigenfunction/FourierPermutations', ['eig_b']),
    (SP + 'Dim8/MagicFunction/a/SpecialValues', ['a_zero']),
    (SP + 'Dim8/MagicFunction/g/CohnElkies/LaplaceA/LaplaceRepresentation', ['aRadial_eq_laplace_phi0_main']),
    (SP + 'Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/Representation', ['aRadial_eq_another_integral_main']),
    (SP + 'Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/B/AnotherIntegral', ['bRadial_eq_another_integral_main']),
    (SP + 'Dim8/MagicFunction/g/CohnElkies/IneqA', ['A_neg']), (SP + 'Dim8/MagicFunction/g/CohnElkies/IneqB', ['B_pos']),
    (SP + 'ModularForms/FG/Basic', ['MLDE_F', 'MLDE_G']),
    (SP + 'ModularForms/FG/Inequalities', ['FmodG_antitone', 'FmodG_rightLimitAt_zero', 'FG_inequality_1', 'FG_inequality_2']),
    (SP + 'Dim8/MagicFunction/g/CohnElkies/SignConditions', ['g_nonpos_of_norm_sq_ge_two', 'fourier_g_nonneg']),
    (SP + 'Dim8/ScaledMagic', ['scaledMagic_ratio']), ('Dec24/PackingJoins/Viazovska', ['quotient_scaledMagicAdmissible', 'e8Lattice_norm_sqrt_two_ncard_eq_colour_states']),
    (SP + 'ModularForms/Lv1Lv2Identities', ['E₄_eq_thetaE4', 'E₆_eq_thetaE6']),
    # dimension 24, inside
    (SP + 'Dim24/ModularForms/Varphi', ['varphi_S_transform']),
    (SP + 'Dim24/MagicFunction/F/Zero', ['f_zero', 'fourier_f_zero']),
    (SP + 'Dim24/MagicFunction/F/Laplace/Equality/B', ['f_eq_laplace_A']),
    (SP + 'Dim24/Inequalities/VarphiNeg/Statement', ['varphi_imagAxis_neg']), (SP + 'Dim24/Inequalities/Ineq2/Statement', ['ineq2_imagAxis']),
    (SP + 'Dim24/Inequalities/BLeadingTerms', ['B_leadingterms_bound']),
    (SP + 'Dim24/MagicFunction/F/Sign/SignConditions', ['f_cohnElkies₁', 'f_cohnElkies₂']),
    ('Dec24/PackingJoins/LeechOptimal', ['quotient_scaledFAdmissible', 'isometricToScaledLeech_of_density_eq']),
    (SP + 'Dim24/Uniqueness/DistanceSpectrum/Reduction', ['optimal_periodic_has_leech_distance_spectrum_normalized']),
    (SP + 'Dim24/Uniqueness/Rigidity/Classify/IsotropicBound', ['card_isotropic_sq_le']),
    (SP + 'Dim24/Uniqueness/Rigidity/Classify/CE/LocalRigidity', ['contactSet_ncard_eq_196560_of_CE']),
    (SP + 'Dim24/Uniqueness/Rigidity/Classify/Niemeier/RootlessCase/MinShell', ['minShell_ncard_eq_196560_of_even_unimodular_rootless']),
    (SP + 'Dim24/Uniqueness/Rigidity/Classify/CE/GlobalRigidity', ['lattice_isometric_leech_of_contactSet_is_leech']),
    # Bannai–Sloane
    (SP + 'Dim24/Uniqueness/BS81/Thm14/DistanceDistribution/FromSharpness', ['dist_eq11_of_optimal']),
    (SP + 'Dim24/Uniqueness/BS81/Thm14/CommonNeighbors44/Basic', ['commonNeighbors44']),
    (SP + 'Dim24/Uniqueness/BS81/Thm15/Lemma19/ContainsD3', ['lattice_contains_D3']),
    (SP + 'Dim24/Uniqueness/BS81/Thm15/Uniqueness', ['lemma20_contains_Dn_all', 'thm15_isometry_to_leechUnitCode']),
    (SP + 'Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/AuxLemmas', ['isExtendedBinaryGolayCode_codeFromLattice']),
    (SP + 'Dim24/Uniqueness/BS81/CodingTheory/GolayUniqueness/Uniqueness', ['extendedBinaryGolay_unique']),
    (SP + 'Dim24/Uniqueness/BS81/CodingTheory/WittDesignUniqueTheory/DesignUniqueness', ['steiner_S_5_8_24_unique_classical']),
    (SP + 'Dim24/Uniqueness/BS81/Thm15/Lemma21/Shell4/LeechConstructionAFourD24', ['mem_LeechLattice_vecOfScaledStd_of_fourMul_of_sum_dvd8']),
    # Niemeier, other ranks, throat
    ('Dec24/NiemeierClasses/NiemeierReal', ['niemeierR_existsUnique']), ('Dec24/NiemeierClasses/NiemeierLeech', ['niemeier_class23']),
    ('Dec24/PackingJoins/NiemeierOptimal', ['niemeier_optimal_iff', 'optimal_iff_rootless', 'density_lt_of_rooted']),
    ('Dec24/PackingJoins/NiemeierKissing', ['niemeierPacking_contactNumber_le', 'kissingNumber_eq_shells']),
    ('Dec24/PackingJoins/NiemeierTheta', ['thetaForm_eq', 'thetaForm_eq_leech_iff_optimal']),
    ('Dec24/PackingJoins/NiemeierGlue', ['kissingNumber_eq_code', 'octads_add_four_tetrads', 'latA_not_optimal']),
    ('Dec24/LeechIsometry/Shells', ['theta_leechT']), ('Dec26/GrassmannCluster/Leech', ['e8cube_leech']), ('Dec24/PlaneJoins/LeechPlane', ['leech_one_lattice']),
    ('Dec24/WittSixteen/RankEight/ThetaN', ['dvd_eight_of_theta']), ('Dec24/WittEight/Mordell', ['mordellRank8']), ('Dec24/WittSixteen/Witt', ['wittRank16', 'massGap_691']),
    ('Dec24/D16Rung/Rank18', ['e8e8_d16_rank18']), ('Dec24/ThetaEveryRank/Rank32', ['rootless32']),
    ('Dec29/ThroatNodes/LatticeThroat24', ['lat_throat_minimal_iff_rootless']), ('Dec29/ThroatNodes/ConwayLeech', ['conway_leech', 'throat_minimal_iff_optimal']),
    ('Dec29/ThroatNodes/SiegelWeilThroat', ['siegel_weil_theta', 'leech_lt_mass']),
    # readings
    ('Dec23/CubeGlue/Tetracode', ['e8_glue', 'centre_invisible']), ('Dec23/CubeGlue/TetracodeRoots', ['roots_states']),
    ('Dec24/PackingJoins/ColourKissing', ['kissingNumber_eight_eq_colour_states', 'kissingNumber_eight_eq_gluing_counts']),
    ('Dec21/FrontierDeSitter/WallLattice', ['split_gram', 'fluxes_in_E8']), ('Dec21/FrontierDeSitter/WallFlux', ['wall_period_eq_glue']),
    ('Dec21/FrontierDeSitter/FluxQuaternion', ['flux_octavians']), ('Dec24/ColourLattice/Centre', ['clock_shift_centre']), ('Dec24/ColourLattice/Eisenstein', ['castQ_fluxOmega']),
    ('Dec24/InversionPath/FourCorners', ['four_cubes_glue']),
    ('Nov22/HeckeTouch/LatticeStates', ['state_horizons', 'state_kappa', 'state_entropy', 'state_temperature']),
    ('Nov16/HawkingPage', ['rung_eight_is_E8']), ('Dec24/PlaneJoins/CascadeSpins', ['spin_vertex_myersPerry']),
    ('Dec25/AbcStacking/ColourHole', ['hole_is_four_crystals']), ('Dec25/AbcStacking/ColourHand', ['leech_sees_hand']),
]

LL = 'Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean'
TAB = 'Vendor/Whole/Dec14/LeechLattice/SP/Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/DeltaHatSqTable.lean'
F24 = 'Vendor/Whole/Dec14/LeechLattice/SP/Dim24/Uniqueness/BS81/LP/F24.lean'
GC = 'Vendor/Whole/Dec14/LeechLattice/SP/Dim24/Uniqueness/BS81/LP/Gegenbauer24/F24Coefficients.lean'


def data():
    """golayLeech (12 rows of 24 bits), the port's table of 1728² [qᵐ] Δ² for m < 50, and the constant Gegenbauer coefficient of f24."""
    g = re.search(r'def golayLeech : Matrix \(Fin 12\) \(Fin 24\) \(ZMod 2\) :=\s*!!\[(.*?)\]', src(LL), re.S).group(1)
    G = [[int(x) for x in r.split(',')] for r in g.split(';')]
    assert len(G) == 12 and all(len(r) == 24 and set(r) <= {0, 1} for r in G)
    t = re.search(r'def deltaHatSqCoeffsZ_table : List ℤ :=[^\n]*\n\s*\[(.*?)\]', src(TAB), re.S).group(1)
    T = [x.strip() for x in t.split(',')]
    assert len(T) == 50 and all(re.fullmatch(r'-?\d+', x) for x in T)
    a = re.search(r'\|\s*0\s*=>\s*(\d+)\s*/\s*(\d+)', src(GC)).group(1, 2)
    NR = []   # the root systems of the Niemeier classes 0 … 22 (RH.NiemeierClasses.RootSysK); class 23 is the rootless one
    for k in range(23):
        t = re.search(r'# The root system of the lattice of class (\d+): `\[(.*?)\]`', src(f'Vendor/Whole/Dec24/NiemeierClasses/RootSys{k}.lean')).group(1, 2)
        assert int(t[0]) == k
        NR.append([[c.strip()[0], int(c.strip()[1:].strip())] for c in t[1].split(',')])
    NR.append([])
    return {'G': G, 'T': T, 'a0': [int(a[0]), int(a[1])], 'N': NR}


BODY = N.STORY + r'''
<style>.story sup{line-height:0} .ok-k{font-variant-numeric:tabular-nums} .story table.sp td,.story table.sp th{white-space:normal;vertical-align:top;overflow-wrap:anywhere}</style>
<section class="story" id="point">
  <h2>What it comes to</h2>
  <p>On the imaginary axis z = it every object on this page is a partition function at inverse temperature t, and there Δ(it) = e<sup>−2πt</sup>∏(1 − e<sup>−2πnt</sup>)²⁴ is positive. The packing theorems are sign conditions on that axis. For each of the 24 even unimodular lattices of rank 24, Θ<sub>L</sub> − Θ<sub>Leech</sub> = r<sub>L</sub>(1)·Δ ({{thetaForm_eq}}): one number, the count of roots, times a positive function decides the optimal packing, the coldest partition function and the lowest throat ({{throat_minimal_iff_optimal}}). Viazovska’s signs are positivity of A and B on the same axis ({{A_neg}}, {{B_pos}}). Her zeros at the lattice radii come from the other direction: the second difference along z ↦ z ± 1 is −4 sin²(πu/2), which vanishes at every even u ({{aRadial_eq_another_integral_main}}).</p>
  <p>Designs and Lehmer’s question live in that other direction, in the q-coefficients: τ(n) of Δ, d₂(m) of Δ². There a statement is about one coefficient, and no sign helps. A shell of E₈ is an 8-design exactly when τ(n) = 0 ({{lehmerTau_iff_no_design}}), and a shell of Leech a 12-design exactly when d₂(m) = 0 ({{isIsoDesign_twelve_iff}}). The tool on that side is congruence, as the tree used it for τ(p) ≠ 0. Mod 2: τ(n) is odd exactly at the odd squares ({{tauZ_zmod_two}}), so d₂(m) is odd exactly at m = 2k² with k odd ({{odd_d2Z_iff}}), and no Leech shell S<sub>2k²</sub>, k odd, is a 12-design ({{not_isIsoDesign_twelve_two_mul_sq}}): an infinite family with no hypothesis, though of density zero, and the congruence behind it, Δ² ≡ Δ(q²) mod 2, is classical. So positivity proves the packings, and arithmetic is what reaches the designs.</p>
  <p>Between the two directions sits the dilation x ↦ sx, which the Fourier transform reverses, and that one fact turns the magic function into a measuring instrument. Where the Cohn–Elkies bound is tight, the function’s zeros on the lattice are forced ({{tight_vanish}}), and its slope at the first zero is the kissing number: N · 2m · p′(m) = −d · f(0) ({{kissing_law}}). On E₈ that slope, in u = ‖x‖², is −ζ(−3) = −1/120 ({{kissing_slope_eight}}); on Leech it is −1/65520, the Leech constant ({{leech_euler}}). The same identity gives the d/4 law of the Gaussian, the crossing law at its fixed point ({{quarter_law}}), and Ramanujan’s τ(2) = −24 on the lattices with roots ({{tau_two_from_magic}}). And with Cohn, Kumar, Miller, Radchenko and Viazovska’s Lemma 6.2 as one named input, Leech has the least energy among all lattices and periodic configurations, at every temperature ({{twinZ_leech_le}}, {{leech_energy_le}}).</p>
</section>

<section class="story" id="port">
  <h2>The proof that is in the tree</h2>
  <p>How densely can equal balls fill space? In three dimensions the answer is the greengrocer’s stack of oranges, Kepler’s guess of 1611, proved by Hales in 1998. In eight dimensions Maryna Viazovska proved in 2016 that the balls centred on the lattice E₈ are the densest, and within a week Cohn, Kumar, Miller, Radchenko and Viazovska proved the same for the Leech lattice in 24. Math Inc’s Lean proof of both theorems is ported into the tree, in <span class="mono">Vendor/Whole/Dec14/LeechLattice/SP</span>, and it compiles on our pin.</p>
  <p>Its shape is the one Cohn and Elkies found in 2003. A function on space whose values are at most 0 outside a ball of radius r, and whose Fourier transform is at least 0 everywhere, bounds the density of every packing with balls of radius r/2 ({{LinearProgrammingBound}}). The difficulty is to find a function for which the bound is reached. Viazovska built hers out of modular forms: Eisenstein series, Δ, and the theta functions of Jacobi. With that function the bound in dimension 8 is the density of E₈ ({{MainTheorem}}, {{spherePackingConstant_eight}}), and with its cousin in dimension 24 it is the density of Leech ({{SpherePackingConstant_eq_leech_density}}, {{spherePackingConstant_twentyFour}}).</p>
  <p>The port holds more than the two numbers. When the bound is reached, the function must vanish on every difference of two centres, and its transform must vanish on the dual lattice ({{tight_forces_of_sub_re_eq_zero}}, in every dimension). In dimension 24 that equality case, together with the theorem of Bannai and Sloane that the 196560 neighbours of a ball form one configuration only ({{kissing_configuration_unique_24_bs81}}), makes every periodic packing of the best density a scaled copy of Leech ({{leech_unique_optimal_periodic}}). The kissing numbers come with it: 240 in dimension 8 and 196560 in 24 ({{kissingNumber_eight}}, {{kissingNumber_twentyFour}}).</p>
  <p><b>Where it comes from.</b> The port is a copy of the Math Inc corpus as the thesis vendored it (<span class="mono">intake/raw/thesis_rh/lean_rh_final/SpherePacking</span>, 829 files, free of <span class="mono">sorry</span>). Of its files, 809 are in the port under their own names or with <span class="mono">Aux</span> renamed. Four of them came in on 30 December: the double zeros of a and b at the Leech radii beyond 2 ({{aRadial_hasDerivAt_zero_of_two_lt}}, {{bRadial_hasDerivAt_zero_of_two_lt}}) and the values of f at √2 and 2 ({{fRadial_sqrtTwo}}, {{fRadial_hasDerivAt_two}}); the dilation section uses them. The 20 others are helpers that Mathlib or the earlier copy <span class="mono">Vendor/Whole/Nov02/SpherePackingMathinc</span> supplies (E₂ and its transformation law among them), Klein’s j, and an empty biplane statement; none of them is needed. The community project it grew from, Sphere-Packing-Lean of Hariharan, Viazovska and others, is in <span class="mono">intake/raw/plans_2026-11-02/sphere_packing/upstream</span>. The blueprint and the papers its files cite are not on disk.</p>
  <p class="not"><b>Whose work.</b> The theorems are Viazovska’s, Cohn–Kumar–Miller–Radchenko–Viazovska’s, Cohn–Elkies’s and Bannai–Sloane’s; the Lean of the port is Math Inc’s. The tree’s part is the joins: the places where the port meets the rest of the tree (December 2026), and the readings, which are marked as readings.</p>
</section>

<section class="story" id="dim8">
  <h2>Dimension 8 from the inside</h2>
  <p>Viazovska’s function is g = (πi/8640)·a − (i/240π)·b, with g(0) = ĝ(0) = 1 ({{g_zero}}, {{fourier_g_zero}}). Both pieces are integrals in the upper half-plane against the Gaussian e<sup>πi‖x‖²z</sup>. For a the kernel is φ₀ = (E₂E₄ − E₆)²/Δ, a quasimodular form of weight 0 built from the Eisenstein series and Δ. For b it is ψ<sub>I</sub> = 128((H₃ + H₄)/H₂² + (H₄ − H₂)/H₃²), where H<sub>j</sub> = θ<sub>j</sub>⁴ are Jacobi’s theta functions to the fourth power. Six contour pieces each, from −1, 0 and 1 up to i and up the imaginary axis.</p>
  <p>The reason it works: in dimension 8 the Fourier transform of e<sup>πi‖x‖²z</sup> is z<sup>−4</sup> e<sup>πi‖ξ‖²(−1/z)</sup>, so the transform is the modular map z ↦ −1/z acting on the kernel. The S-law of φ₀ ({{φ₀_S_transform}}) and the permutation laws of ψ<sub>I</sub>, ψ<sub>T</sub>, ψ<sub>S</sub> carry the six pieces into each other, so a is its own Fourier transform and b is minus its own ({{eig_a}}, {{eig_b}}); then ĝ = (πi/8640)a + (i/240π)b ({{fourier_g_eq}}), and a(0) = −8640i/π ({{a_zero}}).</p>
  <p>For ‖x‖² = u &gt; 2 both pieces are sin²(πu/2) times a Laplace transform ({{aRadial_eq_laplace_phi0_main}}). Subtracting the first terms of the q-expansions continues this to every 0 &lt; u ≠ 2, with explicit poles ({{aRadial_eq_another_integral_main}}, {{bRadial_eq_another_integral_main}}). The factor sin² vanishes to second order at every even u. At u = 2 the pole 1/(u − 2) cancels one of the two orders in g, but the two poles cancel each other in ĝ: g has a simple zero at √2, ĝ a double one, and both have double zeros at √4, √6, √8, …. The picture computes g and ĝ from exactly these two formulas.</p>
  <p>The signs reduce to two functions on the imaginary axis, A(t) &lt; 0 and B(t) &gt; 0 ({{A_neg}}, {{B_pos}}), and these to F ± (18/π²)G with F = (E₂E₄ − E₆)² and G = H₂³(2H₂² + 5H₂H₄ + 5H₄²). The port does not prove them by numerics. F and G satisfy second-order modular differential equations in the Serre derivative ({{MLDE_F}}, {{MLDE_G}}). Their Wronskian is positive, so F/G strictly decreases along the imaginary axis ({{FmodG_antitone}}), with limit 18/π² at 0 ({{FmodG_rightLimitAt_zero}}), and both inequalities follow ({{FG_inequality_1}}, {{FG_inequality_2}}). Then g ≤ 0 beyond √2 and ĝ ≥ 0 ({{g_nonpos_of_norm_sq_ge_two}}, {{fourier_g_nonneg}}). Scaled by √2 the quotient is 16 ({{scaledMagic_ratio}}, {{quotient_scaledMagicAdmissible}}), and the density is π⁴/384.</p>
</section>
<div class="fig"><div class="two"><div class="chart"><h4>Viazovska’s g (blue) and ĝ (orange) along a ray</h4><div class="cap">Computed from aRadial_eq_another_integral_main and bRadial_eq_another_integral_main: q-series for φ₀, φ₂′, φ₄′ and theta sums for ψ<sub>I</sub>, the S-law for the long tail</div><div id="c-magic"></div></div><div class="chart"><h4>The same past √2, magnified</h4><div class="cap">On a cube-root scale: g ≤ 0 with a simple zero at √2 and double zeros at 2, √6, √8; ĝ ≥ 0 with double zeros at all of them</div><div id="c-zoom"></div></div></div><div class="kv" id="mkv" style="max-width:640px;margin-top:10px"></div></div>
<div class="fig"><div class="chart"><h4>F/G along the imaginary axis</h4><div class="cap">F = (E₂E₄ − E₆)², G = H₂³(2H₂² + 5H₂H₄ + 5H₄²) at z = it. It falls from 18/π² (dashed): that is B &gt; 0, the sign of ĝ. <span id="fgsay"></span></div><div id="c-fg"></div></div></div>
<section class="story">
  <p>Two pieces of this are waiting for joins. The differential equations of F and G live in the same Serre-derivative calculus as the tree’s HalphenFlow, which already uses the port’s theta identities; and E₆ = ½(H₂ + 2H₄)(2H₂ + H₄)(H₄ − H₂) ({{E₆_eq_thetaE6}}) sits next to the E₄ = H₂² + H₂H₄ + H₄² that HalphenFlow uses ({{E₄_eq_thetaE4}}), unused.</p>
</section>

<section class="story" id="dim24">
  <h2>Dimension 24 from the inside</h2>
  <p>The kernel is now φ, a quasimodular form of weight −8 and depth 2, a polynomial in E₂, E₄, E₆ divided by Δ² ({{varphi_S_transform}} is its S-law), and ψ<sub>I</sub>, a quotient of theta monomials by Δ² of weight −10. The pieces a and b are built as in dimension 8, and f = −(πi/113218560)·a − (i/262080π)·b, where 113218560 = 576 · 196560 and 262080 = 4 · 65520: the kissing number and the Leech constant of the theta series are in the normalisation. f(0) = 𝓕f(0) = 1 ({{f_zero}}, {{fourier_f_zero}}).</p>
  <p>For ‖x‖ &gt; 2, f(x) = sin²(π‖x‖²/2) ∫ A(t) e<sup>−π‖x‖²t</sup> dt ({{f_eq_laplace_A}}). Here the inequalities are proved by exact computation. Three of them: φ(it) &lt; 0 ({{varphi_imagAxis_neg}}), φ − (432/π²)ψ<sub>S</sub> &gt; 0 ({{ineq2_imagAxis}}), and a lower bound for B at t ≥ 1 ({{B_leadingterms_bound}}). The numerators are expanded in q to 50 or 100 terms by integer arithmetic and matched to tables by the kernel’s <span class="mono">decide</span> (the table of Δ² that the Lehmer section uses is one of them); a rational polynomial certifies the truncation and a geometric bound the tail; t ≤ 1 is brought to t ≥ 1 by the S-law. So f ≤ 0 beyond 2 and 𝓕f ≥ 0 ({{f_cohnElkies₁}}, {{f_cohnElkies₂}}), the quotient is 2²⁴ ({{quotient_scaledFAdmissible}}), and the density is π¹²/12!.</p>
  <p>Uniqueness takes two routes. The first is Cohn and Elkies’s. At the optimum f vanishes on every difference of centres, and its zeros beyond 2 are exactly √(2k), so every squared distance between centres is even ({{optimal_periodic_has_leech_distance_spectrum_normalized}}). The centres are then one coset of a single unimodular lattice: they make an isotropic subgroup of a discriminant group, and an isotropic subgroup has at most the square root of the group’s order ({{card_isotropic_sq_le}}). That lattice is even and has no roots, so its theta series is E₄³ − 720Δ and it has 196560 minimal vectors ({{minShell_ncard_eq_196560_of_even_unimodular_rootless}}, {{contactSet_ncard_eq_196560_of_CE}}); a lattice with Leech’s contact set is Leech ({{lattice_isometric_leech_of_contactSet_is_leech}}). In OpenAI’s packings too: one that reaches the constant is a scaled Leech packing ({{isometricToScaledLeech_of_density_eq}}).</p>
</section>

<section class="story" id="sharp">
  <h2>Why 196560 is exact</h2>
  <p>The kissing number in 24 dimensions has a proof in one polynomial. Put the neighbours of a ball on the unit sphere. Two of them are at least 60° apart, so their inner product t is at most ½. Take</p>
  <p style="text-align:center" class="mono">f(t) = (t + 1)(t + ½)²(t + ¼)² t² (t − ¼)²(t − ½),</p>
  <p>the port’s <span class="mono">f24</span>. It is at most 0 on the interval from −1 to ½, and written in the Gegenbauer polynomials of the 23-sphere it has no negative coefficient ({{isDelsarteDual24_f24}}). Delsarte’s argument then bounds the number of points by f(1) divided by the constant coefficient a₀. Here f(1) = 2025/1024 and a₀ = 15/1490944, and the quotient is exactly 196560.</p>
  <p>Since the bound is reached, every inequality in the argument is an equality. Every inner product between two neighbours is a root of f: −1, −½, −¼, 0, ¼ or ½, with the counts 1, 4600, 47104, 93150, 47104, 4600, 1 from any one point ({{dist_eq11_of_optimal}}). And the Gegenbauer sums of the configuration vanish in degrees 1 to 10, which makes it a spherical 11-design in the port’s sense ({{design11_of_optimal}}). The picture builds the 196560 minimal vectors of Leech from the Golay code, as the tree’s Lean defines them, and counts the inner products with one of them. Choose another: the counts do not change.</p>
</section>
<div class="fig"><div class="controls"><button class="btn sm" id="ynew">another vector</button> <span class="muted" id="ysay"></span></div><div class="two"><div class="chart"><h4>The polynomial f on the inner products that can occur</h4><div class="cap">On a fourth-root scale, so that the double roots show: f ≤ 0 from −1 to ½, and its roots are marked</div><div id="c-lp"></div></div><div class="chart"><h4>The inner products with one minimal vector</h4><div class="cap">t = ⟨x, y⟩/32 over the other 196559, in the tree’s integer model √8 Λ</div><div id="c-ip"></div></div></div><div class="kv" id="lpkv" style="max-width:520px;margin-top:10px"></div></div>

<section class="story" id="bs">
  <h2>The second route: Bannai–Sloane, and D₂₄ inside Leech</h2>
  <p>Bannai and Sloane showed in 1981 that a configuration reaching 196560 is Leech’s, and the port proves it all. Two orthogonal points of the configuration have exactly 44 common neighbours ({{commonNeighbors44}}). The lattice spanned by twice the configuration has no vector of norm 2; with the 44 it contains a copy of D₃ ({{lattice_contains_D3}}), and by induction √2·Dₙ for every n up to 24 ({{lemma20_contains_Dn_all}}). In the frame of D₂₄ every minimal vector has one of three shapes, (±2⁸, 0¹⁶), (±4², 0²²) or (∓3, ±1²³), and counting gives 196560 ≤ 1104 + 2⁷ N₈ + 24·|C|. With at most 759 octads and at most 2¹² code words this is an equality, 1104 + 97152 + 98304, so the binary code read off the lattice is Golay’s ({{isExtendedBinaryGolayCode_codeFromLattice}}). Golay’s code is unique ({{extendedBinaryGolay_unique}}) because the Steiner system S(5, 8, 24) is ({{steiner_S_5_8_24_unique_classical}}), proved through S(3, 6, 22), a 2-(6, 3, 2) design and biplanes. Then 4·D₂₄ lies in Leech ({{mem_LeechLattice_vecOfScaledStd_of_fourMul_of_sum_dvd8}}), Construction A gives the rest, and the configuration is Leech’s ({{thm15_isometry_to_leechUnitCode}}, {{kissing_configuration_unique_24_bs81}}).</p>
  <p>The 1104 in that count is 24 · 46, the number of roots of D₂₄. It comes back with the Niemeier lattices.</p>
</section>

<section class="story" id="lattice">
  <h2>Lattices fall out</h2>
  <p>The density theorems are about all packings. Read for lattices, they say something sharp about the shortest vector. Every lattice in ℝ⁸ with one point to each unit of volume has a nonzero vector of squared length at most 2, and every such lattice in ℝ²⁴ one of squared length at most 4 ({{hermite_eight}}, {{hermite_twentyFour}}). These are the Hermite constants γ₈ = 2 and γ₂₄ = 4.</p>
  <p>The bound is reached only once in each dimension. In ℝ²⁴ a lattice of covolume 1 with no vector shorter than 2 is Leech, up to isometry ({{min_two_iff_leech}}), from the port’s uniqueness. In ℝ⁸ the port has no uniqueness theorem, and the join supplies one: at the optimum Viazovska’s function vanishes on every lattice vector, and past √2 it vanishes only at even squared lengths, so the lattice is even ({{e8_even}}); Mordell’s theorem on even unimodular lattices in rank 8 then makes it E₈ ({{e8_extremal_iff}}).</p>
  <p>Nobody asked for a lattice. The centres of a periodic packing at the best density in 24 dimensions are a moved, turned and scaled copy of Leech ({{optimal_centers_lattice}}).</p>
</section>

<section class="story" id="niemeier">
  <h2>The 24 Niemeier lattices, and D₂₄</h2>
  <p>Niemeier’s theorem is proved in the tree: every even unimodular lattice in ℝ²⁴ is isometric to exactly one of 24 ({{niemeierR_existsUnique}}). The port supplies the hardest class. A rootless one has 196560 minimal vectors, Bannai–Sloane make them Leech’s, and a lattice with Leech’s contact set is Leech ({{niemeier_class23}}). The other 23 are told apart by their root systems, which have one Coxeter number h each and 24h roots: from D₂₄ with h = 46 and 1104 roots down to A₁²⁴ with h = 2 and 48. The tree proves their glue codes unique, among them the hexacode and the ternary Golay code.</p>
  <p>The packing sees only the roots. A lattice with roots has its shortest vectors at √2, so its packing has density 2⁻¹² of the optimum ({{density_lt_of_rooted}}) and at most 1104 contacts, the number for D₂₄ ({{niemeierPacking_contactNumber_le}}); only the rootless class is optimal ({{niemeier_optimal_iff}}, {{optimal_iff_rootless}}). The theta series of class i is Θ<sub>Λ</sub> + r<sub>i</sub>(1)·Δ, with r<sub>i</sub>(1) its number of roots ({{thetaForm_eq}}), and it equals Leech’s exactly when the packing is optimal ({{thetaForm_eq_leech_iff_optimal}}). Reading off q²: r(2) + 24·r(1) = 196560 in every class ({{kissingNumber_eq_shells}}). Every root costs 24 vectors of norm 4. For the lattices made from binary codes the count is a property of the code, 2256 + 1024A₄ + 256A₈ with A₈ + 4A₄ = 759 ({{kissingNumber_eq_code}}, {{octads_add_four_tetrads}}), and none of them is optimal ({{latA_not_optimal}}).</p>
  <p>Leech is also three copies of E₈ glued ({{theta_leechT}}); with a hyperbolic plane added, E₈³ ⊕ U ≅ Λ ⊕ U ({{e8cube_leech}}), and Leech and N(A₁²⁴) become one lattice at rank 26 ({{leech_one_lattice}}).</p>
</section>
<div class="fig"><div class="chart"><h4>The 24 Niemeier lattices and their contacts</h4><div class="cap">Bar: the number of roots r(1) = 24h, which is the contact number of its packing; Leech has no roots and 196560 contacts. Hover for h and r(2) = 196560 − 24·r(1). Root systems read from the tree’s RootSys files; logarithmic scale</div><div id="c-nie"></div></div></div>

<section class="story" id="ranks">
  <h2>Ranks 8, 16 and 32</h2>
  <p>The port’s theta machinery, copied by the tree to other ranks, classifies more. The rank of an even unimodular lattice is a multiple of 8, from (ST)³ = 1 acting on its theta series ({{dvd_eight_of_theta}}). In rank 8 there is only E₈ ({{mordellRank8}}). In rank 16 there are exactly two, E₈ ⊕ E₈ and D₁₆⁺ ({{wittRank16}}), and with a hyperbolic plane they are one lattice at rank 18 ({{e8e8_d16_rank18}}). In rank 32 a rootless one has the theta series of Barnes–Wall and 146880 minimal vectors ({{rootless32}}).</p>
  <p>On the two lattices of rank 16, Kneser’s walk at a prime p has the gap 691·t(p), with eigenvector (405, −286) ({{massGap_691}}): a geometric classification turned into a Hecke eigenvalue, with 691 and Ramanujan’s τ.</p>
</section>

<section class="story" id="temp">
  <h2>A temperature</h2>
  <p>A lattice L gives a partition function. Put a state at every vector x with energy ½‖x‖², weight it by e<sup>−πβ‖x‖²</sup> and sum: Ẑ<sub>L</sub>(β). This is the spinless partition function of the twin bootstrap problem at c = rank/2, read with L as the lattice of charges, and for an even unimodular lattice it obeys the crossing law Ẑ(1/β) = β<sup>c</sup> Ẑ(β), the theta function’s inversion. (The reading fixes the lattice, not one theory: theories with isometric charge lattices share Ẑ.) The lowest excited state sits at Δ = ½ min ‖x‖². Ask how high it can be. The density bounds answer: Δ ≤ 1 at c = 4 and Δ ≤ 2 at c = 12 ({{twin_gap_four}}, {{twin_gap_twelve}}), and only E₈ and Leech reach the bound ({{twin_extremal_four}}, {{twin_extremal_twelve}}).</p>
  <p>The same sum says which lattice is coldest. At low temperature, large β, Ẑ<sub>L</sub> − 1 is ruled by the shortest vectors. Every lattice of covolume 1 in ℝ²⁴ other than Leech has, from some β on, a larger sum than Leech, and Leech is the only lattice of which that cannot be said ({{leech_coldest_iff}}); E₈ in ℝ⁸ the same ({{e8_coldest_iff}}). The tree’s throat, the Gaussian sum with the dilation e<sup>2a</sup> + e<sup>2b</sup>, is this same Ẑ, so at large dilation the Leech throat lies below every other ({{leech_throat_cold_iff}}).</p>
  <p>At every temperature, in the genus. Ẑ<sub>L</sub>(β) − 1 is the energy per point of a gas on L whose points interact by the heat kernel e<sup>−πβr²</sup>. For every even unimodular L in ℝ²⁴ and every β &gt; 0, Ẑ<sub>Leech</sub>(β) ≤ Ẑ<sub>L</sub>(β) ({{leech_twinZ_le_genus}}), with equality at one β exactly when L is Leech ({{twinZ_eq_leech_iff_isometric}}): the difference is the number of roots times a positive Δ-term. Among all lattices and all periodic configurations it is Cohn, Kumar, Miller, Radchenko and Viazovska’s universal optimality, which the tree derives from their Lemma 6.2 in the next section.</p>
  <p>Over the whole genus: summed over any even unimodular lattice in ℝ²⁴, the throat is minimal exactly when the lattice has no roots ({{lat_throat_minimal_iff_rootless}}), so exactly at Leech, which is exactly when the packing is optimal ({{conway_leech}}, {{throat_minimal_iff_optimal}}). The mass-weighted mean over the 24 lattices is the Eisenstein series ({{siegel_weil_theta}}), and Leech lies (65520/691)Δ below it ({{leech_lt_mass}}).</p>
  <p>Below, β<sup>c/2</sup> Ẑ(β) for E₈ (c = 4) and Leech (c = 12): the crossing law makes each curve symmetric about β = 1 ({{twinZ_e8_crossing}}, {{twinZ_leech_crossing}}). On the right, Ẑ − 1 at low temperature for Leech and for E₈³, the rank-24 lattice with roots: Leech lies below.</p>
</section>
<div class="fig two"><div class="chart"><h4>β<sup>c/2</sup> Ẑ(β), symmetric under β ↦ 1/β</h4><div class="cap">Blue: E₈, c = 4. Orange: Leech, c = 12. Logarithmic in both axes</div><div id="c-twin"></div></div><div class="chart"><h4>Ẑ(β) − 1 at low temperature</h4><div class="cap">Orange: Leech, first term 196560 e<sup>−4πβ</sup>. Grey: E₈³, first term 720 e<sup>−2πβ</sup>. Logarithmic in Ẑ − 1</div><div id="c-cold"></div></div></div>

<section class="story" id="every">
  <h2>Every lattice, every potential</h2>
  <p>The Cohn–Elkies bound has a form for energy. Let the points of a periodic configuration interact in pairs through a potential p(r). If a Schwartz function f has Re f(x) ≤ p(‖x‖) away from the origin, a real transform, and Re 𝓕f ≥ 0, then the energy per point is at least ρ·𝓕f(0) − f(0), with ρ the number of points per unit volume ({{energy_ge}}; Cohn and Kumar’s bound). When the bound is reached, f = p at the difference of every two points ({{pair_eq_of_energy_eq}}), and a lattice on which f is sharp has exactly that energy ({{latEnergy_eq_of_sharp}}).</p>
  <p>For the Gaussian potential e<sup>−αr²</sup>, Cohn, Kumar, Miller, Radchenko and Viazovska build such an f for every α &gt; 0, sharp exactly on the Leech radii √(2k), k ≥ 2, out of the Fourier interpolation basis: their Lemma 6.2. The tree carries it as one named statement, <span class="mono">CKMRVLemma62</span>, and proves the rest from it. Among periodic configurations of density 1 in ℝ²⁴, Leech has the least Gaussian energy for every α ({{leech_energy_le}}), and a configuration with Leech’s energy for one α is Leech ({{leech_energy_unique}}). An inverse power r<sup>−2s</sup> is a Gaussian mixture with density α<sup>s−1</sup>/Γ(s) ({{riesz_eq_mixture}}), so the minimum holds for every mixture and every inverse power with no theorem of Bernstein needed ({{leech_energy_mixture_le}}, {{leech_energy_riesz_le}}), and among lattices of covolume 1 Leech minimises the Epstein series Σ‖v‖<sup>−2s</sup>, which is finite for s &gt; 12 ({{leech_epstein_le}}).</p>
  <p>At α = πβ the Gaussian energy of a lattice is Ẑ − 1 ({{latEnergy_gauss_eq_twinZ}}). So the statement of the temperature section reaches past the genus: Ẑ<sub>Leech</sub>(β) ≤ Ẑ<sub>L</sub>(β) for every lattice L of covolume 1 in ℝ²⁴ and every β &gt; 0 ({{twinZ_leech_le}}), with equality at one β exactly when L is Leech ({{twinZ_eq_leech_iff}}). The packing theorem is the end α → ∞ of this family, where only the shortest vectors count; the Gaussians hold the minimum at every temperature, which the packing theorem alone does not.</p>
  <p class="not"><b>What is not here.</b> Lemma 6.2 itself, whose proof is the interpolation theorem: the kernels, the Fourier identity and the positivity (M3 to M5 of <span class="mono">dag/plans/2026-12-30_fourier_interpolation_scope.md</span>). Configurations that are not periodic, uniqueness for mixtures and inverse powers, and the continued Epstein zeta on 0 &lt; s &lt; 12 are not covered, and E₈ would need the dimension-8 lemma.</p>
</section>

<section class="story" id="dilation">
  <h2>Compression and dilation: the kissing number is a slope</h2>
  <p><b>The unlock.</b> The magic function is a measuring instrument, and every reading of it comes from one identity, that the Fourier transform reverses dilation. Its value at the origin measures the density (Cohn–Elkies, {{LinearProgrammingBound}}). Its zeros on the lattice are not an input: where the bound is tight they are forced ({{tight_vanish}}). Its slope at the first zero measures the kissing number, N · 2m · p′(m) = −d · f(0) on every lattice where the bound is tight ({{kissing_law_profile}}). Its data at √2 on a lattice with roots measure Ramanujan’s τ(2). And the same identity applied to the Gaussian is the crossing law of the partition function at its fixed point. The slope is where number theory shows: on E₈ it is −ζ(−3), on Leech −ζ(−11)/1382 = −1/65520, where 2/ζ(−11) = 65520/691 is the constant of Θ<sub>Leech</sub> = E₁₂ − (65520/691)Δ.</p>
  <table class="thm sp" style="margin:12px 0;table-layout:fixed;width:100%">
    <colgroup><col style="width:28%"><col style="width:20%"><col style="width:25%"><col style="width:27%"></colgroup>
    <tr><th>What the magic function shows</th><th>Where</th><th>What it measures</th><th>Lean</th></tr>
    <tr><td>covol · f(0) = 𝓕f(0)</td><td>the origin</td><td>the density is optimal (the bound is tight)</td><td>{{LinearProgrammingBound}}</td></tr>
    <tr><td>zeros of f on Λ ∖ 0, of 𝓕f on Λ* ∖ 0; double beyond the first shell</td><td>every sphere ‖x‖² = 2k the lattice meets</td><td>forced by tightness and the two signs</td><td>{{tight_vanish}}, {{tight_euler_vanish}}, {{leech_shell_exists}}</td></tr>
    <tr><td>slope at the first zero</td><td>the contact radius √m</td><td>the kissing number: N · 2m · p′(m) = −d · f(0)</td><td>{{kissing_law_profile}}, {{e8_euler}}, {{leech_euler}}</td></tr>
    <tr><td>the same slope in u = ‖x‖²</td><td>the contact radius</td><td>zeta values: −ζ(−3) on E₈, −ζ(−11)/1382 = −1/65520 on Leech</td><td>{{e8_slope_zeta}}, {{leech_slope_zeta_u}}</td></tr>
    <tr><td>values and slopes at √2</td><td>the root shell of a lattice with roots</td><td>τ(2) = −24</td><td>{{tau_two_relation_of}}, {{tau_two_from_magic}}</td></tr>
    <tr><td>the Gaussian e<sup>−π‖x‖²</sup></td><td>the self-dual temperature β = 1</td><td>mean energy d/4 per point</td><td>{{quarter_law}}</td></tr>
  </table>
  <p><b>The identity.</b> Let E = x·∇ be the dilation operator. Its Fourier transform is 𝓕(Eg) = −(d·𝓕g + E𝓕g) ({{fourier_euler_apply}}), so the generator of dilations D = E + d/2 satisfies 𝓕D = −D𝓕: squeezing a function stretches its transform. Summed over a lattice and its dual, Poisson summation gives Σ<sub>Λ</sub> Eg = −covol(Λ)<sup>−1</sup> Σ<sub>Λ*</sub> (d·𝓕g + E𝓕g) ({{euler_poisson}}). Everything below is this one line, read on different functions.</p>
  <p><b>First reading: temperature.</b> On a self-dual lattice (which forces covolume 1, {{covolume_eq_one_of_dual}}) both sides run over the same points, so a function equal to its own transform has zero dilation charge, Σ (E + d/2)g = 0 ({{dilation_charge_zero}}): s<sup>d/2</sup> Σ g(sv) is stationary at s = 1, where the lattice is its own dual. The Gaussian is its own transform ({{fourier_gaussianS}}) and its dilation is −2π‖x‖² times itself, so Σ π‖v‖² e<sup>−π‖v‖²</sup> = (d/4) · Σ e<sup>−π‖v‖²</sup> on every self-dual lattice ({{quarter_law}}): 2·Ẑ(1) on E₈ and 6·Ẑ(1) on Leech ({{quarter_law_e8}}, {{quarter_law_leech}}, with E₈’s self-duality {{e8_dual}}). This is the crossing law Ẑ(1/β) = β<sup>d/2</sup>Ẑ(β) differentiated at its fixed point β = 1. It sees self-duality only, so all 24 Niemeier lattices give the same 6. The picture below draws it.</p>
  <p><b>Second reading: the kissing law.</b> Take any lattice Λ and any real Schwartz function f with real transform such that Re f ≤ 0 wherever ‖x‖² ≥ m, m the minimal norm of Λ, and Re 𝓕f ≥ 0: the Cohn–Elkies conditions. Suppose the bound is tight on Λ, covol(Λ) · f(0) = 𝓕f(0). Then three steps, each a theorem:</p>
  <ol>
    <li><b>The zeros are forced.</b> Poisson summation sets Σ Re f over Λ ∖ 0, which is ≤ 0, equal to covol<sup>−1</sup> Σ Re 𝓕f over Λ* ∖ 0, which is ≥ 0. Both vanish term by term: f = 0 on Λ ∖ 0 and 𝓕f = 0 on Λ* ∖ 0 ({{tight_vanish}}).</li>
    <li><b>The double zeros are forced.</b> A real function has no dilation at a zero where it keeps one sign ({{euler_eq_zero_of_isLocalExtr}}). 𝓕f ≥ 0 everywhere, so E𝓕f = 0 on Λ* ∖ 0; f ≤ 0 beyond √m, so Ef = 0 on every shell past the first ({{tight_euler_vanish}}).</li>
    <li><b>The contacts carry everything.</b> In Euler–Poisson the dual side is d · 𝓕f(0) = d · covol · f(0), and the lattice side is the first shell alone: Σ<sub>‖v‖² = m</sub> (E f)(v) = −d · f(0) ({{kissing_law}}). For radial f = p(‖x‖²), N · 2m · p′(m) = −d · f(0), N the kissing number ({{kissing_law_profile}}).</li>
  </ol>
  <p>Read backwards, the slope of the magic function at its first zero is the kissing number: −d · f(0) shared out over N contacts. Nothing about the magic function enters except what makes the bound tight: the two signs, realness, and covol · f(0) = 𝓕f(0).</p>
  <p><b>The two instances.</b> On E₈, with Viazovska’s g: g and 𝓕g vanish on E₈ ∖ 0 ({{fourier_g_e8_zero}}) and 240 · 4 · g<sub>u</sub>′(2) = −8 ({{e8_euler}}), so g<sub>u</sub>′(2) = −1/120 ({{gRadial_slope}}), each contact carries dilation −1/30 ({{euler_g_contact}}), and along a ray 240 · √2 · g′(√2) = −8 ({{kissing_slope_eight}}). On Leech, with the function f of Cohn, Kumar, Miller, Radchenko and Viazovska: 196560 · 2 f′(2) = −24 ({{leech_euler}}), so f′(2) = −1/16380 ({{slope_from_kissing}}); conversely Math Inc’s f′(2), computed from contour integrals ({{fRadial_hasDerivAt_two}}), gives N = 196560 ({{kissing_from_slope}}). The eigenfunctions split out: a′(2) = −a(0)/32760 on Leech ({{a_dilation_charge}}, {{aRadial_slope}}), with a’s zeros read off f + 𝓕f = 2c₁a, and all three of Math Inc’s slopes at the contact follow, f′(2), a′(2) = −3456i/π and b′(2) = −8πi ({{slope_via_even_part}}, {{aRadial_slope_value}}, {{bRadial_slope_value}}). In dimension 8, a<sub>u</sub>′(2) = 36i/π and b<sub>u</sub>′(2) = −πi ({{aRadial8_slope_value}}, {{bRadial8_slope_value}}), slopes Math Inc’s dimension-8 corpus does not have.</p>
  <p><b>Number theory in the slope.</b> The kissing number is the first coefficient of the theta series, so the law turns a modular-form constant into a derivative. On E₈ the theta series is E₄ = 1 + (2/ζ(−3)) Σ σ₃(n) qⁿ, so N = 240 = 2/ζ(−3) = −8/B₄ is its q¹ coefficient, and the law gives g<sub>u</sub>′(2) = −ζ(−3) = −1/120 exactly; the dilation per contact is the Bernoulli number B₄ = −1/30. On Leech the theta series is E₁₂ − (65520/691)Δ, and N = (2/ζ(−11))(σ₁₁(2) − τ(2)) = (65520/691) · 2073. Since 2073 = 3 · 691, Ramanujan’s congruence τ(n) ≡ σ₁₁(n) mod 691 at n = 2, the slope in u comes out as a unit fraction: f<sub>u</sub>′(4) = −24/(8 · 196560) = −1/65520 = −ζ(−11)/1382, where 65520/691 = 2/ζ(−11) is the constant of Θ<sub>Leech</sub>. In Lean: g<sub>u</sub>′(2) = −ζ(−3) ({{e8_slope_zeta}}), 240 = 2/ζ(−3) ({{e8_kissing_zeta}}, with the tree’s {{two_forty}}), r(2) = (2/ζ(−11))(σ₁₁(2) − τ(2)) ({{leech_kissing_zeta}}, with {{leech_two_ladder}}), and f′(2)/4 = −ζ(−11)/1382 = −1/65520 ({{leech_slope_zeta_u}}).</p>
  <p><b>Every sphere, not only the lattice.</b> The law gives the zeros at the lattice vectors. Leech has a vector of every norm 2k ≥ 4 ({{leech_shell_exists}}: 4·(a, a, b, b, c, c, d, d, 0¹⁶) with Lagrange’s four squares for even k; the octad row of the generator matrix plus such a vector for odd k), so by radial symmetry f, 𝓕f and a vanish on every sphere ‖x‖² = 2k ≥ 4, with double zeros past the contact radius. Math Inc computed this zero pattern from the sin² factor of their integrals; here it is the tightness of the packing read on every sphere the lattice meets. A check in the Lean file walks the dependency cones and confirms that none of fourteen zero lemmas of the port is used, and that Math Inc’s own sign proofs use none of them either.</p>
  <p><b>Third reading: τ(2).</b> On an even unimodular lattice of rank 24 with roots the bound is not tight, and the identity keeps the root shell √2 that Leech lacks. Plain Poisson gives f(√2) = 𝓕f(√2) ({{phantom_eq_of}}); Euler–Poisson, with r(2) = 196560 + τ(2) · r(1) from Θ<sub>L</sub> = Θ<sub>Leech</sub> + r(1)Δ, gives √2 f′(√2) + √2 (𝓕f)′(√2) + 24 · 𝓕f(√2) + 2τ(2) f′(2) = 0 ({{tau_two_relation_of}}), whose zeros at √(2k), k ≥ 2, come from the law and the Leech shells. With Math Inc’s three values at √2 it gives τ(2) = −24 ({{tau_two_from_magic}}): every root costs 24 vectors of norm 4, and 24 is the dimension because Δ = η²⁴.</p>
  <p class="not"><b>Reading.</b> The identity is a virial theorem. At the self-dual scale the configuration is in equilibrium under compression and dilation; for the Gaussian that equilibrium is equipartition, d/4 per point at β = 1, and for a tight packing the contacts carry the whole virial, Σ r f′(r) = −d · f(0) over the N touching neighbours. The theorems are the identities; the mechanical words are a reading.</p>
  <p class="not"><b>What rests on what.</b> Proved, on the standard axioms: everything above with a theorem’s name. Taken from Math Inc’s corpus: the signs f ≤ 0 and 𝓕f ≥ 0, realness, the eigenvalue identities and f(0) = 𝓕f(0) = 1. The theorems built to use their computed values, {{kissing_from_slope}} with f′(2) and {{tau_two_from_magic}} with the values at √2, rest on whatever those values rest on.</p>
</section>
<div class="fig"><div class="two"><div class="chart"><h4>U(β) = β·⟨π‖v‖²⟩<sub>β</sub> on E₈ (blue) and Leech (orange)</h4><div class="cap">Computed from the theta coefficients. Both pass through d/4 at β = 1 (2 and 6, dashed), and U(β) + U(1/β) = d/2: the crossing law differentiated. Logarithmic in β</div><div id="c-dil"></div></div><div class="card"><div class="kv" id="dkv"></div></div></div></div>

<section class="story" id="joins">
  <h2>Flux, holes and the 691: the kissing law in the rest of the tree</h2>
  <p>The slope of the magic function at the kissing radius is a single number, and the tree already has it under three other names: the flux budget of the colour states, the temperature of a hole, and the 691 of Ramanujan’s congruence.</p>
  <p><b>Zeta in the slope.</b> On E₈ the slope in u = ‖x‖² is −ζ(−3) ({{e8_slope_zeta}}), because Θ<sub>E₈</sub> = E₄ and the q¹ coefficient of E₄ is 240 = 2/ζ(−3) ({{e8_kissing_zeta}}, {{two_forty}}). Each contact carries dilation −1/30 = B₄ ({{euler_g_contact}}), and 240 · B₄ = −8 = −d.</p>
  <p><b>Colour flux.</b> The 240 contacts are the colour states. E₈ is four copies of A₂ glued by the tetracode, and its roots are the 24 flux-free roots of A₂⁴ together with 27 colour states for each of the 8 nonzero tetracode words ({{kissingNumber_eight_eq_colour_states}}, {{e8Lattice_norm_sqrt_two_ncard_eq_colour_states}}). So the dilation −8 is shared out over the colour states, B₄ to each: −24/30 = −4/5 to the flux-free sector and −27/30 = −9/10 to each charged sector, −4/5 − 8 · 9/10 = −8. The four fluxes of the de Sitter walls are roots of E₈ ({{fluxes_in_E8}}), so each flux quantum is a contact and carries B₄.</p>
  <p><b>The holes.</b> The tree reads the rungs D = 8, 16, 24 as Kerr holes of mass D/4 and spin √(D − 1)/2, with outer horizons 7/2, 15/2, 23/2 ({{state_horizons}}). The d/4 law makes that mass a lattice quantity: D/4 is the mean of π‖v‖² over a self-dual lattice of rank D at its self-dual temperature β = 1 ({{quarter_law}}), 2 on E₈ and 6 on Leech. The tree’s rung temperature, which it reads as the hole’s temperature, is T(D) = 2<sup>D/4</sup> + 2<sup>1−D/4</sup> = (1 + 2<sup>D/2−1</sup>) · 2<sup>1−D/4</sup>, so 9/2, 129/8 and 2049/32 ({{state_temperature}}); its numerator 1 + 2<sup>D/2−1</sup> = σ<sub>D/2−1</sub>(2) is the T₂ eigenvalue of the Eisenstein vector of weight D/2.</p>
  <p><b>The 691.</b> Leech’s kissing number is the Eisenstein constant times the gap between two T₂ eigenvalues at 2, that of the Eisenstein vector, σ₁₁(2) = 2049, and that of Δ, τ(2) = −24: r(2) = (2/ζ(−11)) · (σ₁₁(2) − τ(2)) ({{leech_kissing_zeta}}, from the theta series of Leech). The eigenvalue 2049 is also the numerator of the rung-24 temperature, 32 · T(24) = σ₁₁(2) ({{rungTemp_twentyfour_sigma}}; a match of numbers), and τ(2) = −24 is also read off the magic function ({{tau_two_from_magic}}). The gap is 2073 = 3 · 691 ({{leech_two_ladder}}), which is Ramanujan’s congruence τ(n) ≡ σ₁₁(n) mod 691 at n = 2, and it is why the Leech slope quotient is the unit fraction −ζ(−11)/1382 = −1/65520 ({{leech_slope_zeta_u}}; {{leech_slope_zeta}} writes f′(2) in this form). The same 691 is the gap of Kneser’s walk on the two lattices of rank 16, 691 · t(p) ({{massGap_691}}). The magic function’s slope at the kissing radius, the Hecke gap of weight 12 and the temperature of the rung-24 hole are one number seen three ways.</p>
  <p><b>The throat.</b> The tree’s throat is the lattice sum of the Gaussian under the dilation flow, and over the genus of rank 24 it is least exactly at Leech, the optimal packing ({{throat_minimal_iff_optimal}}, {{leech_throat_cold_iff}}). Zero dilation charge is the throat’s equilibrium: on a self-dual lattice the flowed sum is stationary at unit scale, and the identity behind it is the d/4 law ({{quarter_law}}). The stationarity of the throat itself is stated in the header of the Lean file, not as a separate theorem.</p>
  <p class="not"><b>Readings.</b> Flux budget, the hole’s mass as an equipartition energy, the hole’s temperature as a Hecke eigenvalue: the identities are the theorems cited, and the physical words are readings, as in the section on readings below.</p>
</section>

<section class="story" id="flip">
  <h2>The flip and the dilation: the modular curve and the qubits</h2>
  <p>The Fourier transform reverses the dilation: 𝓕D = −D𝓕 for D = x·∇ + d/2 ({{fourier_dil}}). The golden qubit of B₂(167) has the same algebra. It lives on the golden plane, the −1 outcome of the Frobenius flip at 167. Its Z is the golden block’s energy, centred and normalised, and its X, the Galois swap 1/φ ↔ −φ, anticommutes with Z ({{Z_anticomm_X}}).</p>
  <p><b>One lemma.</b> The tree’s Frobenius-flip lemma says that for a self-adjoint involution W (Fricke, Atkin–Lehner, Frobenius on the supersingular classes) every W-fixed vector is orthogonal to every W-odd vector ({{inner_fixed_odd_vendored}}). In functional form, a functional the flip leaves invariant vanishes on what the flip makes odd ({{odd_unseen}}), and an operator the flip reverses sends flip-fixed vectors to flip-odd ones ({{anticomm_fixed_odd}}). Together: a flip-invariant functional sees nothing of what the flip reverses, on a state the flip fixes ({{flip_unbiased}}; through the tree’s lemma, {{flip_unbiased_inner}}). The flip need not be an involution: 𝓕 has order four. On the Dirac carrier the same lemma is {{mean_of_anticomm}}: an observable that anticommutes with the energy has zero mean in an eigenstate of nonzero energy.</p>
  <p>For the qubit the functional is ψ · w, the flip is Z, and the lemma is “definite in Z, unbiased in X” ({{definite_unbiased_from_flip}}, which strictly generalises {{definite_unbiased}}). The golden eigenvector (φ, −1) is fixed by Z ({{golden_definite}}), so its expectation of X is zero ({{golden_energy_unbiased_from_flip}}, a second proof by this route). For the packing the functional is the lattice sum, which Poisson summation makes invariant under 𝓕 on a self-dual lattice ({{lattice_sum_flip}}), and the lemma is zero dilation charge ({{dilation_unbiased}}). Split the sum and it is the statement of {{dilation_charge_zero}} ({{tsum_dil_split}}, {{dilation_charge_zero_from_flip}}): a second proof from the same two ingredients, Poisson summation and the Fourier transform of x·∇, organised by the lemma. So the d/4 law and the kissing law are the qubit’s “definite in Z, unbiased in X” for the Fourier transform: the part of a function that 𝓕 fixes, the Gaussian or f + 𝓕f, carries no net dilation on the lattice.</p>
  <p><b>The modular curve.</b> Put the packing’s Gaussians on the upper half-plane, g<sub>τ</sub>(x) = e<sup>πiτ‖x‖²</sup>. Dilating space by eᵗ is the modular dilation D<sub>2t</sub>, τ ↦ e<sup>2t</sup>τ ({{gauss_dilate}}); on the imaginary axis that is a translation by 2|t| along the geodesic ({{dilation_is_geodesic_translation_vendored}}). The Fourier transform is S: τ ↦ −1/τ, with the weight (τ/i)<sup>d/2</sup> ({{fourier_gauss_S}}, from the tree’s {{fourier_kernel}}). S reverses the modular dilation, S D<sub>t</sub> = D<sub>−t</sub> S ({{S_smul_diagMat_smul}}). The self-dual Gaussian e<sup>−π‖x‖²</sup> of the d/4 law is the Gaussian of τ = i ({{gaussianS_eq_gauss_I}}), and its self-duality is S · i = i ({{fourier_gauss_I}}, {{S_smul_I}}; {{fourier_gaussianS_from_S}} is a second proof of {{fourier_gaussianS}}): the packing’s self-dual scale is the elliptic point of order two of the modular curve.</p>
  <p><b>The d/2 cancels the weight.</b> Normalise the dilation unitarily, U<sub>t</sub>g(x) = e<sup>dt/2</sup>g(eᵗx), whose generator is D. On the self-dual Gaussian’s orbit the Fourier transform reverses this flow exactly, 𝓕U<sub>t</sub> = U<sub>−t</sub>𝓕, with no weight left ({{fourier_reverses_flow}}). The normaliser e<sup>dt/2</sup> = (Im τ)<sup>d/4</sup> at τ = D<sub>2t</sub> · i cancels the weight of S, and the proof is S D<sub>−2t</sub> = D<sub>2t</sub> S on ℍ. The law on every function is the Fourier transform of a dilation, which the tree has in rank one as Berry–Keating’s {{fhat_dilate}}; what is new is that it is S reversing the geodesic flow. The five facts are one theorem ({{packing_modular_dictionary}}).</p>
  <p><b>Growth.</b> The qubit grows by Hecke’s recursion at 2. Its powers T<sub>2ᵏ</sub> carry one angle through every dimension k + 1 ({{golden_resonance}}), and one step up is the Galois swap, T₄ = X T₂ X ({{T4_eq_conj}}). That T₂ acts on the two-dimensional golden block of B₂(167). Leech’s T₂ acts on forms of weight 12, where the kissing number is the gap between the T₂ eigenvalues of the Eisenstein vector and of Δ, times 2/ζ(−11) ({{leech_kissing_zeta}}). Both contain the dilation τ ↦ 2τ, a step of log 2 along the geodesic. <i>Reading:</i> the qubit’s growth is the dilation flow taken in steps of log 2, each step conjugated by the flip.</p>
  <p class="not"><b>What is proved.</b> These are theorems: the lemma, with its instances on the golden qubit and on the lattice sum; 𝓕D = −D𝓕; the flip invariance of the lattice sum; and the dictionary (dilation is the modular dilation, 𝓕 is S with its weight, S D<sub>t</sub> = D<sub>−t</sub> S, the self-dual Gaussian at the fixed point of S, the weight cancelled by the d/2 of the unitary flow). Two things are readings. One is that the d/4 law is {{neumann_at_I}} for (Im τ)<sup>d/4</sup>|Θ<sub>Λ</sub>|: the tree proves it by Poisson summation, not by differentiating Θ<sub>Λ</sub>, and for a general g zero dilation charge is evenness on the scale line s ↦ 1/s, not on ℍ. The other is that the qubit’s Hecke growth is the dilation flow: the qubit’s T₂ and Leech’s T₂ act on different spaces.</p>
</section>

<section class="story" id="rung">
  <h2>Rung 8</h2>
  <p>For E₈ the partition function is a single known modular form: Ẑ<sub>E₈</sub>(β) = E₄(iβ) ({{twinZ_e8_eq_E4}}), so the extremal theory at c = 4 has exactly 240 σ₃(n) states at Δ = n ({{e8_spectrum}}). Through the tree’s Mellin bridge of November (<span class="mono">RH.E8Absorption</span>), its Mellin transform in the inverse temperature is the ladder’s rung 8:</p>
  <p style="text-align:center">∫₀<sup>∞</sup> (Ẑ<sub>E₈</sub>(β) − 1) β<sup>w−1</sup> dβ = π<sup>−w</sup> Γ(w) · 240 · 2<sup>−w</sup> ζ(w) ζ(w − 3) for Re w &gt; 4 ({{twinZ_e8_mellin_zeta}}).</p>
  <p>The temperature of the theory and the ladder’s variable are Mellin partners, and the two zetas are the σ₃ of the degeneracies. For Leech the tree had the corresponding identity of L-functions already: ζ(s) ζ(s − 11) = L(Δ, s) + (691/65520) Z<sub>Leech</sub>(s) ({{leech_identity}}).</p>
  <p class="not"><b>What this is not.</b> No theorem relates this β to a Hawking temperature κ/2π. Rung 8 is both the line Re w = 2 of this Mellin variable and the Kerr hole of mass 8/4 on the ladder, because both are defined as D/4.</p>
</section>

<section class="story" id="designs">
  <h2>Designs</h2>
  <p>A finite set on a sphere is a t-design if the average of every polynomial of degree at most t over the set equals its average over the sphere. The 240 roots of E₈ are a 7-design and no better ({{e8_isDesign_iff}}). The 196560 minimal vectors of Leech are an 11-design and not a 12-design, in the tree’s moment form ({{minQ_isDesign_iff}}): the 11 comes from Bannai–Sloane’s vanishing Gegenbauer sums ({{kiss_gegenbauerDesign}}) through Delsarte’s equivalence ({{isDesign_iff_isDesignDelsarte}}), and the 12 fails because one sum does not vanish.</p>
  <p>That sum can be computed. Take a = (1, i, 0, …, 0). Its square is 0, so ℓ<sub>a</sub>(x) = x₀ + i x₁ raised to any power k is harmonic. Summed over the minimal vectors of √8 Λ, (x₀ + i x₁)<sup>k</sup> is 0 for k ≤ 11, and for k = 12 its real part is −9909043200, which is −37800 on Λ itself ({{re_sum_minF}}, {{re_sum_shell_two}}). The picture computes these sums for every k up to 16 and for any two coordinates you choose. The value at 12 is the same for every pair.</p>
  <p>Every shell of Leech behaves the same way. For an even unimodular lattice the theta series weighted by ℓ<sub>a</sub><sup>k</sup> is a modular form of weight n/2 + k ({{exists_isoForm}}). Leech has no vector of squared length 2, so for Leech that form vanishes to order 2 at the cusp. In degrees 1 to 11, and in 13, 14 and 15, there is no such form, and every shell sum vanishes ({{leech_harmonic_eq_zero}}). In degree 12 the only such form is Δ², so the sums over the shell S<sub>m</sub> are a single constant times d₂(m), the coefficient of q<sup>m</sup> in Δ² = q² − 48q³ + 1080q⁴ − … ({{leech_harmonic_twelve}}).</p>
</section>
<div class="fig"><div class="controls"><button class="btn sm" id="pnew">another pair of coordinates</button> <span class="muted" id="psay"></span></div><div class="two"><div class="chart"><h4>Σ (x<sub>i</sub> + i x<sub>j</sub>)<sup>k</sup> over the 196560 minimal vectors</h4><div class="cap">Real part, on a logarithmic scale; a grey tick is exactly 0. Orange: degree 12</div><div id="c-shell"></div></div><div class="card"><div class="kv" id="pkv"></div></div></div></div>

<section class="story" id="delta">
  <h2>Δ² and Lehmer’s question</h2>
  <p>So a shell S<sub>m</sub> of Leech kills every harmonic weight ℓ<sub>a</sub><sup>12</sup> exactly when d₂(m) = 0 ({{isIsoDesign_twelve_iff}}). This is the rank-24 form of a statement the tree has at rank 8: a shell of E₈ is an 8-design exactly when Ramanujan’s τ(n) = 0 ({{lehmerTau_iff_no_design}}), so Lehmer’s conjecture, τ(n) ≠ 0, says that no shell of E₈ is an 8-design. In both ranks the cusp form that measures the failure of the design is the one the lattice is forced into by its lack of short vectors: Δ at weight 4 + 8, Δ² at weight 12 + 12.</p>
  <p>At weight 24 the cusp forms make a space of dimension 2, spanned by two Hecke eigenforms f₊ and f₋ with a(2) = 540 ± 12√144169. The tree had them, characterised by the Hecke relation at 2; the join shows that each is an eigenform of the tree’s Hecke operator at 2 ({{heckeT_two_eq}}), and that their difference is a multiple of Δ²: f₊ − f₋ = 24√144169 · Δ² ({{sub_eq_smul_deltaSq}}, {{d2_eq_eigen}}). So a Leech shell is a 12-design exactly where the two eigenforms have the same coefficient, and the Lehmer-type statement for Δ², d₂(m) ≠ 0 for m ≥ 2, says that the two conjugate eigenforms of weight 24 share no coefficient past q ({{lehmerDeltaSq_iff_eigen}}).</p>
  <p>For m below 50 it is proved. Mathlib’s Δ is identified with the port’s coefficient sequence, so d₂(m) is the port’s coefficient of Δ² ({{d2_eq_coeffDeltaSq}}), and the port’s table, checked by the Lean kernel, has no zero from m = 2 to 49 ({{lehmerDeltaSq_lt_fifty}}). No shell S₂, …, S₄₉ of Leech is a 12-design ({{not_isIsoDesign_twelve_lt_fifty}}). And for infinitely many m beyond: τ(n) is odd exactly when n is an odd square, the swap i ↦ m − i pairs the terms of Σ τ(i)τ(m − i) and leaves τ(m/2)², so d₂(m) is odd exactly when m = 2k² with k odd, and an odd number is not 0 ({{odd_d2Z_iff}}, {{d2_two_mul_sq_ne_zero}}). Mod 23 the picture moves to level 23. By Wilton’s congruence d₂(m) is, mod 23, the coefficient of η(z)²η(23z)² ({{d2Z_mod23}}). Classically that is the λ-part of the golden newform of level 23, whose coefficients are x + yλ with λ² + λ − 1 = 0 (by Hecke’s identity, open in the tree and checked by its kernel to q⁶⁰); for m &lt; 50 the tree checks d₂(m) ≡ y<sub>m</sub> mod 23 directly ({{d2Z_golden_lt_fifty}}). The Brandt matrix B₂ on the three supersingular curves at 23, the prime the tree calls the Leech prime, is annihilated mod 23 by the polynomial of T₂ on the weight-24 forms ({{brandt23_weight24_mod23}}), which there is (X − 3)(X² + X − 1), golden ({{hecke_two_poly_golden_mod23}}): Serre’s congruence between weight 24 at level 1 and the supersingular curves at 23. It gives no new d₂(m) ≠ 0. This is the classical congruence Δ² ≡ Δ(q²) mod 2, squaring being Frobenius in characteristic 2, now proved in the tree and read through the Leech shells; the set of such m is infinite but has density zero. The picture draws both eigenforms’ coefficients, divided by m<sup>11.5</sup>; the gap between them at m is 24√144169 |d₂(m)|/m<sup>11.5</sup>. It does not close for m &lt; 50 or at any m = 2k² with k odd, and elsewhere it is computed, not proved.</p>
</section>
<div class="fig"><div class="chart"><h4>The coefficients of the two eigenforms of weight 24, a(m)/m<sup>11.5</sup></h4><div class="cap">Blue: f₊. Orange: f₋. The grey bar between them is the coefficient of Δ². Shaded: m &lt; 50, where d₂(m) ≠ 0 is a theorem, as it is at m = 50 and 2k² generally (k odd); the rest beyond 50 is computed here</div><div id="c-eigen"></div></div><div class="kv" id="ekv" style="max-width:640px;margin-top:10px"></div></div>

<section class="story" id="readings">
  <h2>Readings: colour, flux, holes</h2>
  <p class="not"><b>What follows is reading.</b> Each paragraph names what is proved, then what the tree reads into it. The readings are the author’s, and the files mark them as readings or claims.</p>
  <p><b>Colour flux.</b> E₈ is four copies of A₂ glued by the tetracode ({{e8_glue}}), and the glue is the part of the centre of SU(3)⁴ that cannot be seen ({{centre_invisible}}). Each root carries four colour charges. The roots whose charges are a nonzero word of the tetracode are, one for one, the choices of a colour state, one of 1, 3 or 3̄, in each slot ({{roots_states}}). So 240 = 4·6 + 8·27 ({{kissingNumber_eight_eq_colour_states}}; the thesis’s other two counts, D₄ + D₄ and A₄ + A₄, are {{kissingNumber_eight_eq_gluing_counts}}), and the 240 balls that touch one ball of the densest packing in dimension 8 are these states ({{e8Lattice_norm_sqrt_two_ncard_eq_colour_states}}). <i>Reading:</i> the contacts of the densest 8-dimensional packing are the states of four SU(3) fluxes. The picture sorts the 240 roots by their charges with the formula of the Lean.</p>
</section>
<div class="fig"><div class="controls"><span class="muted" id="colsay">click a word</span></div><div class="two"><div class="chart"><h4>The 240 roots of E₈ by their four colour charges</h4><div class="cap">The nine words of the tetracode, w₂ = w₀ + w₁, w₃ = w₀ + 2w₁ (mod 3). Grey: no flux. Red: 3. Blue: 3̄. The number is how many roots carry that word</div><div id="c-col"></div></div><div class="card"><div class="kv" id="colkv"></div></div></div></div>
<section class="story">
  <p><b>The walls of a de Sitter vacuum.</b> In the vacuum of De Luca, Silverstein and Torroba the lattice of walls is E₈ ⊕ U ({{split_gram}}), its four fluxes are roots of that E₈ ({{fluxes_in_E8}}), the fractional period −1/3 of the wall is the norm of the A₂ part of an E₈ root, modulo 1 ({{wall_period_eq_glue}}), and the fluxes are octavians ({{flux_octavians}}). The colour centre and the wall’s clock and shift share one cube root of unity ({{clock_shift_centre}}), and the vacuum’s flux is the Eisenstein unit ({{castQ_fluxOmega}}). <i>Reading:</i> real roots are fluxes and null roots branes (Brown, Ganor and Helfgott, credited in the file); that positive Λ is the critical line is a claim.</p>
  <p><b>Four cubes.</b> Four SU(2) cube fluxes at a face obey the corner rule of four glued E₈ ({{four_cubes_glue}}). <i>Claim:</i> the tower of glued E₈ is Barnes–Wall and is the flux lattice of four-dimensional Yang–Mills; that the tower is Barnes–Wall is not proved.</p>
  <p><b>The rungs as holes.</b> The rungs D = 8, 16 and 24, the ranks of E₈, of the two lattices of rank 16 and of the Niemeier lattices, read as Kerr holes with mass D/4 and spin √(D − 1)/2: inner horizon ½ and outer horizons 7/2, 15/2, 23/2 ({{state_horizons}}), surface gravities 3/28, 7/120, 11/276 ({{state_kappa}}), entropies 14π, 60π, 138π ({{state_entropy}}), Hawking–Page temperatures 9/2, 129/8, 2049/32 ({{state_temperature}}). Rung 8 is E₈’s Epstein zeta ({{rung_eight_is_E8}}), and the Myers–Perry holes in 8, 16, 24, 32 dimensions have 3, 7, 11, 15 planes of rotation ({{spin_vertex_myersPerry}}). <i>Reading:</i> the lattice is the hole. The theorems are identities of the rung’s quadratic, and the disclaimer of Rung 8 applies: no theorem relates the temperature of the partition function to a Hawking temperature.</p>
  <p><b>Crystals and the hand of a universe.</b> For a spinning hole, M⁴ − M²a² + a⁴ is the theta series of E₈ at the hole’s own time and scale ({{hole_is_four_crystals}}); every even unimodular lattice of rank 24 weighs the handedness Im(F³)² by its roots, and Leech gives the least weight, 7/12 ({{leech_sees_hand}}). The files say themselves that they give no mechanism.</p>
  <p><b>Rank 16 and strings.</b> The gap 691·t(p) is compared in the tree with the weak mixing angle, with no derivation, and the rank-18 equivalence of E₈ ⊕ E₈ and D₁₆⁺ is read as the two heterotic strings; both are marked as readings.</p>
  <p><b>Leech as the vacuum.</b> <i>Claim:</i> the roots of a Niemeier lattice are massless charged states, so the 23 lattices with roots are vacua with gauge groups and Leech, with none, is the vacuum. What is proved is the packing side above: only the rootless class is optimal, and the throat is least there.</p>
  <p><b>What the thesis read, and what is left.</b> The thesis’s Yang–Mills closure read E₈ in dimension 8 and Leech in 24 as a cascade, and its Lean stated those identifications as placeholders (<span class="mono">Prop := True</span>, with <span class="mono">sorry</span>). The port now proves what the placeholders named, and the cascade itself is a named hypothesis of the tree, not a theorem.</p>
</section>

<section id="open-s">
  <h2>What is proved, and what is not</h2>
  <p class="not"><b>Proved</b>, in Lean, on the three standard axioms: every statement above that carries a theorem’s name, with the hypotheses of its file.</p>
  <ul class="open">
    <li><b>Lehmer for Δ²</b> is a named statement, <span class="mono">LehmerDeltaSq</span>, proved for m &lt; 50 and for every m = 2k² with k odd; for the other m, where d₂(m) is even, the parity says nothing, and the congruences mod 23 and 691 are the next step.</li>
    <li><b>Isotropic and harmonic.</b> The shell statements are proved for the weights ℓ<sub>a</sub><sup>k</sup> with a isotropic. That these span the harmonic polynomials of degree k is classical but not in the tree, so for shells other than the minimal one the moment form of a design is not derived.</li>
    <li><b>Hecke at every prime.</b> f₊ and f₋ are eigenforms of T₂. That they are eigenforms of every T<sub>p</sub> needs T<sub>p</sub> T₂ = T₂ T<sub>p</sub>, which the tree does not prove; so the reading “a₊(p) = a₋(p) exactly when T<sub>p</sub> is scalar on the cusp forms of weight 24” is not stated.</li>
    <li><b>The Leech Mellin bridge</b>, the analogue of rung 8 for c = 12 in the temperature, is not built; the tree has the identity of L-functions instead. The Epstein minimum from Lemma 6.2 is in the tree, but Leech’s sum is not rewritten as (65520/691)·2<sup>−s</sup>(ζ(s)ζ(s − 11) − L(Δ, s)).</li>
    <li><b>Universal optimality</b> rests on one named statement, <span class="mono">CKMRVLemma62</span>, a published lemma; the periodic case, every lattice, every Gaussian mixture and inverse power, and the Epstein series follow from it in Lean. Its proof, the Fourier interpolation theorem (a radial function fixed by its values and its transform’s on the shells √(2n), with a magic function for every shell), is the next large build. Configurations that are not periodic are not covered.</li>
    <li><b>The flux and hole readings</b> are readings; the theorems under them are what the page names.</li>
    <li><b>What the packing theorems cannot do.</b> The Cohn–Elkies bound is a ceiling on gaps: its dual says a light state must exist. Its tools are abelian, and U(1) passes every test it can pose, so it gives no input to the Yang–Mills mass gap.</li>
  </ul>
  <details class="card"><summary>The theorems on this page</summary><p class="note">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files.</p><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + r'''
// the sphere-packing proof and its joins (scripts/spherepackingview.py)
const SPD = __DATA__;
const pop = w => { let c = 0; while (w){ c += w & 1; w >>>= 1; } return c; };
// ---------- the Golay code from golayLeech, and the 196560 minimal vectors of √8 Λ as RH.LeechLattice defines them ----------
const ROWS = SPD.G.map(r => r.reduce((m, b, i) => m | (b << i), 0)), CODE = [0]; ROWS.forEach(r => { const n = CODE.length; for (let i = 0; i < n; i++) CODE.push(CODE[i] ^ r); });
const NV = 196560, MVX = new Int8Array(NV * 24); let nv = 0;
for (let k = 0; k < 24; k++) for (const c of CODE){ const o = nv * 24; for (let i = 0; i < 24; i++){ const b = c >> i & 1; MVX[o + i] = i === k ? (b ? 3 : -3) : (b ? -1 : 1); } nv++; }   // oddVec
for (let i = 0; i < 24; i++) for (let j = i + 1; j < 24; j++) for (const si of [4, -4]) for (const sj of [4, -4]){ const o = nv * 24; MVX[o + i] = si; MVX[o + j] = sj; nv++; }   // fourVec
const OCT = CODE.filter(c => pop(c) === 8);
for (const c of OCT){ const P = []; for (let i = 0; i < 24; i++) if (c >> i & 1) P.push(i); for (let s = 0; s < 256; s++){ if (pop(s) % 2) continue; const o = nv * 24; P.forEach((i, k) => MVX[o + i] = s >> k & 1 ? -2 : 2); nv++; } }   // octVec
const dot = (a, b) => { let s = 0; for (let i = 0; i < 24; i++) s += MVX[a * 24 + i] * MVX[b * 24 + i]; return s; };

// ---------- the LP polynomial and the inner products ----------
const f24 = t => (t + 1) * (t + .5) ** 2 * (t + .25) ** 2 * t * t * (t - .25) ** 2 * (t - .5), ROOTS = [-1, -.5, -.25, 0, .25, .5];
const a0num = (() => { const n = 20000, h = 2 / n, w = t => (1 - t * t) ** 10.5; let A = 0, B = 0; for (let i = 0; i <= n; i++){ const t = -1 + i * h, c = i === 0 || i === n ? 1 : i % 2 ? 4 : 2; A += c * f24(t) * w(t); B += c * w(t); } return A / B; })();
let yi = 0;
function drawLP(){ const W = 460, H = 300, x0 = -1, x1 = .56, r4 = v => Math.sign(v) * Math.abs(v) ** .25, pts = []; for (let i = 0; i <= 600; i++){ const t = x0 + i * (x1 - x0) / 600; pts.push([t, r4(f24(t))]); }
  const lo = Math.min(...pts.map(p => p[1])) * 1.08, hi = Math.max(...pts.map(p => p[1])) * 1.08, Xs = t => 46 + (t - x0) / (x1 - x0) * (W - 62), Ys = v => 20 + (hi - v) / (hi - lo) * (H - 56);
  let s = `<g class="ax"><line x1="46" x2="${W - 16}" y1="${Ys(0)}" y2="${Ys(0)}"/><line x1="${Xs(.5)}" x2="${Xs(.5)}" y1="16" y2="${H - 36}" stroke-dasharray="4 4"/></g>` + [-1, -.5, 0, .5].map(t => txt(Xs(t), H - 16, num(t), 'text-anchor="middle"')).join('') + txt(Xs(.5) - 6, 30, 't = ½', 'text-anchor="end"') + `<path d="${line(pts, Xs, Ys)}" fill="none" stroke="var(--s1)" stroke-width="2.2"/>` + ROOTS.map(t => `<circle cx="${Xs(t)}" cy="${Ys(0)}" r="5" fill="var(--s2)" data-tip="root t = ${num(t)}"/>`).join('');
  svg('c-lp', W, H, 'the polynomial f24 on the interval from −1 to one half', s);
  const cnt = {}; for (let b = 0; b < NV; b++) if (b !== yi){ const t = dot(b, yi) / 32; cnt[t] = (cnt[t] || 0) + 1; } const ks = Object.keys(cnt).map(Number).sort((a, b) => a - b), mx = Math.max(...Object.values(cnt)), Xb = t => 50 + (t + 1) / 1.5 * (W - 90), Yb = n => H - 40 - Math.log10(n + 1) / Math.log10(mx + 1) * (H - 76);
  let q = `<g class="ax"><line x1="34" x2="${W - 16}" y1="${Yb(0)}" y2="${Yb(0)}"/></g>` + ks.map(t => `<rect x="${Xb(t) - 16}" y="${Yb(cnt[t])}" width="32" height="${Yb(0) - Yb(cnt[t])}" rx="3" fill="var(--s1)" data-tip="t = ${num(t)}: ${cnt[t]}"/>` + txt(Xb(t), Yb(cnt[t]) - 6, cnt[t].toLocaleString('en-US'), 'text-anchor="middle"') + txt(Xb(t), H - 16, num(t), 'text-anchor="middle"')).join('');
  svg('c-ip', W, H, 'the inner products of the minimal vectors with one of them', q);
  $('ysay').textContent = `y = (${Array.from(MVX.slice(yi * 24, yi * 24 + 24)).join(', ')})`;
  kv('lpkv', [['minimal vectors built', nv.toLocaleString('en-US')], ['f(1)', '2025/1024'], ['a₀ from the Lean', `${SPD.a0[0]}/${SPD.a0[1]}`], ['a₀ by quadrature here', a0num.toExponential(10)], ['f(1)/a₀', (2025 * SPD.a0[1] / (1024 * SPD.a0[0])).toLocaleString('en-US')]]);
  const want = {'-1': 1, '-0.5': 4600, '-0.25': 47104, '0': 93150, '0.25': 47104, '0.5': 4600};
  $('c-ip').dataset.ok = nv === NV && ks.length === 6 && ks.every(t => want[String(t)] === cnt[t]) && ks.every(t => ROOTS.includes(t));
  $('c-lp').dataset.ok = 2025 * SPD.a0[1] === 196560 * 1024 * SPD.a0[0] && Math.abs(a0num / (SPD.a0[0] / SPD.a0[1]) - 1) < 1e-7 && ROOTS.every(t => Math.abs(f24(t)) < 1e-15) && [...Array(200)].every((_, i) => f24(-1 + 1.5 * i / 199) <= 1e-18) && Math.abs(f24(1) - 2025 / 1024) < 1e-12; }
$('ynew').onclick = () => { yi = Math.floor(Math.random() * NV); drawLP(); };

// ---------- the q-series: σ, E₄, E₆, Δ, the Leech theta, Δ², the two eigenforms; exact, in BigInt ----------
const NN = 61, sig = k => { const s = Array(NN).fill(0n); for (let d = 1; d < NN; d++) for (let m = d; m < NN; m += d) s[m] += BigInt(d) ** BigInt(k); return s; }, S3 = sig(3), S5 = sig(5), S11 = sig(11);
const E4 = S3.map((x, n) => n ? 240n * x : 1n), E6 = S5.map((x, n) => n ? -504n * x : 1n), mulS = (a, b) => { const r = Array(NN).fill(0n); for (let i = 0; i < NN; i++) if (a[i]) for (let j = 0; i + j < NN; j++) r[i + j] += a[i] * b[j]; return r; };
const PR = Array(NN).fill(0n); PR[0] = 1n; for (let n = 1; n < NN; n++) for (let r = 0; r < 24; r++) for (let i = NN - 1; i >= n; i--) PR[i] -= PR[i - n];
const TAU = Array(NN).fill(0n); for (let i = 0; i + 1 < NN; i++) TAU[i + 1] = PR[i];
const E43 = mulS(mulS(E4, E4), E4), E62 = mulS(E6, E6), LEECH = S11.map((x, n) => n ? 65520n * (x - TAU[n]) / 691n : 1n), LEECHok = S11.every((x, n) => !n || (65520n * (x - TAU[n])) % 691n === 0n);
const D2 = mulS(TAU, TAU), G1 = mulS(TAU, E43), G2 = mulS(TAU, E62), R144 = Math.sqrt(144169), SP = 540 + 12 * R144, SM = 540 - 12 * R144;
const coefA = (s, m) => ((1032 + s) * Number(G1[m]) + (696 - s) * Number(G2[m])) / 1728;

// ---------- the partition functions ----------
const E8C = E4.map(Number), LC = LEECH.map(Number), E83 = E43.map(Number), Z = (C, b) => C.reduce((s, c, n) => s + c * Math.exp(-2 * Math.PI * n * b), 0);
function drawTwin(){ const W = 460, H = 320, L = Math.log10, bl = .25, bh = 4, Xs = b => 44 + (L(b) - L(bl)) / (L(bh) - L(bl)) * (W - 60), F = (C, c, b) => b ** (c / 2) * Z(C, b), top = 4.2, Ys = v => H - 36 - L(v) / top * (H - 60);
  const curve = (C, c) => { const p = []; for (let i = 0; i <= 200; i++){ const b = bl * (bh / bl) ** (i / 200); p.push([b, F(C, c, b)]); } return p; };
  let s = '<g class="ax">' + [1, 10, 100, 1000, 10000].map(v => `<line x1="44" x2="${W - 16}" y1="${Ys(v)}" y2="${Ys(v)}"/><text x="38" y="${Ys(v) + 4}" text-anchor="end">${v >= 1000 ? '10' + (v === 1000 ? '³' : '⁴') : v}</text>`).join('') + `<line x1="${Xs(1)}" x2="${Xs(1)}" y1="16" y2="${H - 36}" stroke-dasharray="4 4"/></g>` + [.25, .5, 1, 2, 4].map(b => txt(Xs(b), H - 16, num(b), 'text-anchor="middle"')).join('') + txt(W - 8, H - 32, 'β', 'text-anchor="end"');
  s += `<path d="${line(curve(E8C, 4), Xs, v => Ys(Math.min(v, 10 ** top)))}" fill="none" stroke="var(--s1)" stroke-width="2.2"/><path d="${line(curve(LC, 12), Xs, v => Ys(Math.min(v, 10 ** top)))}" fill="none" stroke="var(--s2)" stroke-width="2.2"/>`;
  svg('c-twin', W, H, 'beta to the c over 2 times the partition function, for E8 and Leech', s);
  const bs = [.3, .5, .8, 1.3, 2.2, 3.5]; $('c-twin').dataset.ok = bs.every(b => Math.abs(F(E8C, 4, b) / F(E8C, 4, 1 / b) - 1) < 1e-10 && Math.abs(F(LC, 12, b) / F(LC, 12, 1 / b) - 1) < 1e-10) && LEECHok && LEECH[1] === 0n && LEECH[2] === 196560n && LEECH[3] === 16773120n && NV === Number(LEECH[2]) && E4[1] === 240n;
  const V = 460, cl = .5, ch = 3, Xc = b => 44 + (b - cl) / (ch - cl) * (V - 60), lo = -13, hi = 4, Yc = v => 20 + (hi - L(v)) / (hi - lo) * (H - 56), cc = C => { const p = []; for (let i = 0; i <= 200; i++){ const b = cl + (ch - cl) * i / 200; p.push([b, Z(C, b) - 1]); } return p; };
  let q = '<g class="ax">' + [4, 0, -4, -8, -12].map(e => `<line x1="44" x2="${V - 16}" y1="${Yc(10 ** e)}" y2="${Yc(10 ** e)}"/><text x="38" y="${Yc(10 ** e) + 4}" text-anchor="end">10${e < 0 ? '⁻' : ''}${String(Math.abs(e)).split('').map(d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join('')}</text>`).join('') + '</g>' + [.5, 1, 1.5, 2, 2.5, 3].map(b => txt(Xc(b), H - 16, num(b), 'text-anchor="middle"')).join('') + txt(V - 8, H - 32, 'β', 'text-anchor="end"');
  q += `<path d="${line(cc(E83), Xc, Yc)}" fill="none" stroke="var(--muted)" stroke-width="2.2"/><path d="${line(cc(LC), Xc, Yc)}" fill="none" stroke="var(--s2)" stroke-width="2.2"/>`;
  svg('c-cold', V, H, 'the partition function minus one for Leech and for three copies of E8', q);
  $('c-cold').dataset.ok = [1, 1.5, 2, 3].every(b => Z(LC, b) < Z(E83, b)) && E43[1] === 720n && E43.every((e, n) => e - 720n * TAU[n] === LEECH[n]); }

// ---------- the isotropic sums on the minimal shell ----------
let pi = 0, pj = 1;
function drawShell(){ const cnt = new Map(); for (let b = 0; b < NV; b++){ const key = MVX[b * 24 + pi] * 16 + MVX[b * 24 + pj]; cnt.set(key, (cnt.get(key) || 0) + 1); }
  const sums = []; for (let k = 1; k <= 16; k++){ let re = 0n, im = 0n; for (const [key, n] of cnt){ const a = BigInt(Math.round(key / 16)), b = BigInt(key - Math.round(key / 16) * 16); let zr = 1n, zi = 0n; for (let e = 0; e < k; e++){ [zr, zi] = [zr * a - zi * b, zr * b + zi * a]; } re += BigInt(n) * zr; im += BigInt(n) * zi; } sums.push([re, im]); }
  const W = 460, H = 300, top = 16, Xs = k => 40 + (k - .5) / 16 * (W - 56), Ys = v => H - 36 - v / top * (H - 60);
  let s = '<g class="ax">' + [0, 4, 8, 12, 16].map(e => `<line x1="40" x2="${W - 16}" y1="${Ys(e)}" y2="${Ys(e)}"/><text x="34" y="${Ys(e) + 4}" text-anchor="end">10${String(e).split('').map(d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join('')}</text>`).join('') + '</g>';
  sums.forEach(([re], i) => { const k = i + 1, v = re === 0n ? 0 : Math.log10(Math.abs(Number(re))); s += re === 0n ? `<rect x="${Xs(k) - 9}" y="${Ys(0) - 2}" width="18" height="3" fill="var(--muted)" data-tip="k = ${k}: 0"/>` : `<rect x="${Xs(k) - 9}" y="${Ys(v)}" width="18" height="${Ys(0) - Ys(v)}" rx="2" fill="var(${k === 12 ? '--s2' : '--s1'})" data-tip="k = ${k}: ${re.toLocaleString('en-US')}"/>`; s += txt(Xs(k), H - 16, k, 'text-anchor="middle"'); });
  svg('c-shell', W, H, 'the isotropic power sums over the minimal vectors, degree 1 to 16', s);
  const r12 = sums[11][0]; $('psay').textContent = `coordinates ${pi} and ${pj}`;
  kv('pkv', [['degree 12, √8 Λ', r12.toLocaleString('en-US')], ['degree 12, Λ (÷ 8⁶)', (Number(r12) / 262144).toLocaleString('en-US')], ['degree 16, √8 Λ', sums[15][0].toLocaleString('en-US')], ['degrees 1–11, 13–15', sums.every(([re, im], i) => (i === 11 || i === 15) || (re === 0n && im === 0n)) ? 'all exactly 0' : 'not all 0']]);
  $('c-shell').dataset.ok = sums.every(([re, im], i) => (i === 11 || i === 15) || (re === 0n && im === 0n)) && r12 === -9909043200n && sums[11][1] === 0n && sums[15][0] !== 0n; }
$('pnew').onclick = () => { pi = Math.floor(Math.random() * 24); do pj = Math.floor(Math.random() * 24); while (pj === pi); drawShell(); };

// ---------- the two eigenforms and Δ² ----------
function drawEigen(){ const M = 60, W = 940, H = 340, Xs = m => 46 + (m - .5) / M * (W - 62), nrm = m => m ** 11.5, top = Math.ceil(Math.max(...[...Array(M)].map((_, i) => Math.max(Math.abs(coefA(SP, i + 1)), Math.abs(coefA(SM, i + 1))) / nrm(i + 1))) * 1.15), Ys = v => H / 2 - 8 - v / top * (H / 2 - 30);
  let s = `<rect x="${Xs(.5)}" y="16" width="${Xs(49.5) - Xs(.5)}" height="${H - 52}" fill="var(--s1)" fill-opacity=".05"/><g class="ax">` + [-top, -top / 2, 0, top / 2, top].map(v => `<line x1="46" x2="${W - 16}" y1="${Ys(v)}" y2="${Ys(v)}"/><text x="40" y="${Ys(v) + 4}" text-anchor="end">${num(v)}</text>`).join('') + '</g>' + [1, 10, 20, 30, 40, 50, 60].map(m => txt(Xs(m), H - 16, m, 'text-anchor="middle"')).join('');
  for (let m = 1; m <= M; m++){ const p = coefA(SP, m) / nrm(m), q = coefA(SM, m) / nrm(m), c = (v) => Math.max(-top, Math.min(top, v)); s += `<line x1="${Xs(m)}" x2="${Xs(m)}" y1="${Ys(c(p))}" y2="${Ys(c(q))}" stroke="var(--muted)" stroke-opacity=".55" stroke-width="3"/><circle cx="${Xs(m)}" cy="${Ys(c(p))}" r="3.6" fill="var(--s1)" data-tip="m = ${m}: a₊/m^11.5 = ${num(p, 3)}"/><circle cx="${Xs(m)}" cy="${Ys(c(q))}" r="3.6" fill="var(--s2)" data-tip="m = ${m}: a₋/m^11.5 = ${num(q, 3)}; d₂(${m}) = ${D2[m].toLocaleString('en-US')}"/>`; }
  svg('c-eigen', W, H, 'the coefficients of the two eigenforms of weight 24, normalised', s);
  const T = SPD.T.map(BigInt), tabOk = T.every((t, m) => t === 1728n * 1728n * D2[m]) && T.every((t, m) => m < 2 || t !== 0n), noZero = D2.every((d, m) => m < 2 || d !== 0n);
  kv('ekv', [['a(2) of f₊, f₋', `540 ± 12√144169 = ${num(SP, 3)}, ${num(SM, 3)}`], ['d₂(2), d₂(3), d₂(4)', `${D2[2]}, ${D2[3]}, ${D2[4]}`], ['1728² d₂(m) against the port’s table, m < 50', tabOk ? 'all 50 agree' : 'disagree'], [`d₂(m) ≠ 0 for 2 ≤ m ≤ ${NN - 1}`, noZero ? 'yes (m ≥ 50 computed here, not a theorem)' : 'no']]);
  $('c-eigen').dataset.ok = tabOk && D2[2] === 1n && D2[3] === -48n && D2[4] === 1080n && G1.every((g, m) => g - G2[m] === 1728n * D2[m]) && G1[1] === 1n && G2[1] === 1n && 1032n * G1[4] + 696n * G2[4] === 1728n * 12080128n && 1032n * G1[2] + 696n * G2[2] === 0n && Math.abs((SP - SM) - 24 * R144) < 1e-9 && E43.every((e, n) => e - E62[n] === 1728n * TAU[n]); }

// ---------- dimension 8: Viazovska's g from the port's integral formulas ----------
const QK = 60, sgD = k => { const s = Array(QK).fill(0); for (let d = 1; d < QK; d++) for (let m = d; m < QK; m += d) s[m] += d ** k; return s; }, dd1 = sgD(1), dd3 = sgD(3), dd5 = sgD(5);
const sE2 = dd1.map((x, n) => n ? -24 * x : 1), sE4 = dd3.map((x, n) => n ? 240 * x : 1), sE6 = dd5.map((x, n) => n ? -504 * x : 1);
const smul = (a, b) => { const r = Array(a.length).fill(0); for (let i = 0; i < a.length; i++) if (a[i]) for (let j = 0; i + j < a.length; j++) r[i + j] += a[i] * b[j]; return r; };
const sinv = a => { const r = Array(a.length).fill(0); r[0] = 1 / a[0]; for (let n = 1; n < a.length; n++){ let s = 0; for (let k = 1; k <= n; k++) s += a[k] * r[n - k]; r[n] = -s / a[0]; } return r; };
const sPr = Array(QK).fill(0); sPr[0] = 1; for (let n = 1; n < QK; n++) for (let r = 0; r < 24; r++) for (let i = QK - 1; i >= n; i--) sPr[i] -= sPr[i - n];   // ∏(1 − qⁿ)²⁴, Δ = q·∏
const iPr = sinv(sPr), sX = smul(sE2, sE4).map((x, i) => x - sE6[i]);   // E₂E₄ − E₆ = 720q + …
const F0 = smul(smul(sX, sX), iPr), F2 = smul(smul(sE4, sX), iPr), F4 = smul(smul(sE4, sE4), iPr);   // φ₀, φ₂′, φ₄′ = Σ F[k] q^(k−1)
const evq = (S, q, from) => { let s = 0, p = from === 1 ? 1 : q ** (from - 1); for (let k = from; k < S.length; k++){ s += S[k] * p; p *= q; } return s; };
const PI = Math.PI, PI2 = PI * PI;
// the integrand of aRadial_eq_another_integral_main: t²φ₀(i/t) − (36/π²)e^{2πt} + (8640/π)t − 18144/π²; for t ≥ 1 through φ₀_S_transform at z = it
const Ra = t => t >= 1 ? (q => t * t * evq(F0, q, 2) - 12 * t / PI * evq(F2, q, 2) + 36 / PI2 * evq(F4, q, 2))(Math.exp(-2 * PI * t))
  : t * t * (t > 0 ? evq(F0, Math.exp(-2 * PI / t), 2) : 0) - 36 / PI2 * Math.exp(2 * PI * t) + 8640 / PI * t - 18144 / PI2;
const RaS = t => (q => t * t * evq(F0, q, 2) - 12 * t / PI * evq(F2, q, 2) + 36 / PI2 * evq(F4, q, 2))(Math.exp(-2 * PI * t)), RaD = t => t * t * evq(F0, Math.exp(-2 * PI / t), 2) - 36 / PI2 * Math.exp(2 * PI * t) + 8640 / PI * t - 18144 / PI2;
// theta functions at nome r: [H₂, H₃, H₄] = [θ₂⁴, θ₃⁴, θ₄⁴]
const thH = r => { let a = 0, b = 1, c = 1; for (let n = 0; n < 60; n++){ const e = n ? r ** (n * (n + 1)) : 1; if (e < 1e-300) break; a += e; } for (let n = 1; n < 60; n++){ const e = r ** (n * n); if (e < 1e-300) break; b += 2 * e; c += (n % 2 ? -2 : 2) * e; } return [16 * r * a ** 4, b ** 4, c ** 4]; };
const RM = 40, rpow = (a, e) => { let r = Array(RM).fill(0); r[0] = 1; for (let i = 0; i < e; i++) r = smul(r, a); return r; };
const t3 = Array(RM).fill(0), t4 = Array(RM).fill(0), tA = Array(RM).fill(0); t3[0] = t4[0] = 1; for (let n = 1; n * n < RM; n++){ t3[n * n] += 2; t4[n * n] += n % 2 ? -2 : 2; } for (let n = 0; n * (n + 1) < RM; n++) tA[n * (n + 1)] += 1;
const H3s = rpow(t3, 4), H4s = rpow(t4, 4), SSr = smul(H3s.map((x, i) => x + H4s[i]), sinv(rpow(tA, 8)));   // (H₃ + H₄)/A², H₂ = 16 r A: 2 + 32 r² + …
// the integrand of bRadial_eq_another_integral_main: ψ_I(it) − 144 − e^{2πt}, ψ_I = 128((H₃ + H₄)/H₂² + (H₄ − H₂)/H₃²) (ψI_eq)
const RbS = t => { const r = Math.exp(-PI * t), [h2, h3, h4] = thH(r); let s = 0, p = r * r; for (let k = 4; k < RM; k++){ s += SSr[k] * p; p *= r; } return s / 2 + 128 * (h4 - h2) / (h3 * h3) - 128; };
const RbD = t => { const [g2, g3, g4] = thH(t > 0 ? Math.exp(-PI / t) : 0); return 128 * t * t * ((g3 + g2) / (g4 * g4) + (g2 - g4) / (g3 * g3)) - 144 - Math.exp(2 * PI * t); };   // H₂(it) = t⁻²H₄(i/t), H₃(it) = t⁻²H₃(i/t), H₄(it) = t⁻²H₂(i/t)
const Rb = t => t >= 1 ? RbS(t) : RbD(t);
const TN = 4000, TMAX = 8, TH = TMAX / TN, TG = [...Array(TN + 1)].map((_, i) => i * TH), RA = TG.map(Ra), RB = TG.map(Rb), SWt = TG.map((_, i) => i === 0 || i === TN ? 1 : i % 2 ? 4 : 2);
const lap = (Rv, u) => { let s = 0; for (let i = 0; i <= TN; i++) s += SWt[i] * Rv[i] * Math.exp(-PI * u * TG[i]); return s * TH / 3; };
const gPair = u => { const s = Math.sin(PI * u / 2) ** 2, Pa = 36 / (PI ** 3 * (u - 2)) - 8640 / (PI ** 3 * u * u) + 18144 / (PI ** 3 * u) + lap(RA, u), Pb = 144 / (PI * u) + 1 / (PI * (u - 2)) + lap(RB, u); return [-(PI / 2160) * s * Pa - s * Pb / (60 * PI), -(PI / 2160) * s * Pa + s * Pb / (60 * PI)]; };
function drawMagic(){ const NR = 360, rs = [...Array(NR)].map((_, i) => .004 + 2.996 * i / (NR - 1)), G = rs.map(r => gPair(r * r)), W = 460, H = 300, X = r => 44 + r / 3 * (W - 60), lo = -.12, hi = 1.06, Y = v => 20 + (hi - v) / (hi - lo) * (H - 56);
  const marks = [Math.SQRT2, 2, Math.sqrt(6), Math.sqrt(8)], ax = '<g class="ax">' + [0, .5, 1].map(v => `<line x1="44" x2="${W - 16}" y1="${Y(v)}" y2="${Y(v)}"/><text x="38" y="${Y(v) + 4}" text-anchor="end">${num(v)}</text>`).join('') + '</g>' + [0, 1, 2, 3].map(r => txt(X(r), H - 16, r, 'text-anchor="middle"')).join('') + marks.map(r => `<line x1="${X(r)}" x2="${X(r)}" y1="${Y(0) - 5}" y2="${Y(0) + 5}" stroke="var(--muted)"/>`).join('');
  svg('c-magic', W, H, 'Viazovska magic function g and its Fourier transform along a ray', ax + `<path d="${line(rs.map((r, i) => [r, G[i][0]]), X, Y)}" fill="none" stroke="var(--s1)" stroke-width="2.2"/><path d="${line(rs.map((r, i) => [r, G[i][1]]), X, Y)}" fill="none" stroke="var(--s2)" stroke-width="2.2"/>` + txt(X(Math.SQRT2), Y(0) + 18, '√2', 'text-anchor="middle"'));
  const cb = v => Math.sign(v) * Math.abs(v) ** (1 / 3), zi = rs.map((r, i) => i).filter(i => rs[i] >= 1.3), zm = Math.max(...zi.map(i => Math.max(Math.abs(G[i][0]), Math.abs(G[i][1])))) * 1.1, zc = cb(zm) * 1.05, Xz = r => 44 + (r - 1.3) / 1.7 * (W - 60), Yz = v => H / 2 - 8 - cb(v) / zc * (H / 2 - 30);
  svg('c-zoom', W, H, 'the magic function past root two, magnified', `<g class="ax"><line x1="44" x2="${W - 16}" y1="${Yz(0)}" y2="${Yz(0)}"/></g>` + marks.map((r, k) => `<line x1="${Xz(r)}" x2="${Xz(r)}" y1="22" y2="${H - 40}" stroke="var(--muted)" stroke-dasharray="3 4"/>` + txt(Xz(r), H - 16, ['√2', '2', '√6', '√8'][k], 'text-anchor="middle"')).join('') + `<path d="${line(zi.map(i => [rs[i], G[i][0]]), Xz, Yz)}" fill="none" stroke="var(--s1)" stroke-width="2.2"/><path d="${line(zi.map(i => [rs[i], G[i][1]]), Xz, Yz)}" fill="none" stroke="var(--s2)" stroke-width="2.2"/>`);
  const g0 = gPair(1e-6), cont = [Math.abs(RaS(1) - RaD(1)), Math.abs(RbS(1) - RbD(1))], below = rs.map((r, i) => i).filter(i => rs[i] < Math.SQRT2 - .02), after = rs.map((r, i) => i).filter(i => rs[i] > Math.SQRT2 + .02);
  kv('mkv', [['g(0), ĝ(0)', `${num(g0[0], 6)}, ${num(g0[1], 6)}`], ['g at r = 1.3, 1.5', `${num(gPair(1.69)[0], 5)}, ${gPair(2.25)[0].toExponential(3)}`], ['the two branches at t = 1', `${cont[0].toExponential(1)}, ${cont[1].toExponential(1)}`], ['largest |g| past √2', zm.toExponential(2)]]);
  $('c-magic').dataset.ok = Math.abs(g0[0] - 1) < 1e-4 && Math.abs(g0[1] - 1) < 1e-4 && below.every(i => G[i][0] > 0) && after.every(i => G[i][0] < 1e-9) && G.every(v => v[1] > -1e-9) && cont[0] < 1e-6 && cont[1] < 1e-6 && Math.abs(RA[TN]) < 1e-6 && Math.abs(RB[TN]) < 1e-6 && Math.abs(F2[1] - 720) < 1e-9 && Math.abs(F4[1] - 504) < 1e-9 && Math.abs(F0[2] - 518400) < 1e-6 && Math.abs(SSr[2] - 32) < 1e-9;
  $('c-zoom').dataset.ok = [2, 6, 8].every(u => Math.abs(gPair(u + 1e-7)[0]) < 1e-9 && Math.abs(gPair(u + 1e-7)[1]) < 1e-9) && gPair(1.99)[0] > 0 && gPair(2.01)[0] < 0 && gPair(1.99)[1] > 0 && gPair(2.01)[1] > 0; }
function drawFG(){ const W = 940, H = 280, t0 = .2, t1 = 2, X = t => 50 + (t - t0) / (t1 - t0) * (W - 66), lim = 18 / PI2, Y = v => 20 + (2 - v) / 2 * (H - 56);
  const FG = t => { const q = Math.exp(-2 * PI * t); let e2 = 0, e4 = 0, e6 = 0, p = 1; for (let n = 0; n < QK; n++){ e2 += sE2[n] * p; e4 += sE4[n] * p; e6 += sE6[n] * p; p *= q; } const [h2, , h4] = thH(Math.exp(-PI * t)); return (e2 * e4 - e6) ** 2 / (h2 ** 3 * (2 * h2 * h2 + 5 * h2 * h4 + 5 * h4 * h4)); };
  const ts = [...Array(300)].map((_, i) => t0 + (t1 - t0) * i / 299), v = ts.map(FG);
  svg('c-fg', W, H, 'F over G along the imaginary axis', '<g class="ax">' + [0, .5, 1, 1.5, 2].map(y => `<line x1="50" x2="${W - 16}" y1="${Y(y)}" y2="${Y(y)}"/><text x="44" y="${Y(y) + 4}" text-anchor="end">${num(y)}</text>`).join('') + '</g>' + [.25, .5, 1, 1.5, 2].map(t => txt(X(t), H - 16, num(t), 'text-anchor="middle"')).join('') + txt(W - 8, H - 32, 't', 'text-anchor="end"') + `<line x1="50" x2="${W - 16}" y1="${Y(lim)}" y2="${Y(lim)}" stroke="var(--ink)" stroke-dasharray="6 4"/>` + txt(W - 20, Y(lim) - 6, '18/π²', 'text-anchor="end"') + `<path d="${line(ts.map((t, i) => [t, v[i]]), X, Y)}" fill="none" stroke="var(--s1)" stroke-width="2.4"/>`);
  $('fgsay').innerHTML = `F/G(0.2i) is within ${(lim - v[0]).toExponential(0)} of 18/π²: near t = 0 the gap closes like e<sup>−2π/t</sup>.`;
  $('c-fg').dataset.ok = v.every((x, i) => i === 0 || x <= v[i - 1] + 1e-12) && ts.every((t, i) => i === 0 || t < .4 || v[i] < v[i - 1]) && v.every(x => x > 0 && x <= lim + 1e-12) && lim - v[0] < 1e-6 && v[v.length - 1] < .1; }

// ---------- the Niemeier lattices from their root systems ----------
function drawNie(){ const cox = ([k, n]) => k === 'A' ? n + 1 : k === 'D' ? 2 * n - 2 : {6: 12, 7: 18, 8: 30}[n], nro = ([k, n]) => k === 'A' ? n * (n + 1) : k === 'D' ? 2 * n * (n - 1) : {6: 72, 7: 126, 8: 240}[n], sub = n => String(n).split('').map(d => '₀₁₂₃₄₅₆₇₈₉'[d]).join(''), sup = n => String(n).split('').map(d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join('');
  const name = cs => { if (!cs.length) return 'Leech'; const g = []; cs.forEach(c => { const k = c[0] + sub(c[1]), last = g[g.length - 1]; if (last && last[0] === k) last[1]++; else g.push([k, 1]); }); return g.map(([k, m]) => k + (m > 1 ? sup(m) : '')).join(''); };
  const rows = SPD.N.map((cs, i) => { const hs = [...new Set(cs.map(cox))], r1 = cs.reduce((s, c) => s + nro(c), 0), rank = cs.reduce((s, c) => s + c[1], 0); return {i, nm: name(cs), h: hs[0] || 0, ok: hs.length <= 1 && (!cs.length || rank === 24) && r1 === 24 * (hs[0] || 0), r1, r2: 196560 - 24 * r1, contacts: cs.length ? r1 : 196560}; });
  const W = 940, H = 340, X = i => 56 + (i + .5) / 24 * (W - 70), L = Math.log10, top = L(250000), bot = L(30), Y = v => 24 + (top - L(v)) / (top - bot) * (H - 90);
  let s = '<g class="ax">' + [100, 1000, 10000, 100000].map(v => `<line x1="56" x2="${W - 14}" y1="${Y(v)}" y2="${Y(v)}"/><text x="50" y="${Y(v) + 4}" text-anchor="end">10${sup(Math.round(L(v)))}</text>`).join('') + '</g>';
  rows.forEach(r => { const leech = !r.r1; s += `<rect x="${X(r.i) - 13}" y="${Y(r.contacts)}" width="26" height="${Y(30) - Y(r.contacts)}" rx="3" fill="var(${leech ? '--s2' : '--s1'})" fill-opacity="${r.i === 0 ? 1 : .75}" data-tip="class ${r.i}, ${r.nm}: h = ${r.h || '—'}, roots ${r.r1}, contacts ${r.contacts}, r(2) = ${r.r2}${leech ? ', optimal' : ', density 2⁻¹² of optimal'}"/>` + `<text x="${X(r.i)}" y="${H - 52}" font-size="11" fill="var(--muted)" text-anchor="end" transform="rotate(-55 ${X(r.i)} ${H - 52})">${r.nm}</text>`; });
  svg('c-nie', W, H, 'roots and norm-4 vectors of the 24 Niemeier lattices', s);
  const rooted = rows.filter(r => r.r1), mx = Math.max(...rooted.map(r => r.contacts));
  $('c-nie').dataset.ok = rows.length === 24 && rows.every(r => r.ok) && rooted.length === 23 && mx === 1104 && rows[0].contacts === 1104 && rows[0].nm === 'D₂₄' && rows[23].r1 === 0 && rows.every(r => r.r2 > 0) && rows[22].r1 === 48; }

// ---------- the 240 roots of E₈ by their tetracode charges (RH.ColourGlue.slot_eq) ----------
let colSel = '1011';
function drawCol(){ const R = []; for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) for (const a of [2, -2]) for (const b of [2, -2]){ const v = Array(8).fill(0); v[i] = a; v[j] = b; R.push(v); } for (let m = 0; m < 256; m++){ if (pop(m) % 2) continue; R.push([...Array(8)].map((_, i) => m >> i & 1 ? -1 : 1)); }
  const md3 = x => ((x % 3) + 3) % 3, charge = v => { const a = v[0] + v[1] + v[2], b = v[3] + v[4] + v[5]; return [md3(2 * a), md3(2 * b), md3(2 * (a + b)), md3(2 * a + b)].join(''); };
  const by = {}; R.forEach(v => { const w = charge(v); (by[w] = by[w] || []).push(v); }); const words = []; for (let x = 0; x < 3; x++) for (let y = 0; y < 3; y++) words.push([x, y, md3(x + y), md3(x + 2 * y)].join(''));
  const W = 460, H = 330, hue = ['var(--muted)', 'var(--neg,#e34948)', 'var(--pos,#2a78d6)'], cell = (w, k) => { const cx = 30 + (k % 3) * 140, cy = 20 + Math.floor(k / 3) * 100, on = w === colSel; return `<g data-w="${w}" style="cursor:pointer"><rect x="${cx}" y="${cy}" width="128" height="88" rx="8" fill="var(--panel)" stroke="${on ? 'var(--ink)' : 'var(--line)'}" stroke-width="${on ? 2.5 : 1}"/>` + [...w].map((c, j) => `<circle cx="${cx + 22 + j * 28}" cy="${cy + 28}" r="10" fill="${hue[+c]}"/>`).join('') + `<text x="${cx + 64}" y="${cy + 72}" text-anchor="middle" font-size="20" font-weight="600" fill="var(--ink)">${(by[w] || []).length}</text></g>`; };
  svg('c-col', W, H, 'the roots of E8 sorted by the tetracode word of their colour charges', words.map(cell).join('')); $('c-col').querySelectorAll('[data-w]').forEach(e => e.addEventListener('click', () => { colSel = e.dataset.w; drawCol(); }));
  const sel = by[colSel] || [], dimOf = c => c === '0' ? 1 : 3, fl = c => ['1', '3', '3̄'][+c];
  kv('colkv', [['the word', [...colSel].map(fl).join(' · ')], ['roots with it', sel.length], ['product of the flux dimensions', [...colSel].map(dimOf).reduce((a, b) => a * b, 1)], ['two of them (doubled coordinates)', sel.slice(0, 2).map(v => '(' + v.join(', ') + ')').join('  ')], ['all words', `${(by['0000'] || []).length} + 8 · 27 = ${R.length}`]]);
  $('colsay').textContent = 'click a word';
  $('c-col').dataset.ok = R.length === 240 && R.every(v => v.reduce((s, x) => s + x * x, 0) === 8) && Object.keys(by).every(w => words.includes(w)) && (by['0000'] || []).length === 24 && words.filter(w => w !== '0000').every(w => (by[w] || []).length === 27 && [...w].map(dimOf).reduce((a, b) => a * b, 1) === 27); }

// ---------- compression and dilation: U(β) = β⟨π‖v‖²⟩ from the theta coefficients, and the slopes at the first shell ----------
function drawDil(){ const U = (C, b) => { let z = 0, e = 0; C.forEach((c, n) => { const w = c * Math.exp(-2 * PI * n * b); z += w; e += 2 * PI * n * w; }); return b * e / z; };
  const W = 460, H = 320, L = Math.log10, bl = .25, bh = 4, Xs = b => 44 + (L(b) - L(bl)) / (L(bh) - L(bl)) * (W - 60), Ys = v => 20 + (12.6 - v) / 12.6 * (H - 56);
  const curve = C => { const p = []; for (let i = 0; i <= 240; i++){ const b = bl * (bh / bl) ** (i / 240); p.push([b, U(C, b)]); } return p; };
  let s = '<g class="ax">' + [0, 2, 4, 6, 8, 10, 12].map(v => `<line x1="44" x2="${W - 16}" y1="${Ys(v)}" y2="${Ys(v)}"/><text x="38" y="${Ys(v) + 4}" text-anchor="end">${v}</text>`).join('') + `<line x1="${Xs(1)}" x2="${Xs(1)}" y1="16" y2="${H - 36}" stroke-dasharray="4 4"/></g>` + [.25, .5, 1, 2, 4].map(b => txt(Xs(b), H - 16, num(b), 'text-anchor="middle"')).join('') + txt(W - 8, H - 32, 'β', 'text-anchor="end"');
  s += [2, 6].map(v => `<line x1="44" x2="${W - 16}" y1="${Ys(v)}" y2="${Ys(v)}" stroke="var(--ink)" stroke-dasharray="6 4" stroke-opacity=".5"/>`).join('');
  s += `<path d="${line(curve(E8C), Xs, Ys)}" fill="none" stroke="var(--s1)" stroke-width="2.2"/><path d="${line(curve(LC), Xs, Ys)}" fill="none" stroke="var(--s2)" stroke-width="2.2"/>` + [[2, 's1'], [6, 's2']].map(([v, c]) => `<circle cx="${Xs(1)}" cy="${Ys(v)}" r="4.5" fill="var(--${c})" data-tip="U(1) = d/4 = ${v}"/>`).join('');
  svg('c-dil', W, H, 'beta times the mean of pi |v|^2 for E8 and Leech, through d/4 at beta = 1', s);
  const e1 = U(E8C, 1), l1 = U(LC, 1), z8 = Z(E8C, 1), zl = Z(LC, 1), bs = [.3, .5, .7, 1.4, 2, 3.3], h = 1e-3, dg = (gPair(2 + h)[0] - gPair(2 - h)[0]) / (2 * h), slope8 = 240 * 4 * dg;
  const t2 = 8190 * (-292 - 350 + 630) / 4095;   // 8190·(√2 f′(√2) + √2 (𝓕f)′(√2) + 24 𝓕f(√2)) with Math Inc's −146√2/4095, −5√2/117, 1/156
  kv('dkv', [['Σ π‖v‖² e<sup>−π‖v‖²</sup> on E₈', `${num(e1 * z8, 10)} = ${num(e1, 10)} · Ẑ(1)`], ['on Leech', `${num(l1 * zl, 10)} = ${num(l1, 10)} · Ẑ(1)`],
    ['U(2) + U(½)', `${num(U(E8C, 2) + U(E8C, .5), 10)} (E₈), ${num(U(LC, 2) + U(LC, .5), 10)} (Leech)`], ['196560 · 2f′(2), dimension 24 (theorem)', '196560 · 2 · (−1/16380) = −24'],
    ['240 · √2 g′(√2), dimension 8 (theorem; recomputed here)', num(slope8, 5)], ['τ(2) from the values at √2 (theorem)', `8190 · (−12/4095) = ${num(t2)}`], ['τ(2) from Δ’s q-series', num(Number(TAU[2]))]]);
  $('c-dil').dataset.ok = Math.abs(e1 - 2) < 1e-9 && Math.abs(l1 - 6) < 1e-9 && bs.every(b => Math.abs(U(E8C, b) + U(E8C, 1 / b) - 4) < 1e-9 && Math.abs(U(LC, b) + U(LC, 1 / b) - 12) < 1e-9) && Math.abs(slope8 + 8) < 1e-3 && 196560 * 2 === 16380 * 24 && t2 === -24 && TAU[2] === -24n; }

drawLP(); drawTwin(); drawShell(); drawEigen(); drawMagic(); drawFG(); drawNie(); drawCol(); drawDil();
'''


def main():
    need(F24, '(X + C 1) *\n    (X + C (1 / 2 : ℝ)) ^ 2 *\n      (X + C (1 / 4 : ℝ)) ^ 2 *\n        X ^ 2 *\n          (X - C (1 / 4 : ℝ)) ^ 2 *\n            (X - C (1 / 2 : ℝ))')
    need(LL, 'if i = p.1 then (if (p.2 ᵥ* golayLeech) i = 0 then -3 else 3) else (if (p.2 ᵥ* golayLeech) i = 0 then 1 else -1)',
         'Pi.single p.1.1 (if p.1.2.2.1 then 4 else -4) + Pi.single p.1.2.1 (if p.1.2.2.2 then 4 else -4)',
         'if (p.1.1 ᵥ* golayLeech) i = 0 then 0 else if p.1.2 i = 0 then 2 else -2')
    need('Vendor/Whole/Dec18/TurokCmHartnollMp/Weight24.lean', 'def aPlus : ℝ := 540 + 12 * √144169')
    M8 = 'Vendor/Whole/Dec14/LeechLattice/SP/'
    need(M8 + 'ModularForms/PhiTransform.lean', 'φ₀ (ModularGroup.S • z) = φ₀ z - (12 * Complex.I) / (π * z) * φ₂\' z\n                             - 36 / (π ^ 2 * z ^ 2) * φ₄\' z')
    need(M8 + 'ModularForms/EisensteinBase.lean', 'def φ₀ (z : ℍ) := (((E₂ z) * (E₄ z) - (E₆ z)) ^ 2) / (Δ z)', "def φ₂' (z : ℍ) := (E₄ z) * ((E₂ z) * (E₄ z) - (E₆ z)) / (Δ z)", "def φ₄' (z : ℍ) := ((E₄ z) ^ 2) / (Δ z)")
    need(M8 + 'Dim8/MagicFunction/b/Psi.lean', 'ψI = 128 • ((H₃_MF + H₄_MF) / (H₂_MF ^ 2) + (H₄_MF - H₂_MF) / H₃_MF ^ 2)')
    need(M8 + 'Dim8/MagicFunction/g/Basic.lean', 'def g : 𝓢(ℝ⁸, ℂ) := ((π * I) / 8640) • a - (I / (240 * π)) • b')
    need(M8 + 'Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/A/Representation.lean', '((36 : ℂ) / (π ^ (3 : ℕ) * (u - 2)) -\n            (8640 : ℂ) / (π ^ (3 : ℕ) * u ^ (2 : ℕ)) +\n            (18144 : ℂ) / (π ^ (3 : ℕ) * u) +')
    need(M8 + 'Dim8/MagicFunction/g/CohnElkies/AnotherIntegral/B/AnotherIntegral.lean', '(-4 * (Complex.I : ℂ)) *', '((144 : ℂ) / (π * u) + (1 : ℂ) / (π * (u - 2)) +')
    need('Vendor/Whole/Dec23/CubeGlue/Tetracode.lean', 'slot 0 v = 2 * (v 0 + v 1 + v 2) ∧ slot 1 v = 2 * (v 3 + v 4 + v 5)\n    ∧ slot 2 v = 2 * (v 0 + v 1 + v 2 + v 3 + v 4 + v 5) ∧ slot 3 v = 2 * (v 0 + v 1 + v 2) + (v 3 + v 4 + v 5)', 'carrier := {w | w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1}')
    N.build('spherepacking', 'Sphere packing: the proof in the tree and its joins', CITED, BODY, SCRIPT.replace('__DATA__', json.dumps(data(), separators=(',', ':'))),
            [('point', 'The point'), ('port', 'The proof'), ('dim8', 'Dimension 8'), ('dim24', 'Dimension 24'), ('sharp', '196560'), ('bs', 'Bannai–Sloane'), ('lattice', 'Lattices'), ('niemeier', 'Niemeier'),
             ('ranks', 'Ranks 8, 16, 32'), ('temp', 'A temperature'), ('every', 'Every lattice'), ('dilation', 'Dilation'), ('joins', 'Flux and holes'), ('flip', 'Flip and qubits'), ('rung', 'Rung 8'), ('designs', 'Designs'), ('delta', 'Δ² and Lehmer'), ('readings', 'Readings'), ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
