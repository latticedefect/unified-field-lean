"""scripts/overlaptable.py — the paper-by-paper overlap tables of the Hartnoll and Turok pages (hartnollview.py, turokview.py).

Tom 2026-12-28: "can you actually read the hartnold papers, make a dedicated page, and the same for turok and really highlight the overlap
and show what is going on". Each paper was read whole on 2026-12-28 and set against the Lean; the readings are literature/papers/<key>.md.
A row names the paper's equation, what the paper says, the tree's theorems (each found in its file and run through #print axioms by
notepage.build, which stops if a name is missing or not on the standard axioms), the relation, and the difference. NAMEFILE says which file
under Vendor/Whole holds each name; a name not on that list stops the page."""
import html, sys

NAMEFILE = {
    # the billiard, the waves, the primon gas
    'table_of_bianchiNine': 'Dec24/GravityLaw/BianchiNine', 'billiard_ergodic': 'Dec24/GravityLaw/GaussErgodic',
    'liouville_univ': 'Dec24/GravityLaw/GaussErgodic', 'wave_on_half_line': 'Dec21/BilliardBound/WaveDoor',
    'energy_bound': 'Dec21/BilliardBound/EnergyBound', 'coeff_numbers': 'Dec22/HartnollAdelic/WaveCoeff',
    'odd_automorphic_walls': 'Dec18/TurokCmHartnollMp/HartnollTurok', 'fe': 'Dec22/HartnollAdelic/WaveLambda',
    'lambda_one': 'Dec22/HartnollAdelic/WaveLambda', 'zeros_in_strip': 'Dec24/GravityLaw/WaveRamanujan/ZeroFree',
    'waveEdge': 'Dec25/WaveEdge/Edge', 'primonAverage_inside': 'Dec14/PrimonAverage/PrimonAverage',
    'plancherel_eq_kestenMcKay': 'Dec14/HeckeAngleLaw/HeckeAngleLaw', 'no_global_character': 'Dec22/HartnollAdelic/WaveNoGlue',
    'no_eisenstein': 'Dec22/HartnollAdelic/WaveNoGlue', 'no_hecke_character': 'Dec22/HartnollAdelic/HeckeDirichlet',
    'points_decouple': 'Dec24/GravityLaw/Gowdy', 'flow_decouples': 'Dec24/GravityLaw/Root/LatticeFlow',
    'ladder_axes': 'Dec18/TurokCmHartnollMp/SelbergHalf', 'lap_horizons': 'Dec18/TurokCmHartnollMp/SelbergHalf',
    'sheet_decay': 'Dec18/TurokCmHartnollMp/SelbergHalf', 'selberg_iff': 'Dec18/TurokCmHartnollMp/SelbergHalf',
    'gammaP_phase': 'Dec18/TurokCmHartnollMp/SelbergHalf', 'bianchi_generators': 'Dec22/HartnollAdelic/BianchiHecke',
    'heckeTower_eq_su2Char': 'Dec22/HartnollAdelic/OneCharacter', 'satake': 'Dec18/TurokCmHartnollMp/Glue',
    'glued_phase': 'Dec18/TurokCmHartnollMp/Glue', 'ramanujan_iff_imaginary': 'Dec23/ChemicalPotential/ChargedGas',
    'dedekindZeta_eq_gaussLFun': 'Dec16/ShtukaRH/ShtukaRH', 'mass_primon': 'Dec25/AbcStacking/CornerWave',
    'dchy_gaussian': 'Dec18/TurokCmHartnollMp/GeneralSeat', 'dchy_eisenstein': 'Dec18/TurokCmHartnollMp/GeneralSeat',
    'ncard_norm_prime': 'Dec22/HartnollAdelic/HurwitzCount', 'eichler_theta_weight_two_jacobi': 'Dec25/EichlerTheta/ThetaForm',
    'eichler_theta': 'Dec25/EichlerTheta/ThetaForm', 'exists_eigenform': 'Dec25/EichlerLink/Eigenform',
    'eichler_link': 'Dec25/EichlerLink/Link', 'eichler_link_six': 'Dec25/EichlerLink/Check', 're_half_iff_confined': 'Nov16/LightCone',
    'ramanujanAtTwo_iff_local_rh': 'Dec25/HurwitzWalk/LocalRH', 'hurwitz_walk_photon_and_cusp': 'Dec25/HurwitzWalk/Photon',
    'hurwitz_torus': 'Dec25/HurwitzGauge/HurwitzPlaquette', 'hy_level_photon': 'Dec22/HartnollAdelic/HYLevel',
    # Kasner, the eras, the veiled billiard
    'kasner_isVacuum_iff': 'Dec24/GravityLaw/Kasner/Epochs', 'bkl_one': 'Dec24/GravityLaw/Kasner/Epochs',
    'kasner_epoch_isVacuum': 'Dec24/GravityLaw/Kasner/Epochs', 'kasner_one': 'Dec22/HartnollAdelic/VeiledBilliard',
    'schwarzschild_j': 'Dec22/HartnollAdelic/VeiledBilliard', 'kasner_cubic': 'Dec22/HartnollAdelic/VeiledBilliard',
    'hz_exponents': 'Dec22/HartnollAdelic/VeiledBilliard', 'kasner_sum': 'Dec22/HartnollAdelic/VeiledBilliard',
    'kasner_sum_sq': 'Dec22/HartnollAdelic/VeiledBilliard', 'table_subset_hzTable': 'Dec22/HartnollAdelic/VeiledBilliard',
    'hz_walls': 'Dec22/HartnollAdelic/VeiledBilliard', 'hecke_wave_hz': 'Dec22/HartnollAdelic/VeiledBilliard',
    'hz_bounce': 'Dec22/HartnollAdelic/VeiledBilliard', 'kasner_zero': 'Dec22/HartnollAdelic/VeiledBilliard',
    'hz_principal_series': 'Dec22/HartnollAdelic/VeiledBilliard', 'returnMap_conjugate': 'Dec24/GravityLaw/GaussErgodic/Return',
    'bkl_era_gauss': 'Dec22/HartnollAdelic/GaussMeasure', 'epochs_eq': 'Dec24/GravityLaw/GaussErgodic/Eras',
    'era_eq': 'Dec24/GravityLaw/GaussErgodic/Eras', 'era_frequency': 'Dec24/GravityLaw/GaussErgodic/Eras',
    'levy_orbit': 'Dec24/GravityLaw/GaussErgodic/Levy', 'levy_denominators': 'Dec24/GravityLaw/GaussErgodic/Levy',
    'convergent_era': 'Dec28/CollatzTable/CollatzTable', 'tortoise_split': 'Nov07/KerrComplexTime',
    'bkl_era': 'Dec22/HartnollAdelic/CMEpochs', 'waves_and_cycles': 'Dec24/GravityLaw/ClassicalLimit',
    'que_of_lindenstrauss_soundararajan': 'Dec24/GravityLaw/ClassicalLimit', 'bounce_strip': 'Dec22/HartnollAdelic/TouchStrip',
    'ae3_walls': 'Dec22/HartnollAdelic/AE3Walls', 'lintegral_table_density': 'Dec24/GravityLaw/TwoDim/Area',
    'whittaker_ode_bessel': 'Dec22/HartnollAdelic/Whittaker', 'gauss_kuzmin': 'Dec24/GravityLaw/GaussErgodic/Mixing',
    'noEscape': 'Dec25/NoEscape/Join', 'hyG_eq_iff': 'Nov17/YmGapNewer/LadderBridge',
    # Friedmann, the sheets, the point of the table
    'exists_two_sheeted': 'Dec24/GravityLaw/Friedmann/Solutions', 'pullback_reversal_of_odd': 'Dec24/GravityLaw/Friedmann/Swaps',
    'einstein_sheetSwap_iff': 'Dec24/GravityLaw/Friedmann/Swaps', 'einstein_inversion_iff': 'Dec24/GravityLaw/Friedmann/Swaps',
    'sheetSwap': 'Dec24/GravityLaw/Friedmann', 'close_to_flat_universe_iff': 'Dec24/GravityLaw/Friedmann',
    'far_from_flat_universe_iff': 'Dec24/GravityLaw/Friedmann', 'constraint_iff_turning': 'Dec24/GravityLaw/Friedmann',
    'einstein_iff_turning': 'Dec24/GravityLaw/Friedmann', 'static_universe_iff': 'Dec24/GravityLaw/Friedmann',
    'static_value': 'Dec24/GravityLaw/Friedmann', 'turning_vieta': 'Dec18/TurokCmHartnollMp/SheetSwap',
    'duality': 'Dec18/TurokCmHartnollMp/SheetSwap', 'turok_eq6': 'Dec18/TurokCmHartnollMp/SheetSwap',
    'sheet_quotient_isogenous': 'Dec18/TurokCmHartnollMp/SheetSwap', 'close_to_flat_iff': 'Dec18/TurokCmHartnollMp/SheetSwap',
    'turok_swap_conj': 'Dec18/TurokCmHartnollMp/SpinHalf', 'walls_pt': 'Dec18/TurokCmHartnollMp/FriedmannBilliard',
    'pt_duality': 'Dec18/TurokCmHartnollMp/FriedmannBilliard', 'pt_flip': 'Dec18/TurokCmHartnollMp/FriedmannBilliard',
    'billiard_pt': 'Dec18/TurokCmHartnollMp/FriedmannBilliard', 'isotropic_pt': 'Dec18/TurokCmHartnollMp/FriedmannBilliard',
    'corner_universes': 'Dec18/TurokCmHartnollMp/FriedmannBilliard', 'btv_fixed_ray': 'Dec18/TurokCmHartnollMp/HartnollTurok',
    'btv_standard_model': 'Dec18/TurokCmHartnollMp/HartnollTurok', 'turokX_cay': 'Dec18/TurokCmHartnollMp/HartnollTurok',
    'turok_eq6_wdw': 'Dec18/TurokCmHartnollMp/HartnollTurok', 'wdw_isotropic': 'Dec18/TurokCmHartnollMp/HartnollTurok',
    'universe_of_weight': 'Dec21/FrontierDeSitter/HartnollTurokVacuum', 'event_det': 'Dec25/PenroseSky/Sky',
    'move_sheetM': 'Dec26/HalfTurns/HalfTurns', 'frob_is_boosted_dual': 'Dec26/HalfTurns/HalfTurns',
    'turok_zero_iso': 'Dec27/CMTorus/JInvariant', 'exists_epoch': 'Dec25/AeonCurve/Crossover', 'dust_iff': 'Dec25/AeonCurve/Epochs',
    'jLegendre_eq_jTurok': 'Dec14/CMCorners/CMCorners',
    'exists_complexUniverse': 'Dec28/TwistedTime/TwistedTime', 'exists_periodPair': 'Dec28/TwistedTime/TwistedTime',
    'twisted_iff': 'Dec28/TwistedTime/TwistedTime', 'half_loops': 'Dec28/TwistedTime/TwistedTime',
    'phi4_is_square': 'Dec28/GhostField/GhostField',
    'phi4_coupling': 'Dec28/GhostField/GhostField',
    'ward_quartic': 'Dec28/GhostField/GhostField',
    'ward_protects_square': 'Dec28/GhostField/GhostField',
    'shift_is_boost': 'Dec28/GhostField/GhostField',
    'krein_index': 'Dec28/GhostField/GhostField',
    'born_total': 'Dec28/GhostField/GhostField',
    'born_weak': 'Dec28/GhostField/GhostField',
    'born_ghost_even': 'Dec28/GhostField/GhostField',
    'exponent_eq': 'Dec28/TwistedTime/GravitationalEntropy',
    'exists_loop': 'Dec28/TwistedTime/GravitationalEntropy',
    'entropy_static': 'Dec28/TwistedTime/GravitationalEntropy',
    'entropy_flat': 'Dec28/TwistedTime/GravitationalEntropy',
    'entropy_strictAnti': 'Dec28/TwistedTime/GravitationalEntropy',
    'tendsto_flat': 'Dec28/TwistedTime/GravitationalEntropy',
    'tendsto_deSitter': 'Dec28/TwistedTime/GravitationalEntropy',
    'first_law': 'Dec28/TwistedTime/GravitationalEntropy',
    'temperature_neg': 'Dec28/TwistedTime/GravitationalEntropy',
    'temperature_pos': 'Dec28/TwistedTime/GravitationalEntropy',
    'never_turns_of_deSitter_lt': 'Dec28/TwistedTime/GravitationalEntropy',
    'modes_count': 'Dec28/RadiationEntropy/SphereModes',
    'modes_frequency': 'Dec28/RadiationEntropy/SphereModes',
    'gasEntropy_boltzmann': 'Dec28/RadiationEntropy/SphereGas',
    'gas_trace': 'Dec28/RadiationEntropy/SphereGas',
    'gas_first_law': 'Dec28/RadiationEntropy/SphereGas',
    'cub_eq_E4': 'Dec28/RadiationEntropy/ExactEnergy',
    'scalar_exact': 'Dec28/RadiationEntropy/ExactEnergy',
    'light_exact': 'Dec28/RadiationEntropy/ExactEnergy',
    'stefan_boltzmann': 'Dec28/RadiationEntropy/RadiationEntropy',
    'adiabatic': 'Dec28/RadiationEntropy/RadiationEntropy',
    'radEntropy_curv': 'Dec28/RadiationEntropy/RadiationEntropy',
    'entropy_lt_iff': 'Dec28/RadiationEntropy/RadiationEntropy',
    'total_lt_iff': 'Dec28/RadiationEntropy/RadiationEntropy',
    'never_turns_iff_radiation': 'Dec28/RadiationEntropy/RadiationEntropy',
    'entropy_flat_radiation': 'Dec28/RadiationEntropy/RadiationEntropy',
    'turok_D': 'Dec28/RadiationEntropy/RadiationEntropy',
    'entropy_per_radiation': 'Dec28/RadiationEntropy/RadiationEntropy',
    'conformal_four': 'Dec28/RadiationEntropy/LightModes',
    'light_scaling': 'Dec28/RadiationEntropy/LightModes',
    'light_count': 'Dec28/RadiationEntropy/LightModes',
    'curl_curl': 'Dec28/RadiationEntropy/LightHands',
    'light_wave_iff': 'Dec28/RadiationEntropy/LightHands',
    'light_count_hand': 'Dec28/RadiationEntropy/LightHands',
    'light_complete': 'Dec28/RadiationEntropy/LightHands',
    'hopf_light': 'Dec28/RadiationEntropy/LightHands',
    'hopf_hand': 'Dec28/RadiationEntropy/LightHands',
    'hopf_circle': 'Dec28/RadiationEntropy/LightHands',
    'weyl_iff_dirac': 'Dec28/RadiationEntropy/WeylCount',
    'weyl_count': 'Dec28/RadiationEntropy/WeylCount',
    'weyl_wave_iff': 'Dec28/RadiationEntropy/WeylCount',
    'fermion_count': 'Dec28/RadiationEntropy/WeylCount',
    'weyl_complete': 'Dec28/RadiationEntropy/WeylCount',
    'gasEntropy_modes': 'Dec28/RadiationEntropy/ModeCounts',
    'stefan_boltzmann_modes': 'Dec28/RadiationEntropy/ModeCounts',
    'hopf_linked': 'Dec28/HopfLink/Linked',
    'hopf_disc_once': 'Dec28/HopfLink/Linked',
    'deform': 'Dec28/HopfLink/Deform',
    'hopf_gauss': 'Dec28/HopfLink/GaussLink',
    'hopf_linked_once': 'Dec28/HopfLink/GaussLink',
    'light_hand_is_linking': 'Dec28/HopfLink/LightLink',
    'curl_Apot': 'Dec28/HopfLink/Monopole',
    'dirac_string': 'Dec28/HopfLink/Monopole',
    'gauss_whole': 'Dec28/HopfLink/WholeNumber',
    'gaussLink_symm': 'Dec28/HopfLink/WholeNumber',
    'two_wires': 'Dec28/HopfLink/TwoWires',
    'jump': 'Dec28/HopfLink/Crossing',
    'jump_one': 'Dec28/HopfLink/Crossing',
    'rings_linked': 'Dec28/HopfLink/Rings',
    'link_avg': 'Dec28/HopfLink/Average',
    'gauss_whole_corners': 'Dec28/HopfLink/Average',
    'link_homotopy': 'Dec28/HopfLink/Homotopy',
    'corner_jump_one': 'Dec28/HopfLink/Corners',
    'corner_half': 'Dec28/HopfLink/CornerPass',
    'jump_agree': 'Dec28/HopfLink/CornerPass',
    'jump_differ': 'Dec28/HopfLink/CornerPass',
    'squares_jump': 'Dec28/HopfLink/Frames',
    'shapes_linked': 'Dec28/HopfLink/Frames',
    'tip_jump': 'Dec28/HopfLink/Frames',
    'brush_jump': 'Dec28/HopfLink/Frames',
    'link_press': 'Dec28/HopfLink/Flat',
    'crossing_half': 'Dec28/HopfLink/Flat',
    'crossing_count': 'Dec28/HopfLink/Count',
    'signs_cancel': 'Dec28/HopfLink/Count',
    'even_crossings': 'Dec28/HopfLink/Count',
    'over_count': 'Dec28/HopfLink/Count',
    'rings_count': 'Dec28/HopfLink/CountRings',
    'squares_count': 'Dec28/HopfLink/CountRings',
    'orbitClasses': 'Dec24/GravityLaw/ClassicalLimit/OrbitClasses',
    'logD_T': 'Dec29/EraKnot/LogDelta',
    'logD_R': 'Dec29/EraKnot/LogDelta',
    'turns_Pm': 'Dec29/EraKnot/Words',
    'era_knot': 'Dec29/EraKnot/EraKnot',
    'two_eras': 'Dec29/EraKnot/EraKnot',
    'odd_cycle': 'Dec29/EraKnot/EraKnot',
    'trefoil': 'Dec29/EraKnot/EraKnot',
    'off_trefoil': 'Dec29/EraKnot/EraKnot',
    'I_view': 'Dec29/GhysLink/View',
    'ring_link': 'Dec29/GhysLink/ShearLoop',
    'F_shear': 'Dec29/GhysLink/ShearLoop',
    'links_Pm': 'Dec29/GhysLink/Ghys',
    'ghys': 'Dec29/GhysLink/Ghys',
    'turns_eq_linking': 'Dec29/GhysLink/Ghys',
    'reciprocity': 'Dec29/DedekindSum/Reciprocity',
    'pos_word': 'Dec29/DedekindSum/Formula',
    'dedekind_log': 'Dec29/DedekindSum/Formula',
    'ghys_dedekind': 'Dec29/DedekindSum/Formula',
    'ghys_length': 'Dec29/DedekindSum/Formula',
    # Turok's recent papers
    'kasner_not_free': 'Dec18/TurokCmHartnollMp/TurokRecent', 'mirror_coordinate': 'Dec18/TurokCmHartnollMp/TurokRecent',
    'mirror_period': 'Dec18/TurokCmHartnollMp/TurokRecent', 'mirror_radial': 'Dec18/TurokCmHartnollMp/TurokRecent',
    'power_law_free': 'Dec18/TurokCmHartnollMp/TurokRecent', 'radiation_free': 'Dec18/TurokCmHartnollMp/TurokRecent',
    'cubic_vertex': 'Dec18/TurokCmHartnollMp/TurokRecent', 'perfect_square_line': 'Dec18/TurokCmHartnollMp/TurokRecent',
    'ghost_swap': 'Dec18/TurokCmHartnollMp/TurokRecent', 'ghost_pole': 'Dec18/TurokCmHartnollMp/TurokRecent',
    'two_pole': 'Dec18/TurokCmHartnollMp/TurokRecent', 'hole_two_horizons_iff': 'Dec18/TurokCmHartnollMp/HeckeHoles',
    'hole_no_horizon_iff': 'Dec18/TurokCmHartnollMp/HeckeHoles', 'kerr_whole_isVacuum': 'Dec24/GravityLaw/KerrWhole',
    'kerr_complex_period': 'Dec25/HoleComplexTime/ComplexTime', 'host_curvature': 'Dec25/WeakCoupling/OnePrinciple',
    'krein_kappa_self': 'Nov17/GhostHost', 'weakGhost_nonneg': 'Nov17/GhostHost', 'krein_null_of_eigen': 'Nov17/GhostHost',
    'dirac_iff': 'Dec26/DiracTwistor/GammaMatrices', 'parabolic_pairing': 'Dec21/FrontierDeSitter/WallLattice',
    'split_gram': 'Dec21/FrontierDeSitter/WallLattice', 'inflate_eigen': 'Dec25/PenroseTiles/PenroseTiles',
    'universe_landen': 'Dec28/LandenJoin/LandenJoin', 'landen_isogenous': 'Dec28/LandenJoin/LandenJoin',
    'table_one': 'Dec28/VeiledTable/VeiledTable', 'bkl_even': 'Dec28/VeiledTable/VeiledTable',
    'epoch_not_free': 'Dec28/FreeBoundary/EpochsNotFree', 'history_not_free': 'Dec28/FreeBoundary/EpochsNotFree',
    'kasner_free_iff': 'Dec28/FreeBoundary/EpochsNotFree', 'kasner_freeQuantity': 'Dec28/FreeBoundary/EpochsNotFree',
    'stiff_not_free': 'Dec28/FreeBoundary/EpochsNotFree', 'radiation_free_metric': 'Dec28/FreeBoundary/EpochsNotFree',
}

REL = {'same': ('same statement', 'r1'), 'sub': ("theirs is a case of ours", 'r1'), 'sup': ('ours is a case of theirs', 'r2'),
       'obj': ('same object, different statement', 'r2'), 'answers': ('the tree answers their open question', 'r1'),
       'analogy': ('analogy only', 'r3'), 'disagree': ('disagreement', 'r4'), 'computed': ('computed, not a Lean statement', 'r3')}

CSS = '''<style>table.ov{border-collapse:collapse;font-size:13.5px;width:100%;margin:6px 0 4px} table.ov th{text-align:left;font-weight:600;color:var(--muted);
border-bottom:1px solid var(--line);padding:5px 10px 5px 0} table.ov td{border-top:1px solid var(--line);padding:6px 10px 6px 0;vertical-align:top}
table.ov td:first-child{white-space:nowrap;font:12.5px var(--mono);color:var(--muted)} .rel{display:inline-block;font-size:11.5px;padding:1px 7px;border-radius:9px;
border:1px solid var(--line);white-space:nowrap} .r1{background:color-mix(in srgb,var(--s1) 16%,transparent)} .r2{background:color-mix(in srgb,var(--s2) 14%,transparent)}
.r4{background:color-mix(in srgb,#c1121f 18%,transparent)} details.pp{border:1px solid var(--line);border-radius:10px;padding:8px 14px;margin:10px 0}
details.pp summary{cursor:pointer;font-weight:600} details.pp summary span{font-weight:400;color:var(--muted)} .going{margin:8px 0 4px}</style>'''


def names(papers):
    """Every theorem the tables cite."""
    out = []
    for p in papers:
        for r in p['rows']:
            for n in r[2]:
                if n not in NAMEFILE:
                    sys.exit(f'overlaptable: {n} has no file in NAMEFILE')
                if n not in out:
                    out.append(n)
    return out


def cited(*name_lists):
    """[(file, [names])] for notepage.build, in first-seen order."""
    by = {}
    for ns in name_lists:
        for n in ns:
            by.setdefault(NAMEFILE[n], [])
            if n not in by[NAMEFILE[n]]:
                by[NAMEFILE[n]].append(n)
    return list(by.items())


def merge(*lists):
    """Join [(file, [names])] lists, each name once."""
    by = {}
    for lst in lists:
        for f, ns in lst:
            by.setdefault(f, [])
            by[f] += [n for n in ns if n not in by[f]]
    return list(by.items())


def render(papers, open_first=1):
    out = []
    for i, p in enumerate(papers):
        rows = ''.join(f'<tr><td>{html.escape(eq)}</td><td>{says}</td><td>{", ".join("{{" + n + "}}" for n in ns)}</td>'
                       f'<td><span class="rel {REL[rel][1]}">{REL[rel][0]}</span>{(" " + diff) if diff else ""}</td></tr>'
                       for eq, says, ns, rel, diff in p['rows'])
        src = f'<a class="mono" href="../../literature/papers/{p["key"]}.md">literature/papers/{p["key"]}.md</a>'
        out.append(f'<details class="pp"{" open" if i < open_first else ""}><summary>{p["title"]} <span>{p["who"]}, arXiv:{p["arxiv"]}</span></summary>'
                   f'<p class="note">{p["read"]} The full reading, every equation against the tree: {src}.</p>'
                   f'<table class="ov"><tr><th>Paper</th><th>What they say</th><th>The tree</th><th>How they meet</th></tr>{rows}</table>'
                   f'<p class="lede going"><b>What is going on.</b> {p["going"]}</p></details>')
    return ''.join(out)
