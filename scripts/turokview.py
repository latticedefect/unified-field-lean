#!/usr/bin/env python3
"""scripts/turokview.py — write dag/viewer/turok.html: Boyle and Turok's universe, paper by paper, against the tree.

Tom 2026-12-28: "can you actually read the hartnold papers, make a dedicated page, and the same for turok and really highlight the overlap
and show what is going on", then "Build both pages ... each Lean name checked first". Sixteen Boyle–Turok papers were read whole that day
(two from read notes, their texts not on disk) and set against the Lean: literature/papers/<key>.md. The universe-as-a-point section and its
chart came from the combined Hartnoll–Yang and Turok page (scripts/hartnollview.py), which is now Hartnoll's. The frame, the reading of the
Lean and the check of the axioms are scripts/notepage.py; the tables are scripts/overlaptable.py. Run from the repo root with
/usr/bin/python3; `--axioms` asks Lean about what is new."""
import json
import notepage as N
import overlaptable as O
import spacedraw as D, turokfigs as F   # the drawing helpers; the pictures of the universe itself
from dec25view import need
from hartnollview import maass

W = N.W
BASE = [('Dec18/TurokCmHartnollMp/FriedmannBilliard', ['beta_pt', 'walls_pt', 'billiard_pt', 'pt_duality', 'wave_pt', 'corner_universes', 'isotropic_pt', 'pt_flip']),
        ('Dec18/TurokCmHartnollMp/HartnollTurok', ['turokX_cay', 'cay_swap', 'cay_modular', 'walls_are_swap_loci', 'turok_eq6_wdw', 'einstein_static_bottom',
                                                   'odd_inversion', 'btv_fixed_ray', 'wdw_isotropic']),
        ('Dec21/FrontierDeSitter/HartnollTurokVacuum', ['vacuum_selberg', 'window_below_waves', 'universe_of_weight']),
        ('Dec18/TurokCmHartnollMp/TurokRecent', ['cubic_vertex', 'ghost_pole', 'ghost_swap', 'kasner_not_free', 'mirror_radial']),
        ('Dec25/WeakCoupling/OnePrinciple', ['frame_blind', 'action_is_square', 'self_force']),
        ('Dec24/GravityLaw/Friedmann', ['einstein_iff_turning', 'close_to_flat_universe_iff', 'far_from_flat_universe_iff', 'static_universe_iff']),
        ('Dec18/TurokCmHartnollMp/SheetSwap', ['close_to_flat_iff', 'sheet_quotient_isogenous']), ('Dec26/HalfTurns/HalfTurns', ['move_sheetM', 'aeon_swaps_are_half_turns', 'quaternion_relations', 'sheetM_eq_boost']),
        ('Dec24/GravityLaw/Friedmann/Solutions', ['exists_two_sheeted']), ('Dec28/FreeBoundary/EpochsNotFree', ['radiation_free_metric', 'stiff_not_free']),
        ('Dec14/CMCorners/CMCorners', ['jLegendre_eq_jTurok']),
        ('Dec28/TwistedTime/TwistedTime', ['exists_complexUniverse', 'exists_periodPair', 'twisted_iff', 'half_loops', 'swap_real_iff', 'twisted_iff_never_turns']),
        ('Dec28/TwistedTime/RealTime', ['isUniverse_near_bang']),
        ('Dec28/TwistedTime/Periods', ['period_iff', 'real_period_iff', 'conformalLength_eq_mean', 'conformalLength_eq_mean_of_gt', 'conformalLength_eq_integral']),
        ('Dec28/TwistedTime/GravitationalEntropy', ['exponent_eq', 'exists_loop', 'entropy_pos', 'entropy_neg', 'entropy_static', 'first_law', 'temperature_neg', 'temperature_pos', 'entropy_flat', 'rel_strictAnti', 'tendsto_deSitter', 'tendsto_flat',
                                                    'entropy_strictAnti', 'never_turns_of_deSitter_lt']),
        ('Dec28/RadiationEntropy/SphereModes', ['modes_count', 'modes_frequency']), ('Dec28/RadiationEntropy/SphereGas', ['gasEntropy_boltzmann', 'gas_trace', 'gas_first_law']),
        ('Dec28/RadiationEntropy/ExactEnergy', ['cub_eq_E4', 'scalar_exact', 'light_exact']),
        ('Dec28/RadiationEntropy/RadiationEntropy', ['stefan_boltzmann', 'adiabatic', 'radEntropy_curv', 'entropy_lt_iff', 'total_lt_iff', 'never_turns_iff_radiation', 'entropy_flat_radiation', 'turok_D', 'entropy_per_radiation']),
        ('Dec28/RadiationEntropy/LightModes', ['conformal_four', 'light_scaling', 'light_count']), ('Dec28/RadiationEntropy/LightHands', ['curl_curl', 'light_wave_iff', 'light_count_hand', 'light_complete', 'hopf_light', 'hopf_hand', 'hopf_circle']),
        ('Dec28/RadiationEntropy/WeylCount', ['weyl_iff_dirac', 'weyl_count', 'weyl_wave_iff', 'fermion_count', 'weyl_complete']), ('Dec28/RadiationEntropy/ModeCounts', ['gasEntropy_modes', 'stefan_boltzmann_modes']),
        ('Dec28/HopfLink/Linked', ['hopf_linked', 'hopf_disc_once']), ('Dec28/HopfLink/Deform', ['deform']), ('Dec28/HopfLink/GaussLink', ['hopf_gauss', 'hopf_linked_once']), ('Dec28/HopfLink/LightLink', ['light_hand_is_linking']),
        ('Dec28/HopfLink/Monopole', ['curl_Apot', 'dirac_string']), ('Dec28/HopfLink/WholeNumber', ['gauss_whole', 'gaussLink_symm']),
        ('Dec28/HopfLink/TwoWires', ['two_wires']), ('Dec28/HopfLink/Crossing', ['jump', 'jump_one']), ('Dec28/HopfLink/Rings', ['rings_linked']),
        ('Dec28/HopfLink/Average', ['link_avg', 'gauss_whole_corners']), ('Dec28/HopfLink/Homotopy', ['link_homotopy']), ('Dec28/HopfLink/Corners', ['corner_jump_one']),
        ('Dec28/HopfLink/CornerPass', ['corner_half', 'jump_agree', 'jump_differ']), ('Dec28/HopfLink/Frames', ['squares_jump', 'shapes_linked', 'tip_jump', 'brush_jump']),
        ('Dec28/HopfLink/Flat', ['link_press', 'crossing_half']), ('Dec28/HopfLink/Count', ['crossing_count', 'signs_cancel', 'even_crossings', 'over_count']), ('Dec28/HopfLink/CountRings', ['rings_count', 'squares_count']),
        ('Dec28/GhostField/GhostField', ['phi4_is_square', 'complete_square', 'phi4_coupling', 'shift_is_boost', 'current_conserved', 'ward_quartic', 'ward_protects_square', 'krein_index',
                                         'born_total', 'born_ghost_even', 'born_weak', 'born_negative'])]
FE, FB, SS, HT = (W + x for x in ('Dec14/FabricEntropy/FabricEntropy.lean', 'Dec18/TurokCmHartnollMp/FriedmannBilliard.lean', 'Dec18/TurokCmHartnollMp/SheetSwap.lean',
                                  'Dec18/TurokCmHartnollMp/HartnollTurok.lean'))

T = 'intake/raw/thesis_other/notes/Turok Correspondance/turok papers/'
PAPERS = [
    dict(key='boyle2018cptuniverse', title='CPT-symmetric universe', who='Boyle, Finn, Turok', arxiv='1803.08928', read='Read whole from its text, equations (1)–(9) included.',
         rows=[('(1), i)', 'a is odd at the bang, a ∝ τ', ['exists_two_sheeted'], 'sub', 'they impose the oddness; the tree has an odd solution through the bang for positive radiation and every Λ and K; that every solution is odd is used in the proof and not stated'),
               ('τ → −τ', 'time reversal is an isometry', ['pullback_reversal_of_odd'], 'same', 'of the metric; the tree has no tetrad'),
               ('pair', 'a universe and its anti-universe', ['sheetSwap', 'einstein_sheetSwap_iff'], 'same', 'classical only'),
               ('"bounces are misguided"', 'no bounce is needed', ['close_to_flat_universe_iff', 'far_from_flat_universe_iff'], 'obj', 'close to flat never turns; bounces happen only far from flat'),
               ('(8)', 'the CPT vacuum at half the rapidity', ['frob_is_boosted_dual'], 'analogy', 'the same midpoint of a boost, on different objects')],
         going='The tree has the classical skeleton: for positive radiation there is an odd solution through a = 0, the metric a²η is even, and η ↦ −η is an isometry, all from the Einstein tensor. Oddness at the bang costs nothing classically; the paper\'s one real hypothesis is the CPT-invariant vacuum, and the Fock spaces it lives on are not in the tree.'),
    dict(key='boyle2018neutrinodm', title='The Big Bang, CPT, and neutrino dark matter', who='Boyle, Finn, Turok', arxiv='1803.08930', read='Read whole from its text.',
         rows=[('§I, §VI', 'a passes through zero', ['exists_two_sheeted'], 'sub', ''),
               ('(7e)', 'time reversal of the background', ['pullback_reversal_of_odd'], 'same', 'the metric only'),
               ('(116)–(117)', 'the Friedmann equations', ['constraint_iff_turning'], 'obj', 'they also carry a Higgs field')],
         going='The quantum half of the first paper. The tree meets it only at the metric; the CPT-invariant frames are the midpoint of a boost, the same geometry as the tree\'s boosted Frobenius duality, but nothing in Lean is about vacua.'),
    dict(key='boyle2021twosheeted', title='Two-sheeted universe, analyticity and the arrow of time', who='Boyle, Turok', arxiv='2109.06204', read='Read whole from its text.',
         rows=[('(1)–(3)', 'the Friedmann equation as a quadratic in A = a²', ['einstein_iff_turning'], 'same', 'the tree derives it from the Einstein tensor'),
               ('turning points', 'the roots of the quadratic', ['turning_vieta'], 'same', ''),
               ('(4)', 'the duality λ ↔ r, a ↦ 1/a', ['duality', 'einstein_inversion_iff'], 'same', 'the tree proves the full Einstein equations, and when 1/a keeps the parameters'),
               ('(6)', "Turok's modulus m", ['turok_eq6'], 'same', 'derived from (3): it is Vieta'),
               ('Fig. 1', 'close to flat, far from flat, static', ['close_to_flat_universe_iff', 'far_from_flat_universe_iff', 'static_universe_iff'], 'same', ''),
               ('the root', 'which root is m', ['turok_swap_conj'], 'sub', 'close to flat |m| = 1'),
               ('(5)', 'a(η) = α sn(βη, m) over complex time, with two periods', ['exists_complexUniverse', 'exists_periodPair'], 'same', 'built from ℘ and not from sn; the tree also proves it is the only one'),
               ('Fig. 2, 3', 'the swap a ↦ −a as a shift of complex time', ['twisted_iff', 'half_loops'], 'sub', 'the gluing carries half a twist exactly for (3κ)² < 4λr; the paper does not state it'),
               ('the torus', 'quotient by the sheet swap', ['sheet_quotient_isogenous'], 'sub', 'the quotient is 2-isogenous to the torus, for every m'),
               ('—', 'the universe as a point of a modular table', ['walls_pt', 'pt_duality', 'pt_flip'], 'sub', 'not in the paper; depends on the unit of a (below)')],
         going='The universe is one quadratic form λA² − 3κA + r. Its roots are the turning points and m is their ratio, so eq. (6) is Vieta; the discriminant is the close/far-from-flat divide; the curve (a, a′) is their time torus, the tree\'s aeon curve. Their isometry is the reflection through the bang, (a, a′) ↦ (−a, a′), which is P ↦ −P on the curve and fixes the bang; the 2-isogeny belongs to a translation, not to their isometry.'),
    dict(key='boyle2021dimensionzero', title='Cancelling the vacuum energy and Weyl anomaly with dimension-zero scalars', who='Boyle, Turok', arxiv='2110.06258', read='Read whole from its text.',
         rows=[('(13), (16), (17)', 'the free-field sums vanish on one ray', ['btv_fixed_ray'], 'same', 'the coefficients are inputs to the Lean'),
               ('(12, 48, 0, 36)', 'the Standard Model point', ['btv_standard_model'], 'same', 'arithmetic')],
         going='The paper\'s central equation is in the tree: the sums vanish exactly on the ray (1 : 4 : 0 : 3). The tree proves the linear algebra; the physics is in the coefficients it takes as given. Nothing else in the tree meets the dimension-zero field.'),
    dict(key='boyle2022mirrorstrongcp', title='The Big Bang as a mirror: a solution of the strong CP problem', who='Boyle, Teuscher, Turok', arxiv='2208.10396', read='Read whole from its text.',
         rows=[('n n̄ = n²', 'events as Hermitian matrices', ['event_det'], 'obj', 'no spinor boundary conditions in the tree'),
               ('the mirror', 'time reversal of spacetime', ['move_sheetM'], 'disagree', "the tree's sheetM turns space by π and keeps time; it cannot reverse time"),
               ('saddles', 'symmetric saddles through the origin', ['exists_two_sheeted', 'sheetSwap'], 'obj', 'they have two fields, the tree one')],
         going='The tree has the mirror only as an isometry of the metric. On the scale factor a ↦ −a is the half-turn w ↦ −w; on events the tree\'s sheetM is a rotation that keeps time. The physics, in the antilinear left–right exchange, is not in the tree.'),
    dict(key='turok2022gravitationalentropy', title='Gravitational entropy and the flatness, homogeneity and isotropy puzzles', who='Turok, Boyle', arxiv='2201.07279', read='Read whole from its text.',
         rows=[('ESU', 'r_s = 9κ²/4λ', ['static_universe_iff', 'static_value'], 'same', ''),
               ('Table I', 'm/(1 + m)² = λr/(3κ)²', ['turokX_cay', 'turok_eq6_wdw'], 'same', 'with s = m/(1 + m) it is s(1 − s)'),
               ('Fig. 3', 'one torus', ['exists_periodPair', 'exists_epoch'], 'same', 'complex time modulo the periods, and the curve'),
               ('(2), Fig. 3', 'the exponent iS/ħ is the same on every loop', ['exponent_eq', 'exists_loop'], 'same', 'for 3κ > −2√(λr); the reading as an entropy is theirs'),
               ('r = r_s', 'the static universe has none', ['entropy_static'], 'same', ''),
               ('(5)', 'S_g ≈ C V r^¾ λ^−¼, C = 8K(½)/√3', ['entropy_flat'], 'same', 'exact for flat space'),
               ('(5), note 26', 'S_g ≈ D S_r S_Λ^¼, with s ≈ ρ^¾', ['turok_D', 'entropy_flat_radiation'], 'same', 'D with their rounding; with the numerical factors kept it is (180/(π⁴g))^¼ K(½)'),
               ('before (2)', 'Tr e^(−βH) = e^(S − βU) for the radiation', ['gas_trace', 'gasEntropy_boltzmann'], 'same', 'on the three-sphere, mode by mode'),
               ('p. 2', 'S_r is an adiabatic invariant', ['adiabatic'], 'same', ''),
               ('Fig. 4', 'S_g against S_r', ['entropy_lt_iff', 'total_lt_iff', 'tendsto_flat', 'tendsto_deSitter'], 'same', 'strictly rising, and the larger the total the smaller the curvature, for closed universes'),
               ('—', 'S_r⁴ > (π⁴g/720) S_Λ³: the universe never turns', ['never_turns_iff_radiation'], 'obj', 'if and only if; not stated in the paper'),
               ('—', 'dS/dU is the loop of imaginary time', ['first_law'], 'obj', 'not stated in the paper'),
               ('p. 4', 'a thousand times de Sitter\'s: curvature at most a hundredth', ['never_turns_of_deSitter_lt'], 'obj', 'ours is the case of one de Sitter entropy: the universe never turns'),
               ('flat limit', 'm = −1, self-dual', ['turok_zero_iso'], 'obj', 'the self-duality is the automorphism [i] of the square torus')],
         going='The tree has the torus in the paper\'s own normalisation, the trichotomy and the parametrisation by m. The rotation to complex time is κ ↦ −κ; on the flat wall it maps the universe to itself, the automorphism [i] of the square torus, which is why the lemniscatic K(½) and Γ(¼)² appear. The tree has one real period, the conformal length of an aeon, finite and twice the time to size 1 (aeon_length), and the whole period lattice as a lattice of rank two (exists_periodPair); each side in closed form (period_iff, conformalLength_eq_mean), and the action around the loop of imaginary time, which is their gravitational entropy: the same on every loop (exponent_eq), zero for the static universe, their constant for the flat one, de Sitter\'s without radiation, and larger the flatter space is. The entropy of the radiation is there too, from the modes of the three-sphere: it fixes the shape of a closed universe and decides whether it turns (never_turns_iff_radiation). What is not there is that the gravitational number counts states, and the open universes far from flat.'),
    dict(key='boyle2022thermodynamic', title='Thermodynamic solution of the homogeneity, isotropy and flatness puzzles', who='Boyle, Turok', arxiv='2210.01142', read='Read whole from its text.',
         rows=[('dust, −µa', 'adding dust', ['dust_iff'], 'obj', 'dust breaks the crossover, and a ↦ −a too'),
               ('(11a)', 'the modulus as a cross-ratio of four roots', ['universe_landen', 'landen_isogenous'], 'sub', 'at µ = 0 it is Landen\'s transform of the 2021 modulus; its Legendre curve is the time torus, the 2021 one its quotient, and the two are 2-isogenous'),
               ('(16)', 'S_g is the same on every contour that avoids the poles', ['exponent_eq'], 'sup', 'without dust, on every line of imaginary time'),
               ('two checks', 'de Sitter\'s entropy without matter; none for the static universe', ['tendsto_deSitter', 'entropy_static'], 'sup', 'without dust'),
               ('(20)', 'T_g is positive for a turnaround universe and negative otherwise', ['temperature_neg', 'temperature_pos'], 'obj', 'here the sign comes from the first law, with the loop in conformal time; theirs is in ordinary time'),
               ('Figs. 2, 4', 'more entropy, less curvature', ['entropy_strictAnti'], 'sup', 'without dust, for closed universes at fixed dark energy; they read it from the plots')],
         going='The tree sits at this paper\'s µ = 0 edge. Their cross-ratio modulus belongs to the time torus, the 2021 modulus to the quotient by a ↦ −a, and the tree\'s modular relation between jSn and jTurok is the 2-isogeny between them, which neither paper states. The thermodynamics is integrals over the periods; the tree has the periods as a lattice and, at µ = 0, the action around one of them (exponent_eq) with the sign of the temperature as its first law; not with dust.'),
    dict(key='turok2023minimalperturbations', title='A minimal explanation of the primordial cosmological perturbations', who='Turok, Boyle', arxiv='2302.00344', read='Read whole from its text.',
         rows=[('premise', 'Kasner and BKL are excluded', ['kasner_not_free'], 'obj', 'the later free-boundary form'),
               ('N₀ = 36', 'the count of dimension-zero fields', ['btv_fixed_ray', 'btv_standard_model'], 'same', '')],
         going='The tree has the classical premise and the 36. The mechanism, the dimension-zero vacuum and its trace-anomaly coupling, is absent.'),
    dict(key='tzanavaris2024blackmirrors', title='Black mirrors', who='Tzanavaris, Boyle, Turok', arxiv='2412.09558', read='Read whole from its text.',
         rows=[('(2), (3)', 'the mirror coordinate', ['mirror_coordinate'], 'same', ''),
               ('horizons', 'sub-extremal holes', ['hole_two_horizons_iff', 'hole_no_horizon_iff'], 'obj', 'the tree covers all three cases'),
               ('(A14)', 'the inverse temperature', ['mirror_period'], 'sup', 'Kerr with Ξ = 1'),
               ('(A13)', 'the complex period', ['kerr_complex_period'], 'obj', 'the tree gives the period 2πi/(κ + iΩ)'),
               ('(D9)', 'the radial equation', ['mirror_radial'], 'same', 'the Friedmann reading needs λ = −Λ, 3κ = −1'),
               ('interior', 'removed by the mirror', ['kerr_whole_isVacuum'], 'disagree', 'the tree builds the interior the mirror deletes')],
         going='The mirror and the Friedmann universe are carried by one quadratic, the horizon function r² − 2Mr + a². The mirror uses only the outer root and its period, which the tree has in full. They part at the involution: the mirror reflects about r₊ and discards r₋, while the tree\'s swap exchanges r₊ and r₋ and builds the region between them. Every close-to-flat universe sits at a hole with no horizon, where no mirror can form ({{close_to_flat_iff}}).'),
    dict(key='boyle2025fixedpoints', title='Fixed points of classical gravity', who='Boyle, Turok, Vaibhav', arxiv='2509.09346', read='Read whole from its text.',
         rows=[('(12), (17)', 'the β functions vanish on one ray', ['btv_fixed_ray'], 'same', 'β_{1/G}, β₄ not stated'),
               ('(14)', 'the Standard Model content', ['btv_standard_model'], 'same', 'arithmetic'),
               ('§III', 'realistic parameters', ['turok_eq6_wdw'], 'obj', 'close-to-flat universes sit on Re s = ½')],
         going='The condition n½ = 4n₁, n₀′ = 3n₁, n₀ = 0 is the hinge of the programme: it cancels the vacuum energy, both Weyl anomalies and the gravitational running, and with twelve gauge fields gives three generations. The tree holds the linear algebra: three equations of rank 3 in four unknowns, so one ray.'),
    dict(key='tzanavaris2026freeboundary', title='The free boundary problem in general relativity', who='Tzanavaris, Boyle, Turok', arxiv='2606.18128', read='Read whole from its text.',
         rows=[('(6), (17)', 'the free boundary condition', ['power_law_free'], 'obj', 'for power laws; K and µ entered by hand'),
               ('(8)', 'radiation satisfies it', ['radiation_free'], 'same', 'leading term'),
               ('(9)', 'Kasner does not', ['kasner_not_free'], 'same', "the paper's own claim; the Lean is the component identity (pᵢ/t)·t^{Σp} = pᵢ"),
               ('(9), vacuum', 'vacuum Kasner', ['kasner_isVacuum_iff', 'kasner_epoch_isVacuum'], 'sub', 'the tree derives which power laws are vacuum'),
               ('(6) on power laws', 'which power laws are free', ['kasner_freeQuantity', 'kasner_free_iff'], 'sub', 'read off the metric: K^i_i μ_t = pᵢ t^{∑p−1}, free exactly when p = 0 (flat space) or ∑p > 1'),
               ('BKL', 'Kasner and BKL are excluded', ['epoch_not_free', 'history_not_free'], 'same', 'every epoch of every history, from Einstein\'s equations'),
               ('(10)', 'the Neumann condition on perturbations', ['odd_automorphic_walls'], 'disagree', "Turok's sector is even; Hartnoll and Yang's walls are odd (Dirichlet)")],
         going='The paper derives the reflecting bang from a variational principle, and the same condition removes Kasner and BKL, the regime Root I is built on. The tree holds both sides of this fork: the billiard derived from Einstein\'s equations, and Turok\'s condition on the billiard\'s exponents. On perturbations the two sectors are opposite.'),
    dict(key='anderson2026fourderivative', title='On divergences in a four-derivative scalar field theory', who='Anderson, Bateman, Herzog, Turok', arxiv='2608.12210', read='Read whole from its text.',
         rows=[('(2.5), (2.7)', 'the cubic vertex', ['cubic_vertex'], 'same', ''),
               ('(2.3), (5.1)', 'the action is a perfect square', ['perfect_square_line'], 'same', 'RG invariance not in Lean'),
               ('(5.4), (5.5)', 'the curvature of the host', ['host_curvature'], 'same', 'pointwise'),
               ('(5.3)–(5.6)', 'the φ⁴ field behind the square, at g = −3λ²', ['phi4_is_square', 'phi4_coupling'], 'same', 'at a point of space-time; the path integral over Υ is not in Lean'),
               ('(5.8)', 'the symmetry keeps the action a square', ['ward_quartic', 'ward_protects_square'], 'obj', 'which terms the shift allows, and that they give a square again; not the renormalisation constants'),
               ('(5.3)–(5.6)', 'the shift symmetry', ['shift_is_boost', 'ghost_swap'], 'same', 'the shift is the boost of the pair')],
         going='The ghost half of the programme: the scalars are renormalisable, IR finite and asymptotically free, and a Ward identity keeps the square. The tree meets it at the algebra, and in OnePrinciple\'s run of the same principle on Wilson\'s SU(2) lattice, which parts where links fail to commute.'),
    dict(key='boyle2025kahlerdirac', title='CPT-symmetric Kähler–Dirac fermions', who='Boyle, Deng', arxiv='2511.11548', read='Read whole from its text.',
         rows=[('(5), (6)', 'Λ = diag(1, 1, −1, −1)', ['krein_kappa_self'], 'obj', 'the second sheet against κ-positivity'),
               ('PT', 'the mirror of the columns', ['dirac_iff'], 'obj', 'P on Weyl halves against PT on Kähler–Dirac columns')],
         going='Boyle and Deng carry the two sheets down to fermions. No Kähler–Dirac or polyform object exists in the Lean; the lattice fermion there is Wilson\'s operator (DefectClimb/QuarkPair.lean), so the main claim has nothing in Lean to stand on or against.'),
    dict(key='boyle2026spacetimequasicrystals', title='Spacetime quasicrystals', who='Boyle, Mygdalas', arxiv='2601.07769', read='Read whole from its text.',
         rows=[('(12)–(13)', 'the pairing at m = ∞', ['parabolic_pairing'], 'same', ''),
               ('II₉,₁ = E₁₀', 'the hyperbolic lattice', ['split_gram'], 'obj', 'the tree has E₈ ⊕ U and its Coxeter element, with Lehmer\'s polynomial and a real eigenvalue between 1.17 and 1.18 (coxStar_charpoly, coxStar_eigenvalue); that this is the least Salem number is not in Lean'),
               ('φ inflation', 'golden self-similarity', ['inflate_eigen'], 'obj', '')],
         going='Their E₁₀ = II₉,₁ is the BKL wall lattice, which the tree proves is E₈ ⊕ U; its smallest cousin is Hartnoll\'s AE₃, whose Coxeter element has characteristic polynomial (λ + 1)(λ² − 3λ + 1), eigenvalue φ² and infinite order (coxAE3_golden, coxAE3_eigen, coxAE3_infinite_order): a φ² boost on a Lorentzian lattice, not a quasicrystal. The free-boundary paper removes the billiard; this one uses its lattice.'),
    dict(key='bateman2026ghostparity', title='Escape from Ostrogradsky via hidden ghost parity', who='Bateman, Turok', arxiv='2607.00096', read='No text of this paper is on disk; read from the earlier read notes and the tree\'s GhostParity work.',
         rows=[('(1)', 'a Krein space, one ghost in every mode', ['krein_index', 'krein_kappa_self'], 'same', 'finitely many modes; the older one has κ a reflection of zeros'),
               ('(6)', 'the Born rule tr(A†A), and that it adds up', ['born_total'], 'same', 'in finite dimension'),
               ('(7), (8)', 'weak ghost symmetry gives positive probabilities', ['born_weak', 'born_ghost_even', 'weakGhost_nonneg'], 'same', 'in finite dimension; that the theory satisfies it is not in Lean'),
               ('(14)', 'the O(1, 1) φ⁴ model', ['phi4_is_square', 'phi4_coupling'], 'same', 'at a point'),
               ('light cone', 'the null pair', ['krein_null_of_eigen'], 'obj', '')],
         going='Ghost parity is what makes the scalars acceptable. The tree has the paper\'s own steps in finite dimension: the Krein index, the Born rule, that it adds up, and weak ghost symmetry. An older Krein space on the zeros of zeta, with κ the reflection, has (8) in vector form; there the mechanism adds nothing to the Weil form\'s own positivity.'),
    dict(key='boyle2026radiationera', title='Might the radiation era extend back to the Big Bang?', who='Boyle, Turok, Vaibhav', arxiv='2609.11750', read='No text of this paper is on disk; read from TUROK_RECENT_READING.md.',
         rows=[('(2), (3)', 'the spin-2 propagator\'s poles', ['ghost_pole'], 'same', 'the spin-2 part'),
               ('(4), (5)', 'the double pole', ['two_pole'], 'analogy', 'two_pole assumes two distinct poles')],
         going='This paper closes the loop: the BTV content, ghost parity and a free-boundary radiation bang, pushed back to the bang with dark matter from graviton exchange. The tree meets it at ghost_pole and at the Friedmann radiation universe.')]

BODY_HEAD = r'''
<style>#tur svg{display:block;margin:0 auto}</style>
<section>
  <h2>Boyle and Turok's universe in the tree</h2>
  <p class="lede">Latham Boyle and Neil Turok describe a universe that is its own mirror image in time. Its expansion obeys one quadratic, λA² − 3κA + r in A = a², with λ the dark energy, κ the
  curvature and r the radiation, and it continues through the bang onto a second sheet. Since 2024 Turok and his collaborators have added black mirrors, a free boundary at the bang, the fixed points of
  classical gravity and a four-derivative scalar whose ghosts are kept in check by a hidden parity.</p>
  <p class="lede">Sixteen of their papers were set against the Lean on 28 December, fourteen read whole and two from earlier notes. The tree holds the classical background of their universe as theorems derived from
  Einstein's equations: the Friedmann quadratic, the two sheets, the duality, the trichotomy and the time torus ({{einstein_iff_turning}}, {{exists_two_sheeted}}), and since the same evening the gravitational entropy as an action
  ({{exponent_eq}}) and the entropy of the radiation as a sum over states ({{gasEntropy_boltzmann}}). It holds their quantum field theory only at a point or in finite dimension. The <a href="hartnoll.html">Hartnoll–Yang page</a> is the other half: the billiard their universe lands on.</p>
</section>
'''
BODY_TAIL = r'''
<section id="papers-s">
  <h2>The papers, one by one</h2>
  <p class="lede">For each paper, the places where it and the tree touch, with the relation stated plainly. Click a title to open it. Every name in the third column is a theorem of the tree, found
  in its file and run through Lean's axiom check when this page is made.</p>
  __PAPERS__
</section>

<section id="hi-s">
  <h2>Open questions and highlights</h2>
  <p class="lede"><b>What the tree adds to the papers.</b></p>
  <ul class="open">
    <li><b>Turok's modulus is Vieta.</b> His eq. (6) follows from the Friedmann quadratic, which the tree derives from the Einstein tensor ({{einstein_iff_turning}}, {{turok_eq6}}).</li>
    <li><b>The two moduli are 2-isogenous.</b> The 2021 modulus belongs to the quotient of the time torus by a ↦ −a, the 2022 cross-ratio modulus to the torus itself; the quotient is 2-isogenous to
    the torus ({{sheet_quotient_isogenous}}), and the tree's modular relation between the two j-invariants is that isogeny ({{jLegendre_eq_jTurok}}). The 2022 modulus is Landen's transform 4t/(1 + t)² of the 2021 modulus t² ({{universe_landen}}), and
    the two Legendre curves are 2-isogenous ({{landen_isogenous}}). Neither paper states it.</li>
    <li><b>The gluing is twisted exactly when the universe never turns.</b> Over complex time the scale factor has a lattice of periods ({{exists_periodPair}}), and some complex time carries a to −a. Glued along it, the torus has
    half a twist if and only if (3κ)² &lt; 4λr ({{twisted_iff}}); for positive λ, κ and r that is, if and only if no solution of Einstein's equations with those constants ever turns ({{twisted_iff_never_turns}}).</li>
    <li><b>The entropy has a first law.</b> The derivative of Turok and Boyle's gravitational entropy in the radiation's energy is the length of the loop of imaginary time ({{first_law}}). Gravity's own energy is minus the radiation's, so the first law
    gives a sign they met and called a possible clue: the temperature is negative for a universe that never turns ({{temperature_neg}}) and positive for one that recollapses ({{temperature_pos}}). And a closed universe with more entropy than de
    Sitter space never turns back ({{never_turns_of_deSitter_lt}}). The first law and that threshold are in neither of their two papers.</li>
    <li><b>The entropy of the light decides the fate of the universe.</b> A closed universe filled with radiation never turns back exactly when S<sup>4</sup> &gt; (π⁴g/720) S<sub>Λ</sub><sup>3</sup>, S the entropy of its radiation and S<sub>Λ</sub> de Sitter's
    ({{never_turns_iff_radiation}}): S alone fixes the shape ({{radEntropy_curv}}). And each unit of it brings gravitational entropy at the rate of the radiation's temperature times the loop of imaginary time ({{entropy_per_radiation}}).</li>
    <li><b>The lowest light on a closed universe is Hopf's fibration.</b> Maxwell's equations on the three-sphere have 2(n² − 1) modes at the frequency n, half for each hand ({{light_count_hand}}); the six at n = 2 are the fields x ↦ Mx with M
    antisymmetric, three for each hand ({{hopf_light}}). For light of one hand M² is a negative number, scaled to −1, and then the lines are circles ({{hopf_circle}}), any two linked exactly once ({{hopf_gauss}}); the hand of the light is their linking number, curl V = −2 L V ({{light_hand_is_linking}}). The counts are textbook physics; here they are ranks computed from the field equations, with a proof that nothing is missing ({{light_complete}}, {{weyl_complete}}).</li>
    <li><b>Gauss's linking integral is always a whole number, by Dirac's argument.</b> For any two closed curves that do not touch ({{gauss_whole}}). The element of the integral is the field of a magnetic pole, and the string of its potential can
    be moved for whole multiples of 4π ({{dirac_string}}). And when two curves pass cleanly through each other the number changes by exactly one ({{jump_one}}). Both hold for curves with sharp
    corners ({{gauss_whole_corners}}, {{corner_jump_one}}); when a corner itself goes through, each of its arms counts for a half ({{corner_half}}). And it is
    half the sum of the signed crossings in a flat drawing ({{crossing_count}}): press the curves flat, and Gauss's integral is left with a half from each crossing ({{crossing_half}}). The theorems are classical; they were not in Mathlib.</li>
    <li><b>The energy of a scalar field's radiation is E₄.</b> On a closed universe the sum over its modes is the modular form E₄ at i√κ/(2πT) ({{cub_eq_E4}}, {{scalar_exact}}). For light the same sum is E₄, less a term with E₂, plus the temperature ({{light_exact}}). That such sums are modular is known in physics (Cardy 1991; Kutasov and Larsen 2001); here it
    is proved, with the lowest energy ½ζ(−3) as the same constant term.</li>
    <li><b>The flat universe is the square torus.</b> The rotation to complex time is κ ↦ −κ, and on the flat wall it maps the universe to itself: the automorphism [i] of the square torus
    ({{turok_zero_iso}}). That is why the lemniscatic K(½) and Γ(¼)² appear in the entropy paper.</li>
    <li><b>No mirror at a close-to-flat universe.</b> A close-to-flat universe sits at a hole with no horizon ({{close_to_flat_iff}}), where no black mirror can form.</li>
    <li><b>Turok's bang and Hartnoll's billiard exclude each other.</b> Read off the metric, Turok's free boundary quantity for a power law is K<sup>i</sup><sub>i</sub>μ<sub>t</sub> =
    pᵢ t<sup>∑p − 1</sup> ({{kasner_freeQuantity}}), so the condition holds exactly when p = 0, flat space, or ∑ pᵢ &gt; 1 ({{kasner_free_iff}}). The billiard's epochs sit on the edge ∑ pᵢ = 1: every one solves
    Einstein's vacuum equations and violates the condition ({{epoch_not_free}}), at every epoch of every history ({{history_not_free}}); radiation satisfies it ({{radiation_free_metric}}).</li>
    <li><b>Close to flat is the critical line.</b> Every close-to-flat universe with κ ≠ 0 has a wave with weight on Re s = ½ ({{turok_eq6_wdw}}).</li>
  </ul>
  <p class="lede"><b>Open, and what would close it.</b></p>
  <ul class="open">
    <li><b>The aeon curve's j.</b> j(aeon curve with K) = jSn(K²), by hand with the twist K/(1 + m); not written.</li>
    <li><b>The flat period.</b> The flat aeon's conformal length is twice L(E, 1) for the congruent-number curve of 2, computed and not proved; proved, it would tie the entropy paper's flat-limit
    constants to a central L-value.</li>
    <li><b>The CPT frames.</b> The classification of CPT-invariant Bogoliubov frames is short SL₂ algebra and would put the first two papers' quantum statement in Lean.</li>
  </ul>
</section>

<section id="stops-s">
  <h2>Where the readings stop</h2>
  <ul class="open">
    <li><b>The unit of a.</b> Rescaling (a, η, κ) ↦ (ca, η/c, c²κ) is a change of coordinates; it sends (λ, κ, r) to (λ, c²κ, c⁴r) and the point pt to c²·pt. So a universe is a ray, not a point, and
    only the angle of pt is physical. The walls 3κ = λ and λ = r of {{walls_pt}}, the corners and the table itself depend on the unit; only the flat wall κ = 0 does not. (The reader's derivation,
    not a Lean statement.)</li>
    <li><b>The half-turn and spacetime.</b> On the scale factor, Turok's sheet swap a ↦ −a is the half-turn w ↦ −w. On events the tree's sheetM turns space by π about an axis and keeps the time
    ({{move_sheetM}}), so it is not their time reversal, which also carries an antilinear exchange of left and right. The docstrings of HalfTurns now say so (corrected 28 December).</li>
    <li><b>Even and odd.</b> The free boundary paper's admissible perturbations satisfy a Neumann condition, the even sector of the reflection; Hartnoll and Yang's walls are Dirichlet, the odd sector
    ({{odd_automorphic_walls}}). The two boundary conditions are not one.</li>
    <li><b>"Isotropic".</b> The name of {{wdw_isotropic}} calls the universe with modulus e<sup>iπ/3</sup>, x = 3, isotropic. By {{isotropic_pt}} isotropy is 3κ = λ = r, which is x = 1
    ({{corner_universes}}), with modulus e<sup>2iπ/3</sup>; e<sup>iπ/3</sup> is the isotropic universe's point on the table, the same number in another role. The theorem is true; its docstring now
    says so (corrected 28 December), and the name is kept because other files use it.</li>
    <li><b>Kasner excluded.</b> That the free boundary condition excludes Kasner is the paper's own claim. The Lean {{kasner_not_free}} is the component identity, and the join to the billiard is
    now proved ({{epoch_not_free}}). "Exactly the Kasner epochs" is too strong: the stiff isotropic universe sits on the same edge and is excluded too ({{stiff_not_free}}).</li>
  </ul>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>The quantum state.</b> The CPT-invariant vacuum is not in the tree. A Fock space, its vacuum and a Bogoliubov transformation are, for the horizon of a Kerr hole (<span class="mono">GravityLaw/Bogoliubov/Fock.lean</span>) and not for Boyle and Turok's frames. Their classification is short SL₂ algebra and could be written.</li>
    <li><b>What the entropy counts.</b> The gravitational entropy is the action around a loop of the time torus, and that is a theorem ({{exponent_eq}}); that it counts states is not. The entropy of the radiation does count states ({{gas_trace}}). The tree has the period lattice ({{exists_periodPair}}) and both sides of it in closed form, as twice the conformal lengths of the universe and of its opposite ({{period_iff}}, {{conformalLength_eq_mean}}). For the flat universe the period is a
    central L-value of the congruent-number curve of 2 (a computation, not Lean).</li>
    <li><b>The anomaly and the fermions.</b> The trace anomaly, the dimension-zero vacuum and the Kähler–Dirac fermions have no counterpart in the Lean.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT_HEAD = r'''
// the Turok page (scripts/turokview.py)
const on = (ids, f) => { ids.forEach(i => $(i).addEventListener('input', f)); f(); };
const f3 = x => (Math.abs(x) < 5e-4 ? 0 : x).toFixed(3);
const MAASS = __MAASS__;
'''

TURBLOCK = r'''<section id="tur-s">
  <h2>Turok's universe is a point of the table</h2>
  <p class="lede">Boyle and Turok's quadratic λA² − 3κA + r has two turning points. For a universe close to flat, (3κ)² &lt; 4λr, they are complex, and the one above the axis is a point pt of the upper
  half plane. The three scale-factor exponents of Hartnoll and Yang are linear in Turok's parameters there, β₁ : β₂ : β₃ = 3κ : 2λ − 3κ : 2r − 3κ ({{beta_pt}}); the walls are the flat universes,
  3κ = λ, and the self-dual universes λ = r ({{walls_pt}}); and the table is exactly 0 ≤ 3κ ≤ λ ≤ r ({{billiard_pt}}). Turok's duality λ ↔ r is the reflection in the wall x² + y² = 1 ({{pt_duality}}).
  The flat self-dual universe is the corner i and the isotropic one the corner e<sup>iπ/3</sup> ({{corner_universes}}).</p>
  <p class="lede">The universe has a conformal weight s = pt/(2 Re pt), on the line Re s = ½, with eigenvalue s(1 − s) = λr/(3κ)² ({{wave_pt}}). The ratio of the two weights, m = s/(1 − s), is Turok's
  modulus: his x = (1 + m)²/m is the reciprocal eigenvalue ({{turokX_cay}}), his swap m ↦ 1/m is s ↦ 1 − s ({{cay_swap}}), and the map is a modular transformation ({{cay_modular}}). The mirrors of the
  table's walls are the critical line and Turok's close-to-flat circle ({{walls_are_swap_loci}}). Turok's sixth equation is the Wheeler–DeWitt equation: a universe is close to flat exactly when its wave
  is on the line, and far from flat exactly when it is real and off it ({{turok_eq6_wdw}}); Einstein's static universe is the bottom ¼ of the spectrum ({{einstein_static_bottom}}). A state odd under
  the inversion x ↦ 1/x vanishes at x = 1, the fixed point of Turok's swap, which is Hartnoll and Yang's boundary condition ({{odd_inversion}}).</p>
  <div class="controls"><div class="ctl"><label for="tl">dark energy λ = <b id="tlv"></b></label><input id="tl" type="range" min="0.2" max="3" step="0.01" value="1"></div>
    <div class="ctl"><label for="tk">curvature 3κ = <b id="tkv"></b></label><input id="tk" type="range" min="-1.5" max="3.5" step="0.01" value="0.7"></div>
    <div class="ctl"><label for="tr">radiation r = <b id="trv"></b></label><input id="tr" type="range" min="0.2" max="10" step="any" value="1.6"></div></div>
  <div class="controls"><div class="ctl"><label for="tw">put the universe on a wave</label><select id="tw">__WOPTS__</select></div><button type="button" id="twb" class="btn">put it there</button></div>
  <p class="lede" style="margin-top:0">For a wave of weight s on the line, a dark energy λ and a curvature κ ≠ 0, the radiation r = (3κ)²(¼ + (Im s)²)/λ gives a close-to-flat universe with the wave's eigenvalue,
  on the table when λ/(2π) &lt; 3κ &lt; λ ({{universe_of_weight}}). The button takes λ = 1 and 3κ = 0.18, inside that window.</p>
  <div class="two"><div class="chart"><h4>The universe pt and its dual on the upper half plane</h4><div class="cap">Shaded: the table. Dashed: the line x = ½ and the unit circle, the mirrors of its walls.</div><div id="tur"></div></div><div class="card" id="turf"></div></div>
  <div class="two"><div class="card"><pre class="lean">__TURN__</pre><pre class="lean">__ATTR__</pre><pre class="lean">__PT__</pre><pre class="lean">__CAY__</pre></div>
    <div class="card"><dl class="f"><dt>turning λ κ r A</dt><dd>Boyle and Turok's Friedmann polynomial in A = a²; its zeros are the turning points</dd><dt>attractor A q</dt><dd>the root of z² − Az + q above the axis</dd><dt>pt λ κ r</dt><dd>the universe's point: the turning point above the axis</dd><dt>cay s</dt><dd>the ratio of the two conformal weights, Turok's modulus m</dd></dl></div></div>
  <p class="lede">The same quadratic is the volume potential of De Luca, Silverstein and Torroba's de Sitter model in M theory: at a well the vacuum energy is positive, zero or negative exactly as the wave is on
  the line, at its bottom, or off it ({{vacuum_selberg}}), and the window of positive energy lies below every wave of the table ({{window_below_waves}}).</p>
</section>
'''
TURJS = r'''// ---- Turok's universe: pt = attractor(3κ/λ, r/λ), the root of λz² − 3κz + r above the axis
function drawTurok(){ const l = +$('tl').value, k3 = +$('tk').value, r = +$('tr').value; $('tlv').textContent = l.toFixed(2); $('tkv').textContent = k3.toFixed(2); $('trv').textContent = r.toFixed(2);
  const disc = k3 * k3 - 4 * l * r, X0 = -0.75, X1 = 1.35, Y0 = 0, Y1 = 2.25, S = 230, W = (X1 - X0) * S, H = (Y1 - Y0) * S, px = x => ((x - X0) * S).toFixed(1), py = y => ((Y1 - y) * S).toFixed(1);
  let circ = '', arc = ''; for (let i = 0; i <= 90; i++){ const a = Math.PI * i / 90; circ += (i ? 'L' : 'M') + px(Math.cos(a)) + ',' + py(Math.sin(a)); } for (let i = 0; i <= 30; i++){ const x = 0.5 * i / 30; arc += 'L' + px(x) + ',' + py(Math.sqrt(1 - x * x)); }
  let svg = `<path d="M${px(0)},${py(Y1)}L${px(0)},${py(1)}${arc}L${px(0.5)},${py(Y1)}Z" fill="var(--s1)" fill-opacity=".12"/><line x1="0" y1="${py(0)}" x2="${W}" y2="${py(0)}" stroke="var(--line)"/>
    <path d="${circ}" fill="none" stroke="var(--muted)" stroke-dasharray="4 4"/><line x1="${px(0.5)}" y1="${py(0)}" x2="${px(0.5)}" y2="0" stroke="var(--muted)" stroke-dasharray="4 4"/><line x1="${px(0)}" y1="${py(0)}" x2="${px(0)}" y2="0" stroke="var(--line)"/>
    <circle cx="${px(0)}" cy="${py(1)}" r="3" fill="var(--muted)"/><text x="${(+px(0)) - 5}" y="${(+py(1)) - 5}" text-anchor="end" font-size="11" fill="var(--muted)">i</text><circle cx="${px(0.5)}" cy="${py(Math.sqrt(3) / 2)}" r="3" fill="var(--muted)"/><text x="${(+px(0.5)) + 5}" y="${(+py(Math.sqrt(3) / 2)) + 13}" font-size="11" fill="var(--muted)">e<tspan dy="-5" font-size="9">iπ/3</tspan></text>`;
  let kv;
  if (disc < 0){ const x = k3 / (2 * l), y = Math.sqrt(4 * r / l - (k3 / l) ** 2) / 2, n2 = x * x + y * y, dx = x / n2, dy = y / n2, on = k3 >= 0 && k3 <= l && l <= r;
    const sIm = y / (2 * x), eig = l * r / (k3 * k3), tx = k3 * k3 / (l * r), mArg = 2 * Math.atan2(y, x);
    svg += `<line x1="${px(x)}" y1="${py(y)}" x2="${px(dx)}" y2="${py(dy)}" stroke="var(--muted)" stroke-width=".8"/><circle cx="${px(dx)}" cy="${py(dy)}" r="5" fill="var(--panel)" stroke="var(--s1)" stroke-width="2"/><circle cx="${px(x)}" cy="${py(y)}" r="6" fill="var(--s2)"/>`;
    kv = `<span>the universe</span><b>close to flat: (3κ)² &lt; 4λr</b><span>its point pt</span><b>${f3(x)} + ${f3(y)}i, |pt|² = r/λ = ${(r / l).toFixed(3)}</b><span>β₁ : β₂ : β₃</span><b>${f3(k3)} : ${f3(2 * l - k3)} : ${f3(2 * r - k3)}</b><span>on the table</span><b>${on ? 'yes: 0 ≤ 3κ ≤ λ ≤ r' : 'no: 0 ≤ 3κ ≤ λ ≤ r fails'}</b><span>its dual (λ ↔ r)</span><b>${f3(dx)} + ${f3(dy)}i, the reflection in |z| = 1</b>`
      + (Math.abs(k3) > 1e-9 ? (() => { const W = MAASS.find(F => Math.abs(l * r / (k3 * k3) - 0.25 - F.r * F.r) < 1e-6 * (0.25 + F.r * F.r)); return W ? `<span>a wave of the table</span><b>${W.label}: this universe has its eigenvalue, ¼ + r² = ${(0.25 + W.r * W.r).toFixed(4)}; λ/(2π) &lt; 3κ &lt; λ ${l / (2 * Math.PI) < k3 && k3 < l ? 'holds' : 'fails'}</b>` : ''; })() + `<span>its wave</span><b>s = ½ ${sIm >= 0 ? '+' : '−'} ${Math.abs(sIm).toFixed(3)}i</b><span>eigenvalue s(1 − s)</span><b>λr/(3κ)² = ${eig.toFixed(4)}</b><span>Turok's x</span><b>(3κ)²/(λr) = ${tx.toFixed(4)} = 1/eigenvalue</b><span>his modulus m</span><b>pt/conj pt, on the unit circle, angle ${(mArg * 180 / Math.PI).toFixed(1)}°</b>` : `<span>its wave</span><b>κ = 0: a flat universe, on the wall x = 0</b>`); }
  else if (Math.abs(disc) < 1e-9) kv = `<span>the universe</span><b>(3κ)² = 4λr: Einstein's static universe</b><span>its wave</span><b>s = ½, the bottom ¼ of the spectrum</b>`;
  else { const A1 = (k3 + Math.sqrt(disc)) / (2 * l), A2 = (k3 - Math.sqrt(disc)) / (2 * l);
    kv = `<span>the universe</span><b>far from flat: (3κ)² &gt; 4λr</b><span>turning points</span><b>A = ${A1.toFixed(3)} and ${A2.toFixed(3)}, real</b><span>its wave</span><b>real s, off the line: an exceptional eigenvalue, below ¼</b>`; }
  $('tur').innerHTML = `<svg viewBox="0 0 ${W.toFixed(0)} ${H.toFixed(0)}" role="img" aria-label="the universe as a point of the upper half plane">${svg}</svg>`;
  $('turf').dataset.v = disc.toFixed(6); $('turf').innerHTML = `<div class="kv">${kv}</div><p class="note" style="margin:10px 0 0">Orange: the universe. Open circle: its dual under λ ↔ r. Close-to-flat universes inside the shaded table have 0 ≤ 3κ ≤ λ ≤ r; the waves of the table itself have eigenvalue at least 4π² ≈ 39.5.</p>`; }
on(['tl', 'tk', 'tr'], drawTurok);
$('twb').addEventListener('click', () => { const F = MAASS[+$('tw').value]; $('tl').value = 1; $('tk').value = 0.18; $('tr').value = 0.18 ** 2 * (0.25 + F.r * F.r); drawTurok(); });

'''
RECBLOCK = r'''<section id="rec-s">
  <h2>Turok's recent papers</h2>
  __FIGS__
  <h3 style="font-size:16.5px;margin:0 0 4px">The same papers against the quadratic</h3>
  <p class="lede">Turok's papers since 2024 were read equation by equation against the same quadratic. The cubic vertex of his four-derivative scalar is half the quadratic's discriminant ({{cubic_vertex}}).
  The inverse of a quadratic splits into two poles of opposite sign, which in quadratic gravity are the graviton and the ghost ({{ghost_pole}}), and his ghost symmetry exchanges the two null fields
  ({{ghost_swap}}). The radial equation of his black mirror is the tree's horizon function less Λr⁴, and without mass his Friedmann polynomial ({{mirror_radial}}; the Friedmann reading needs λ = −Λ and 3κ = −1). The beta functions of Boyle, Turok and
  Vaibhav vanish together exactly on one ray of field content ({{btv_fixed_ray}}).</p>
  <p class="lede">One difference is stated in the papers themselves. Turok's free boundary at the bang asks Kμ to vanish as t → 0, and the free boundary paper says this excludes Kasner and BKL. In the tree,
  for Kasner's power laws each diagonal component of Kμ equals its exponent at every time ({{kasner_not_free}}): the condition excludes the epochs of Hartnoll and Yang's billiard.</p>
  <p class="lede">Turok's route to a gap, one symmetry that fixes the action to one square, was followed step by step on Wilson's SU(2) lattice: a price blind to the frame is a function of the trace of the
  plaquette ({{frame_blind}}), Wilson's action is that square with one coupling ({{action_is_square}}), and it acts on itself only through what does not commute ({{self_force}}). His turns commute and the
  lattice's do not, which is where the two theories part.</p>
</section>
'''


def main():
    need(FE, 'noncomputable def attractor (A q : ℝ) : ℂ := ⟨A / 2, √(4 * q - A ^ 2) / 2⟩')
    need(FB, 'noncomputable def pt (lam κ r : ℝ) : ℂ := attractor (3 * κ / lam) (r / lam)')
    need(SS, 'def turning (lam κ r A : K) : K := lam * A ^ 2 - 3 * κ * A + r')
    need(HT, 'noncomputable def cay (s : ℂ) : ℂ := s / (1 - s)')
    for p in PAPERS:
        need('literature/papers/' + p['key'] + '.md', 'against the tree', '2026-12-28')
    code = {'__TURN__': N.block(SS, 'def turning'), '__ATTR__': N.block(FE, 'noncomputable def attractor'), '__PT__': N.block(FB, 'noncomputable def pt'),
            '__CAY__': N.block(HT, 'noncomputable def cay')}
    forms = maass()
    opts = ''.join(f'<option value="{i}">{f["label"]}, r = {f["rs"][:7]}</option>' for i, f in enumerate(forms))
    body = O.CSS + D.CSS + BODY_HEAD + F.UNI + TURBLOCK.replace('__WOPTS__', opts) + RECBLOCK.replace('__FIGS__', F.REC) + BODY_TAIL.replace('__PAPERS__', O.render(PAPERS))
    script = SCRIPT_HEAD.replace('__MAASS__', json.dumps([{'label': f['label'], 'r': f['r'], 'rs': f['rs'], 'a': f['a']} for f in forms])) + D.JS + F.JS + TURJS
    cited = O.merge(BASE, O.cited(O.names(PAPERS)))
    N.build('turok', 'Boyle and Turok', cited, body, script,
            [('uni-s', 'In pictures'), ('tur-s', 'One quadratic'), ('rec-s', 'Recent papers'), ('papers-s', 'The papers'), ('hi-s', 'Highlights'), ('stops-s', 'Where it stops'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
