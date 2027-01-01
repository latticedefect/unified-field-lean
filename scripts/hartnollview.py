#!/usr/bin/env python3
"""scripts/hartnollview.py — write dag/viewer/hartnoll.html: Hartnoll–Yang's billiard at the end of time and Boyle–Turok's universe, and
what the tree proves about each.

Tom 2026-12-28: "is there a hartnold yang and turok page please?". Hartnoll and Yang's conformal primon gas at the end of time
(arXiv:2502.02661), which is Root I of LIVE_PROOF.md (RH.GravityLaw.Root.RootI); Boyle and Turok's universe (arXiv:2109.06204) and
Turok's recent papers; the Plancherel average of the horizon factor (Hartnoll–Yang eq. 91). Then (Tom: "go for it"): the first five odd
Hecke waves of the table drawn from the LMFDB's rigorously computed Maass forms (scripts/data/lmfdb_maass_level1_odd.json, not Lean; the
page checks them against the walls, z ↦ −1/z and Hecke's relations), RootI's 45 clauses read from Root/Path.lean, a universe put on a
wave (universe_of_weight), and the ball's height and the eras of the BKL map (era_frequency). Then (Tom: "isn't there a big interactions with pi
and 3:2 2:3 and collataz", "can you join them prove them"): the corners' 2 and 3, the (2, 3, n) triangles, and Collatz's loops on the history of log₂ 3. The frame, the reading of the Lean and the
check of the axioms are scripts/notepage.py. Then (Tom: "can you actually read the hartnold papers, make a dedicated page, and the same for
turok and really highlight the overlap"): the six Hartnoll papers read whole against the Lean, one overlap table each (scripts/overlaptable.py,
literature/papers/<key>.md), and the open questions and highlights; Boyle and Turok moved to scripts/turokview.py. Run from the repo root with
/usr/bin/python3; `--axioms` asks Lean about what is new."""
import sys
import notepage as N
import overlaptable as O
import spacedraw as D, hartnollfigs as F   # the drawing helpers; the pictures of what the ball, the waves and the gas stand for
from dec25view import need

W = N.W
CITED = [('Jan01/GasCharge/Wave', ['wave_gas', 'every_wave_gas', 'wave_gas_HY', 'wave_potential', 'glued_gas']), ('Dec30/TwinLink/TwinSquare', ['wave_twin_link', 'twin_phase']), ('Dec30/WindowAverage/WickWindow', ['window_wick']), ('Dec29/GLnWaves/Eigenform', ['isEigenform']), ('Dec29/GLnWaves/Join', ['completed_eq', 'ramanujan_of_gln', 'waveZerosOnLine_of_gln']), ('Dec29/GLnGalois/SatoTate', ['satoTate_of_gln']),
         ('Dec24/GravityLaw/BianchiNine/Walls', ['walls_betaOf', 'reflect_curvWall']), ('Dec24/GravityLaw/BianchiTwo/Bounce', ['bounce_law']), ('Dec24/GravityLaw/BianchiTwo', ['bkl_is_taub_transition']),
         ('Dec24/GravityLaw/CoverJoins', ['coverOp_eq_heckeOp']), ('Dec24/GravityLaw/CoverSum', ['cover_count']), ('Dec24/GravityLaw/Root/Path', ['RootI']), ('Dec24/GravityLaw/BianchiNine', ['table_of_bianchiNine']), ('Dec24/GravityLaw/GaussErgodic', ['billiard_ergodic']),
         ('Dec21/BilliardBound/EnergyBound', ['energy_bound']), ('Dec21/BilliardBound/WaveDoor', ['wave_on_half_line']), ('Dec21/BilliardBound/Existence', ['exists_wave']),
         ('Dec21/BilliardBound/HeckeWave', ['exists_hecke_wave']), ('Dec21/BilliardBound/HeckeSymm', ['heckeOp_symm']), ('Dec24/GravityLaw/WeylLaw/OnTable', ['table_weyl_law']),
         ('Dec24/GravityLaw/Root/Complete', ['evolution_complete']),
         ('Dec24/PrimeLayer/DecayCone', ['cone_iff_rate', 'cone_iff_local_rh', 'cone_iff_no_horizon', 'wave_cover_rate', 'rp_iff_balanced']), ('Dec25/RootIILimit/CausalWave', ['linear_causal']), ('Dec25/NoEscape/Join', ['noEscape']), ('Dec25/WaveEdge/Edge', ['waveEdge']),
         ('Dec24/GravityLaw/GaussErgodic/Eras', ['era_frequency']),
         ('Dec14/PrimonAverage/PrimonAverage', ['primonAverage_inside', 'primonAverage_outside', 'kink_third', 'witten_ramanujan']),
         ('Dec14/FabricEntropy/FabricEntropy', ['gas_summable_iff']), ('Dec23/ChemicalPotential/ChargedGas', ['ramanujan_iff_imaginary', 'photon_condenses']),
         ('Dec28/CollatzTable/CollatzTable', ['convergent_era', 'cycle_convergent', 'table_area_corners', 'weyl_constant', 'circle_wall_is_crossover', 'cycle_reversed_by_wall']),
         ('Dec28/CollatzTable/TwoThreeFive', ['table_is_half_modular', 'two_three_hyperbolic_iff', 'spherical_primes_unique', 'icosahedral_orbifold_order', 'herschfeld_five', 'gap_five_no_cycle', 'nontrivial_cycle_gap_ge_seven',
                                              'two_three_five_cell_and_klein', 'two_three_five_galois_bridge']),
                           ('Dec22/HartnollAdelic/AE3Walls', ['ae3_walls']), ('Dec22/HartnollAdelic/ScatteringJoin', ['ymRenorm_zero_iff_resonance']),
         ('Dec24/GravityLaw/ManyPoints/HeckeZero', ['heckeAll_never_commutes']), ('Dec24/GravityLaw/ManyPoints/StateSymmetry', ['heckeOne_not_commutes']),
         ('Dec29/HeckeUnfolded/Operator', ['heckeU_commutes', 'norm_heckeU_le']), ('Dec29/HeckeUnfolded/Flow', ['exists_hecke_gowdyFlow', 'hecke_conserved', 'heckeDiag_sampled']),
         ('Dec28/FreeBoundary/EpochsNotFree', ['epoch_not_free']), ('Dec24/GravityLaw/ClassicalLimit/OrbitClasses', ['orbitClasses']),
         ('Dec29/EraKnot/LogDelta', ['logD_T', 'logD_R']), ('Dec29/EraKnot/Words', ['turns_Pm']), ('Dec29/EraKnot/EraKnot', ['era_knot', 'two_eras', 'odd_cycle', 'trefoil', 'off_trefoil']),
         ('Dec29/GhysLink/View', ['I_view']), ('Dec29/GhysLink/ShearLoop', ['ring_link', 'F_shear']), ('Dec29/GhysLink/Ghys', ['links_Pm', 'ghys', 'turns_eq_linking']),
         ('Dec29/DedekindSum/Reciprocity', ['reciprocity']), ('Dec29/DedekindSum/Formula', ['pos_word', 'dedekind_log', 'ghys_dedekind', 'ghys_length'])]

HPAPERS = [
    dict(key='hartnoll2025primongas', title='The conformal primon gas at the end of time', who='Hartnoll, Yang', arxiv='2502.02661',
         read='Its PDF is not on disk: read from a text conversion whose displayed equations are omitted, and from an earlier equation-level reading of the PDF (§§4–5 only summarised).',
         rows=[('(1)–(4)', 'near a singularity each point is a ball on half the modular domain', ['table_of_bianchiNine'], 'sup', 'the tree derives it for homogeneous Bianchi IX; their inhomogeneous claim is, by their footnote 1, not established'),
               ('§2', 'the billiard is chaotic', ['billiard_ergodic'], 'obj', 'the tree proves ergodicity and that the return map is BKL'),
               ('(5), (29)', 'the waves have real ε (assumed)', ['wave_on_half_line', 'energy_bound'], 'same', 'proved in the tree, assumed in the paper'),
               ('(7)', 'the Bessel expansion of a wave', ['coeff_numbers'], 'same', 'derived in the tree'),
               ('(8)–(9)', 'odd and automorphic means Dirichlet on the walls', ['odd_automorphic_walls'], 'same', 'one direction'),
               ('(17)–(18)', 'the completed L-function and its reflection; the central zero', ['fe', 'lambda_one'], 'same', 'proved for every odd Hecke wave'),
               ('(19)–(20)', 'the zeros on the line (believed)', ['zeros_in_strip', 'waveEdge'], 'obj', 'the line itself is proved in the accepted Lean of constantterm/gln, not built here'),
               ('(88)', 'Kesten–McKay', ['plancherel_eq_kestenMcKay'], 'obj', ''),
               ('(89)–(91)', 'the averaged primon gas', ['primonAverage_inside'], 'same', 'per prime; the tree adds the form outside the radius and the kink'),
               ('(117)', '"we do not understand" how to combine the local factors into a global character', ['no_eisenstein', 'no_global_character', 'no_hecke_character'], 'answers', 'no GL₁ character glues the places; the glue is the wave\'s own GL₂ Euler product'),
               ('§7.3', 'the points decouple at the singularity', ['points_decouple', 'flow_decouples'], 'obj', '')],
         going='The paper reads one object three ways: a Wheeler–DeWitt wave on the table, a state of a boundary conformal quantum mechanics, and a primon gas with the Satake angles as chemical potentials. The tree has the first and the third and the bridge between them from first principles: Root I derives the table from Einstein\'s equations, puts every finite-energy wave on the line, and builds the L-function the paper quotes. The one question the paper leaves open, a global character, the tree settles in the negative. Missing: the conformal quantum mechanics and the explicit formula of §§4–5, and the paper\'s two assumed inputs, Ramanujan and the zeros on the line, which are Root I\'s open inputs.'),
    dict(key='declerck2025wdwbianchi', title='Wheeler–DeWitt wavefunctions for 5d BKL dynamics, automorphic L-functions and complex primon gases', who='De Clerck, Hartnoll, Yang', arxiv='2507.08788',
         read='Read whole, all 40 pages and equations (1)–(158).',
         rows=[('§1.2', 'the tower ℍ², ℍ³, ℍ⁵, ℍ⁹ for ℝ, ℂ, ℍ, 𝕆', ['ladder_axes'], 'obj', 'the tree computes the axes (D − 1)/2'),
               ('(26)–(27), (66)', 'on ℍ³: −∇²ψ = (1 + ε²)ψ, decay e^{−τ}', ['lap_horizons', 'sheet_decay'], 'sub', 'D = 3; the tree holds for every D'),
               ('(27)–(28)', 'cusp forms with real ε', ['selberg_iff'], 'obj', 'the bound itself is proved only on ℍ²'),
               ('(55)', 'generators of the Bianchi groups', ['bianchi_generators'], 'obj', 'membership, not generation'),
               ('(84)', 'the Hecke recursion at pⁿ', ['heckeTower_eq_su2Char'], 'same', 'the tree adds: it is the SU(2) character'),
               ('(93)–(97)', 'the local factor splits into two oscillators', ['satake'], 'sub', ''),
               ('(96), (101)', 'an imaginary chemical potential', ['ramanujan_iff_imaginary'], 'sub', 'the tree proves the equivalence with Ramanujan'),
               ('(105)–(109)', 'the simplest complex primon gas: ζ_𝒪 = ζ·L(χ)', ['dedekindZeta_eq_gaussLFun', 'mass_primon'], 'same', 'and the two gases are the ℍ² Eisenstein series at the corners of Hartnoll and Yang\'s table'),
               ('"by GRH"', 'the zeros of the two Dedekind gases', ['dchy_gaussian', 'dchy_eisenstein'], 'same', 'proved; the cusp-form L_n have no zero statement'),
               ('(115)', 'the averaged gas', ['primonAverage_inside'], 'sub', 'n = 0'),
               ('(135), (138)', 'local Γ factors and their product', ['gammaP_phase', 'glued_phase'], 'sub', 'each a phase on Re s = ½ in the Lean\'s variable, their Re s = 1; the ramified factor is not covered')],
         going='The paper moves Hartnoll and Yang one rung up, to ℍ³ modulo a Bianchi group, with the axis Re s = 1 = (D − 1)/2. The tree has that rung\'s skeleton: Selberg\'s dichotomy on every ℍ^D, the Bianchi Hecke operators, every local statement at a complex prime, Kesten–McKay with its average, and the two simplest gases with their zeros proved rather than assumed. What it lacks is the analytic heart: a Bianchi cusp form with its Euler product and reflection.'),
    dict(key='hartnoll2026adelicsigma', title='Adelic sigma models and L-functions', who='Hartnoll, Yang', arxiv='2612.30019', read='Read whole, all 57 pages and equations (1)–(213).',
         rows=[('Thm 2.1', 'p + 1 Hurwitz quaternions of norm p', ['ncard_norm_prime'], 'same', 'by the same route'),
               ('(22)–(26)', 'the theta series on Γ₀(2)', ['eichler_theta_weight_two_jacobi'], 'same', ''),
               ('(29)–(32)', 'harmonic theta series', ['eichler_theta'], 'same', 'cuspidal'),
               ('(173)–(176)', 'Hecke matrices and their eigenforms', ['exists_eigenform'], 'same', ''),
               ('(37)–(38)', 'Jacquet–Langlands', ['eichler_link'], 'obj', 'surjectivity and multiplicity one not stated'),
               ('Table 1', 'the first column, p = 3', ['eichler_link_six'], 'same', 'kernel values: 12 here, and −156 and 6252 in HurwitzWalk/Ramanujan.lean'),
               ('(73)–(76)', 'the principal series and the band', ['re_half_iff_confined', 'ramanujanAtTwo_iff_local_rh'], 'sub', 'both directions'),
               ('(56)–(59)', 'the uniform state', ['hurwitz_walk_photon_and_cusp'], 'same', ''),
               ('(114)–(129)', 'the transfer matrix and partition function', ['hurwitz_torus'], 'obj', 'the tree gives the trace at one prime, the paper Σ L_i^M'),
               ('(130), (210)–(212)', 'ζ_𝒪 dominates for s > s⋆', ['hy_level_photon'], 'obj', 'finite sets of primes, every s > 1'),
               ('(194)–(198)', 'the Kesten–McKay density of states', ['plancherel_eq_kestenMcKay'], 'same', '')],
         going='The adelic sigma model is Eichler\'s construction of the level-2 newforms from the Hurwitz order, written as statistical mechanics. The tree built the same object independently on 25 December and proved most of it: their theta matrix, projector, form count and eigenforms are the tree\'s, and their Table 1 at p = 3 is a list of kernel values. Their eq. (51), ζ_𝒪 = ζ(s)ζ(s − 1)(1 − 2^{1−s}), is the tree\'s photon_carries_zeta_vendored (Vendor/Nov02/CascadeBridge.lean), at any prime. Where they part: the paper keeps the Hecke matrix and quotes Deligne; the tree keeps the trace and has Deligne at level 2 only at p = 3.'),
    dict(key='hartnoll2026hearsingularity', title='Can one hear the shape of a black hole singularity?', who='Hartnoll, Zhiboedov', arxiv='2609.07514', read='Read whole, including Appendices D–F.',
         rows=[('(1.1), (3.25)', 'a Kasner interior with Σp = 1', ['kasner_isVacuum_iff'], 'sup', 'they need only Σp = 1; three of their four backgrounds are not vacuum'),
               ('Table 1', 'Schwarzschild: (−⅓, ⅔, ⅔), α = ½', ['kasner_one', 'schwarzschild_j'], 'same', 'the tree adds j = 1728'),
               ('(4.21)', 'the sequence of exponents α(m)', ['kasner_cubic'], 'obj', 'each band of overtones hears one u, one Legendre curve'),
               ('p. 14, α = 0', 'the resonant case pᵢ = 1', ['bkl_one'], 'obj', 'the epoch after Schwarzschild is the flat one'),
               ('(4.12)', 'the bounces are governed by the Gauss map (cited)', ['returnMap_conjugate', 'bkl_era_gauss'], 'sub', 'proved in the tree'),
               ('fn. 2', 'eras of k epochs, P(k) ∼ 1/k²', ['epochs_eq', 'era_eq', 'era_frequency'], 'sub', 'P(k) ∼ 1/(k² ln 2)'),
               ('(4.13)–(4.14)', 'T(m) ∼ m/log m', ['levy_orbit'], 'obj', 'joining them needs Abramov\'s formula, not in Lean'),
               ('(4.20)–(4.22)', 'doubly exponential mode numbers', ['levy_denominators', 'convergent_era'], 'obj', 'the tree counts eras, the paper epochs'),
               ('(2.15)', 'Im Z = 1/(4T)', ['tortoise_split'], 'obj', 'the same half-residue, for Kerr')],
         going='The exponent α is a coordinate on the Kasner circle: on the vacuum circle α_x/α_y = u², so hearing the singularity means hearing u, and through the cubic the epoch\'s Legendre curve. Schwarzschild is u = 1, j = 1728, α = ½, and the next epoch is flat. The paper conjectures its bands from a heuristic; the tree proves the map behind them: the return map is BKL, the eras follow the Gauss map with the Gauss–Kuzmin law, the stretch per era is Lévy\'s constant. On the paper\'s own picture the bands spell out the continued fraction of u, one digit per era. Missing: any wave equation on the black hole, quasinormal modes, and Abramov\'s identity between Lévy\'s constant and billiard time.'),
    dict(key='hartnoll2026veiledbkl', title='A veiled BKL singularity and its holographic probes', who='Hartnoll, Zhiboedov', arxiv='2611.41791', read='Read whole; figures read from their captions, p. 34 as an image.',
         rows=[('(2.13)', 'the exponents in terms of β; Σp = Σp² = 1', ['hz_exponents', 'kasner_sum', 'kasner_sum_sq'], 'same', ''),
               ('(2.15)–(2.17)', 'Misner\'s triangle', ['table_subset_hzTable'], 'obj', 'the tree proves only that the table lies inside it'),
               ('Fig. 3', 'the three walls', ['hz_walls', 'hecke_wave_hz'], 'sub', ''),
               ('(5.33)', 'the epochs before and after a bounce', ['hz_bounce'], 'same', ''),
               ('Table 1', 'q_in/q_out for M1–M7', ['table_one', 'bkl_even'], 'sub', 'from M2 alone the BKL map gives M3–M7 to between four and six digits, what M2\'s printed digits allow; M1, which the paper calls least accurate, does not fit'),
               ('§2.4', 'interiors oscillating between p_t = −⅓ and 1', ['kasner_zero', 'schwarzschild_j'], 'obj', 'mass inflation runs between j = 1728 and the cusp j = ∞'),
               ('(5.3)', 'Δ = 3/2 − iμ', ['hz_principal_series', 'selberg_iff'], 'same', ''),
               ('§6 (speculative)', 'automorphic forms of the billiard, zeros on a line', ['waves_and_cycles', 'bounce_strip'], 'sub', 'on the 4D table; their billiard is the six-fold cover')],
         going='The paper builds Misner\'s mixmaster in M-theory; the tree derives the same triangle from vacuum Bianchi IX, and its epochs and bounce are the paper\'s, so both sit on the BKL map in u. The label of which axis is boundary time, which the paper needs because only g_tt bounces make veils, the tree folds away; restored by hand, Table 1 is one eleven-epoch era with a magnetic bounce every other epoch. The paper\'s §6 speculation is, on the 4D table, a chain of theorems in the tree. The one-point zeros are another object: two per bounce, spaced doubly exponentially.'),
    dict(key='blacker2026holographicbanners', title='Holographic banners', who='Blacker, Hartnoll', arxiv='2604.02514', read='Read whole.',
         rows=[('(61), Fig. 2', 'the billiard 0 < x < ½, x² + y² ≥ 1', ['table_of_bianchiNine'], 'same', ''),
               ('(62), (73)', 'the billiard is ergodic (cited)', ['billiard_ergodic'], 'sub', ''),
               ('p. 23', 'the reflections z ↦ −z̄, 1 − z̄, 1/z̄', ['ae3_walls'], 'same', ''),
               ('p. 23', '"an order one area"', ['lintegral_table_density', 'liouville_univ'], 'sub', 'exactly π/6, and Liouville mass π²/3'),
               ('(64)', 'WKB of K_{iε}(ky)', ['whittaker_ode_bessel'], 'obj', ''),
               ('(71), (74)', 'Lyapunov exponent 1, mixing time log(k₀/Δk)', ['gauss_kuzmin', 'levy_orbit'], 'obj', 'per era in the tree, per unit flow time in the paper'),
               ('p. 23', '"uniform, by QUE"', ['que_of_lindenstrauss_soundararajan', 'noEscape'], 'disagree', 'in the tree QUE rests on the published theorem of Lindenstrauss; no-escape is proved'),
               ('(75)–(76)', 'the volume clock', ['hyG_eq_iff'], 'obj', 'the factor in (75) is hyG/2')],
         going='The banner is a Hamilton–Jacobi object on the field theory side; it meets the tree where the state at each point near the singularity is a wavepacket on the table, whose billiard, return map, waves and Weyl law are theorems in the tree that the paper cites. Their mixing clock runs at rate 1 in flow time, the tree\'s per era; Abramov\'s formula would tie the two (about 2.37 units of τ per era) and is not in the Lean. Their last step, uniformity after mixing, is QUE, conditional in the tree on Lindenstrauss.')]

TB, PA, FE, FB, SS, HT, HA = (W + x for x in ('Dec21/BilliardBound/Table.lean', 'Dec14/PrimonAverage/PrimonAverage.lean', 'Dec14/FabricEntropy/FabricEntropy.lean',
                                              'Dec18/TurokCmHartnollMp/FriedmannBilliard.lean', 'Dec18/TurokCmHartnollMp/SheetSwap.lean',
                                              'Dec18/TurokCmHartnollMp/HartnollTurok.lean', 'Dec14/HeckeAngleLaw/HeckeAngleLaw.lean'))

BODY = r'''
<style>#bil svg,#tur svg{display:block;margin:0 auto} .rootmap .g{margin:0 0 10px} .rootmap .g:last-child{margin:0} .rootmap .g b{display:block;font-size:13px;font-weight:600;color:var(--muted);margin-bottom:2px}
.rootmap a{display:inline-block;font:12px/1.4 var(--mono);padding:2px 7px;margin:3px 4px 0 0;border:1px solid var(--line);border-radius:6px;text-decoration:none;color:var(--ink)} .rootmap a:hover{background:var(--soft,rgba(128,140,180,.18))}</style>
<section>
  <h2>Hartnoll and Yang's singularity</h2>
  <p class="lede">Sean Hartnoll and his collaborators describe the universe near a singularity at the start or end of time. At each point of space its shape is a ball bouncing on a small table in the
  hyperbolic plane, the table 0 ≤ x ≤ ½, x² + y² ≥ 1; its quantum states are the standing waves of that table, and adding them up gives L-functions, the partition functions of gases whose particles
  are the primes (Hartnoll and Yang, <i>The conformal primon gas at the end of time</i>, 2025). Their later papers take the table one rung up, to ℍ³ and the Bianchi groups, build it from quaternions as
  a statistical model, hear its epochs in the ringing of a black hole, and hide it behind a veil in M-theory.</p>
  <p class="lede">Five of these six papers were read whole on 28 December, each equation against the Lean, and the first from a text copy and earlier notes. The tree proves the first picture, at one point of space, as one theorem with no hypothesis
  left ({{RootI}}), and in three places it is ahead of the papers: they cite the Gauss map behind the bounces, assume that every wave has real ε, and leave open how to glue the local factors into a
  global character; the tree proves the first two and settles the third in the negative. Boyle and Turok's universe, which lands on this table, has <a href="turok.html">its own page</a>.</p>
  <p class="not"><b>What is not claimed.</b> That our universe is this billiard; the theorems are about the picture. Four inputs of Root I, the last of them the continuum of points, and Root II are open, and
  the section at the end lists them.</p>
</section>
__STORY__

<section id="bil-s">
  <h2>The singularity is a billiard</h2>
  <p class="lede">Near the singularity of a vacuum Bianchi IX universe the potential of Einstein's equations tends to 0 inside the ideal triangle 0 &lt; x &lt; 1, x² + y² &gt; x and to +∞ beyond each of its three sides, and relabelling the axes folds that triangle six to one onto the table ({{table_of_bianchiNine}}), so the
  shape of space moves freely and bounces. The motion is chaotic: for almost every starting state there is one path, the flow is ergodic for Liouville measure of total mass π²/3, and
  its return map to the wall x = 0 is the map of Belinski, Khalatnikov and Lifshitz ({{billiard_ergodic}}).</p>
  __SHAPE__
  <h3 style="font-size:16.5px;margin:0 0 4px">Its path, bounce by bounce</h3>
  <p class="lede">The same ball, from the start and direction set above, followed for as many bounces as you like.</p>
  <div class="controls"><div class="ctl"><label for="bn">bounces = <b id="bnv"></b></label><input id="bn" type="range" min="1" max="160" step="1" value="40"></div></div>
  <div class="two"><div class="chart"><h4>The ball on Hartnoll and Yang's table</h4><div class="cap">The walls x = 0, x = ½ and x² + y² = 1; the cusp goes on upward</div><div id="bil"></div></div><div class="card" id="bilf"></div></div>
  <div class="two"><div class="chart"><h4>How high the ball climbs</h4><div class="cap">The height y along the path, on a log scale; dots mark the bounces on the circle</div><div id="bht"></div></div>
    <div class="chart"><h4>The lengths of the eras</h4><div class="cap">20,000 eras of the BKL map, counted in this page, against the Gauss–Kuzmin law</div><div id="era"></div>
    <div class="key"><span><svg viewBox="0 0 12 12"><rect y="2" width="12" height="10" rx="2" fill="var(--s1)"/></svg>counted</span><span><svg viewBox="0 0 12 12"><rect y="2" width="12" height="10" rx="2" fill="var(--s2)"/></svg>log₂(1 + 1/(k(k + 2)))</span></div></div></div>
  <p class="lede">In the Lean the return map of the flow to the wall x = 0 is conjugate to the two-sided BKL map (a clause of {{billiard_ergodic}}), which steps u ↦ u − 1 inside an era and u ↦ 1/(u − 1) to the
  next, and for almost every history the share of eras with k epochs tends to log₂(1 + 1/(k(k + 2))), the Gauss–Kuzmin law ({{era_frequency}}). Read on the table, and not a Lean statement: two bounces on the
  straight walls compose to a translation z ↦ z ± 1, the step inside an era, and a long era is a long climb into the cusp before the ball comes back to the circle.</p>
  __KNOT__
</section>

<section id="wave-s">
  <h2>Its quantum states are Hecke waves on the line</h2>
  <p class="lede">Quantised, the ball becomes a wave ψ on the table that vanishes on the walls, with −y²Δψ = s(1 − s)ψ. The table is narrow, so every such wave has energy at least 4π² times its norm
  ({{energy_bound}}). Hence every nonzero wave of finite energy has Re s = ½ and (Im s)² ≥ 4π² − ¼ ({{wave_on_half_line}}): Selberg's bound for the odd waves of level one, and the
  conformal weights s, 1 − s of Hartnoll and Yang. Such waves exist ({{exists_wave}}), and they can be taken to be eigenfunctions of every Hecke operator ({{exists_hecke_wave}}), which are symmetric, so their
  eigenvalues are real ({{heckeOp_symm}}).</p>
  <div class="controls"><div class="ctl"><label for="wf">wave</label><select id="wf">__WOPTS__</select></div></div>
  <div class="two"><div class="chart"><h4>An odd Hecke wave on Hartnoll and Yang's table</h4><div class="cap">ψ = Σ a(n) √y K<sub>ir</sub>(2πny) sin 2πnx with the LMFDB's coefficients; orange above zero, blue below</div>
    <canvas id="wav" style="display:block;margin:6px auto 0;width:200px;max-width:100%" role="img" aria-label="a wave on the table"></canvas></div><div class="card" id="wavf"></div></div>
  __COVER__
  <p class="lede"><b>The light cone at each prime.</b> At a prime p a wave's Hecke eigenvalue λ<sub>p</sub> has two roots, α + β = λ<sub>p</sub> and αβ = p, and the wave is inside the light cone at p
  when λ<sub>p</sub>² ≤ 4p. Inside, and only there, the sum over the covers of degree p<sup>k</sup> grows no faster than e<sup>τ/2</sup> in the area time τ = k log p ({{cone_iff_rate}}), the zeros of
  the local factor are on Re s = ½ ({{cone_iff_local_rh}}), and the hole of λ has no two distinct real horizons ({{cone_iff_no_horizon}}). For a wave, the summed covers balance its own decay
  e<sup>−τ/2</sup> exactly when λ<sub>p</sub> is inside the cone ({{wave_cover_rate}}). So Ramanujan–Petersson, proved for these waves in constantterm/gln, is one statement: at no prime does any universe's covers
  outgrow its own decay ({{rp_iff_balanced}}).</p>
  <div class="chart"><h4>The light cone λ² ≤ 4p, and the selected wave's eigenvalues λ<sub>p</sub> = √p·a(p) at the primes below 100</h4><div class="cap" id="conec">The two curves are ±2√p</div><div id="cone"></div></div>
  <p class="lede">They are a complete basis of states, counted by Weyl's law, the number with |Im s| ≤ T being T²/24 to leading order ({{table_weyl_law}}). Every state of the table evolves by one unitary
  group in the time log s, with frequencies at least √(4π² − ¼) ({{evolution_complete}}). No mass of the waves escapes into the cusp, uniformly over the basis, which is Soundararajan's theorem
  ({{noEscape}}); and no wave's L-function vanishes on the edge of its strip ({{waveEdge}}).</p>
  <p class="lede">All of this is one theorem, Root I of the proof path: 45 clauses, each a theorem of the tree, from Kasner's solutions and the bounce through the table, the waves, their L-functions and
  the unitary evolution to N coupled points that decouple at the singularity ({{RootI}}). Here are the 45, read from the statement in its own groups, each linked to its theorem:</p>
  <div class="card rootmap">__ROOTMAP__</div>
  <p class="lede"><b>Many places at once</b> (29 December, after the 45). Put a table at each of N places round a circle, N at least 2, and let neighbours pull on each other by the distance between them. Fold each point back into its own table, and the
  Hecke operator that moves every point by the same map commutes with the energy at no strength of the pull ({{heckeAll_never_commutes}}); the one that moves a single point is broken by any pull at all ({{heckeOne_not_commutes}}).
  Fold the whole circle back together, by one common map, and the operator that moves every point commutes with the energy at every strength of the pull ({{heckeU_commutes}}). It commutes with a unitary evolution of the quantised
  wave map too ({{exists_hecke_gowdyFlow}}), so its mean never changes along it ({{hecke_conserved}}). Read on a space-time at those places, it is the sum over the p + 1 covers of degree p ({{heckeDiag_sampled}}).</p>
  <p class="lede"><b>Between twin primes</b> (30 December, after the 45). A wave's numbers multiply, and the product of twin primes p and p + 2 is one below the square of the number between them. So each wave ties the twins together at that place, b(p) b(p + 2) = b((p + 1)² − 1) with b(p) = λ<sub>p</sub>/√p ({{wave_twin_link}}). Averaged over the 1092 odd waves of the LMFDB at level one the tie is
  −0.062 ± 0.005, and Kuznetsov's formula, with nothing left to choose, gives −0.060. That comparison is computed, not proved. In Lean are the angle at which the formula's first term meets a twin pair ({{twin_phase}}) and the window of frequencies it is averaged over, which is a Wick rotation of the wave's clock ({{window_wick}}). It is drawn on <a href="dec30.html#wave-s">the page for 30 December</a>.</p>
  <p class="lede">What would complete Root I, and where each piece goes: Ramanujan–Petersson and the zeros on the centre line extend the L-functions; Lindenstrauss's limit, with no-escape (proved), extends the
  classical billiard to quantum unique ergodicity; the continuum core extends the many points. Three inputs that were open on 24 December are proved: no escape, the edge of the strip, and the symmetric
  square entire.</p>
  <p class="not">Of the four inputs left, two are proved in the accepted Lean of constantterm/gln and not built here: Ramanujan–Petersson for the waves and the zeros of their L-functions on the centre line. Lindenstrauss's limit of the densities (the classical limit) is published and not yet in Lean. One is open: the continuum
  past N points. The waves drawn here are not computed in Lean: their spectral parameters and coefficients are the LMFDB's rigorous ones (scripts/data/lmfdb_maass_level1_odd.json), and |a(p)| ≤ 2 at the
  primes below 100 is Ramanujan–Petersson as numbers, not a proof.</p>
</section>

<section id="two-s">
  <h2>Two, three, five</h2>
  <p class="lede"><b>The table is made of 2, 3 and π.</b> Its corner i is fixed by a turn of order 2 and its corner e<sup>iπ/3</sup>, at the other end of the arc, by a turn of order 3, and the area is what the two corners leave of a
  half-turn: π(1 − ½ − ⅓) = π/6 ({{table_area_corners}}). Divided by 4π that is 1/24, the constant in Weyl's count of the waves ({{weyl_constant}}). The table is half of the triangle orbifold (2, 3, ∞)
  ({{table_is_half_modular}}), the last member of a family: replace the cusp by a corner of order n. Up to n = 5 the triangle lies on a sphere, at 6 it is flat, from 7 on it is hyperbolic
  ({{two_three_hyperbolic_iff}}). So 5 is where 2 and 3 stop closing up, and (2, 3, 5) is the only spherical triangle whose three orders are different primes ({{spherical_primes_unique}}).</p>
  <div class="controls"><div class="ctl"><label for="tn">third corner n = <b id="tnv"></b></label><input id="tn" type="range" min="2" max="13" step="1" value="5"></div></div>
  <div class="two"><div class="chart"><h4>The area of the (2, 3, n) orbifold, in units of π</h4><div class="cap">2(1 − ½ − ⅓ − 1/n); the dashed line is the cusp, 1/3, twice the table</div><div id="tri"></div></div><div class="card" id="trif"></div></div>
  <p class="lede"><b>Collatz walks the same table.</b> A Collatz loop with K steps, m of them odd, needs 2<sup>K</sup> just above 3<sup>m</sup>, so K/m just above log₂ 3. Start the billiard's map at log₂ 3 and read the
  lengths of its eras: they are the digits of the continued fraction ({{convergent_era}}). Any loop whose smallest number is at least 2m² has K/m at one of the fractions they build ({{cycle_convergent}}). Steiner's theorem, that 1 → 2 → 1 is the only loop with one run, is a check along this one history of
  the ball. And the circle wall, which is the swap τ ↦ −1/τ after the mirror x = 0 ({{circle_wall_is_crossover}}), runs a loop backwards: once round, distances from the
  loop shrink by 3<sup>m</sup>/2<sup>K</sup>, and the wall turns that into growth by 2<sup>K</sup>/3<sup>m</sup> ({{cycle_reversed_by_wall}}).</p>
  <div class="card" style="overflow-x:auto"><table class="n" id="erat"></table><p class="note" style="margin:10px 0 0">The history of log₂ 3, computed in this page. The proof uses 29 of these fractions, each checked in the kernel (<a href="collatz.html#cyc-s">the Collatz page</a>).</p></div>
  <p class="lede" style="margin-top:12px"><b>Five is not a gap.</b> The gap of a loop is 2<sup>K</sup> − 3<sup>m</sup>. It is 5 only for 8 − 3 and 32 − 27, which is Herschfeld's theorem of 1936 ({{herschfeld_five}}), and none of the
  13 patterns with those counts closes, so no loop of any length has gap 5 ({{gap_five_no_cycle}}). Every loop but 1 → 2 → 1 therefore has gap at least 7, and 1 → 2 → 1 walked twice has exactly 7
  ({{nontrivial_cycle_gap_ge_seven}}). The same 2, 3, 5 are the orders of the 120 icosians up to sign, the exponents of Klein's identity and the triple of the extremal hole in eight dimensions
  ({{two_three_five_cell_and_klein}}); and how often 5 divides a gap is read from Frobenius at 2 and at 3 on the roots of unity of order 5, 25, 125 and so on, the first of
  which carry the golden ratio ({{two_three_five_galois_bridge}}).</p>
  <p class="not">The Collatz conjecture is open. Loops with three or more runs are not ruled out, and a gap of 7 or more is not excluded here. The triangle (2, 3, n) with n the gap is a way to read the number; the triangle group does
  not act on the loop in the Lean.</p>
</section>


<section id="gas-s">
  <h2>The primon gas</h2>
  __PRIMON__
  <h3 style="font-size:16.5px;margin:0 0 4px">One prime at a time</h3>
  <p class="lede">Add a wave up along the axis iy against the tones y<sup>s−1</sup> (the tree takes the derivative ∂ₓψ on x = 0; Hartnoll and Yang take their own Mellin transform, eqs. 21–24) and
  what comes out, either way, is the same completed L-function, the partition function of a gas whose particles are the primes. At one prime the tree's version is the horizon factor
  1 − λρ + qρ² of a Hecke eigenvalue λ = 2√q cos θ. The average of its logarithm over θ, against the Plancherel measure of the tree, is −((q − 1)/2) log(1 − ρ²) inside the Ramanujan radius ρ₀ = 1/√q, Hartnoll and Yang's
  equation 91 ({{primonAverage_inside}}), and log(qρ²) − ((q − 1)/2) log(1 − 1/(q²ρ²)) outside it ({{primonAverage_outside}}). The two agree to second order at ρ₀ and the third derivative jumps there
  ({{kink_third}}): at that radius the horizon factor is the edge's, |1 − e<sup>iθ</sup>|² ({{witten_ramanujan}}).</p>
  <div class="controls"><div class="ctl"><label for="gq">q = <b id="gqv"></b></label><input id="gq" type="range" min="1.2" max="12" step="0.01" value="3"></div></div>
  <div class="two"><div class="chart"><h4>The Plancherel average A(ρ), integrated in this page</h4><div class="cap">Dots: the integral of log(1 − λρ + qρ²) against μ<sub>q</sub>; lines: the two closed forms, solid where each is proved</div><div id="gas"></div>
    <div class="key"><span><svg viewBox="0 0 12 12"><rect y="5" width="12" height="2" fill="var(--s1)"/></svg>inside form</span><span><svg viewBox="0 0 12 12"><rect y="5" width="12" height="2" fill="var(--s2)"/></svg>outside form</span></div></div><div class="card" id="gasf"></div></div>
  <div class="two"><div class="card"><pre class="lean">__WIT__</pre><pre class="lean">__PLAN__</pre><pre class="lean">__IN__</pre><pre class="lean">__OUT__</pre></div>
    <div class="card"><p class="lede" style="margin:0">The gas of one prime converges exactly while its fugacity is below the small hole 1/α ({{gas_summable_iff}}). Ramanujan's bound is the statement that the gas's chemical
    potential is imaginary ({{ramanujan_iff_imaginary}}), and the photon, the trivial eigenvalue, condenses at s = 1 at every prime ({{photon_condenses}}). The <a href="hysteresis.html">hysteresis page</a>
    puts these condensations on the band between Ramanujan's bound and the vacuum.</p></div></div>
</section>

<section id="papers-s">
  <h2>The papers, one by one</h2>
  <p class="lede">For each paper, the places where it and the tree touch, with the relation stated plainly. Click a title to open it. Every name in the third column is a theorem of the tree, found in its
  file and run through Lean's axiom check when this page is made. Two more of Hartnoll's newer papers meet the tree in one theorem each: the table's walls are the simple roots of the Kac–Moody algebra AE₃, whose reflections are the table's
  ({{ae3_walls}}), and the zeros in the strip of the Yang–Mills torus's area transform are the scattering resonances of the modular surface ({{ymRenorm_zero_iff_resonance}}).</p>
</section>
  __PAPERS__
</section>

<section id="hi-s">
  <h2>Open questions and highlights</h2>
  <p class="lede"><b>Where the tree is ahead of the papers.</b></p>
  <ul class="open">
    <li><b>The global character.</b> Hartnoll and Yang do not know how to combine the local factors into a global adelic character (their eq. 117). No GL₁ character glues the places: the only candidates
    are the Eisenstein values, which the walls exclude ({{no_eisenstein}}, {{no_global_character}}). The glue is the wave's own GL₂ Euler product.</li>
    <li><b>What they assume, proved.</b> Every finite-energy wave has real ε, Selberg's bound for the table ({{wave_on_half_line}}); the bounces follow the Gauss map ({{returnMap_conjugate}}); the
    billiard is ergodic with area exactly π/6 ({{billiard_ergodic}}, {{lintegral_table_density}}).</li>
    <li><b>Their gases are the table's corners.</b> De Clerck, Hartnoll and Yang's two simplest complex primon gases are the ℍ² Eisenstein series at the corners i and ρ of Hartnoll and Yang's own table
    ({{mass_primon}}, and <span class="mono">eisStar_rho</span> for ρ), and their zeros are proved on the line ({{dchy_gaussian}}, {{dchy_eisenstein}}).</li>
    <li><b>Their table, in the kernel.</b> The first column of the adelic sigma model's Table 1 at p = 3 is a list of kernel values (12 in {{eichler_link_six}}, −156 and 6252 in <span class="mono">heckeTr_eight_three</span> and <span class="mono">heckeTr_fourteen_three</span>).</li>
    <li><b>Their numerical table, predicted.</b> In the veiled paper's Table 1, M2's ratio and the BKL map give the rows M3–M7 to between four and six digits ({{table_one}}): an era of one
    epoch, one of two, then an era of eleven with a magnetic bounce every other epoch ({{bkl_even}}). Their M-theory interior bounces by BKL's map.</li>
    <li><b>A cycle of the billiard is a knot that Δ counts.</b> Round a cycle with eras of a₀, a₁, a₂, … epochs the modular discriminant turns round zero a₀ − a₁ + a₂ − … times ({{era_knot}}): the epochs near the bang are the turns of log η
    ({{logD_T}}, {{logD_R}}). The number is Rademacher's function, and it is the linking number of the cycle with the trefoil, by Gauss's integral
    ({{ghys}}, {{turns_eq_linking}}): Ghys's theorem, for the cycles of the billiard. It can be read off the matrix (a b; c d) of the cycle without its eras, as (a + d)/c − 3 − 12 s(d, c) with Dedekind's sum ({{ghys_dedekind}}).</li>
    <li><b>Schwarzschild, then flat.</b> The Schwarzschild interior is the epoch u = 1, the curve j = 1728 ({{kasner_one}}, {{schwarzschild_j}}), and the epoch after it is the flat one, their resonant
    α = 0 ({{bkl_one}}).</li>
  </ul>
  <p class="lede"><b>Open, and what would close it.</b></p>
  <ul class="open">
    <li><b>Abramov's formula.</b> Lévy's constant per era ({{levy_orbit}}) against the papers' time per epoch, T(m) ∼ m/log m, and the banners' mixing time: Abramov's identity ties era to flow time
    (about 2.37 units of τ per era) and is not in the Lean.</li>
    <li><b>Hearing the eras.</b> On Hartnoll and Zhiboedov's picture each band of overtones hears one epoch; the tree's {{convergent_era}} then says the bands spell out the continued fraction of u. Stated
    for quasinormal modes this needs complex frequencies and the paper's anti-de Sitter holes. The tree has the scalar wave equation on Kerr, separated, with its scattering at real frequency (<span class="mono">separation</span>, <span class="mono">exists_hole_scattering_all</span>).</li>
    <li><b>The ℍ³ rung.</b> A Bianchi cusp form with its Euler product and reflection; on ℍ³ the reflection does not commute with the Hecke operators, so the gas belongs to the eigenform, not the billiard
    wave.</li>
    <li><b>Smaller joins.</b> Misner's triangle is the tree's six-fold triangle under w = 2z − 1; that map is not in Lean, only that the small table lies inside it ({{table_subset_hzTable}}); QUE, conditional on Lindenstrauss ({{que_of_lindenstrauss_soundararajan}}).</li>
  </ul>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>Root I with nothing left open.</b> Three of its four inputs are about the waves, and two of those are proved. The first two, Ramanujan–Petersson for every odd Hecke wave and the zeros of their L-functions on the centre line, follow from one theorem on Maass forms in the repository constantterm/gln. The billiard's waves are proved to be its forms ({{isEigenform}}), with the same completed L-function
    ({{completed_eq}}); the theorem enters as two statements quoted from that repository, since its 129,496 files are not compiled here ({{ramanujan_of_gln}}, {{waveZerosOnLine_of_gln}}). On 30 December Andrew Sutherland’s comparator accepted that repository, at the commit read here, on the standard axioms: so both are proved, outside this build. On the same source every wave obeys the Sato–Tate law ({{satoTate_of_gln}}). The third is
    Lindenstrauss's theorem that the densities tend to the area, which with Soundararajan's no-escape (proved) gives quantum unique ergodicity. The fourth, the continuum of points, is the one still open, below. And no single
    statement in the shape of OpenAI's JointExistence is written for the 45 clauses to prove.</li>
    <li><b>Past one point.</b> N coupled points have a unitary evolution that decouples at the singularity, for every finite N. The linear Gowdy lattice has no signal outside the light cone of the
    Gowdy metric in the limit, uniformly in the number of points ({{linear_causal}}); that signals reach the edge of that cone is not proved. The Hecke operators of the whole circle are symmetries at every finite N ({{heckeU_commutes}}), but the only bound on them there is p + 1 ({{norm_heckeU_le}}), and their joint spectrum with the energy is not known.
    The continuum of points and the whole metric, Root II, are open.</li>
    <li><b>From the waves to the primon gas.</b> Joined on 1 January (join 878): an odd Hecke wave of the table with Ramanujan's bound and its zeros on the line is the gas of the primes with the charges e<sup>±iθ<sub>p</sub></sup>, and its Euler product tends to its L-function at every Re u &gt; ½ with nothing taken off ({{wave_gas}}). On constantterm/gln's two statements this holds for every wave ({{every_wave_gas}}); in Hartnoll and Yang's units it holds at every Re s &gt; 1 ({{wave_gas_HY}}), and λ<sub>p</sub> = 2√p cosh(iθ<sub>p</sub>) is their imaginary chemical potential ({{wave_potential}}). The charges p<sup>±iε</sup> that a glue of one character would force make two neutral gases and need two counterterms ({{glued_gas}}). Still missing: a theorem joining the wave's gas to the theta-function gas or to the average over one prime, and the gas on the line itself.</li>
    <li><b>Nature.</b> That the universe is mirror-symmetric in time, or that its beginning is this billiard, is not claimed. Turok's free boundary and the billiard disagree on the approach to the bang, and that they do is a theorem: every epoch of the billiard violates the free boundary condition
    ({{epoch_not_free}}); but
    which one nature follows is not a theorem.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the Hartnoll–Yang and Turok page (scripts/hartnollview.py)
const on = (ids, f) => { ids.forEach(i => $(i).addEventListener('input', f)); f(); };
const f3 = x => (Math.abs(x) < 5e-4 ? 0 : x).toFixed(3);
const MAASS = __MAASS__;
// e^{πr/2} K_{ir}(x), x > 0: the series of I_{ir} for x ≤ r + 2 (K = −π Im I_{ir}/sinh πr), the integral ∫₀^∞ e^{−x cosh t} cos(rt) dt beyond
const cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], cdiv = (a, b) => { const d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; };
function cgamma(z){ // Lanczos, g = 7, for Re z > 0.5
  const g = 7, c = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
  const w = [z[0] - 1, z[1]]; let s = [c[0], 0]; for (let i = 1; i < 9; i++) s = [s[0] + cdiv([c[i], 0], [w[0] + i, w[1]])[0], s[1] + cdiv([c[i], 0], [w[0] + i, w[1]])[1]];
  const t = [w[0] + g + 0.5, w[1]], lt = [Math.log(Math.hypot(t[0], t[1])), Math.atan2(t[1], t[0])], e = [(w[0] + 0.5) * lt[0] - w[1] * lt[1] - t[0], (w[0] + 0.5) * lt[1] + w[1] * lt[0] - t[1]];
  const m = Math.exp(e[0]) * Math.sqrt(2 * Math.PI); return cmul([m * Math.cos(e[1]), m * Math.sin(e[1])], s); }
function kscaled(r, x){
  if (x <= r + 2){ const L = Math.log(x / 2), q = (x / 2) ** 2; let term = cdiv([Math.cos(r * L), Math.sin(r * L)], cgamma([1, r])), sum = term.slice();
    for (let k = 1; k < 400; k++){ term = cmul(term, cdiv([q / k, 0], [k, r])); sum = [sum[0] + term[0], sum[1] + term[1]]; if (k > x && Math.hypot(term[0], term[1]) < 1e-18 * Math.hypot(sum[0], sum[1])) break; }
    return -2 * Math.PI * sum[1] / (Math.exp(Math.PI * r / 2) - Math.exp(-1.5 * Math.PI * r)); }
  const T = Math.acosh(Math.max(1, 60 / x + 1)), n = Math.max(400, Math.ceil(T * r * 8 / Math.PI) * 2), h = T / n; let s = 0;
  for (let i = 0; i <= n; i++){ const t = i * h, w = i === 0 || i === n ? 1 : i % 2 ? 4 : 2; s += w * Math.exp(-x * Math.cosh(t) + Math.PI * r / 2) * Math.cos(r * t); }
  return s * h / 3; }

// ---- the waves: ψ(x + iy) = Σ a(n) √y K_{ir}(2πny) sin 2πnx (times e^{πr/2}); checks against the table's walls, z ↦ −1/z, Hecke's relations and the trivial bound
const PR = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97];
function wave(F){ const r = F.r, a = F.a; return (x, y) => { let s = 0; for (let n = 1; n <= a.length; n++){ const X = 2 * Math.PI * n * y; if (X > r + 60) break; s += a[n - 1] * Math.sqrt(y) * kscaled(r, X) * Math.sin(2 * Math.PI * n * x); } return s; }; }
function hexrgb(c){ c = c.trim(); if (c[0] === '#'){ const n = parseInt(c.length === 4 ? c.slice(1).split('').map(d => d + d).join('') : c.slice(1), 16); return [n >> 16 & 255, n >> 8 & 255, n & 255]; } const m = c.match(/\d+(\.\d+)?/g); return m ? m.slice(0, 3).map(Number) : [128, 128, 128]; }
function drawWave(){ const F = MAASS[+$('wf').value], r = F.r, a = F.a, cs = getComputedStyle(document.documentElement), neg = hexrgb(cs.getPropertyValue('--s1')), pos = hexrgb(cs.getPropertyValue('--s2')), mid = hexrgb(cs.getPropertyValue('--panel') || '#fff');
  const Y0 = Math.sqrt(3) / 2, Y1 = 2.3, NX = 100, NY = Math.round(NX * (Y1 - Y0) / 0.5), cv = $('wav'), dpr = 1;
  const rows = []; for (let j = 0; j < NY; j++){ const y = Y1 - (Y1 - Y0) * (j + 0.5) / NY, K = []; for (let n = 1; n <= a.length; n++){ const X = 2 * Math.PI * n * y; if (X > r + 60) break; K.push(a[n - 1] * Math.sqrt(y) * kscaled(r, X)); } rows.push([y, K]); }
  const NN = Math.max(...rows.map(q => q[1].length)), S = []; for (let i = 0; i < NX; i++){ const x = 0.5 * (i + 0.5) / NX; S.push(Array.from({length: NN}, (_, n) => Math.sin(2 * Math.PI * (n + 1) * x))); }
  const V = rows.map(([y, K]) => S.map(sn => K.reduce((t, k, n) => t + k * sn[n], 0)));
  let mx = 0; V.forEach((row, j) => row.forEach((v, i) => { const x = 0.5 * (i + 0.5) / NX; if (x * x + rows[j][0] ** 2 >= 1) mx = Math.max(mx, Math.abs(v)); }));
  cv.width = NX * 2; cv.height = NY * 2; const g = cv.getContext('2d'), im = g.createImageData(NX, NY);
  V.forEach((row, j) => row.forEach((v, i) => { const x = 0.5 * (i + 0.5) / NX, k = 4 * (j * NX + i), inside = x * x + rows[j][0] ** 2 >= 1, t = Math.min(1, Math.abs(v) / mx), c = v >= 0 ? pos : neg;
    for (let q = 0; q < 3; q++) im.data[k + q] = inside ? Math.round(mid[q] + (c[q] - mid[q]) * t) : mid[q]; im.data[k + 3] = inside ? 255 : 0; }));
  const tmp = document.createElement('canvas'); tmp.width = NX; tmp.height = NY; tmp.getContext('2d').putImageData(im, 0, 0); g.imageSmoothingEnabled = true; g.clearRect(0, 0, cv.width, cv.height); g.drawImage(tmp, 0, 0, cv.width, cv.height);
  g.strokeStyle = cs.getPropertyValue('--ink') || '#000'; g.lineWidth = 2; g.beginPath(); const X = x => x / 0.5 * cv.width, Yp = y => (Y1 - y) / (Y1 - Y0) * cv.height; g.moveTo(X(0), 0); g.lineTo(X(0), Yp(1)); for (let i = 0; i <= 40; i++){ const x = 0.5 * i / 40; g.lineTo(X(x), Yp(Math.sqrt(1 - x * x))); } g.lineTo(X(0.5), 0); g.stroke();
  const psi = wave(F); let arc = 0; for (let i = 0; i <= 100; i++){ const x = 0.5 * i / 100; arc = Math.max(arc, Math.abs(psi(x, Math.sqrt(1 - x * x)))); }
  let sv = 0; for (let k = 0; k < 20; k++){ const x = 0.03 + 0.44 * (k % 5) / 4, y = Math.sqrt(1 - x * x) + 0.05 + 0.3 * Math.floor(k / 5), d = x * x + y * y; sv = Math.max(sv, Math.abs(psi(x, y) - psi(-x / d, y / d))); }
  const A = n => a[n - 1], gcd = (m, n) => n ? gcd(n, m % n) : m; let mul = 0; for (let m = 2; m <= 100; m++) for (let n = m + 1; m * n <= 100; n++) if (gcd(m, n) === 1) mul = Math.max(mul, Math.abs(A(m * n) - A(m) * A(n)));
  let pw = 0; PR.forEach(q => { for (let e = q; e * q <= 100; e *= q) pw = Math.max(pw, Math.abs(A(e * q) - A(q) * A(e) + (e === q ? 1 : A(e / q)))); });
  const big = PR.reduce((b, q) => Math.abs(A(q)) > Math.abs(A(b)) ? q : b, 2);
  $('wavf').dataset.v = [arc / mx, sv / mx, mul, pw].map(v => v.toExponential(1)).join(); $('wavf').innerHTML = `<div class="kv"><span>the wave</span><b>${F.label}, r = ${F.rs}</b><span>its weight</span><b>s = ½ + ${r.toFixed(6)}i</b><span>its energy</span><b>¼ + r² = ${(0.25 + r * r).toFixed(4)}</b><span>(Im s)² against 4π² − ¼</span><b>${(r * r).toFixed(2)} ≥ ${(4 * Math.PI ** 2 - 0.25).toFixed(2)}</b><span>on the circle |z| = 1</span><b>|ψ| ≤ ${(arc / mx).toExponential(1)} of its largest value</b><span>ψ(−1/z) − ψ(z)</span><b>≤ ${(sv / mx).toExponential(1)} of it, at 20 points</b><span>a(mn) = a(m)a(n), coprime, mn ≤ 100</span><b>off by ${mul.toExponential(1)}</b><span>a(p^{k+1}) = a(p)a(p^k) − a(p^{k−1})</span><b>off by ${pw.toExponential(1)}</b><span>largest |a(p)|, p &lt; 100</span><b>${Math.abs(A(big)).toFixed(4)} at p = ${big}, below 2</b></div>
    <p class="note" style="margin:10px 0 0">The straight walls are zero by the sine series. The circle and z ↦ −1/z test the data: only an odd wave that is invariant under the modular group vanishes there. In the Lean's normalisation the eigenvalue of T<sub>p</sub> is √p·a(p), and Ramanujan–Petersson is (Re λ<sub>p</sub>)² ≤ 4p.</p>`; }
function drawCone(){ const F = MAASS[+$('wf').value], ps = PR.map(q => [q, Math.sqrt(q) * F.a[q - 1], `p = ${q}: λ = ${(Math.sqrt(q) * F.a[q - 1]).toFixed(3)}, a(p) = ${F.a[q - 1].toFixed(4)}`]), edge = Array.from({length: 101}, (_, i) => i);
  plot($('cone'), {w: 900, h: 300, x: {min: 0, max: 100, label: 'prime p'}, y: {min: -21, max: 21, label: 'λ_p'}, aria: 'the light cone and the eigenvalues of the wave',
    series: [{pts: edge.map(q => [q, 2 * Math.sqrt(q)]), line: true, r: 0, color: 'var(--muted)'}, {pts: edge.map(q => [q, -2 * Math.sqrt(q)]), line: true, r: 0, color: 'var(--muted)'}, {pts: ps, r: 4.5, color: 'var(--s2)'}]});
  const out = ps.filter(([q, l]) => l * l > 4 * q).map(p => p[0]); $('conec').textContent = 'The two curves are ±2√p. ' + (out.length ? `Outside the cone at p = ${out.join(', ')}.` : `${F.label} is inside the cone at all ${ps.length} primes below 100.`); }
on(['wf'], () => { drawWave(); drawCone(); });

// ---- the billiard: geodesics of the upper half plane, x' = y cos θ, y' = y sin θ, θ' = −cos θ (unit hyperbolic speed), reflected at x = 0, x = ½, |z| = 1
function billiard(x0, y0, th0, nb){ const F = (x, y, t) => [y * Math.cos(t), y * Math.sin(t), -Math.cos(t)];
  const step = (x, y, t, h) => { const a = F(x, y, t), b = F(x + h / 2 * a[0], y + h / 2 * a[1], t + h / 2 * a[2]), c = F(x + h / 2 * b[0], y + h / 2 * b[1], t + h / 2 * b[2]), d = F(x + h * c[0], y + h * c[1], t + h * c[2]);
    return [x + h / 6 * (a[0] + 2 * b[0] + 2 * c[0] + d[0]), y + h / 6 * (a[1] + 2 * b[1] + 2 * c[1] + d[1]), t + h / 6 * (a[2] + 2 * b[2] + 2 * c[2] + d[2])]; };
  const out = (x, y) => x < 0 ? 'x = 0' : x > 0.5 ? 'x = ½' : x * x + y * y < 1 ? 'the circle' : null;
  let x = x0, y = y0, t = th0, top = y0, len = 0; const P = [[x, y, 0]], hits = [], C = [];
  for (let k = 0; k < 400000 && hits.length < nb; k++){ const h = 0.004, [a, b, c] = step(x, y, t, h), w = out(a, b);
    if (!w){ x = a; y = b; t = c; len += h; if (k % 3 === 0) P.push([x, y, len]); top = Math.max(top, y); continue; }
    let lo = 0, hi = h; for (let i = 0; i < 40; i++){ const m = (lo + hi) / 2, [u, v] = step(x, y, t, m); if (out(u, v)) hi = m; else lo = m; }
    [x, y, t] = step(x, y, t, lo); len += lo; P.push([x, y, len]); hits.push(w); if (w === 'the circle') C.push([len, y, `bounce ${hits.length} on the circle`]);
    if (w === 'the circle'){ const r = Math.hypot(x, y), nx = x / r, ny = y / r, dx = Math.cos(t), dy = Math.sin(t), dn = dx * nx + dy * ny; t = Math.atan2(dy - 2 * dn * ny, dx - 2 * dn * nx); }
    else t = Math.PI - t; }
  return {P, hits, top, len, C}; }
on(['bx', 'bt', 'bn'], () => { const x0 = +$('bx').value, th = +$('bt').value, nb = +$('bn').value, y0 = 1.25 + 0 * x0;
  $('bxv').textContent = x0.toFixed(3); $('btv').textContent = th.toFixed(1) + '°'; $('bnv').textContent = nb;
  const {P, hits, top, len, C} = billiard(x0, Math.max(y0, Math.sqrt(1 - x0 * x0) + 0.05), th * Math.PI / 180, nb);
  const X0 = -0.06, X1 = 0.56, Y0 = 0.82, Y1 = 2.3, S = 330, W = (X1 - X0) * S, H = (Y1 - Y0) * S, px = x => ((x - X0) * S).toFixed(1), py = y => ((Y1 - y) * S).toFixed(1);
  let arc = ''; for (let i = 0; i <= 40; i++){ const x = 0.5 * i / 40; arc += (i ? 'L' : 'M') + px(x) + ',' + py(Math.sqrt(1 - x * x)); }
  const table = `M${px(0)},${py(Y1)}L${px(0)},${py(1)}` + arc.replace(/^M/, 'L') + `L${px(0.5)},${py(Y1)}Z`;
  const path = P.map((p, i) => (i ? 'L' : 'M') + px(p[0]) + ',' + py(Math.min(p[1], Y1 + 2))).join('');
  $('bil').innerHTML = `<svg viewBox="0 0 ${W.toFixed(0)} ${H.toFixed(0)}" style="max-width:${W.toFixed(0)}px" role="img" aria-label="a billiard path on the table"><defs><clipPath id="bclip"><rect width="${W}" height="${H}"/></clipPath></defs>
    <path d="${table}" fill="var(--s1)" fill-opacity=".09"/><g clip-path="url(#bclip)"><path d="${path}" fill="none" stroke="var(--s2)" stroke-width="1.3" stroke-linejoin="round"/></g>
    <path d="M${px(0)},${py(Y1)}L${px(0)},${py(1)}${arc.replace(/^M/, 'L')}L${px(0.5)},${py(Y1)}" fill="none" stroke="var(--ink)" stroke-width="1.6"/>
    <circle cx="${px(P[0][0])}" cy="${py(P[0][1])}" r="4.5" fill="var(--s2)"/><text x="${px(0) - 4}" y="${py(1) + 14}" text-anchor="end" font-size="11" fill="var(--muted)">i</text><text x="${(+px(0.5)) + 4}" y="${py(Math.sqrt(3) / 2) + 12}" font-size="11" fill="var(--muted)">e<tspan dy="-5" font-size="9">iπ/3</tspan></text></svg>`;
  const c = w => hits.filter(h => h === w).length, runs = hits.join('|').split('the circle').map(s => s.split('|').filter(Boolean).length).slice(1, -1);
  plot($('bht'), {w: 620, h: 260, x: {min: 0, max: len, label: 'hyperbolic length along the path'}, y: {min: 0.8, max: Math.max(3, top * 1.3), log: true, label: 'height y'}, aria: 'the height of the ball along its path',
    series: [{pts: P.map(p => [p[2], p[1]]), line: true, r: 0, color: 'var(--s2)'}, {pts: C, r: 3.5, color: 'var(--s1)'}]});
  $('bilf').dataset.v = [hits.length, c('x = 0'), c('x = ½'), c('the circle')].join(); $('bilf').innerHTML = `<div class="kv"><span>bounces</span><b>${hits.length}</b><span>on x = 0</span><b>${c('x = 0')}</b><span>on x = ½</span><b>${c('x = ½')}</b><span>on the circle</span><b>${c('the circle')}</b><span>highest point</span><b>y = ${top.toFixed(2)}</b><span>hyperbolic length</span><b>${len.toFixed(2)}</b><span>straight-wall runs between circle bounces</span><b style="font-weight:400">${runs.length ? runs.slice(0, 16).join(', ') + (runs.length > 16 ? ' …' : '') : 'none yet: add bounces'}</b><span>the walls in order</span><b style="font-weight:400">${hits.slice(0, 24).map(h => ({'x = 0': '0', 'x = ½': '½', 'the circle': '○'})[h]).join(' ')}${hits.length > 24 ? ' …' : ''}</b></div>
    <p class="note" style="margin:10px 0 0">Each bounce is a reflection, an isometry of the hyperbolic plane. The ball can run far up into the cusp, the long Kasner epochs, but it always comes back down: the table has finite area, π/6.</p>`; });

// ---- the eras of bkl: epochs u = ⌊u⌋, era u = 1/(u − ⌊u⌋) (Eras.lean), from u = π; the share with k epochs against log₂(1 + 1/(k(k + 2)))
{ const N = 20000, cnt = new Array(10).fill(0); let u = Math.PI; for (let i = 0; i < N; i++){ const k = Math.floor(u); cnt[Math.min(k, 9)]++; u = 1 / (u - k); if (!isFinite(u) || u > 1e12) u = Math.PI + i * 1e-3; }
  const law = k => Math.log2(1 + 1 / (k * (k + 2)));
  bars($('era'), {w: 620, h: 260, y: {max: 0.45, label: 'share of eras'}, cats: [1, 2, 3, 4, 5, 6, 7, 8].map(k => ({label: String(k), bars: [{v: cnt[k] / N, color: 'var(--s1)', tip: `${k} epochs: ${(cnt[k] / N).toFixed(4)} counted`, text: ''}, {v: law(k), color: 'var(--s2)', tip: `${k} epochs: ${law(k).toFixed(4)} by the law`, text: ''}]}))});
  $('era').dataset.v = [1, 2, 3].map(k => (cnt[k] / N - law(k)).toFixed(4)).join(); }

// ---- the (2, 3, n) orbifold: groupArea 2 3 n = 2π(1 − 1/2 − 1/3 − 1/n)
on(['tn'], () => { const n = +$('tn').value, ar = k => 2 * (1 - 1 / 2 - 1 / 3 - 1 / k), ks = Array.from({length: 12}, (_, i) => i + 2), kind = k => k <= 5 ? 'spherical' : k === 6 ? 'flat' : 'hyperbolic'; $('tnv').textContent = n;
  plot($('tri'), {w: 620, h: 290, x: {min: 1.5, max: 13.5, ticks: ks, label: 'n'}, y: {min: -0.8, max: 0.45, label: 'area / π'}, aria: 'the area of the (2, 3, n) orbifold', hlines: [{y: 0, label: 'flat', color: 'var(--muted)'}],
    series: [{pts: [[1.5, 1 / 3], [13.5, 1 / 3]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: ks.filter(k => k <= 5).map(k => [k, ar(k), `(2, 3, ${k}): ${ar(k).toFixed(4)}π, spherical`]), r: 4, color: 'var(--s2)'},
      {pts: [[6, 0, '(2, 3, 6): flat']], r: 4, color: 'var(--muted)'}, {pts: ks.filter(k => k >= 7).map(k => [k, ar(k), `(2, 3, ${k}): ${ar(k).toFixed(4)}π, hyperbolic`]), r: 4, color: 'var(--s1)'}, {pts: [[n, ar(n)]], r: 8, open: true, color: 'var(--ink)'}]});
  const g = (a, b) => b ? g(b, a % b) : a, num = n - 6, den = 3 * n, d = g(Math.abs(num), den) || 1, a = num === 0 ? '0' : `${num < 0 ? '−' : ''}${Math.abs(num) / d === 1 ? '' : Math.abs(num) / d}π/${den / d}`, cop = n < 6 ? 12 * n / (6 - n) : 0;
  const nm = {2: 'the dihedral group of order 6', 3: 'the tetrahedral group, order 12', 4: 'the octahedral group, order 24', 5: 'the icosahedral group, order 60', 7: 'Hurwitz’s triangle; 168 copies make Klein’s quartic'}[n];
  $('trif').dataset.v = [n, ar(n).toFixed(6), cop].join(); $('trif').innerHTML = `<div class="kv"><span>triangle</span><b>(2, 3, ${n}), ${kind(n)}</b><span>area</span><b>${a}</b>${n < 6 ? `<span>copies that cover the sphere</span><b>4π ÷ ${a.replace('−', '')} = ${cop}</b>` : ''}${nm ? `<span>known as</span><b>${nm}</b>` : ''}</div>
    <p class="note" style="margin:10px 0 0">The signs for every n, and the counts at 5 and 7 (60 copies make the sphere, 168 make a surface of genus 3), are theorems ({{icosahedral_orbifold_order}}). The names of the other groups are the usual ones and are not in the Lean on this page.</p>`; });

// ---- log₂ 3 on the BKL map: eras epochs u = ⌊u⌋, era u = 1/(u − ⌊u⌋); the convergents h/k; 2^h − 3^k exactly
{ let u = Math.log2(3), h = [1n, 0n], k = [0n, 1n], rows = '', dig = []; const sup = v => `<sup>${v}</sup>`;
  for (let i = 0; i < 10; i++){ const a = BigInt(Math.floor(u)); dig.push(a); h = [a * h[0] + h[1], h[0]]; k = [a * k[0] + k[1], k[0]]; u = 1 / (u - Number(a));
    const G = 2n ** h[0] - 3n ** k[0], s = String(G < 0n ? -G : G), above = G > 0n;
    rows += `<tr><td>${a}</td><td>${h[0]}/${k[0]}</td><td>${s.length < 12 ? (G < 0n ? '−' : '') + s : (G < 0n ? '−' : '') + `a number of ${s.length} digits`}</td><td>${above ? 'above' : 'below'}</td><td>${above ? (h[0] === 2n ? '1 → 2 → 1' : (k[0] <= 2965n ? 'no loop: every number to a million was checked' : 'allowed by size; no loop with one or two runs')) : 'no loop: 2' + sup('K') + ' < 3' + sup('m')}</td></tr>`; }
  $('erat').dataset.v = dig.join(); $('erat').innerHTML = '<tr><th>length of the era</th><th>K/m</th><th>2<sup>K</sup> − 3<sup>m</sup></th><th>K/m against log₂ 3</th><th>a loop with K steps, m odd</th></tr>' + rows; }

// ---- the primon average: A(ρ) = ∫₀^π log(1 − 2√q cos θ ρ + qρ²) μ_q(θ) dθ, μ_q = law q⁻¹ = (2/π) sin²θ (1 + 1/q)/(1 − (2/q) cos 2θ + 1/q²)
on(['gq'], () => { const q = +$('gq').value, r0 = 1 / Math.sqrt(q); $('gqv').textContent = q.toFixed(2);
  const mu = t => 2 / Math.PI * Math.sin(t) ** 2 * (1 + 1 / q) / (1 - 2 / q * Math.cos(2 * t) + 1 / q ** 2);
  const A = rho => { const n = 2000, h = Math.PI / n; let s = 0; for (let i = 0; i <= n; i++){ const t = i * h, w = (i === 0 || i === n) ? 1 : (i % 2 ? 4 : 2); const v = 1 - 2 * Math.sqrt(q) * Math.cos(t) * rho + q * rho * rho; s += w * Math.log(Math.max(v, 1e-300)) * mu(t); } return s * h / 3; };
  const inF = rho => -((q - 1) / 2) * Math.log(1 - rho * rho), outF = rho => Math.log(q * rho * rho) - ((q - 1) / 2) * Math.log(1 - 1 / (q * q * rho * rho));
  const xs = Array.from({length: 161}, (_, i) => 0.005 + 1.6 * i / 160), inS = xs.filter(x => x < r0).map(x => [x, inF(x)]), inD = xs.filter(x => x >= r0 && x < 0.985).map(x => [x, inF(x)]),
    outS = xs.filter(x => x > r0).map(x => [x, outF(x)]), outD = xs.filter(x => x <= r0 && q * q * x * x > 1.02).map(x => [x, outF(x)]);
  const dots = Array.from({length: 17}, (_, i) => 0.05 + 1.5 * i / 16).map(x => { const a = A(x); return [x, a, `ρ = ${x.toFixed(2)}: A = ${a.toFixed(4)}`]; });
  const all = [...inS, ...outS, ...dots].map(p => p[1]), lo = Math.min(...all), hi = Math.max(...all), pad = (hi - lo) * 0.12;
  plot($('gas'), {w: 620, h: 300, x: {min: 0, max: 1.6, label: 'ρ'}, y: {min: lo - pad, max: hi + pad, label: 'A(ρ)'}, aria: 'the Plancherel average of the horizon factor',
    series: [{pts: [[r0, lo - pad], [r0, hi + pad]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: [[1, lo - pad], [1, hi + pad]], line: true, r: 0, dash: true, color: 'var(--line)'},
      {pts: inD, line: true, r: 0, dash: true, color: 'var(--s1)'}, {pts: outD, line: true, r: 0, dash: true, color: 'var(--s2)'}, {pts: inS, line: true, r: 0, color: 'var(--s1)'}, {pts: outS, line: true, r: 0, color: 'var(--s2)'},
      {pts: dots, r: 4, color: 'var(--ink)'}]});
  const err = Math.max(...dots.map(([x, a]) => Math.abs(a - (x < r0 ? inF(x) : outF(x))))), j3 = -8 * (q + 1) * q ** 2.5 / (q - 1) ** 2;
  $('gasf').dataset.v = err; $('gasf').innerHTML = `<div class="kv"><span>Ramanujan radius</span><b>ρ₀ = 1/√q = ${r0.toFixed(4)}</b><span>Hawking–Page</span><b>ρ = 1, where the inside form diverges and A(1) = ${A(1).toFixed(4)} is finite</b><span>integral against the forms</span><b>largest difference ${err.toExponential(1)}</b><span>jump of A‴ at ρ₀</span><b>−8(q + 1)q^{5/2}/(q − 1)² = ${j3.toPrecision(4)}</b></div>
    <p class="note" style="margin:10px 0 0">Left dashed line: ρ₀; right: ρ = 1. The dots are computed here by Simpson's rule from the definitions; they sit on the inside form left of ρ₀ and on the outside form right of it, as the two theorems say.</p>`; });
'''


def rootmap():
    """The clauses of RootI as its statement groups them (the `--` comments of Root/Path.lean), each linked to the file and line of its theorem."""
    import glob, html, os, re
    path = W + 'Dec24/GravityLaw/Root/Path.lean'
    st = open(N.P(path), encoding='utf-8').read()
    st = st[st.index('theorem RootI :'):]
    st = st[:st.index(':=')]
    groups = []
    for line in st.split('\n'):
        m = re.match(r'\s*-- (.+)$', line)
        if m:
            groups.append((m.group(1), []))
            continue
        if groups:
            groups[-1][1].extend(re.findall(r'type_of% \(@?([\w.]+?)(?:\.\{0\})?\)', line))
    files = [f for f in glob.glob(N.P('Vendor', 'Whole', '**', '*.lean'), recursive=True) if '/Axioms/' not in f and any(k in f for k in ('GravityLaw', '/Dec25/', '/Dec26/'))]
    texts = {f: open(f, encoding='utf-8').read() for f in files}
    out, total = [], 0
    for g, names in groups:
        chips = []
        for n in names:
            short, pre = n.split('.')[-1], n.split('.')[:-1]
            hits = [(f, t[:m.start()].count('\n') + 1) for f, t in texts.items() for m in re.finditer(r'^(?:protected )?(?:theorem|lemma) ' + re.escape(short) + r'[\s({\[:]', t, re.M)]
            if len(hits) > 1 and pre:
                hits = [h for h in hits if all(q in h[0] for q in pre)] or hits
            if len(hits) != 1:
                sys.exit(f'hartnoll: RootI clause {n} found {len(hits)} times')
            f, line = hits[0]
            chips.append(f'<a href="../../{os.path.relpath(f, N.ROOT)}#L{line}" title="{html.escape(n)}">{html.escape(short)}</a>')
        total += len(names)
        out.append(f'<div class="g"><b>{html.escape(g)} ({len(names)})</b>{"".join(chips)}</div>')
    if total != 45:
        sys.exit(f'hartnoll: RootI has {total} clauses, the page says 45')
    return ''.join(out)


def maass():
    import json
    d = json.load(open(N.P('scripts', 'data', 'lmfdb_maass_level1_odd.json'), encoding='utf-8'))
    forms = [{'label': f['label'], 'r': float(f['r']), 'rs': f['r'][:12], 'a': f['a']} for f in d['forms']]
    if any(len(f['a']) != 100 or f['a'][0] != 1.0 for f in forms):
        sys.exit('hartnoll: the LMFDB data is not 100 coefficients with a(1) = 1')
    return forms


def main():
    need(TB, 'def table : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ 1 < p.1 ^ 2 + p.2 ^ 2}')
    need(FE, 'noncomputable def attractor (A q : ℝ) : ℂ := ⟨A / 2, √(4 * q - A ^ 2) / 2⟩')
    need(FB, 'noncomputable def pt (lam κ r : ℝ) : ℂ := attractor (3 * κ / lam) (r / lam)')
    need(SS, 'def turning (lam κ r A : K) : K := lam * A ^ 2 - 3 * κ * A + r')
    need(HT, 'noncomputable def cay (s : ℂ) : ℂ := s / (1 - s)')
    need(PA, 'noncomputable def witten (q ρ θ : ℝ) : ℝ := 1 - 2 * √q * cos θ * ρ + q * ρ ^ 2', 'noncomputable def insideForm (q ρ : ℝ) : ℝ := -((q - 1) / 2) * Real.log (1 - ρ ^ 2)',
         'Real.log (q * ρ ^ 2) - ((q - 1) / 2) * Real.log (1 - 1 / (q ^ 2 * ρ ^ 2))')
    need(HA, 'noncomputable def haar (θ : ℝ) : ℝ := 2 / π * sin θ ^ 2', 'noncomputable def letter (r θ : ℝ) : ℝ := 1 - 2 * r * cos (2 * θ) + r ^ 2',
         'noncomputable def law (r θ : ℝ) : ℝ := haar θ * (1 + r) / letter r θ', 'noncomputable def plancherel (q θ : ℝ) : ℝ := law q⁻¹ θ')
    for p in HPAPERS:
        need('literature/papers/' + p['key'] + '.md', 'against the tree', '2026-12-28')
    code = {'__WIT__': N.block(PA, 'noncomputable def witten'), '__PLAN__': N.block(HA, 'noncomputable def plancherel'),
            '__IN__': N.block(PA, 'noncomputable def insideForm'), '__OUT__': N.block(PA, 'noncomputable def outsideForm')}
    import json
    forms = maass()
    opts = ''.join(f'<option value="{i}">{f["label"]}, r = {f["rs"][:7]}</option>' for i, f in enumerate(forms))
    body = O.CSS + D.CSS + F.CSS + BODY.replace('__STORY__', F.STORY).replace('__SHAPE__', F.SHAPE).replace('__KNOT__', F.KNOT).replace('__COVER__', F.COVER).replace('__PRIMON__', F.PRIMON).replace('__WOPTS__', opts).replace('__ROOTMAP__', rootmap()).replace('__PAPERS__', O.render(HPAPERS))
    script = SCRIPT.replace('__MAASS__', json.dumps([{'label': f['label'], 'r': f['r'], 'rs': f['rs'], 'a': f['a']} for f in forms]))
    script += D.JS + F.JS
    N.build('hartnoll', 'Hartnoll and Yang', O.merge(CITED, O.cited(O.names(HPAPERS))), body, script,
            [('story-s', 'In four pictures'), ('bil-s', 'The billiard'), ('wave-s', 'The waves'), ('two-s', 'Two, three, five'), ('gas-s', 'The primon gas'), ('papers-s', 'The papers'),
             ('hi-s', 'Highlights'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
