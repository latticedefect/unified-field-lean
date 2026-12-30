#!/usr/bin/env python3
"""scripts/amplituhedronview.py — write dag/viewer/amplituhedron.html: Arkani-Hamed's positive geometry as the tree has it.

Tom 2026-12-28: "All four, BSD first". The amplituhedron's definition and what positivity gives; the polygon, whose form does not depend on how it is cut;
the wavefunction whose residue is the amplitude; the cosmohedron, built here from the inequalities in the Lean; the associahedron's faces counted against
an integral; and what is missing. Tom 2026-12-29: "add the tiling and the gluing to the amplituhedron viewer page", "you should be also able to link it
to the defects on the amplitudedron", "binary codes can you show": the binary code tiled by the repetition, Hamming and Golay codes at 4, 8, 16, 24 brackets, gluing two legs of a self-dual code, and the cell defect with
those codes as the rule (Dec29/AmplituhedronCodes). Tom 2026-12-29: "add the proof to the amplituhedron viewer page": the two parities of §11 and the proof of
(11.2), that ⟨Y 0 j+1 j+2 j+3⟩ flips k times, with the rows ⟨0 a b b+1⟩ telescoping (Dec29/AmplituhedronParity/Consecutive). Tom 2026-12-29: "add the throat lattice to the amplituhedron page how does the defect affect the geometry": the throat over a code's
lattice, and the defect on it (Dec29/ThroatLattice/ThroatDefect). Tom 2026-12-29: "add the duality to the amplituhedron page": the S law of θ₃ as
Kramers–Wannier duality on the throat's cells, and the gap at one width as a flip's cost at the dual width (Dec29/ThroatLattice/ThroatDuality). Tom 2026-12-29: "Add a fabric-duality section to the amplituhedron page":
MacWilliams for every code on the throat, and Wegner's duality of the fabric's ℤ₂ gauge theory (Dec29/ThroatLattice/CodeDuality, Dec29/FabricDuality). Tom 2026-12-29: "this shape is a shadow",
"Add a two-shadows section to the amplituhedron page": the seed's square and hexagonal shadows, one Fourier transform of ℤ/q (Dec29/ThroatLattice/TwoShadows). Tom 2026-12-29: "Draw the shadows.
Picture the cubic seed casting its square and hexagonal shadows, coloured by the cells": the seed turned to look down (100) and (111), each shadow drawn exactly. Tom 2026-12-29: "Add a centre-duality section to the amplituhedron page":
't Hooft's duality for SU(2), the 64 twist classes, electric flux as a trace (Dec29/CentreDuality). Tom 2026-12-29: "Hard ≤ soft":
Z̄_hard ≤ Z̄_soft from the duality and S₄, and the cup square as the electric sector k = m̃_s (Dec29/CentreDuality/SoftHard). Tom 2026-12-29: "search and connect": the
dualities against the tree's earlier copies, with the joins CodeWalsh, ThroatE8Theta, WittJoin. The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py. Run from the repo root with
/usr/bin/python3; `--axioms` asks Lean again."""
import notepage as N
from dec25view import need

W = N.W
PG = W + 'Dec25/PositiveGeometry/'
AMP, WAV, COS, MAT, ASS = PG + 'Amplituhedron.lean', PG + 'Wavefunction.lean', PG + 'CosmohedronPoints.lean', PG + 'Matryoshka.lean', PG + 'AssociahedronHecke.lean'
CITED = [('Dec25/PositiveGeometry/Amplituhedron', ['posData_moment', 'finrank_of_mem', 'bracket_four_nonneg', 'bracket_four_pos', 'form_flip', 'form_eq']),
         ('Dec25/PositiveGeometry/PenroseLightCone', ['bracket_eq_interval', 'bracket_eq_zero_iff', 'amp_eq_interval']),
         ('Dec25/PositiveGeometry/Wavefunction', ['residue_tendsto', 'two_site']), ('Dec25/PositiveGeometry/Cosmohedron', ['cosmohedron_eq_convexHull', 'cosmohedron_faces']),
         ('Dec25/PositiveGeometry/AssociahedronHecke', ['faces_weight_eq_moment', 'tori_eq_moment', 'faces_weight_bounds']),
         ('Dec27/SyntheticRR/BCFWFour', ['bcfw_eq']), ('Dec27/SyntheticRR/PositiveFour', ['canonical4_pos']), ('Dec25/AmplituhedronABL/PluckerRelation', ['grassmannPlucker']), ('Dec25/AmplituhedronABL/WhatItStates', ['exists_foundations_iff']),
         ('Dec28/ArkaniHamed/FlipCount', ['flips_two', 'flips_four']),
         ('Dec29/AmplituhedronCodes/FlipTiling', ['nflips_eq_wt', 'amplituhedron_word_two', 'card_ball', 'perfect_of_card', 'ham7_perfect', 'golay23_dist', 'golay23_perfect', 'eight_signs',
                                                   'twentyfour_signs', 'resign_eight', 'resign_twentyfour', 'parity_flips', 'ones_ham7', 'ones_golay23', 'amplituhedron_leader_nine',
                                                   'amplituhedron_leader_twentyfive', 'ham7_extend', 'golay23_extend']),
         ('Dec12/OpenaiErh/ConstructionE8', ['constructionA_e8']),
         ('Dec29/AmplituhedronCodes/NullGrassmannian', ['gauge_null_iff', 'golay_gauge', 'ham_gauge', 'det_eq_compl', 'golayA_det', 'abjm_vertex_null', 'vertex_angles']),
         ('Dec29/AmplituhedronCodes/Glue', ['glue_selfOrth', 'finrank_le_inf_legs', 'finrank_glue_ge', 'glue_selfDual', 'finrank_glue', 'golay_glue']),
         ('Dec26/GrassmannCluster/Seam', ['halves_D4', 'glue_root_counts']),
         ('Dec28/CellDefect/Glue', ['four_words', 'fourteen', 'disagree_cell', 'agree_glue']), ('Dec28/CellDefect/Shared', ['code_lose']),
         ('Dec29/AmplituhedronCodes/Defects', ['e8_cells_lose', 'golay_cells_lose', 'glued_cells_lose']),
         ('Dec29/AmplituhedronCodes/SmallCodes', ['rep3_perfect', 'four_signs', 'four_split', 'ham15_perfect', 'sixteen_signs', 'ones_ham15']),
         ('Dec29/AmplituhedronParity/Resign', ['resign_flips_four']), ('Dec29/AmplituhedronParity/DualTwistor', ['parity_bracket', 'twistW_seq']),
         ('Dec29/AmplituhedronParity/ParityW', ['amplituhedron_W_pos', 'amplituhedron_W_flips']),
         ('Dec29/AmplituhedronParity/TwoRows', ['two_rows', 'row_coefficient_changes_sign']),
         ('Dec29/AmplituhedronParity/Consecutive', ['plucker_left', 'plucker_right', 'rowR_step', 'consecutive_of_twistors', 'dense_generic', 'consecutiveFlips',
                                                    "amplituhedron_W_flips_k'"]),
         ('Dec29/ThroatLattice/ThroatLattice', ['throat_rank', 'throat_lattice', 'throat_Zn', 'throat_e8', 'throat_golay']),
         ('Dec29/ThroatLattice/ThroatDefect', ['throat_coset', 'cosetWeight_eq_word', 'word_sum_one', 'throat_rule', 'agree_cosets', 'throat_e8_agree',
                                               'throat_golay_agree']),
         ('Dec29/ThroatNodes/LatticeLevels', ['lattice_throat_poisson', 'zero_shell_is_integral']), ('Dec29/ThroatNodes/LeechThroat', ['leech_throat_poisson', 'golay_minus_leech']),
         ('Dec29/ThroatLattice/ThroatDuality', ['thA_S', 'thrQ_halves', 'cell_hadamard', 'kramers_wannier', 'self_dual_odds', 'self_dual_place', 'throat_signed',
                                                'throat_parity_dual', 'throat_self_dual']),
         ('Dec29/ThroatLattice/CodeDuality', ['macwilliams', 'throat_code_duality', 'throat_e8_selfdual']),
         ('Dec29/FabricDuality/Wegner', ['mem_faceCode_iff_incid', 'gauge_surfaces', 'gauge_tanh', 'surfaces_twists', 'wegner', 'dual_coupling', 'self_dual_coupling',
                                         'throat_fabric']),
         ('Dec26/TwinNode/SeedShells', ['cube_breaks', 'square_keeps', 'hex_keeps']), ('Dec25/AbcStacking/ColourFlip', ['flip_zero', 'flip_one', 'ratio_flip', 'balanced_share']),
         ('Dec29/ThroatLattice/TwoShadows', ['potts_fixed', 'fourier_two', 'fourier_three', 'two_shadows']),
         ('Dec29/CentreDuality/Duality', ['twistedZ_eq_sigZ', 'twAt_cm', 'leaf_eq_twisted', 'ze_eq_leaf', 'ze_nonneg', 'duality', 'dualityAll']),
         ('Dec29/CentreDuality/SixTwists', ['twisted_flux', 'sector_flux', 'ze_flux', 'flux_sector_nonneg']),
         ('Dec25/YmChainJoins/FluxFourier', ['seamZ_eq_twistedZ', 'boxZ_eq_twistedZ', 'fluxZ_eq_fourier']), ('Dec25/ToricCode/SheetHole', ['twistedZ_eq_wordZ']),
         ('Dec25/TwinObjects/TwistForm', ['kappa_eq_q', 'hard_eq_seven_times_four']),
         ('Dec29/CentreDuality/SoftHard', ['zHard_le_zSoft', 'twisted_hard_le_soft', 'witten', 'witten_nonneg']),
         ('Dec29/ThroatLattice/CodeWalsh', ['sg2_dot_eq_codeOn', 'dualSum_eq_perp']), ('Dec25/ToricCode/WalshDual', ['walshOn_indicator']),
         ('Dec29/ThroatLattice/ThroatE8Theta', ['fourSum_cells', 'throat_e8_theta']), ('Dec25/AbcStacking/ColourHole', ['crystals_are_E8']),
         ('Dec25/HoleComplexTime/DoublingHole', ['theta3_sq', 'theta2_sq']),
         ('Dec29/SymplecticCodes/WittJoin', ['bf_hyp', 'golay_totally_singular']), ('Dec24/WittSixteen/RankEight/Lagrangian', ['exists_lagrangian_two']),
         ('Dec25/TwinObjects/ExchangeFails', ['twistedZ_symm', 'soft_iff_free_energy']), ('Dec29/FractalFabric/ClogLimit', ['clog_rate'])]

BODY = r'''
<style>:root{--s3:#00b894} @media (prefers-color-scheme: dark){:root:where(:not([data-theme="light"])){--s3:#00a888}} :root[data-theme="dark"]{--s3:#00a888} #poly,#cosmo{touch-action:none;cursor:grab;user-select:none}</style>
<section>
  <h2>Shapes in place of diagrams</h2>
  <p class="lede">To predict what comes out when particles collide, physicists add up diagrams, sometimes thousands of them, and the sum is often far simpler than its parts. Nima Arkani-Hamed and others proposed that the answer is there first, as the volume or the form of a single shape, and that the diagrams are only ways of cutting it up. The shape for one theory is
  called the amplituhedron.</p>
  <p class="lede">The tree has several of these shapes, defined in Lean, with theorems about them. What they say is geometry and algebra: a set has the right dimension, certain quantities are never negative, a sum does not depend on the cutting, a list of inequalities bounds a polytope with known faces.</p>
  <p class="not"><b>That these shapes give the amplitudes of a physical theory is not proved here.</b> For the wavefunction below the link is proved for every tree diagram. For the amplituhedron and N = 4 Yang–Mills it is not.</p>
</section>

<section id="def-s">
  <h2>The amplituhedron</h2>
  <p class="lede">Start from n vectors Z in k + m dimensions, placed so that every determinant of k + m of them, taken in order, is positive. Combine them with a k × n table C whose own k × k determinants, in order, are never negative. Each such C gives k vectors, and they span a plane. The amplituhedron is the set of all those planes. The physical case is m = 4.</p>
  <div class="two"><div class="card"><pre class="lean">__TNN__</pre><pre class="lean">__POS__</pre><pre class="lean">__AMP__</pre></div>
    <div class="card"><dl class="f"><dt>TNN C</dt><dd>every ordered maximal determinant of C is at least 0</dd><dt>PosData Z</dt><dd>the ordered maximal determinants of Z are positive. Points on a moment curve are an example ({{posData_moment}})</dd><dt>amplituhedron k m Z</dt><dd>the planes C · Z</dd></dl>
      <p class="note" style="margin:12px 0 0">It is not obvious that C · Z always has k independent rows. It does, for every k and m ({{finrank_of_mem}}).</p></div></div>
  <p class="lede"><b>Where the poles are.</b> The amplitude blows up where a determinant ⟨Y Z<sub>i</sub> Z<sub>i+1</sub> Z<sub>j</sub> Z<sub>j+1</sub>⟩ vanishes. On the amplituhedron none of these is ever negative ({{bracket_four_nonneg}}), and inside it they are positive ({{bracket_four_pos}}). So the poles sit exactly on its boundary. In physics that is called locality, and here it
  follows from positivity. Try it at k = 2, n = 8:</p>
  <div class="controls"><button class="btn on" id="cp" type="button">C positive</button><button class="btn" id="ca" type="button">C arbitrary</button><button class="btn" id="cr" type="button">draw again</button></div>
  <div class="card" id="brk" style="overflow-x:auto"></div>
  <p class="lede">With no Y at all the same determinant is the interval between two points of space-time, up to a factor ({{bracket_eq_interval}}), and it vanishes exactly when one ray of light joins them ({{bracket_eq_zero_iff}}). The poles are Penrose's light cone.</p>
</section>

<section id="poly-s">
  <h2>A polygon, cut any way you like</h2>
  <p class="lede">For k = 1 and m = 2 the amplituhedron is a polygon. Its form at a point Y is a sum over triangles: cut the polygon into triangles, and give each one its determinant squared over the product of the three determinants of Y with its sides. Each term blows up on the diagonals that were used. The sum does not, and it is the same for every way of cutting
  ({{form_eq}}). It comes down to one identity for a quadrilateral ({{form_flip}}).</p>
  <div class="controls"><button class="btn" id="pt" type="button">another triangulation</button> <span class="mono" id="ptn"></span></div>
  <div class="two"><div class="chart"><div id="poly"></div><div class="cap">Drag the point</div></div><div class="card" id="polyf"></div></div>
</section>

<section id="wave-s">
  <h2>The wavefunction and the amplitude</h2>
  <p class="lede">In cosmology the thing to compute is a wavefunction: what the universe looks like at one time. For a diagram with energies at its sites and along its edges there is a simple recipe. Take one over the total energy. Cut each edge in turn, give the energy of the edge to both sides, and multiply the wavefunctions of the two pieces. Add up. Arkani-Hamed, Benincasa and
  Postnikov noticed that the amplitude is hidden inside: as the total energy goes to zero the wavefunction blows up, and what multiplies the blow-up is the amplitude. In Lean this is a theorem for every tree diagram none of whose proper nested pieces has energy zero ({{residue_tendsto}}).</p>
  <div class="two"><div class="card"><pre class="lean">__CUTS__</pre><pre class="lean">__PSI__</pre><pre class="lean">__AMPL__</pre></div>
    <div class="card"><dl class="f"><dt>cuts</dt><dd>the two pieces left when an edge is cut, once for each edge</dd><dt>psi</dt><dd>the wavefunction, by the recipe</dd><dt>amp</dt><dd>the amplitude: one factor 1/(y² − E²) for each edge, with y the energy of the edge and E the energy that flows through it</dd></dl></div></div>
  <p class="lede">Here are three sites in a row, with edges of energy 2 and 1.5. The curve is the total energy times the wavefunction. At total energy 0 it passes through the amplitude.</p>
  <div class="controls"><label for="w2">middle site</label> <input id="w2" type="range" min="-1" max="1" step="0.05" value="0.4"> <span id="w2v" class="mono"></span> <label for="w3">last site</label> <input id="w3" type="range" min="-1" max="1" step="0.05" value="0.6"> <span id="w3v" class="mono"></span></div>
  <div class="two"><div class="chart"><div id="wave"></div></div><div class="card" id="wavef"></div></div>
  <p class="lede">The propagator that appears is again one over the interval between two points of space-time ({{amp_eq_interval}}).</p>
</section>

<section id="cos-s">
  <h2>The cosmohedron</h2>
  <p class="lede">Every way of cutting a polygon into smaller polygons is a face of a classical shape, the associahedron. The wavefunction needs more: polygons nested inside polygons, like Russian dolls. In 2024 Arkani-Hamed, Figueiredo and Vazão proposed a shape whose faces are those nestings, the cosmohedron, and in 2026 they and Ardila-Mantilla gave inequalities for it. The Lean has
  these inequalities, with one choice of the constants:</p>
  <div class="card"><pre class="lean">__COS__</pre></div>
  <p class="lede">For every polygon and every small enough ε the tree proves that this is a polytope ({{cosmohedron_eq_convexHull}}), and that its faces, ordered by inclusion, are exactly the nestings ({{cosmohedron_faces}}). The proof is a different one from the paper's. Below is the shape for the hexagon, computed on this page from the inequalities. At ε = 0 it is the associahedron.</p>
  <div class="controls"><label for="eps">ε</label> <input id="eps" type="range" min="0" max="0.15" step="0.005" value="0.12"> <span id="epsv" class="mono"></span></div>
  <div class="two"><div class="chart"><div id="cosmo"></div><div class="key"><span><svg viewBox="0 0 12 12"><rect width="12" height="12" rx="3" fill="var(--s1)"/></svg>one diagonal</span><span><svg viewBox="0 0 12 12"><rect width="12" height="12" rx="3" fill="var(--s2)"/></svg>two</span><span><svg viewBox="0 0 12 12"><rect width="12" height="12" rx="3" fill="var(--s3)"/></svg>three</span></div><div class="cap">Drag to turn it. Hover a face to see its cut</div></div>
    <div class="card" id="cosmof"></div></div>
  <p class="note">The theorem covers ε below 1/(n + 2)⁵, which for the hexagon is 0.0001. The picture uses larger values so that the small faces can be seen. The page checks that the faces meet in the same way as at 0.0001.</p>
</section>

<section id="ass-s">
  <h2>Counting the faces</h2>
  <p class="lede">Give each face of the associahedron the weight q − 1 to the power of its dimension and add them up. The total is an integral over the angle θ of the n-th power of q + 1 − 2√q cos θ, with Sato and Tate's weight ({{faces_weight_eq_moment}}). For q the size of a finite field, it counts points: one torus for each face ({{tori_eq_moment}}). The integrand is the gap
  between the two kinds of eigenvalue of a Hecke operator, which is how the project came to it. The two ingredients were known. We have not seen them joined before.</p>
  <div class="controls"><label for="aq">q</label> <input id="aq" type="range" min="0" max="13" step="0.5" value="5"> <span id="aqv" class="mono"></span></div>
  <div class="card" style="overflow-x:auto"><table class="n" id="asst"></table></div>
</section>

<section id="code-s">
  <h2>The binary code, and the Hamming and Golay codes</h2>
  <p class="lede">Arkani-Hamed, Thomas and Trnka described the amplituhedron "in binary": a point is read by the signs of one row of brackets, and it has exactly k changes of sign. On the tree's amplituhedron that is a theorem for m = 2 and m = 4 ({{flips_two}}, {{flips_four}}). Write each sign as 0 or 1 and mark where neighbours differ: that is the
  <b>flip word</b>, and the number of flips is its weight ({{nflips_eq_wt}}), so a point's flip word has weight k ({{amplituhedron_word_two}}). For m = 1 their cells are exactly the flip words of weight k (arXiv:1704.05069, (7.1)).</p>
  <p class="lede">The cells with few flips form a ball around the all-plus signs. A linear code whose balls fill the space with no overlap tiles it ({{perfect_of_card}}, {{card_ball}}). With 8 brackets the Hamming code does, 16 · 8 = 2⁷ ({{ham7_perfect}}); with 24 the Golay code, 4096 · 2048 = 2²³, its distance read off the tree's minimum weight ({{golay23_dist}}, {{golay23_perfect}}). So every row of signs is a cell with at most one flip (three for 24), re-signed by a word whose flips are a codeword, and that codeword is unique ({{eight_signs}}, {{resign_eight}}, {{twentyfour_signs}}, {{resign_twentyfour}}).</p>
  <p class="lede">The same holds at every power of two brackets, by the Hamming codes of length 2<sup>r</sup> − 1. At 4 brackets the code is {000, 111} ({{rep3_perfect}}, {{four_signs}}), and the four letters can be the ways of four copies of one cell: the 14 words that are not constant are the cell's defect ({{fourteen}}), and the tiling splits them into 6 within one change of agreeing and 8 within one change of alternating ({{four_split}}). At 16 brackets the code is Hamming's [15, 11, 3], 2048 · 16 = 2¹⁵, its distance counted over all 2048 words ({{ham15_perfect}}, {{sixteen_signs}}). Click the signs:</p>
  <div class="controls"><button class="btn" id="c4" type="button">4 brackets, repetition</button><button class="btn on" id="c8" type="button">8 brackets, Hamming</button><button class="btn" id="c16" type="button">16 brackets, Hamming [15, 11]</button><button class="btn" id="c24" type="button">24 brackets, Golay</button><button class="btn" id="crand" type="button">random signs</button><button class="btn" id="cpar" type="button">parity (−1)ᵃ</button></div>
  <div class="card" id="signs" style="overflow-x:auto"></div>
  <div class="card" id="tile"></div>
  <p class="lede">The paper's parity, Z<sub>a</sub> ↦ (−1)<sup>a</sup> Z<sub>a</sub>, adds the all-ones word to the flip word, k ↦ N − k ({{parity_flips}}), and the all-ones word is in every one of these codes ({{ones_ham7}}, {{ones_ham15}}, {{ones_golay23}}), so parity maps the tiling to itself. Put the deleted coordinate back as a parity bit and these are the tree's codes of E₈ and of the Golay lattice ({{ham7_extend}}, {{golay23_extend}}; E₈ by Construction A, {{constructionA_e8}}). With 9 particles and k ≤ 1, or 25 and k ≤ 3, the amplituhedron's points sit at the centres of their tiles ({{amplituhedron_leader_nine}}, {{amplituhedron_leader_twentyfive}}).</p>
  <p class="note">That every flip word of weight k is read by some point is not proved for m ≥ 2; the paper leaves it open.</p>
</section>

<section id="glue-s">
  <h2>Gluing two legs</h2>
  <p class="lede">The ABJM on-shell diagrams of Arkani-Hamed and his coauthors (arXiv:1212.5605, §13.2) live on the null Grassmannian: planes C with C · Cᵀ = 0. Over the field with two elements a null plane is a self-dual code, and the gauge (1 | R) is null exactly when R is orthogonal ({{gauge_null_iff}}). The tree's Golay generator is literally (1 | A) ({{golay_gauge}}), and the E₈ code is (1 | B) after one swap of coordinates ({{ham_gauge}}). A maximal minor of a null plane equals its complement over 𝔽₂ ({{det_eq_compl}}), which gives det A = 1 for free ({{golayA_det}}).</p>
  <p class="lede">A diagram is glued by identifying two legs. Over 𝔽₂: keep the codewords with x<sub>A</sub> = x<sub>B</sub> and delete both coordinates. A self-dual code of length n + 2 becomes a self-dual code of length n, one dimension less ({{glue_selfDual}}, {{finrank_glue}}). Orthogonality survives because two equal coordinates add 2 x<sub>A</sub> y<sub>A</sub> = 0 ({{glue_selfOrth}}). The dimension is the content: the condition costs at most one ({{finrank_le_inf_legs}}), the deletion at most one more, and the two never both happen ({{finrank_glue_ge}}). The Golay code glues to a self-dual [22, 11] code ({{golay_glue}}). Pick a code and two legs:</p>
  <div class="controls"><button class="btn on" id="g8" type="button">E₈ code, length 8</button><button class="btn" id="g24" type="button">Golay code, length 24</button> <label for="ga">leg A</label> <input id="ga" type="number" min="1" max="24" value="7" style="width:4em"> <label for="gb">leg B</label> <input id="gb" type="number" min="1" max="24" value="8" style="width:4em"></div>
  <div class="card" id="gluef"></div>
  <p class="note">The theorem is stated for the last two coordinates; any two are the same after relabelling. ABJM's vertex is null at every angle ({{abjm_vertex_null}}), but over 𝔽₂ it is the identity or the swap ({{vertex_angles}}), so gluing vertices over 𝔽₂ builds only codes {(x, Px)}, never E₈. The tree's own gluing of the amplituhedron is the other one in the same paper, cluster amalgamation: the seed of Gr(3, 8) is two of Gr(3, 6) and a seam, and E₈ is two D₄ and a glue ({{halves_D4}}, {{glue_root_counts}}).</p>
</section>

<section id="cdef-s">
  <h2>The defect, with the codes as the rule</h2>
  <p class="lede">A cell of Gr(2, 4) exchanges in two ways, the two terms of its Plücker relation, with weights x and 1 − x. Four copies of the exchange agree when they all choose the same way; the gluons' defect is that they do not ({{four_words}}, {{disagree_cell}}). Free cells multiply their chances to agree ({{agree_glue}}). When cells share what they exchange, their ways are bound by a linear rule over 𝔽₂, a code, and each set of disjoint codewords is a move that can be made by itself: the chance to agree falls by one factor for each ({{code_lose}}).</p>
  <p class="lede">Take the codes of the tiling as the rule. The E₈ code on 8 cells has two disjoint words of weight 4, so four copies agree with chance at most exp(−7 (m(1 − m))⁴) ({{e8_cells_lose}}). The Golay code on 24 cells has a trio, three disjoint octads: at most exp(−(21/2)(m(1 − m))⁸) ({{golay_cells_lose}}). Glued at two legs, two octads of the trio miss the legs and survive: at most exp(−7 (m(1 − m))⁸) on the 22 cells ({{glued_cells_lose}}). Here every cell sits at the same place x, and m is its distance from the nearer end:</p>
  <div class="controls"><label for="dx">place x</label> <input id="dx" type="range" min="0.02" max="0.98" step="0.01" value="0.3"> <span id="dxv" class="mono"></span></div>
  <div class="card" style="overflow-x:auto"><table class="n" id="deft"></table></div>
  <p class="note">The exact chance is the sum over the codewords of the fourth power of each word's weight, over the fourth power of the sum, computed here from the generators. The rule raises the chance to agree far above that of free cells, because it allows far fewer words; the free moves still keep it below the bound. The proved bounds use only the disjoint moves, so they are far from sharp, most of all for the octads away from the middle of the cell. That physical cells are bound by these codes is the rule supposed, not derived.</p>
</section>

<section id="thr-s">
  <h2>The throat over a code's lattice, and the defect on it</h2>
  <p class="lede">The throat of rank n is the overlap of two Gaussians in n dimensions, one widened by e<sup>a</sup> and one by e<sup>b</sup>. Integrated over all of space it is (1/√cosh(a − b))<sup>n</sup> ({{throat_rank}}). Sum it instead over the lattice of a binary code of length n, the integer vectors that reduce mod 2 to a codeword, placed at v/√2. Then it is the code's weight enumerator, evaluated at Qₑ and Qₒ, the sums of one coordinate over the even and over the odd integers ({{throat_lattice}}). For the E₈ code at rank 8 that is Qₑ⁸ + 14 Qₑ⁴Qₒ⁴ + Qₒ⁸ ({{throat_e8}}); for the Golay code at rank 24, its own enumerator ({{throat_golay}}); for all of ℤⁿ, (Qₑ + Qₒ)<sup>n</sup> ({{throat_Zn}}). For a doubly even self-dual code it is the integral throat times the lattice's theta function at the dual point ({{lattice_throat_poisson}}, {{zero_shell_is_integral}}). Over the Leech lattice it is cosh(a − b)<sup>−12</sup>(E₄³ − 720Δ) at that point, and the Golay lattice exceeds it by 48 Δ ({{leech_throat_poisson}}, {{golay_minus_leech}}).</p>
  <p class="lede"><b>How the defect acts on it.</b> Each coset of 2ℤⁿ, the integer vectors with one given reduction mod 2, carries a throat weight that is a product of Qₑ's and Qₒ's ({{throat_coset}}). That weight is (Qₑ + Qₒ)<sup>n</sup> times the weight of a word of ways in the cell defect above, with every cell at the place x = Qₑ/(Qₑ + Qₒ) ({{cosetWeight_eq_word}}). So the code's lattice keeps, out of the throat over ℤⁿ, exactly the chance that n free cells at the place x obey the code: the code's rule and the code's lattice are the same cut ({{throat_rule}}, {{word_sum_one}}). The defect, four copies that do not agree, becomes four points of the throat in different cosets. Their chance to agree is the cells' chance at x ({{agree_cosets}}), so the bounds proved for cells hold on the lattice: exp(−7 (m(1 − m))⁴) on E₈ and exp(−(21/2)(m(1 − m))⁸) on the Golay lattice, with m = min(x, 1 − x) ({{throat_e8_agree}}, {{throat_golay_agree}}).</p>
  <p class="lede">The geometry sets the place. Qₑ and Qₒ are the sums of e<sup>−π s m²/2</sup> over even and odd m, with s = e<sup>2a</sup> + e<sup>2b</sup>. When the throat is narrow (s large) nearly all of its weight sits at the origin: x is near 1, every cell takes the same way, and four copies agree. When it is wide (s small) the even and odd integers weigh alike: x is near ½, the cells are fair coins, and four copies agree with chance near 1/|C|³, 1/4096 for the E₈ code. The defect grows as the throat widens.</p>
  <div class="controls"><label for="ts">s = e<sup>2a</sup> + e<sup>2b</sup></label> <input id="ts" type="range" min="-3.9" max="3" step="0.01" value="0"> <span id="tsv" class="mono"></span></div>
  <div class="card" id="thrf"></div>
  <div class="card" style="overflow-x:auto"><table class="n" id="thrt"></table></div>
  <p class="note">Qₑ and Qₒ are summed in the page over |m| ≤ 60, and the enumerators are made from the generators of the codes above. The share is the throat over the code's lattice divided by the throat over ℤⁿ; the last column is n free cells, the code ℤⁿ itself. The limits x → 1 and x → ½ are read off the sums; they are not in the Lean.</p>
</section>

<section id="dual-s">
  <h2>The duality: the gap at one width is a flip's cost at the other</h2>
  <p class="lede">Under the throat of width s each coordinate of a lattice point is a cell, flipped (odd) or not (even). Its two halves are Qₒ and Qₑ, the sums of e<sup>−π s m²/2</sup> over the odd and the even m ({{thrQ_halves}}). Jacobi's θ₃ obeys the modular S law θ₃(it) = t<sup>−1/2</sup> θ₃(i/t), which is Poisson summation ({{thA_S}}). On a cell's two halves it is the Hadamard transform: at the dual width 1/s the even half is proportional to Qₑ + Qₒ, and the odd half to Qₑ − Qₒ ({{cell_hadamard}}). So the odds r = Qₒ/Qₑ of a flipped cell go to (1 − r)/(1 + r) ({{kramers_wannier}}). That is Kramers and Wannier's duality between order and disorder, here the S law on one coordinate. Its fixed point is the width s = 1, with odds √2 − 1 and place 1/√2 ({{self_dual_odds}}, {{self_dual_place}}).</p>
  <p class="lede">Now weight each point by the parity sign of its coordinates. Over d coordinates the throat's mean parity is ((Qₑ − Qₒ)/(Qₑ + Qₒ))<sup>d</sup> ({{throat_signed}}), and that ratio at width s is the odds of a flipped cell at width 1/s ({{throat_parity_dual}}). So the parity forgets across d cells as e<sup>−δd</sup>, with δ(s) = log(Qₑ/Qₒ) at 1/s. <b>The gap at one width is the cost of one flip at the dual width.</b> A narrow throat sees a wide dual, where flips cost nothing, and its gap closes. A wide throat sees a narrow dual, where a flip is dear, and its gap opens. The two curves below are mirror images and cross at s = 1, at log(1 + √2) per cell ({{throat_self_dual}}). The cells are independent, so the correlation is exactly geometric and the gap is the strip. For a code, the same law is MacWilliams: a code's lattice throat at 1/s is its dual code's at s, and for self-dual codes it is self-dual (the section above).</p>
  <div class="controls"><label for="ds">s = e<sup>2a</sup> + e<sup>2b</sup></label> <input id="ds" type="range" min="-3" max="3" step="0.01" value="0.7"> <span id="dsv" class="mono"></span></div>
  <div class="two"><div class="chart"><div id="dualc"></div><div class="key"><span><svg viewBox="0 0 12 12"><rect width="12" height="12" rx="3" fill="var(--s1)"/></svg>gap at s, δ(s) = log(Qₑ/Qₒ) at 1/s</span><span><svg viewBox="0 0 12 12"><rect width="12" height="12" rx="3" fill="var(--s2)"/></svg>cost of a flip at s, log(Qₑ/Qₒ) at s</span></div><div class="cap">The horizontal axis is log s; the dashed line is the self-dual width s = 1</div></div><div class="card" id="dualf"></div></div>
  <p class="note">Qₑ and Qₒ are summed in the page over |m| ≤ 80; the curves are cut at 6. <b>This is not the Yang–Mills gap.</b> The cells are independent parities of one Gaussian lattice, a model in which the gap is exactly the dual flip cost. Whether non-commuting flips keep a gap at weak coupling is the fabric's open question. √2 − 1 is the fixed point of the same duality map as the square-lattice Ising model's e<sup>−2K<sub>c</sub></sup>; nothing here is a theorem about a spin lattice.</p>
</section>

<section id="fab-s">
  <h2>The duality on the fabric</h2>
  <p class="lede">On n coordinates bound by a code, the S law of the section above becomes MacWilliams' identity, here proved for every binary code ({{macwilliams}}). A code's throat sum at width 1/s is (s/2)<sup>n/2</sup>·|C| times its dual code's at width s ({{throat_code_duality}}). The Hamming code [7, 4] goes to the simplex code [7, 3], and the repetition code to the even-weight code. The E₈ code is its own dual, so its throat sum is self-dual ({{throat_e8_selfdual}}).</p>
  <p class="lede">The fabric's own code is the code of face words that close up at every link of the 4D lattice, the rule the cell defect uses on the faces. Over ℤ₂ a configuration of link flips gives each face the sum of its four edges. A face word closes up exactly when it is orthogonal to every link's flux, so the fabric's code is the dual code of ℤ₂ gauge theory ({{mem_faceCode_iff_incid}}). MacWilliams then makes the strong-coupling expansion exact. The gauge theory with face weights e<sup>±β</sup> is 2<sup>links</sup> cosh(β)<sup>faces</sup> times the sum over closed surfaces of tanh(β)<sup>area</sup> ({{gauge_surfaces}}, {{gauge_tanh}}). Every closed surface is, once, a word of cubes plus a combination of the six planes that wrap the torus. A cube is a link of the dual lattice, so the closed surfaces are the dual theory's flux sums over 't Hooft's six twists, at the dual coupling e<sup>−2β*</sup> = tanh β ({{surfaces_twists}}, {{wegner}}). That is Wegner's duality on the torus.</p>
  <p class="lede">The map between the couplings is the one the S law puts on a cell: tanh β = (1 − r)/(1 + r) at r = e<sup>−2β</sup> ({{dual_coupling}}). Read a throat of width s as a face weight, r = Qₒ/Qₑ. Then the width s is the coupling β(s) = ½ log(Qₑ/Qₒ), and the dual width 1/s is the dual coupling β* ({{throat_fabric}}). They meet at s = 1, at β = ½ log(1 + √2) ≈ 0.4407 ({{self_dual_coupling}}). That is where 4D ℤ₂ lattice gauge theory has its transition (first order: Creutz, Jacobs and Rebbi; known, not proved here). On the strong side the smallest closed surface, a cube's six faces, costs tanh⁶ β: the lowest defect, on the fabric's own lattice.</p>
  <div class="controls"><label for="fs">s = e<sup>2a</sup> + e<sup>2b</sup></label> <input id="fs" type="range" min="-2.5" max="2.5" step="0.01" value="-0.5"> <span id="fsv" class="mono"></span></div>
  <div class="card" id="fabf"></div>
  <div class="card" style="overflow-x:auto"><table class="n" id="fabt"></table></div>
  <p class="note">The duals are found in the page by testing every word against the code, and both sides are summed over the words. <b>The duality is abelian.</b> SU(2) has none, and the strip question for the real gap sits where this argument stops. In the Lean the dual side is a sum over cube words, the dual theory's flux patterns. Writing it over dual link configurations needs one more constant, and spelling out cubes as dual links would take a relabelling proof. Neither is proved here.</p>
</section>

<section id="cen-s">
  <h2>The duality of SU(2): electric flux is a trace</h2>
  <p class="lede">The fabric's ℤ₂ is its own dual; SU(2) is not. What SU(2) has is 't Hooft's duality between electric and magnetic flux. Twist the 4D torus by a class n ∈ H²(T⁴; ℤ₂) = ℤ₂⁶: in each plane where n is 1, multiply the faces of one sheet by −1 ({{twistedZ_eq_sigZ}}). The six planes split into the three space planes (12), (13), (23), the magnetic twist m<sub>s</sub>, and the three time planes (01), (02), (03), the temporal twist m<sub>t</sub>. Tom's thm:duality says that for every m<sub>s</sub> and every k ∈ ℤ₂³ the signed sum Z<sub>e</sub>[m<sub>s</sub>, k] = ∑<sub>m<sub>t</sub></sub> (−1)<sup>k·m<sub>t</sub></sup> Z[m<sub>s</sub>, m<sub>t</sub>] is ≥ 0. It is now proved for Wilson's SU(2) on (ℤ/L)⁴, for every L ≥ 2 and every β ≥ 0, with any axis taken as time ({{duality}}, {{dualityAll}}, with the symmetry {{twistedZ_symm}}).</p>
  <p class="lede">The reason is that the magnetic twist lives inside a slice of time. The transfer kernel with it in its slices is still e<sup>−βS₃/2</sup> · K · e<sup>−βS₃/2</sup>, which is a positive operator. The temporal twists are the three flips through the planes x₁ = 0, x₂ = 0 and x₃ = 0 of that slice: a twisted trace of the kernel is a twisted partition function ({{twAt_cm}}). The eight signs (−1)<sup>k·m<sub>t</sub></sup> project onto the joint eigenspace of the three flips with eigenvalues (−1)<sup>k<sub>i</sub></sup>, the states of electric flux k. So Z<sub>e</sub> is eight times the trace of T<sup>L</sup> on that eigenspace ({{leaf_eq_twisted}}, {{ze_eq_leaf}}), a sum of powers of eigenvalues ≥ 0 ({{ze_nonneg}}). <b>Magnetic flux twists the space of states; electric flux is one sector of it.</b></p>
  <div class="controls"><span>electric flux k through</span> <button class="btn" id="ck0" type="button">x₁ = 0</button><button class="btn" id="ck1" type="button">x₂ = 0</button><button class="btn" id="ck2" type="button">x₃ = 0</button></div>
  <div class="controls"><span>magnetic twist m<sub>s</sub> in</span> <button class="btn" id="cm0" type="button">(12)</button><button class="btn" id="cm1" type="button">(13)</button><button class="btn" id="cm2" type="button">(23)</button></div>
  <div class="two"><div class="chart"><div id="cenc"></div><div class="key"><span><svg viewBox="0 0 12 12"><rect width="12" height="12" rx="3" fill="var(--s1)"/></svg>soft, q(n) = 0</span><span><svg viewBox="0 0 12 12"><rect width="12" height="12" rx="3" fill="var(--s2)"/></svg>hard, q(n) = 1</span></div><div class="cap">The 64 twist classes: a row for each magnetic twist m<sub>s</sub>, a column for each temporal twist m<sub>t</sub>. The chosen row carries the eight signs of Z<sub>e</sub>[m<sub>s</sub>, k]. q(n) = n₀₁n₂₃ + n₀₂n₁₃ + n₀₃n₁₂</div></div><div class="card" id="cenf"></div></div>
  <p class="lede">The same 64 numbers appear in the character expansion. There the partition function is a sum over patterns of spins on the faces, and a pattern that contributes is a word of the fabric's code. Its flux through the six wrapped planes, its class in the code modulo cube words, is its magnetic class w ∈ ℤ₂⁶. Each twisted Z[n] is the sum over patterns signed by (−1)<sup>n·w</sup> ({{twisted_flux}}). So the 64 magnetic sectors are the Fourier transform of ℤ₂⁶ of the 64 twisted partition functions ({{sector_flux}}), the transform that gives MacWilliams and Wegner above. Z<sub>e</sub>[m<sub>s</sub>, k] is then the weight of the patterns whose flux through the time planes is k, each signed by (−1) to the power of m<sub>s</sub> against their flux through the space planes ({{ze_flux}}). These signed sums are ≥ 0 ({{flux_sector_nonneg}}). Nothing in the expansion shows this, because an amplitude has no sign and m<sub>s</sub> signs the terms; the positivity is the operator's. With one plane the tree had this already, by a translation of the lattice rather than the expansion: the class 0 is the box ({{boxZ_eq_twistedZ}}), the class (01) is the twisted seam ({{seamZ_eq_twistedZ}}), and the box's electric flux through x₁ = 0 is (Z[0] − Z[(01)])/2 ({{fluxZ_eq_fourier}}). The expansion starts from the face-by-face form of the twisted torus ({{twistedZ_eq_wordZ}}).</p>
  <p class="lede">The colours of the grid order the averages. Z̄<sub>soft</sub> and Z̄<sub>hard</sub> are Tom's averages of Z[n]/Z[0] over the 35 soft and the 28 hard classes. The cup square is ym_gap's 't Hooft form κ ({{kappa_eq_q}}), and 28 = 7 · 4: four hard classes over each point of the coarse plaquette's Fano plane ({{hard_eq_seven_times_four}}). The duality and the S₄ symmetry give <b>Z̄<sub>hard</sub> ≤ Z̄<sub>soft</sub></b> for every spectrum that has them ({{zHard_le_zSoft}}), so for the SU(2) torus at every β ≥ 0 ({{twisted_hard_le_soft}}). Eight of the 64 sums Z<sub>e</sub> ≥ 0, with integer multipliers, add up to it orbit by orbit over the eleven orbits (the graphs on four vertices). At β = 0 every Z[n] is 1 and the two averages are equal, so the bound cannot be improved. In a row the cup square is a character of the temporal twist, q(m<sub>t</sub>, m<sub>s</sub>) = m̃<sub>s</sub> · m<sub>t</sub>, where m̃<sub>s</sub> is the magnetic twist read through the complementary axes. So summing every class with the sign (−1)<sup>q</sup> picks the electric sector k = m̃<sub>s</sub> in each row: ∑<sub>n</sub> (−1)<sup>q(n)</sup> Z[n] = ∑<sub>m<sub>s</sub></sub> Z<sub>e</sub>[m<sub>s</sub>, m̃<sub>s</sub>] ≥ 0 ({{witten}}, {{witten_nonneg}}). The sign (−1)<sup>q</sup> is the one a turn of the θ angle by 2π puts on a class, and the electric flux it selects is shifted by the magnetic flux. That is Witten's effect; this reading of the identity is physics, not proved here.</p>
  <p class="note">The grid is the bookkeeping of the theorem, not values of Z: no twisted partition function of SU(2) is computed in this page. The colours are the cup square q, which separates what the classes cost at weak coupling: −log Z[n]/β → 0 exactly when q(n) = 0 ({{soft_iff_free_energy}}). The two crossed units (01) + (23), a hard class, cost at least (π² − ε)β on every large enough torus ({{clog_rate}}). With m<sub>s</sub> = 0 the row is all soft. With m<sub>s</sub> ≠ 0, q is a nonzero linear form in m<sub>t</sub>, so four of the eight classes in the row are hard. The duality is positivity in the three time directions for each m<sub>s</sub>. Positivity of the transform over all six at once is not implied, and is not proved; see below.</p>
</section>

<section id="sha-s">
  <h2>The two shadows of the seed</h2>
  <p class="lede">This shape is a shadow. The cubic seed's shadows along (100) and (111) are the square and the hexagonal lattices. Their shells factor over primes, and the seed's do not ({{cube_breaks}}, {{square_keeps}}, {{hex_keeps}}). Each shadow carries its own cells. On the square they have two colours: a coordinate even or odd, the throat's cells above. On the hexagon they have three: the colours of an A₂ layer.</p>
  <div class="controls"><button class="btn on" id="sv1" type="button">look down (100)</button><button class="btn" id="sv3" type="button">look down (111)</button><button class="btn" id="sv0" type="button">a generic direction</button></div>
  <div class="two"><div class="chart"><div id="seedc" style="touch-action:none;cursor:grab;user-select:none"></div><div class="cap" id="seedcap">The cubic seed, 5 × 5 × 5 points, coloured by the cells of the shadow it casts. It turns to the direction chosen; drag to turn it yourself.</div></div><div class="chart"><div id="shadc"></div><div class="cap" id="shadcap"></div></div></div>
  <div class="card" style="overflow-x:auto"><table class="n" id="shellt"></table></div>
  <p class="lede">On both, the modular flip t ↦ 1/t is the Fourier transform of ℤ/q, with q the number of colours ({{fourier_two}}, {{fourier_three}}, {{two_shadows}}). On the hexagon this was proved first, from Poisson summation along and across the rows of a layer ({{flip_zero}}, {{flip_one}}). So the odds r of a colour against none go to (1 − r)/(1 + (q − 1)r): (1 − r)/(1 + r) on the square ({{kramers_wannier}}) and (1 − r)/(1 + 2r) on the hexagon ({{ratio_flip}}). For every q > 1, the odds that equal their image are exactly 1/(1 + √q) ({{potts_fixed}}): √2 − 1 on the square ({{self_dual_odds}}) and (√3 − 1)/2 on the hexagon ({{balanced_share}}). 1 + √q is the self-dual point of the q-state Potts model, Ising at q = 2, so the two shadows are the Potts family at q = 2 and 3. Each shadow also brings its own arithmetic: the prime gases in its shells, and the codes the flip does not see, E₈'s and Golay's on the square and the tetracode and the ternary Golay code on the hexagon.</p>
  <div class="controls"><label for="st">width t</label> <input id="st" type="range" min="-2" max="2" step="0.01" value="-0.4"> <span id="stv" class="mono"></span></div>
  <div class="two"><div class="chart"><div id="shac"></div><div class="key"><span><svg viewBox="0 0 12 12"><rect width="12" height="12" rx="3" fill="var(--s1)"/></svg>square, q = 2: (1 − r)/(1 + r)</span><span><svg viewBox="0 0 12 12"><rect width="12" height="12" rx="3" fill="var(--s2)"/></svg>hexagon, q = 3: (1 − r)/(1 + 2r)</span></div><div class="cap">Horizontal: the odds at t. Vertical: at 1/t. The dashed diagonal meets each curve at 1/(1 + √q); the large dots are the two shadows' odds at the chosen width</div></div><div class="card" id="shaf"></div></div>
  <p class="note">The square's odds are Qₒ/Qₑ, summed over |m| ≤ 80. The hexagon's are share₁/share₀, the sums of e<sup>−(2π/3) t (a² + ab + b²)</sup> over the points of colour (a − b) mod 3 with |a|, |b| ≤ 24. The seed itself, whose shells do not factor, is not covered: nothing here says what the flip does on the cube. The two widths are separate variables, set equal here only to draw them together. The Potts reading is the reading of a number the theorem fixes.</p>
</section>

<section id="par-s">
  <h2>Two parities, and the dual twistors</h2>
  <p class="lede">The paper has two parities (arXiv:1704.05069, §11). The first re-signs the vectors, Z<sub>a</sub> ↦ (−1)<sup>a</sup> Z<sub>a</sub>: with Y held fixed, a point with k flips becomes one with n − 4 − k ({{resign_flips_four}}). The second replaces each Z<sub>a</sub> by W<sub>a</sub>, the plane through Z<sub>a−1</sub>, Z<sub>a</sub>, Z<sub>a+1</sub> seen through Y. A bracket of four W's is a product of three brackets of Z's ({{parity_bracket}}), so the W's are positive data again ({{amplituhedron_W_pos}}). Their first row is the row ⟨Y Z₀ Z<sub>j+1</sub> Z<sub>j+2</sub> Z<sub>j+3</sub>⟩ times two constants ({{twistW_seq}}, {{amplituhedron_W_flips}}).</p>
  <p class="lede">The paper says that this row changes sign exactly k times; it is their (11.2). It is a theorem at every point of the amplituhedron where no term of the row is zero ({{consecutiveFlips}}). So the dual twistors flip k times too ({{amplituhedron_W_flips_k'}}): the osculating planes of the curve, seen through Y, wind as often as the curve.</p>
  <p class="lede">The paper argues by drawing the rows ⟨0 a b b+1⟩ and ⟨0 a b+1 b+2⟩ one above the other. The coefficient of their 2 × 2 blocks contains ⟨0 b+1 a a+1⟩, which is not a boundary and can change sign ({{row_coefficient_changes_sign}}). The proof here goes between the same two rows through the row ⟨b b+1 b+2 a⟩, which shares two neighbours with each. Both coefficients are then a term of the sequence times a boundary ({{plucker_left}}, {{plucker_right}}), so the two-row lemma applies ({{two_rows}}). Let R<sub>b</sub> be the number of flips of the row ⟨0 a b b+1⟩. Then R<sub>b</sub> − R<sub>b+1</sub> is 1 exactly where the sequence flips ({{rowR_step}}). Adding over b, the sequence has as many flips as the first row ⟨0 1 2 a⟩, which has k ({{flips_four}}, {{consecutive_of_twistors}}). The comparisons need every bracket to be nonzero, and such points are dense ({{dense_generic}}).</p>
  <div class="controls"><button class="btn on" id="pk1" type="button">k = 1</button><button class="btn" id="pk2" type="button">k = 2</button><button class="btn" id="pk3" type="button">k = 3</button><button class="btn" id="pnew" type="button">another point</button><button class="btn" id="pex" type="button">the paper's step fails here</button></div>
  <div class="card" style="overflow-x:auto"><table class="n" id="part"></table></div>
  <div class="card" id="parf"></div>
  <p class="note">Ten vectors on the moment curve and a random C with every maximal minor positive. Row b gives the signs of ⟨Y Z₀ Z<sub>a</sub> Z<sub>b</sub> Z<sub>b+1</sub>⟩ for a = b + 2, …, 9; the last row gives the sequence ⟨Y Z₀ Z<sub>j+1</sub> Z<sub>j+2</sub> Z<sub>j+3</sub>⟩ under a = j + 3. The last button loads the point of {{row_coefficient_changes_sign}}: eight vectors, k = 1, Y = Z₁ + Z₆. There some brackets vanish (shown 0), so the step-by-step count is not defined, and the proof works at generic points nearby. The numbers are computed in this page; the theorem is the Lean.</p>
</section>

<section id="one-s">
  <h2>One transform, and where the tree had it</h2>
  <p class="lede">The dualities on this page are one transform seen in different places. It is the Fourier transform of ℤ/q. On ℤ/2 it is the Hadamard gate of OpenAI's tensor code. On the throat's cells it is the S law of θ₃, which is Villain's τ ↔ 1/τ. On codes it is MacWilliams, and on the fabric it is Wegner's duality. Searched by the objects themselves (formulas, types, numbers), nearly every result of these sections was already in the tree, derived another way. Where both sides compile together they are joined in Lean.</p>
  <div class="card" style="overflow-x:auto"><table class="n">
    <tr><th>on this page</th><th>already in the build, joined</th><th>in ym_gap (another Lean pin)</th></tr>
    <tr><td>MacWilliams ({{macwilliams}})</td><td>the code transform of the toric code: its sign is the tensor character ({{sg2_dot_eq_codeOn}}), its dual code is the orthogonal code ({{dualSum_eq_perp}}), and the transform sends a code to it ({{walshOn_indicator}})</td><td><span class="mono">Z2Poisson.poisson</span>, <span class="mono">FlatCode</span></td></tr>
    <tr><td>the throat over the E₈ code ({{throat_e8}})</td><td>the theta function of E₈, four coloured crystals ({{crystals_are_E8}}); with Jacobi's duplication ({{theta3_sq}}, {{theta2_sq}}) the crystals' sum is the Hamming enumerator of the two halves ({{fourSum_cells}}), so the throat is K⁸ θ<sub>E₈</sub>(i(e<sup>2a</sup> + e<sup>2b</sup>)) ({{throat_e8_theta}})</td><td>—</td></tr>
    <tr><td>Kramers–Wannier on the cells ({{kramers_wannier}})</td><td>—</td><td><span class="mono">ZNDuality.villain_dual</span>, <span class="mono">WilsonVillain.villain_two_dual</span></td></tr>
    <tr><td>Wegner on the fabric ({{wegner}}, {{self_dual_coupling}})</td><td>—</td><td>Yamaguchi's Theorem 2 on the ℤ/2 four-torus, <span class="mono">ZNDuality.duality_two_torus</span>, <span class="mono">wilson_two_selfDual</span>; <span class="mono">Z2Vacua</span></td></tr>
    <tr><td>the two shadows' 1/(1 + √q) ({{potts_fixed}})</td><td>—</td><td>the self-dual weight w<sub>P</sub> = 1 + √N δ₀, <span class="mono">ZNDuality.F_wP</span>; <span class="mono">DiagonalBisector.selfDual_three</span></td></tr>
    <tr><td>the seam and the box's electric flux of SU(2)</td><td>the tree's own, by a translation ({{seamZ_eq_twistedZ}}, {{fluxZ_eq_fourier}}); the copies are deleted</td><td>the duality at m<sub>s</sub> = 0, <span class="mono">JointFlux.joint_nonneg</span></td></tr>
    <tr><td>the Golay code's Lagrangian of 𝔽₂⁴⁸</td><td>its symplectic form is the polar form of the hyperbolic quadratic form ({{bf_hyp}}), and the Lagrangian is totally singular ({{golay_totally_singular}}), the object WittSixteen finds for an even unimodular lattice ({{exists_lagrangian_two}})</td><td>—</td></tr>
  </table></div>
  <p class="note">Two results here are new: SU(2)'s duality with the magnetic twist in the slices ({{duality}}), and hard ≤ soft ({{twisted_hard_le_soft}}). Those in the ym_gap column are on another pin and are not in this build, so they are named, not linked.</p>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>The form of the amplituhedron.</b> The polygon is done, and so is the physical case m = 4 for a line (k = 1): the form is a sum over the ways of cutting, equal to a sum over the outer facets ({{bcfw_eq}}), and it is positive at every point built from positive weights on the moment curve, off the places where a cut's own pole sits ({{canonical4_pos}}). For planes (k ≥ 2) the form is not defined in the tree.</li>
    <li><b>Loops.</b> The shape with one loop and k = 0 is the definition above with k = 2 and m = 2, and with four particles each loop is a point of space-time: both are on <a href="arkanihamed.html#loop-s">Arkani-Hamed's page</a>. The forms with loops are not in the tree.</li>
    <li><b>The link to the theory.</b> That the form is the amplitude of N = 4 Yang–Mills is a statement of physics with a large literature. No part of it is in Lean here.</li>
    <li><b>From the cosmohedron to the wavefunction.</b> The two halves are proved separately: the shape with its faces, and the wavefunction with its residue. The authors read the first off the second by a recipe that gives each face two poles and keeps the terms with simple poles; it is not the shape's own form. The recipe is not in the tree.</li>
    <li><b>Positivity in all six directions.</b> The duality above is positivity of the transform over the three time planes, for each magnetic twist. Tom's lock (thm:lock) uses positivity of the transform over all six planes (DZ ≥ 0, thm:loop). Seth's counterexample <span class="mono">LockCounterexample.lean</span> (his branch, in intake) shows that the three-direction positivity and the S₄ symmetry do not give it: the spectrum 1<sub>q=0</sub> has both and fails it. For the real SU(2) torus it is not proved.</li>
    <li><b>A claimed proof elsewhere.</b> A proof that the m = 4 amplituhedron is a positive geometry was posted on 24 December 2026 with a Lean library (<a href="https://doi.org/10.5281/zenodo.25606793">Henry</a>). We compiled the library. Its main theorem takes the paper's chief steps as hypotheses, and as stated it can be instantiated for any true proposition
      ({{exists_foundations_iff}}). So the library does not settle the question, and we do not use it. This says nothing about the paper's own argument.</li>
  </ul>
  <p class="lede">Underneath all of this are the relations among the determinants of a table, the Grassmann–Plücker relations. The tree has them over any commutative ring ({{grassmannPlucker}}).</p>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the amplituhedron page (scripts/amplituhedronview.py)
const num = x => x.toLocaleString('en-US'), choose = (n, k) => { let r = 1; for (let i = 0; i < k; i++) r = r * (n - i) / (i + 1); return Math.round(r); };
function det(M){ const A = M.map(r => r.slice()), n = A.length; let d = 1; for (let i = 0; i < n; i++){ let p = i; for (let r = i + 1; r < n; r++) if (Math.abs(A[r][i]) > Math.abs(A[p][i])) p = r; if (A[p][i] === 0) return 0; if (p !== i){ [A[p], A[i]] = [A[i], A[p]]; d = -d; } d *= A[i][i]; for (let r = i + 1; r < n; r++){ const f = A[r][i] / A[i][i]; for (let c = i; c < n; c++) A[r][c] -= f * A[i][c]; } } return d; }

// ---- brackets ⟨Y Zᵢ Zᵢ₊₁ Zⱼ Zⱼ₊₁⟩ at k = 2, m = 4, n = 8: Z on the moment curve (momentCurve), Y = C·Z, the four vectors below Y (bracketFour)
let POSC = true; const Z8 = Array.from({length: 8}, (_, a) => Array.from({length: 6}, (_, i) => (a / 4) ** i));
function sampleC(pos){ if (!pos) return [0, 1].map(() => Array.from({length: 8}, () => 2 * Math.random() - 1)); const t = Array.from({length: 8}, Math.random).sort((a, b) => a - b), w = t.map(() => .2 + Math.random()); return [w, w.map((x, i) => x * t[i])]; }
function brackets(C){ const Y = C.map(r => Z8[0].map((_, j) => r.reduce((s, c, a) => s + c * Z8[a][j], 0))), out = []; for (let i = 0; i < 6; i++) for (let j = i + 2; j < 7; j++) out.push([i + 1, j + 1, det([...Y, Z8[i], Z8[i + 1], Z8[j], Z8[j + 1]])]); return out; }
function drawBrk(){ $('cp').classList.toggle('on', POSC); $('ca').classList.toggle('on', !POSC); const b = brackets(sampleC(POSC)); let ok = 0; const T = 2000; for (let t = 0; t < T; t++) if (brackets(sampleC(POSC)).every(x => x[2] > 0)) ok++; const cell = (i, j) => { const x = b.find(q => q[0] === i && q[1] === j); return x ? `<td style="color:${x[2] > 0 ? 'var(--s1)' : 'var(--s2)'}">${x[2] > 0 ? '+' : '−'}${Math.abs(x[2]).toPrecision(2)}</td>` : '<td class="no">·</td>'; };
  $('brk').innerHTML = `<table class="n"><tr><th>i \\ j</th>${[3, 4, 5, 6, 7].map(j => `<th>${j}</th>`).join('')}</tr>${[1, 2, 3, 4, 5].map(i => `<tr><td>${i}</td>${[3, 4, 5, 6, 7].map(j => cell(i, j)).join('')}</tr>`).join('')}</table><p class="note" style="margin:10px 0 0">One random C. Of ${num(T)} more, ${ok === T ? 'all' : num(ok)} had every bracket positive.</p>`; $('brk').dataset.ok = ok; }
$('cp').addEventListener('click', () => { POSC = true; drawBrk(); }); $('ca').addEventListener('click', () => { POSC = false; drawBrk(); }); $('cr').addEventListener('click', drawBrk);

// ---- the hexagon: triForm = ⟨abc⟩²/(⟨Yab⟩⟨Ybc⟩⟨Yca⟩), summed over a triangulation (Tri.form)
const HX = [-2.7, -1.75, -.7, .3, 1.35, 2.4].map(t => [1, Math.cos(t), Math.sin(t)]), br = (a, b, c) => det([a, b, c]), triF = (Y, a, b, c) => br(a, b, c) ** 2 / (br(Y, a, b) * br(Y, b, c) * br(Y, c, a));
function tris(i, j){ if (j - i < 2) return [[]]; const r = []; for (let k = i + 1; k < j; k++) for (const a of tris(i, k)) for (const b of tris(k, j)) r.push([[i, k, j], ...a, ...b]); return r; } const TR = tris(0, 5); let TI = 0, YP = [1, -.29, .02];
function drawPoly(){ const S = 380, k = 165, X = p => S / 2 + k * p[1], Yy = p => S / 2 - k * p[2], T = TR[TI], F = T.map(t => triF(YP, ...t.map(i => HX[i]))), tot = F.reduce((a, b) => a + b, 0), all = TR.map(q => q.reduce((s, t) => s + triF(YP, ...t.map(i => HX[i])), 0)), spread = Math.max(...all) - Math.min(...all), col = ['--s1', '--s2', '--s3', '--muted'];
  $('poly').innerHTML = `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="a hexagon cut into triangles">${T.map((t, i) => `<path d="M${t.map(v => X(HX[v]).toFixed(1) + ',' + Yy(HX[v]).toFixed(1)).join('L')}Z" fill="var(${col[i]})" fill-opacity=".16" stroke="var(${col[i]})" stroke-width="1.6"/>`).join('')}${HX.map((p, i) => `<circle cx="${X(p)}" cy="${Yy(p)}" r="4" fill="var(--ink)"/><text x="${S / 2 + k * 1.1 * p[1]}" y="${S / 2 - k * 1.1 * p[2] + 4}" text-anchor="middle" font-size="13" fill="var(--muted)">${i + 1}</text>`).join('')}<circle cx="${X(YP)}" cy="${Yy(YP)}" r="8" fill="var(--panel)" stroke="var(--ink)" stroke-width="2.4"/><text x="${X(YP) + 13}" y="${Yy(YP) + 4}" font-size="13" fill="var(--ink)">Y</text></svg>`;
  $('ptn').textContent = `${TI + 1} of ${TR.length}`; $('polyf').dataset.spread = spread / Math.abs(tot); $('polyf').innerHTML = `<table class="n"><tr><th>triangle</th><th>its term at Y</th></tr>${T.map((t, i) => `<tr><td><span style="color:var(${col[i]})">■</span> ${t.map(v => v + 1).join(' ')}</td><td>${F[i].toFixed(4)}</td></tr>`).join('')}<tr><td><b>sum</b></td><td><b>${tot.toFixed(4)}</b></td></tr></table><p class="note" style="margin:10px 0 0">All 14 triangulations give this sum here${spread / Math.abs(tot) < 1e-7 ? '' : ', up to rounding'}. Bring Y close to a diagonal: two terms grow without bound with opposite signs, and the sum stays put. Bring it close to a side and the sum grows too.</p>`; }
$('pt').addEventListener('click', () => { TI = (TI + 1) % TR.length; drawPoly(); });
{ const el = $('poly'), mv = e => { const r = el.querySelector('svg').getBoundingClientRect(), x = ((e.clientX - r.left) / r.width * 380 - 190) / 165, y = -((e.clientY - r.top) / r.height * 380 - 190) / 165, P = [1, x, y]; if (HX.every((p, i) => br(P, p, HX[(i + 1) % 6]) > .02)){ YP = P; drawPoly(); } }; let dn = false; el.addEventListener('pointerdown', e => { dn = true; mv(e); }); addEventListener('pointermove', e => { if (dn) mv(e); }); addEventListener('pointerup', () => { dn = false; }); }

// ---- the wavefunction: a site is a number, a graft is [y, S, T] (Diagram)
const en = G => typeof G === 'number' ? G : en(G[1]) + en(G[2]), sh = (z, G) => typeof G === 'number' ? G + z : [G[0], sh(z, G[1]), G[2]], cuts = G => typeof G === 'number' ? [] : [[sh(G[0], G[1]), sh(G[0], G[2])], ...cuts(G[1]).map(([a, b]) => [[G[0], a, G[2]], b]), ...cuts(G[2]).map(([a, b]) => [[G[0], G[1], a], b])], psi = G => typeof G === 'number' ? 1 / G : cuts(G).reduce((s, [a, b]) => s + psi(a) * psi(b), 0) / en(G), amp = G => typeof G === 'number' ? 1 : amp(G[1]) * amp(G[2]) / (G[0] ** 2 - en(G[2]) ** 2);
function drawWave(){ const x2 = +$('w2').value, x3 = +$('w3').value, G = [2, -x2 - x3, [1.5, x2, x3]], A = amp(G), pts = []; $('w2v').textContent = x2.toFixed(2); $('w3v').textContent = x3.toFixed(2); for (let i = 0; i <= 200; i++){ const s = -.9 + 3.9 * i / 200; if (Math.abs(s) > 1e-9){ const v = s * psi(sh(s, G)); if (Math.abs(v) < 3) pts.push([s, v]); } }
  plot($('wave'), {aria: 'total energy times the wavefunction', x: {min: -1, max: 3, label: 'total energy E'}, y: {min: 0, max: Math.max(.3, Math.ceil(A * 2.2 * 10) / 10), label: 'E · Ψ'}, series: [{pts, line: true, r: 0, color: 'var(--s1)'}, {pts: [[0, A, `amplitude ${A.toFixed(5)}`]], r: 6, color: 'var(--s2)'}]});
  const near = [.1, .01, .001].map(s => [s, s * psi(sh(s, G))]); $('wavef').dataset.err = Math.abs(1e-6 * psi(sh(1e-6, G)) - A); $('wavef').innerHTML = `<table class="n"><tr><th>total energy E</th><th>E · Ψ</th></tr>${near.map(([s, v]) => `<tr><td>${s}</td><td>${v.toFixed(6)}</td></tr>`).join('')}<tr><td><b>the amplitude</b></td><td><b>${A.toFixed(6)}</b></td></tr></table><p class="note" style="margin:10px 0 0">The amplitude is 1/(2² − (${(x2 + x3).toFixed(2)})²) · 1/(1.5² − (${x3.toFixed(2)})²). The wavefunction of this diagram is a sum over 2 nestings, one for each order of cutting.</p>`; }
['w2', 'w3'].forEach(i => $(i).addEventListener('input', drawWave));

// ---- the cosmohedron of the hexagon (n = 4), from its inequalities: Σ_{c∈A} X_c ≥ −ε Σ_P b(P) on Σ x = 10
const NN = 4, DG = []; for (let r = 0; r < NN + 2; r++) for (let s = r + 2; s < NN + 2; s++) if (!(r === 0 && s === NN + 1)) DG.push([r, s]); const crosses = (c, d) => c[0] < d[0] && d[0] < c[1] && c[1] < d[1], SUBS = []; for (let m = 1; m < 1 << DG.length; m++){ const A = DG.filter((_, i) => m >> i & 1); if (A.length < NN && A.every((c, i) => A.every((d, j) => i === j || !crosses(c, d)))) SUBS.push(A); }
// the polygons of a subdivision: the one under each chord and the one under the base (cell, cells); b(P) = t(n − t) with t = |P| − 2 (bfun)
const cellsOf = A => [[0, NN + 1], ...A].map(c => { const v = []; for (let i = c[0]; i <= c[1]; i++) if (!A.some(d => !(d[0] === c[0] && d[1] === c[1]) && d[0] >= c[0] && d[1] <= c[1] && d[0] < i && i < d[1])) v.push(i); return v; }), bf = P => (P.length - 2) * (NN - P.length + 2);
const INEQ = SUBS.map(A => ({A, a: [1, 2, 3, 4].map(v => A.filter(c => c[0] < v && v < c[1]).length), b: A.reduce((s, c) => s + choose(c[1] - c[0], 2), 0), t: cellsOf(A).reduce((s, P) => s + bf(P), 0)})), BAS = [[1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]].map(v => v.map(x => x / 2)), dt = (u, v) => u.reduce((s, x, i) => s + x * v[i], 0);
const PL = INEQ.map(q => { const c = q.a.reduce((s, x) => s + x, 0) / 4; return {n: BAS.map(e => dt(e, q.a)), c}; });
function hull(eps){ const h = INEQ.map((q, i) => q.b - eps * q.t - PL[i].c * 10), V = [], key = new Map(); for (let i = 0; i < PL.length; i++) for (let j = 0; j < i; j++) for (let k = 0; k < j; k++){ const M = [PL[i].n, PL[j].n, PL[k].n], D = det(M); if (Math.abs(D) < 1e-9) continue; const R = [h[i], h[j], h[k]], x = [0, 1, 2].map(c => det(M.map((r, l) => r.map((v, m) => m === c ? R[l] : v))) / D); let ok = true; const T = []; for (let l = 0; l < PL.length && ok; l++){ const s = dt(PL[l].n, x) - h[l]; if (s < -1e-9) ok = false; else if (s < 1e-8) T.push(l); } if (ok && !key.has(T.join())){ key.set(T.join(), V.length); V.push({x, T}); } }
  const F = PL.map((p, i) => { const vs = V.filter(v => v.T.includes(i)); if (vs.length < 3) return null; const c = [0, 1, 2].map(k => vs.reduce((s, v) => s + v.x[k], 0) / vs.length), l = Math.hypot(...p.n), nn = p.n.map(x => -x / l), u0 = vs[0].x.map((x, k) => x - c[k]), ul = Math.hypot(...u0), u = u0.map(x => x / ul), w = [nn[1] * u[2] - nn[2] * u[1], nn[2] * u[0] - nn[0] * u[2], nn[0] * u[1] - nn[1] * u[0]]; vs.sort((a, b) => { const g = q => Math.atan2(dt(q.x.map((x, k) => x - c[k]), w), dt(q.x.map((x, k) => x - c[k]), u)); return g(a) - g(b); }); return {i, vs, n: nn}; }).filter(Boolean);
  return {V, F, E: F.reduce((s, f) => s + f.vs.length, 0) / 2, type: [...key.keys()].sort().join('|')}; }
const REF = hull(1e-4).type; let ROT = [[.8, .1, .6], [-.35, .88, .32], [-.49, -.46, .74]], H = null, HOV = -1; { const g = (a, b) => { const l = dt(a, b); return a.map((x, i) => x - l * b[i]); }, u = a => { const l = Math.hypot(...a); return a.map(x => x / l); }; ROT[0] = u(ROT[0]); ROT[1] = u(g(ROT[1], ROT[0])); ROT[2] = [ROT[0][1] * ROT[1][2] - ROT[0][2] * ROT[1][1], ROT[0][2] * ROT[1][0] - ROT[0][0] * ROT[1][2], ROT[0][0] * ROT[1][1] - ROT[0][1] * ROT[1][0]]; }
function hexa(A){ const p = i => { const a = Math.PI / 2 + Math.PI / 6 - i * Math.PI / 3; return [80 + 60 * Math.cos(a), 76 - 60 * Math.sin(a)]; }; return `<svg viewBox="0 0 160 152" style="max-width:190px;display:block;margin:0 auto" role="img" aria-label="a hexagon and its cut"><path d="M${[0, 1, 2, 3, 4, 5].map(i => p(i).map(x => x.toFixed(1)).join(',')).join('L')}Z" fill="none" stroke="var(--ink)" stroke-width="2"/>${A.map(c => `<path d="M${p(c[0]).map(x => x.toFixed(1)).join(',')}L${p(c[1]).map(x => x.toFixed(1)).join(',')}" stroke="var(--${['s1', 's2', 's3'][A.length - 1]})" stroke-width="2.6"/>`).join('')}</svg>`; }
const MID = [0, 1, 2].map(k => { const V = hull(0).V; return V.reduce((s, v) => s + v.x[k], 0) / V.length; }), RAD = Math.max(...hull(.15).V.map(v => Math.hypot(...v.x.map((x, k) => x - MID[k]))));
function paint(){ const S = 440, k = 235 / RAD, P = x => ROT.map(r => dt(r, x.map((v, i) => v - MID[i]))); let s = ''; H.F.map(f => ({f, z: dt(ROT[2], f.n)})).filter(o => o.z > 1e-6).forEach(({f, z}) => { const A = INEQ[f.i].A; s += `<path data-f="${f.i}" d="M${f.vs.map(v => { const q = P(v.x); return (S / 2 + k * q[0]).toFixed(1) + ',' + (S / 2 - k * q[1]).toFixed(1); }).join('L')}Z" fill="var(--${['s1', 's2', 's3'][A.length - 1]})" fill-opacity="${HOV === f.i ? 1 : (.3 + .55 * z).toFixed(2)}" stroke="var(--panel)" stroke-width="1.6"/>`; }); $('cosmo').innerHTML = `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="the cosmohedron of the hexagon">${s}</svg>`; }
function drawCos(){ const e = +$('eps').value; $('epsv').textContent = e.toFixed(3); H = hull(e); HOV = -1; paint(); info(); }
function info(){ const e = +$('eps').value, h = HOV >= 0 ? INEQ[HOV].A : null; $('cosmof').dataset.v = [H.V.length, H.E, H.F.length, H.type === REF].join(); $('cosmof').innerHTML = `<div class="kv"><span>corners</span><b>${H.V.length}</b><span>edges</span><b>${H.E}</b><span>faces</span><b>${H.F.length}</b><span>corners − edges + faces</span><b>${H.V.length - H.E + H.F.length}</b></div><p class="note" style="margin:10px 0">${e === 0 ? 'The associahedron: 14 corners, one for each way to cut the hexagon into triangles, and 9 faces, one for each diagonal.' : `One face for each of the 44 ways to cut the hexagon.${H.type === REF ? ' The faces meet as they do at ε = 0.0001.' : ''} Each corner is a complete nesting. Of the 14 triangulations, 12 have 5 nestings and 2 have 6: 12 · 5 + 2 · 6 = 72.`}</p>${h ? hexa(h) + `<p class="note" style="text-align:center;margin:4px 0 0">cut along ${h.map(c => `${c[0] + 1}–${c[1] + 1}`).join(', ')}</p>` : ''}`; }
$('eps').addEventListener('input', drawCos);
{ const el = $('cosmo'); let d = null; el.addEventListener('pointerdown', e => { d = [e.clientX, e.clientY]; e.preventDefault(); }); addEventListener('pointerup', () => { d = null; }); addEventListener('pointermove', e => { if (d){ const a = (e.clientX - d[0]) * .01, b = (e.clientY - d[1]) * .01; d = [e.clientX, e.clientY]; const [x, y, z] = ROT, x1 = x.map((v, i) => v * Math.cos(a) + z[i] * Math.sin(a)), z1 = z.map((v, i) => v * Math.cos(a) - x[i] * Math.sin(a)); ROT = [x1, y.map((v, i) => v * Math.cos(b) - z1[i] * Math.sin(b)), z1.map((v, i) => v * Math.cos(b) + y[i] * Math.sin(b))]; paint(); return; } const f = e.target.closest && e.target.closest('[data-f]'), n = f ? +f.dataset.f : -1; if (n !== HOV && el.contains(e.target)){ HOV = n; paint(); info(); } }); }

// ---- faces of the associahedron of the (n + 3)-gon by dimension, by listing the cuts; and the integral, exact for a trigonometric polynomial on 64 nodes
function fvec(N){ const D = []; for (let r = 0; r < N; r++) for (let s = r + 2; s < N; s++) if (!(r === 0 && s === N - 1)) D.push([r, s]); const f = new Array(N - 2).fill(0); const go = (i, A) => { f[N - 3 - A.length]++; for (let j = i; j < D.length; j++) if (A.every(c => !crosses(c, D[j]) && !crosses(D[j], c))) go(j + 1, [...A, D[j]]); }; go(0, []); return f; }
const FV = [1, 2, 3, 4, 5].map(n => fvec(n + 3)), mom = (q, n) => { let s = 0; for (let i = 0; i < 64; i++){ const t = 2 * Math.PI * i / 64; s += (q + 1 - 2 * Math.sqrt(q) * Math.cos(t)) ** n * 2 * Math.sin(t) ** 2; } return s / 64; };
function drawAss(){ const q = +$('aq').value; $('aqv').textContent = q; let bad = 0; $('asst').innerHTML = '<tr><th>polygon</th><th>faces of dimension 0, 1, 2, …</th><th>sum of (q − 1)<sup>dim</sup></th><th>the integral</th></tr>' + FV.map((f, i) => { const n = i + 1, a = f.reduce((s, c, d) => s + c * (q - 1) ** d, 0), b = mom(q, n); if (Math.abs(a - b) > 1e-6 * (1 + Math.abs(a))) bad++; return `<tr><td>${n + 3} sides</td><td>${f.join(', ')}</td><td>${num(+a.toFixed(3))}</td><td>${num(+b.toFixed(3))}</td></tr>`; }).join(''); $('asst').dataset.bad = bad; }
$('aq').addEventListener('input', drawAss);
drawBrk(); drawPoly(); drawWave(); drawCos(); drawAss();

// ---- codes (scripts/amplituhedronview.py): words as bit masks, coordinate j is bit j; generators copied from CodeLadder.lean (hamGen, golayGen)
const HAMG = [[1,1,1,1,1,1,1,1],[0,1,0,1,0,1,0,1],[0,0,1,1,0,0,1,1],[0,0,0,0,1,1,1,1]];
const GOLG = [[1,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,1,0,0,0,1,1],[0,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,0,0,1,0,0,1,0],[0,0,1,0,0,0,0,0,0,0,0,0,1,1,0,1,0,0,1,0,1,0,1,1],
  [0,0,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0,1,1,1,0,1,1,0],[0,0,0,0,1,0,0,0,0,0,0,0,1,1,0,0,1,1,0,1,1,0,0,1],[0,0,0,0,0,1,0,0,0,0,0,0,0,1,1,0,0,1,1,0,1,1,0,1],
  [0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,1,0,0,1,1,0,1,1,1],[0,0,0,0,0,0,0,1,0,0,0,0,1,0,1,1,0,1,1,1,1,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,1,1,0,1,1,1,1,0,0],
  [0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,1,1,0,1,1,1,1,0],[0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,1,0,0,0,1,1,0,1],[0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,1,1,0,0,0,1,1,1]];
const mask = r => r.reduce((m, b, j) => m | (b << j), 0), pc = x => { let c = 0; while (x){ x &= x - 1; c++; } return c; };
const span = G => { const R = G.map(mask), W = []; for (let c = 0; c < 1 << R.length; c++){ let w = 0; R.forEach((r, i) => { if (c >> i & 1) w ^= r; }); W.push(w); } return W; };
const E8W = span(HAMG), GOLW = span(GOLG);
// the punctured codes: Hamming = E8 code less coordinate 0; Golay23 = Golay less coordinate 23
const H7 = [...new Set(E8W.map(w => w >> 1))], G23 = [...new Set(GOLW.map(w => w & ((1 << 23) - 1)))], REP3 = [0, 7];
// Hamming [15, 11]: ham15Mask of SmallCodes.lean
const H15 = (() => { const R = [24577, 20482, 12292, 18440, 10256, 6176, 28736, 26752, 22784, 14848, 31744], W = []; for (let c = 0; c < 2048; c++){ let w = 0; R.forEach((r, i) => { if (c >> i & 1) w ^= r; }); W.push(w); } return W; })();
const CODES = {4: [REP3, 1, 'repetition'], 8: [H7, 1, 'Hamming'], 16: [H15, 1, 'Hamming [15, 11]'], 24: [G23, 3, 'Golay']};
const DIST = Object.fromEntries(Object.entries(CODES).map(([n, [C]]) => [n, Math.min(...C.filter(w => w).map(pc))]));
const BALL = (N, t) => { let s = 0; for (let i = 0; i <= t; i++) s += choose(N, i); return s; };
let CM = 8, SG = [0, 0, 1, 1, 1, 0, 0, 0];
function flipOf(s){ let f = 0; for (let i = 0; i + 1 < s.length; i++) if (s[i] !== s[i + 1]) f |= 1 << i; return f; }
function drawCode(){ [4, 8, 16, 24].forEach(n => $('c' + n).classList.toggle('on', CM === n)); const N = CM - 1, [C, t, nm] = CODES[CM], f = flipOf(SG);
  let best = null, cnt = 0; for (const c of C){ const d = pc(f ^ c); if (d <= t){ cnt++; best = c; } }
  const s0 = SG.slice(); { let e = 0; for (let i = 0; i < CM; i++){ if (i > 0 && (best >> (i - 1) & 1)) e ^= 1; s0[i] ^= e; } }
  const sg = b => b ? '−' : '+', bits = (x, n) => Array.from({length: n}, (_, i) => x >> i & 1 ? '1' : '0').join('');
  $('signs').innerHTML = `<div style="display:flex;flex-wrap:wrap;gap:4px">${SG.map((b, i) => `<button class="btn${b ? '' : ' on'}" data-i="${i}" type="button" style="min-width:2.2em;padding:4px 6px">${sg(b)}</button>`).join('')}</div><p class="note" style="margin:8px 0 0">The signs of ${CM} brackets ⟨Y Z₀ Zⱼ⟩. Click one to turn it over.</p>`;
  $('signs').querySelectorAll('[data-i]').forEach(b => b.addEventListener('click', () => { SG[+b.dataset.i] ^= 1; drawCode(); }));
  $('tile').dataset.unique = cnt; $('tile').dataset.hok = HOK; $('tile').innerHTML = `<div class="kv"><span>flip word</span><b class="mono">${bits(f, N)}</b><span>flips k</span><b>${pc(f)}</b><span>the ${nm} word within ${t}</span><b class="mono">${bits(best, N)}</b><span>codewords within ${t}</span><b>${cnt}</b><span>the cell, re-signed</span><b class="mono">${s0.map(sg).join(' ')}</b><span>its flips</span><b>${pc(f ^ best)}</b></div>
    <p class="note" style="margin:10px 0 0">${CM === 8 ? (HOK ? `All 128 flip words checked here: each has exactly one Hamming word within one flip (${H7.length} words, ${H7.length} · 8 = 128).` : 'The check over the 128 flip words failed.') : `The ${num(C.length)} ${nm} words are at distance at least ${DIST[CM]} from each other, so the balls of radius ${t} do not overlap, and ${num(C.length)} · ${num(BALL(N, t))} = ${num(C.length * BALL(N, t))} = 2<sup>${N}</sup> fills the space.`}${CM === 4 ? ' Read the four letters as the ways of four copies of a cell: + + + + and − − − − are the copies that agree.' : ''}</p>`; }
const GMIN = Math.min(...G23.filter(w => w).map(pc)), HOK = (() => { for (let f = 0; f < 128; f++){ if (H7.filter(c => pc(f ^ c) <= 1).length !== 1) return false; } return true; })();
$('c4').addEventListener('click', () => { CM = 4; SG = [0, 1, 1, 0]; drawCode(); }); $('c16').addEventListener('click', () => { CM = 16; SG = Array.from({length: 16}, (_, i) => i > 3 && i < 9 ? 1 : 0); drawCode(); });
$('c8').addEventListener('click', () => { CM = 8; SG = [0, 0, 1, 1, 1, 0, 0, 0]; drawCode(); }); $('c24').addEventListener('click', () => { CM = 24; SG = Array.from({length: 24}, (_, i) => i > 7 && i < 15 ? 1 : 0); drawCode(); });
$('crand').addEventListener('click', () => { SG = SG.map(() => Math.random() < .5 ? 1 : 0); drawCode(); }); $('cpar').addEventListener('click', () => { SG = SG.map((b, i) => b ^ (i & 1)); drawCode(); });

// ---- gluing: keep x_A = x_B, delete A and B; rank over F2 by elimination on masks
function rank2(W){ const B = []; for (let w of W){ for (const b of B) w = Math.min(w, w ^ b); if (w) B.push(w); } return B.length; }
let GC = 8;
function drawGlue(){ $('g8').classList.toggle('on', GC === 8); $('g24').classList.toggle('on', GC === 24); const W = GC === 8 ? E8W : GOLW, n = GC; let A = Math.min(Math.max(1, +$('ga').value), n) - 1, B = Math.min(Math.max(1, +$('gb').value), n) - 1;
  if (A === B){ $('gluef').innerHTML = '<p class="note">Pick two different legs.</p>'; return; }
  const keep = W.filter(w => (w >> A & 1) === (w >> B & 1)), del = w => { let r = 0, k = 0; for (let j = 0; j < n; j++){ if (j === A || j === B) continue; if (w >> j & 1) r |= 1 << k; k++; } return r; };
  const G = [...new Set(keep.map(del))], k0 = rank2(W), k1 = rank2(G), orth = G.every(u => G.every(v => pc(u & v) % 2 === 0)), legs = (1 << A) | (1 << B), inC = W.includes(legs);
  const wd = {}; G.forEach(w => { const d = pc(w); wd[d] = (wd[d] || 0) + 1; });
  $('gluef').dataset.v = [k0, k1, orth].join(); $('gluef').innerHTML = `<div class="kv"><span>the code</span><b>length ${n}, dimension ${k0}</b><span>words with x<sub>A</sub> = x<sub>B</sub></span><b>${keep.length} of ${W.length}</b><span>the glued code</span><b>length ${n - 2}, dimension ${k1}</b><span>self-orthogonal</span><b>${orth ? 'yes' : 'no'}</b><span>self-dual</span><b>${orth && 2 * k1 === n - 2 ? 'yes' : 'no'}</b><span>weights of the glued code</span><b>${Object.keys(wd).sort((a, b) => a - b).map(d => `${wd[d]} of weight ${d}`).join(', ')}</b></div>
    <p class="note" style="margin:10px 0 0">${inC ? `e<sub>A</sub> + e<sub>B</sub> is a codeword, so every word already had x<sub>A</sub> = x<sub>B</sub>: the condition cost nothing and the deletion lost the one line of e<sub>A</sub> + e<sub>B</sub>.` : `e<sub>A</sub> + e<sub>B</sub> is not a codeword, so the condition halved the code and the deletion lost nothing.`}${Object.keys(wd).some(d => d % 4) ? ' The glued code is not doubly even: a word with x<sub>A</sub> = x<sub>B</sub> = 1 lost weight 2.' : ''}</p>`; }
$('g8').addEventListener('click', () => { GC = 8; $('ga').value = 7; $('gb').value = 8; drawGlue(); }); $('g24').addEventListener('click', () => { GC = 24; $('ga').value = 23; $('gb').value = 24; drawGlue(); }); ['ga', 'gb'].forEach(i => $(i).addEventListener('input', drawGlue));

// ---- the defect under a code: every cell at x; word x w = x^(n − wt) (1 − x)^wt (CellDefect.word, way); agree = Σ word⁴ / (Σ word)⁴
const GLUED = (() => { const n = 24, A = 22, B = 23, keep = GOLW.filter(w => (w >> A & 1) === (w >> B & 1)); return [...new Set(keep.map(w => w & ((1 << 22) - 1)))]; })();
const wdist = W => { const d = {}; W.forEach(w => { const k = pc(w); d[k] = (d[k] || 0) + 1; }); return d; };
const DEFC = [['E₈ code', 8, wdist(E8W), t => Math.exp(-7 * t ** 4)], ['Golay code', 24, wdist(GOLW), t => Math.exp(-10.5 * t ** 8)], ['Golay code glued', 22, wdist(GLUED), t => Math.exp(-7 * t ** 8)]];
function drawDef(){ const x = +$('dx').value, m = Math.min(x, 1 - x), t = m * (1 - m); $('dxv').textContent = x.toFixed(2);
  const ag = (n, D) => { let a = 0, b = 0; for (const k in D){ const w = x ** (n - k) * (1 - x) ** k; a += D[k] * w ** 4; b += D[k] * w; } return a / b ** 4; };
  let bad = 0; $('deft').innerHTML = '<tr><th>rule</th><th>cells</th><th>codewords</th><th>chance that four copies agree</th><th>proved bound</th><th>free cells, same places</th></tr>' + DEFC.map(([nm, n, D, bd]) => { const a = ag(n, D), b = bd(t), fr = (x ** 4 + (1 - x) ** 4) ** n; if (a > b + 1e-12) bad++; return `<tr><td>${nm}</td><td>${n}</td><td>${num(Object.values(D).reduce((s, c) => s + c, 0))}</td><td>${a.toExponential(3)}</td><td>${b > .99 ? '1 − ' + (1 - b).toExponential(2) : b.toFixed(4)}</td><td>${fr.toExponential(3)}</td></tr>`; }).join(''); $('deft').dataset.bad = bad; }
$('dx').addEventListener('input', drawDef);
// ---- two parities and (11.2): the rows ⟨0 a b b+1⟩ with their flips R_b, and the sequence ⟨0 j+1 j+2 j+3⟩ (Consecutive.lean: rowR_step, consecutive_of_twistors)
let PK = 1;
function drawPar(){ [1, 2, 3].forEach(q => $('pk' + q).classList.toggle('on', PK === q)); $('pex').classList.toggle('on', PK === 'ex');
  const ex = PK === 'ex', n = ex ? 8 : 10, k = ex ? 1 : PK, K = n - 4, d = k + 4, tt = Array.from({length: n}, (_, a) => ex ? a : (a - 4.5) / 2);
  const Z = tt.map(t => Array.from({length: d}, (_, i) => t ** i));
  const lam = Array.from({length: k}, () => 0.4 + 2.4 * Math.random()).sort((a, b) => a - b);
  const C = ex ? [tt.map((_, a) => a === 1 || a === 6 ? 1 : 0)] : lam.map(l => tt.map(t => Math.exp(l * t)));
  const Y = C.map(r => Z[0].map((_, j) => r.reduce((s, c, a) => s + c * Z[a][j], 0)));
  const br = (p, q, r, t) => { const v = det([...Y, Z[p], Z[q], Z[r], Z[t]]); return ex && Math.abs(v) < 1e-6 ? 0 : v; };
  const fl = v => v.reduce((c, x, i) => c + (i && x * v[i - 1] < 0 ? 1 : 0), 0);
  const cell = x => x === 0 ? '<td>0</td>' : `<td style="color:${x > 0 ? 'var(--s1)' : 'var(--s2)'}">${x > 0 ? '+' : '−'}</td>`;
  const s = Array.from({length: K + 1}, (_, j) => br(0, j + 1, j + 2, j + 3)), R = [], rowv = [], zero = [];
  for (let b = 1; b <= K + 1; b++){ const v = []; for (let a = b + 2; a < n; a++) v.push(br(0, a, b, b + 1)); rowv[b] = v; R[b] = fl(v); zero[b] = v.some(x => x === 0); }
  let okAll = true, generic = true, paperBad = 0, bdMin = Infinity;
  let h = `<tr><th>b \\ a</th>${Array.from({length: n - 3}, (_, i) => `<th>${i + 3}</th>`).join('')}<th>R<sub>b</sub></th><th>flip at b</th><th>R<sub>b</sub> − R<sub>b+1</sub></th></tr>`;
  for (let b = 1; b <= K + 1; b++){
    const f = b <= K ? (s[b - 1] * s[b] < 0 ? 1 : 0) : null, nz = !zero[b] && (b > K || !zero[b + 1]), dR = b <= K ? R[b] - R[b + 1] : null, ok = b > K || f === dR;
    if (!nz) generic = false; else okAll = okAll && ok;
    h += `<tr><td>${b}</td>${Array.from({length: n - 3}, (_, i) => { const a = i + 3; return a >= b + 2 ? cell(rowv[b][a - b - 2]) : '<td class="no">·</td>'; }).join('')}<td>${zero[b] ? '·' : R[b]}</td><td>${f === null ? '' : f}</td><td>${dR === null ? '' : nz ? dR + (ok ? ' ✓' : ' ✗') : 'a bracket is 0'}</td></tr>`;
  }
  h += `<tr><td>⟨0 j+1 j+2 j+3⟩</td>${Array.from({length: n - 3}, (_, i) => i <= K ? cell(s[i]) : '<td class="no">·</td>').join('')}<td>${fl(s)}</td><td colspan="2">flips of the sequence</td></tr>`;
  for (let b = 1; b <= K - 1; b++){ const w = []; for (let a = b + 3; a < n - 1; a++){ w.push(br(0, b + 1, a, a + 1)); bdMin = Math.min(bdMin, br(b, b + 1, a, a + 1), br(b + 1, b + 2, a, a + 1)); } if (w.some(x => x > 0) && w.some(x => x < 0)) paperBad++; }
  const exv = ex ? `<span>⟨Y Z₀ Z₂ Z₄ Z₅⟩, ⟨Y Z₀ Z₂ Z₅ Z₆⟩</span><b class="mono">${Math.round(br(0, 2, 4, 5))}, ${Math.round(br(0, 2, 5, 6))}</b>` : '';
  $('part').innerHTML = h; $('parf').dataset.ok = okAll; $('parf').dataset.flips = fl(s); $('parf').dataset.k = k;
  $('parf').innerHTML = `<div class="kv"><span>k</span><b>${k}</b><span>flips of ⟨0 j+1 j+2 j+3⟩</span><b>${fl(s)}</b><span>R<sub>b</sub> − R<sub>b+1</sub> is the flip at b</span><b>${generic ? (okAll ? 'at every b' : 'no') : 'at every b where no bracket is 0'}</b><span>steps b where the paper's ⟨0 b+1 a a+1⟩ changes sign</span><b>${paperBad} of ${K - 1}</b><span>the coefficients used here, ⟨b b+1 a a+1⟩ and ⟨b+1 b+2 a a+1⟩</span><b>${bdMin > 0 ? 'all positive' : bdMin === 0 ? 'never negative, some 0' : 'a negative one'}</b>${exv}</div>`;
}
[1, 2, 3].forEach(q => $('pk' + q).addEventListener('click', () => { PK = q; drawPar(); })); $('pnew').addEventListener('click', () => { if (PK === 'ex') PK = 1; drawPar(); }); $('pex').addEventListener('click', () => { PK = 'ex'; drawPar(); });
// ---- the throat over a code's lattice and the defect on it (ThroatLattice, ThroatDefect): x = Qₑ/(Qₑ + Qₒ), Qₑ, Qₒ = Σ over even, odd m of e^(−π s m²/2)
function drawThr(){ const s = Math.exp(+$('ts').value); $('tsv').textContent = s < 1 ? s.toFixed(3) : s.toFixed(2);
  let qe = 0, qo = 0; for (let m = -60; m <= 60; m++){ const v = Math.exp(-Math.PI * s * m * m / 2); if (m % 2 === 0) qe += v; else qo += v; }
  const x = qe / (qe + qo), mm = Math.min(x, 1 - x), t = mm * (1 - mm);
  const W = (D, n, p, q) => { let r = 0; for (const w in D) r += D[w] * p ** (n - w) * q ** w; return r; };
  const R = [['E₈ code', 8, wdist(E8W), u => Math.exp(-7 * u ** 4)], ['Golay code', 24, wdist(GOLW), u => Math.exp(-10.5 * u ** 8)]];
  let ok = true;
  $('thrt').innerHTML = '<tr><th>lattice</th><th>rank</th><th>share of the ℤⁿ throat, W(x, 1 − x)</th><th>chance four points share a coset</th><th>proved bound</th><th>ℤⁿ, same rank</th></tr>' + R.map(([nm, n, D, bd]) => {
    const share = W(D, n, x, 1 - x), ag = W(D, n, x ** 4, (1 - x) ** 4) / share ** 4, b = bd(t), free = (x ** 4 + (1 - x) ** 4) ** n; ok = ok && ag <= b * (1 + 1e-12);
    return `<tr><td>${nm}</td><td>${n}</td><td>${share.toPrecision(4)}</td><td>${ag.toPrecision(4)}</td><td>${b > 0.99 ? '1 − ε' : b.toPrecision(4)}</td><td>${free.toPrecision(4)}</td></tr>`; }).join('');
  const say = x > 0.99 ? 'narrow: nearly all the weight is at the origin, the copies agree' : x < 0.52 ? 'wide: even and odd weigh alike, the copies disagree most' : 'between';
  $('thrf').dataset.ok = ok; $('thrf').innerHTML = `<div class="kv"><span>Qₑ, Qₒ (per coordinate, up to the throat's constant)</span><b class="mono">${qe.toPrecision(5)}, ${qo.toPrecision(5)}</b><span>the place x = Qₑ/(Qₑ + Qₒ)</span><b>${x.toFixed(4)}</b><span>the throat</span><b>${say}</b><span>agreement within the proved bound</span><b>${ok ? 'yes, both codes' : 'no'}</b></div>`;
}
$('ts').addEventListener('input', drawThr);
// ---- the duality (ThroatDuality): r = Qₒ/Qₑ; r(1/s) = (1 − r)/(1 + r) (kramers_wannier); gap δ(s) = log(Qₑ/Qₒ) at 1/s (throat_parity_dual)
const halves = s => { let e = 0, o = 0; for (let m = -80; m <= 80; m++){ const v = Math.exp(-Math.PI * s * m * m / 2); if (m % 2 === 0) e += v; else o += v; } return [e, o]; };
function drawDual(){ const ls = +$('ds').value, s = Math.exp(ls); $('dsv').textContent = s < 1 ? s.toFixed(3) : s.toFixed(2);
  const [e, o] = halves(s), [ed, od] = halves(1 / s), r = o / e, rd = od / ed, kw = (1 - r) / (1 + r), gap = Math.log(ed / od), cost = Math.log(e / o);
  const cond = 2.3e-16 * (e + o) / Math.abs(e - o), corr = ((e - o) / (e + o)) ** 4, viaGap = Math.exp(-4 * gap);   // cond: the rounding of e − o when e ≈ o
  const ok = Math.abs(rd - kw) <= (1e-9 + 20 * cond) * Math.max(kw, 1e-300) && Math.abs(corr - viaGap) <= (1e-9 + 80 * cond) * Math.max(corr, 1e-300);
  const W = 560, H = 240, X = t => 44 + (t + 3) / 6 * (W - 60), YM = 6, Y = v => H - 32 - Math.min(Math.max(v, 0), YM) / YM * (H - 52);
  let pg = '', pc = ''; for (let i = 0; i <= 240; i++){ const t = -3 + 6 * i / 240, q = Math.exp(t), [a, b] = halves(1 / q), [c, d] = halves(q); pg += (i ? 'L' : 'M') + X(t).toFixed(1) + ' ' + Y(Math.log(a / b)).toFixed(1); pc += (i ? 'L' : 'M') + X(t).toFixed(1) + ' ' + Y(Math.log(c / d)).toFixed(1); }
  const ticks = [-3, -2, -1, 0, 1, 2, 3].map(t => `<line x1="${X(t)}" y1="${H - 32}" x2="${X(t)}" y2="${H - 27}" stroke="currentColor" opacity=".5"/><text x="${X(t)}" y="${H - 12}" text-anchor="middle" font-size="11" fill="currentColor" opacity=".7">${t}</text>`).join('') + [0, 2, 4, 6].map(v => `<text x="36" y="${Y(v) + 4}" text-anchor="end" font-size="11" fill="currentColor" opacity=".7">${v}</text>`).join('');
  const sd = Math.log(1 + Math.SQRT2);
  $('dualc').innerHTML = `<svg viewBox="0 0 ${W} ${H}" width="100%" role="img" aria-label="the gap and the cost of a flip against log s"><line x1="44" y1="${H - 32}" x2="${W - 16}" y2="${H - 32}" stroke="currentColor" opacity=".35"/><line x1="44" y1="20" x2="44" y2="${H - 32}" stroke="currentColor" opacity=".35"/>${ticks}<line x1="${X(0)}" y1="20" x2="${X(0)}" y2="${H - 32}" stroke="currentColor" opacity=".4" stroke-dasharray="4 4"/><path d="${pg}" fill="none" stroke="var(--s1)" stroke-width="2.2"/><path d="${pc}" fill="none" stroke="var(--s2)" stroke-width="2.2"/><circle cx="${X(0)}" cy="${Y(sd)}" r="4" fill="currentColor" opacity=".75"/><circle cx="${X(ls)}" cy="${Y(gap)}" r="5.5" fill="var(--s1)"/><circle cx="${X(ls)}" cy="${Y(cost)}" r="5.5" fill="var(--s2)"/></svg>`;
  const f = v => v < 1e-4 || v > 1e4 ? v.toExponential(3) : v.toPrecision(5);
  $('dualf').dataset.ok = ok; $('dualf').innerHTML = `<div class="kv"><span>width s, dual width 1/s</span><b class="mono">${f(s)}, ${f(1 / s)}</b><span>odds of a flip at s, r = Qₒ/Qₑ</span><b>${f(r)}</b><span>odds at 1/s</span><b>${f(rd)}</b><span>(1 − r)/(1 + r)</span><b>${f(kw)}</b><span>gap at s, δ = log(Qₑ/Qₒ) at 1/s</span><b>${f(gap)}</b><span>cost of a flip at s</span><b>${f(cost)}</b><span>parity over 4 cells, and e<sup>−4δ</sup></span><b class="mono">${f(corr)}, ${f(viaGap)}</b><span>at s = 1</span><b>odds √2 − 1 = ${f(Math.SQRT2 - 1)}, gap log(1 + √2) = ${f(sd)}</b><span>Kramers–Wannier and the parity identity, here</span><b>${ok ? (cond > 1e-12 ? 'both hold, to the rounding of Qₑ − Qₒ at this width' : 'both hold') : 'no'}</b></div>`;
}
$('ds').addEventListener('input', drawDual);
// ---- the duality on the fabric (CodeDuality, FabricDuality): β(s) = ½ log(Qₑ/Qₒ)(s), β* at 1/s, tanh β = e^(−2β*); MacWilliams on the throat for small codes
const dualOf = (C, n) => { const D = []; for (let u = 0; u < 1 << n; u++) if (C.every(c => pc(u & c) % 2 === 0)) D.push(u); return D; };
const FABC = [['repetition [3, 1]', 3, REP3], ['Hamming [7, 4]', 7, H7], ['E₈ code [8, 4]', 8, E8W]].map(([nm, n, C]) => [nm, n, C, dualOf(C, n)]);
function drawFab(){ const s = Math.exp(+$('fs').value); $('fsv').textContent = s < 1 ? s.toFixed(3) : s.toFixed(2);
  const [e, o] = halves(s), [ed, od] = halves(1 / s), b = Math.log(e / o) / 2, bs = Math.log(ed / od) / 2, th = Math.tanh(b), ok1 = Math.abs(th - Math.exp(-2 * bs)) <= 1e-9 + 1e-6 * th;
  const bc = Math.log(1 + Math.SQRT2) / 2, side = Math.abs(b - bc) < 0.01 ? 'at the self-dual coupling' : b < bc ? 'strong coupling (β < 0.4407): each face of a closed surface weighs tanh β, which is small' : 'weak coupling (β > 0.4407): the dual coupling β* is strong';
  const f = v => v < 1e-4 || v > 1e4 ? v.toExponential(3) : v.toPrecision(5);
  let ok2 = true;
  $('fabt').innerHTML = '<tr><th>code</th><th>n</th><th>words</th><th>dual words</th><th>code at 1/s</th><th>(s/2)<sup>n/2</sup>·|C|·dual at s</th><th></th></tr>' + FABC.map(([nm, n, C, D]) => {
    const lhs = C.reduce((t, c) => t + ed ** (n - pc(c)) * od ** pc(c), 0), rhs = (s / 2) ** (n / 2) * C.length * D.reduce((t, u) => t + e ** (n - pc(u)) * o ** pc(u), 0), good = Math.abs(lhs - rhs) <= 1e-9 * Math.abs(rhs); ok2 = ok2 && good;
    return `<tr><td>${nm}</td><td>${n}</td><td>${C.length}</td><td>${D.length}${D.length === C.length && D.every(u => C.includes(u)) ? ' (itself)' : ''}</td><td>${f(lhs)}</td><td>${f(rhs)}</td><td>${good ? '✓' : '✗'}</td></tr>`; }).join('');
  $('fabf').dataset.ok = ok1 && ok2;
  $('fabf').innerHTML = `<div class="kv"><span>the face weight r = Qₒ/Qₑ at s</span><b>${f(o / e)}</b><span>the coupling β(s) = ½ log(Qₑ/Qₒ)</span><b>${f(b)}</b><span>the dual coupling β* at 1/s</span><b>${f(bs)}</b><span>tanh β and e<sup>−2β*</sup></span><b class="mono">${f(th)}, ${f(Math.exp(-2 * bs))}</b><span>a cube's six faces on the strong side, tanh⁶ β</span><b>${f(th ** 6)}</b><span>the self-dual coupling ½ log(1 + √2)</span><b>${f(bc)}</b><span>here</span><b>${side}</b></div>`;
}
$('fs').addEventListener('input', drawFab);
// ---- the duality of SU(2) (CentreDuality): Z_e[m_s, k] = Σ_{m_t} (−1)^{k·m_t} Z[m_s, m_t] = 8 Tr_{H_{m_s}}[P_k T^L] ≥ 0 (ze_eq_leaf, duality); q = n01 n23 + n02 n13 + n03 n12
let CEK = [0, 0, 0], CEM = [0, 0, 0];
const b3 = v => [v & 1, (v >> 1) & 1, (v >> 2) & 1], d3 = (a, b) => (a[0] * b[0] + a[1] * b[1] + a[2] * b[2]) % 2, cq = (mt, ms) => (mt[0] * ms[2] + mt[1] * ms[1] + mt[2] * ms[0]) % 2, lab3 = (v, P) => v.some(x => x) ? P.filter((_, i) => v[i]).join('·') : '0';
function drawCen(){ [0, 1, 2].forEach(i => { $('ck' + i).classList.toggle('on', CEK[i] === 1); $('cm' + i).classList.toggle('on', CEM[i] === 1); });
  const TP = ['01', '02', '03'], SP = ['12', '13', '23'], sel = CEM[0] + 2 * CEM[1] + 4 * CEM[2], c = 46, L0 = 74, T0 = 46, W = L0 + 8 * c + 10, H = T0 + 8 * c + 10;
  let cells = '', hard = 0, soft = 0;
  for (let r = 0; r < 8; r++) for (let col = 0; col < 8; col++){ const ms = b3(r), mt = b3(col), zero = r === 0 && col === 0, q = cq(mt, ms); if (!zero){ if (q) hard++; else soft++; }
    const on = r === sel, fill = zero ? 'currentColor' : q ? 'var(--s2)' : 'var(--s1)', op = zero ? .18 : on ? .9 : .28;
    cells += `<rect x="${L0 + col * c + 2}" y="${T0 + r * c + 2}" width="${c - 4}" height="${c - 4}" rx="6" fill="${fill}" fill-opacity="${op}"${on ? ' stroke="currentColor" stroke-width="1.2"' : ''}/>`;
    if (on) cells += `<text x="${L0 + col * c + c / 2}" y="${T0 + r * c + c / 2 + 7}" text-anchor="middle" font-size="20" font-weight="700" fill="currentColor">${d3(CEK, mt) ? '−' : '+'}</text>`; }
  const heads = [0, 1, 2, 3, 4, 5, 6, 7].map(i => `<text x="${L0 + i * c + c / 2}" y="${T0 - 8}" text-anchor="middle" font-size="10.5" fill="currentColor" opacity=".75">${lab3(b3(i), TP)}</text><text x="${L0 - 8}" y="${T0 + i * c + c / 2 + 4}" text-anchor="end" font-size="10.5" fill="currentColor" opacity="${i === sel ? 1 : .75}" font-weight="${i === sel ? 700 : 400}">${lab3(b3(i), SP)}</text>`).join('');
  $('cenc').innerHTML = `<svg viewBox="0 0 ${W} ${H}" width="100%" role="img" aria-label="the 64 twist classes, magnetic by temporal"><text x="${L0 + 4 * c}" y="14" text-anchor="middle" font-size="11.5" fill="currentColor" opacity=".8">temporal twist mₜ (time planes)</text><text x="12" y="${T0 + 4 * c}" text-anchor="middle" font-size="11.5" fill="currentColor" opacity=".8" transform="rotate(-90 12 ${T0 + 4 * c})">magnetic twist mₛ (space planes)</text>${heads}${cells}</svg>`;
  let orth = true; for (let k = 0; k < 8; k++) for (let e = 0; e < 8; e++){ let t = 0; for (let m = 0; m < 8; m++) t += (d3(b3(k), b3(m)) ? -1 : 1) * (d3(b3(m), b3(e)) ? -1 : 1); orth = orth && t === (k === e ? 8 : 0); }
  const ms = b3(sel), row = [0, 1, 2, 3, 4, 5, 6, 7].map(m => b3(m)), signs = row.map(mt => d3(CEK, mt) ? '−' : '+'), hr = row.filter(mt => cq(mt, ms)).length;
  const ok = orth && hard === 28 && soft === 35; $('cenf').dataset.ok = ok; $('cenf').dataset.v = `${hard} ${soft} ${hr}`;
  const terms = row.map((mt, i) => `${signs[i]} Z[${lab3(ms, SP)}; ${lab3(mt, TP)}]`).join(' ').replace(/^\+ /, '');
  $('cenf').innerHTML = `<div class="kv"><span>electric flux k</span><b class="mono">${lab3(CEK, ['x₁', 'x₂', 'x₃'])}</b><span>magnetic twist m<sub>s</sub></span><b class="mono">${lab3(ms, SP)}</b><span>Z<sub>e</sub>[m<sub>s</sub>, k]</span><b class="mono" style="font-size:.86em">${terms}</b><span>it equals</span><b>8 × the trace of T<sup>L</sup> on the states of electric flux k of the kernel twisted by m<sub>s</sub>: ≥ 0</b><span>in the expansion</span><b>the patterns with flux ${lab3(CEK, TP)} through the time planes, signed by (−1)<sup>m<sub>s</sub>·w</sup> on their flux w through ${lab3(ms, SP) === '0' ? 'the space planes (here no sign)' : 'the space planes'}</b><span>hard classes in this row</span><b>${hr} of 8</b><span>classes over all 64</span><b>1 zero, ${soft} soft, ${hard} hard</b><span>∑<sub>m<sub>t</sub></sub> (−1)<sup>k·m<sub>t</sub></sup> (−1)<sup>m<sub>t</sub>·e</sup> = 8δ<sub>ke</sub>, all 64 pairs, here</span><b>${orth ? 'holds' : 'fails'}</b></div>`;
}
[0, 1, 2].forEach(i => { $('ck' + i).addEventListener('click', () => { CEK[i] ^= 1; drawCen(); }); $('cm' + i).addEventListener('click', () => { CEM[i] ^= 1; drawCen(); }); });
// ---- the two shadows (TwoShadows): odds r ↦ (1 − r)/(1 + (q − 1) r), fixed point 1/(1 + √q); square Qₒ/Qₑ, hexagon share₁/share₀ (ColourFlip)
const hexShares = y => { const sh = [0, 0, 0], N = 24; for (let a = -N; a <= N; a++) for (let b = -N; b <= N; b++){ const q = a * a + a * b + b * b; sh[((a - b) % 3 + 3) % 3] += Math.exp(-(2 * Math.PI / 3) * y * q); } return sh; };
function drawSha(){ const lt = +$('st').value, t = Math.exp(lt); $('stv').textContent = t < 1 ? t.toFixed(3) : t.toFixed(2);
  const [e, o] = halves(t), [ed, od] = halves(1 / t), r2 = o / e, r2d = od / ed, m2 = (1 - r2) / (1 + r2);
  const h = hexShares(t), hd = hexShares(1 / t), r3 = h[1] / h[0], r3d = hd[1] / hd[0], m3 = (1 - r3) / (1 + 2 * r3);
  const ok = Math.abs(r2d - m2) <= 1e-8 * Math.max(m2, 1e-12) + 1e-14 && Math.abs(r3d - m3) <= 1e-8 * Math.max(m3, 1e-12) + 1e-14 && Math.abs(h[1] - h[2]) <= 1e-12 * h[1];
  const W = 420, H = 300, X = r => 44 + r * (W - 64), Y = v => H - 34 - v * (H - 54), f2 = r => (1 - r) / (1 + r), f3 = r => (1 - r) / (1 + 2 * r);
  let p2 = '', p3 = ''; for (let i = 0; i <= 200; i++){ const r = i / 200; p2 += (i ? 'L' : 'M') + X(r).toFixed(1) + ' ' + Y(f2(r)).toFixed(1); p3 += (i ? 'L' : 'M') + X(r).toFixed(1) + ' ' + Y(f3(r)).toFixed(1); }
  const fp2 = 1 / (1 + Math.SQRT2), fp3 = 1 / (1 + Math.sqrt(3)), tk = [0, 0.25, 0.5, 0.75, 1];
  $('shac').innerHTML = `<svg viewBox="0 0 ${W} ${H}" width="100%" role="img" aria-label="the duality maps of the two shadows"><line x1="44" y1="${H - 34}" x2="${W - 20}" y2="${H - 34}" stroke="currentColor" opacity=".35"/><line x1="44" y1="20" x2="44" y2="${H - 34}" stroke="currentColor" opacity=".35"/>${tk.map(v => `<text x="${X(v)}" y="${H - 16}" text-anchor="middle" font-size="11" fill="currentColor" opacity=".7">${v}</text><text x="36" y="${Y(v) + 4}" text-anchor="end" font-size="11" fill="currentColor" opacity=".7">${v}</text>`).join('')}<line x1="${X(0)}" y1="${Y(0)}" x2="${X(1)}" y2="${Y(1)}" stroke="currentColor" opacity=".4" stroke-dasharray="4 4"/><path d="${p2}" fill="none" stroke="var(--s1)" stroke-width="2.2"/><path d="${p3}" fill="none" stroke="var(--s2)" stroke-width="2.2"/><circle cx="${X(fp2)}" cy="${Y(fp2)}" r="4" fill="var(--s1)" stroke="var(--panel)" stroke-width="1.5"/><circle cx="${X(fp3)}" cy="${Y(fp3)}" r="4" fill="var(--s2)" stroke="var(--panel)" stroke-width="1.5"/><text x="${X(fp2) + 8}" y="${Y(fp2) - 6}" font-size="11" fill="currentColor">√2 − 1</text><text x="${X(fp3) - 8}" y="${Y(fp3) + 16}" text-anchor="end" font-size="11" fill="currentColor">(√3 − 1)/2</text><circle cx="${X(r2)}" cy="${Y(r2d)}" r="6.5" fill="var(--s1)"/><circle cx="${X(r3)}" cy="${Y(r3d)}" r="6.5" fill="var(--s2)"/></svg>`;
  const f = v => v < 1e-4 || v > 1e4 ? v.toExponential(3) : v.toPrecision(5);
  $('shaf').dataset.ok = ok; $('shaf').innerHTML = `<div class="kv"><span>width t, and 1/t</span><b class="mono">${f(t)}, ${f(1 / t)}</b><span>square: odds at t, at 1/t</span><b class="mono">${f(r2)}, ${f(r2d)}</b><span>square: (1 − r)/(1 + r)</span><b>${f(m2)}</b><span>hexagon: odds at t, at 1/t</span><b class="mono">${f(r3)}, ${f(r3d)}</b><span>hexagon: (1 − r)/(1 + 2r)</span><b>${f(m3)}</b><span>fixed points 1/(1 + √q)</span><b class="mono">${f(fp2)}, ${f(fp3)}</b><span>both flips, and a colour equal to its anticolour</span><b>${ok ? 'hold here' : 'no'}</b></div>`;
}
$('st').addEventListener('input', drawSha);
// ---- the seed and its shadows (SeedShells): ℤ³ looked at down (100) is the square lattice, down (111) the triangular; the colours are constant on each line of sight
const SEEDP = []; for (let x = -2; x <= 2; x++) for (let y = -2; y <= 2; y++) for (let z = -2; z <= 2; z++) SEEDP.push([x, y, z]);
const nrm3 = v => { const l = Math.hypot(v[0], v[1], v[2]); return v.map(c => c / l); }, dot3 = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross3 = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const SVIEWS = {1: {v: [1, 0, 0], e: [0, 1, 0]}, 3: {v: nrm3([1, 1, 1]), e: nrm3([1, -1, 0])}, 0: {v: nrm3([0.86, 0.38, 0.34]), e: nrm3([-0.4, 0.92, 0])}};
const SCOL = ['var(--s1)', 'var(--s2)', 'var(--s3)'];
let SV = {v: SVIEWS[0].v.slice(), e: SVIEWS[0].e.slice()}, SMODE = 1, STGT = 1;
const cell3 = (p, m) => m === 3 ? ((p[0] + p[1] + p[2]) % 3 + 3) % 3 : ((p[1] + p[2]) % 2 + 2) % 2;
const frame = st => { const v = nrm3(st.v); let e = st.e.map((c, i) => c - dot3(st.e, v) * v[i]); e = nrm3(e); return [v, e, cross3(v, e)]; };
function drawSeed(){ const [v, e1, e2] = frame(SV), W = 330, H = 330, c = 165, k = 34, m = STGT === 0 ? SMODE : STGT;
  const pts = SEEDP.map(p => ({p, X: c + k * dot3(p, e1), Y: c - k * dot3(p, e2), d: dot3(p, v)})).sort((a, b) => a.d - b.d);
  const edges = []; const C = [-2.4, 2.4]; for (const a of C) for (const b of C){ edges.push([[-2.4, a, b], [2.4, a, b]], [[a, -2.4, b], [a, 2.4, b]], [[a, b, -2.4], [a, b, 2.4]]); }
  const P2 = q => [c + k * dot3(q, e1), c - k * dot3(q, e2)];
  $('seedc').innerHTML = `<svg viewBox="0 0 ${W} ${H}" width="100%" role="img" aria-label="the cubic seed">${edges.map(([a, b]) => { const [x1, y1] = P2(a), [x2, y2] = P2(b); return `<line x1="${x1.toFixed(1)}" y1="${y1.toFixed(1)}" x2="${x2.toFixed(1)}" y2="${y2.toFixed(1)}" stroke="currentColor" opacity=".18"/>`; }).join('')}${pts.map(q => `<circle cx="${q.X.toFixed(1)}" cy="${q.Y.toFixed(1)}" r="${(5.2 + 0.55 * q.d).toFixed(2)}" fill="${SCOL[cell3(q.p, m)]}" stroke="var(--panel)" stroke-width="1" opacity="${(0.55 + 0.11 * (q.d + 3.5)).toFixed(2)}"/>`).join('')}</svg>`;
}
function drawShadow(){ const W = 330, H = 330, c = 165, k = 34; let dots = [], cap = '';
  if (STGT === 1){ for (let y = -4; y <= 4; y++) for (let z = -4; z <= 4; z++) dots.push({X: c + k * y, Y: c - k * z, col: ((y + z) % 2 + 2) % 2, inSeed: Math.abs(y) <= 2 && Math.abs(z) <= 2});
    cap = 'Looking down (100): the square lattice. Two colours, the parity of y + z, the same all along each line of sight; in one dimension they are the throat\'s even and odd cells. The brighter points are the shadow of the 5 × 5 × 5 block.'; }
  else if (STGT === 3){ const e1 = nrm3([1, -1, 0]), e2 = nrm3([1, 1, -2]), seen = new Set(SEEDP.map(p => { const h = ((p[0] + p[1] + p[2]) % 3 + 3) % 3, t = (p[0] + p[1] + p[2] - h) / 3; return [p[0] - t, p[1] - t, p[2] - t].join(); }));
    for (let h = 0; h < 3; h++) for (let x = -7; x <= 7; x++) for (let y = -7; y <= 7; y++){ const p = [x, y, h - x - y], X = dot3(p, e1), Y = dot3(p, e2); if (Math.hypot(X, Y) <= 4.6) dots.push({X: c + k * X, Y: c - k * Y, col: h, inSeed: seen.has(p.join())}); }
    cap = 'Looking down (111): the triangular lattice. Three colours, the (111) layer x + y + z mod 3, the same all along each line of sight: the colours of an A₂ layer, three cosets. The brighter points are the shadow of the block.'; }
  else { const [v, e1, e2] = frame(SVIEWS[0]); dots = SEEDP.map(p => ({X: c + k * dot3(p, e1), Y: c - k * dot3(p, e2), col: cell3(p, SMODE), inSeed: true}));
    cap = 'A generic direction: the 125 points fall on 125 different places. Grown, the shadow fills the plane; it is a lattice only down a lattice direction.'; }
  $('shadc').innerHTML = `<svg viewBox="0 0 ${W} ${H}" width="100%" role="img" aria-label="the shadow">${dots.map(d => `<circle cx="${d.X.toFixed(1)}" cy="${d.Y.toFixed(1)}" r="${STGT === 0 ? 4 : 7}" fill="${SCOL[d.col]}" opacity="${d.inSeed ? 1 : 0.28}"/>`).join('')}</svg>`;
  $('shadcap').textContent = cap;
  ['sv1', 'sv3', 'sv0'].forEach((id, i) => $(id).classList.toggle('on', STGT === [1, 3, 0][i]));
}
function turnSeed(t){ STGT = t; if (t !== 0) SMODE = t; const a = {v: SV.v.slice(), e: SV.e.slice()}, b = SVIEWS[t], t0 = performance.now();
  const step = now => { const u = Math.min(1, (now - t0) / 900), w = u * u * (3 - 2 * u); SV = {v: a.v.map((x, i) => x + (b.v[i] - x) * w), e: a.e.map((x, i) => x + (b.e[i] - x) * w)}; drawSeed(); if (u < 1) requestAnimationFrame(step); };
  drawShadow(); requestAnimationFrame(step); }
$('sv1').addEventListener('click', () => turnSeed(1)); $('sv3').addEventListener('click', () => turnSeed(3)); $('sv0').addEventListener('click', () => turnSeed(0));
{ let drag = null; const el = $('seedc');
  el.addEventListener('pointerdown', ev => { drag = [ev.clientX, ev.clientY]; el.setPointerCapture(ev.pointerId); });
  el.addEventListener('pointerup', () => { drag = null; }); el.addEventListener('pointercancel', () => { drag = null; });
  el.addEventListener('pointermove', ev => { if (!drag) return; const dx = (ev.clientX - drag[0]) * 0.01, dy = (ev.clientY - drag[1]) * 0.01; drag = [ev.clientX, ev.clientY];
    const [v, e1, e2] = frame(SV), rot = (x, ax, an) => { const cs = Math.cos(an), sn = Math.sin(an), d = dot3(x, ax), cr = cross3(ax, x); return x.map((xi, i) => xi * cs + cr[i] * sn + ax[i] * d * (1 - cs)); };
    let nv = rot(rot(v, e2, -dx), e1, dy), ne = rot(rot(e1, e2, -dx), e1, dy); SV = {v: nv, e: ne}; if (STGT !== 0){ STGT = 0; drawShadow(); } drawSeed(); }); }
{ const cnt = (dim, n, f) => { let r = 0, N = Math.ceil(Math.sqrt(n)) + 1; if (dim === 3){ for (let x = -N; x <= N; x++) for (let y = -N; y <= N; y++) for (let z = -N; z <= N; z++) if (x * x + y * y + z * z === n) r++; }
    else for (let a = -N - 2; a <= N + 2; a++) for (let b = -N - 2; b <= N + 2; b++) if (f(a, b) === n) r++; return r; };
  const cube = [1, 2, 3, 6].map(n => cnt(3, n)), sq = [1, 2, 5, 10].map(n => cnt(2, n, (a, b) => a * a + b * b)), hx = [1, 3, 4, 12].map(n => cnt(2, n, (a, b) => a * a + a * b + b * b));
  const row = (nm, ns, r, pr, thm) => { const L = r[3] * r[0], R = r[1] * r[2]; return `<tr><td>${nm}</td><td class="mono">${ns.map((n, i) => `r(${n}) = ${r[i]}`).join(', ')}</td><td class="mono">r(${ns[3]}) r(${ns[0]}) = ${L}, r(${ns[1]}) r(${ns[2]}) = ${R}</td><td>${L === R ? 'factors over primes' : 'does not factor'}</td><td>${thm}</td></tr>`; };
  $('shellt').innerHTML = '<tr><th>lattice</th><th>shells</th><th>the product at ' + '6 = 2·3, 10 = 2·5, 12 = 3·4' + '</th><th></th><th>in the Lean</th></tr>' + row('the seed ℤ³', [1, 2, 3, 6], cube, 0, '{{cube_breaks}}') + row('square shadow, down (100)', [1, 2, 5, 10], sq, 0, '{{square_keeps}}') + row('hexagonal shadow, down (111)', [1, 3, 4, 12], hx, 0, '{{hex_keeps}}');
  $('shellt').dataset.v = [cube, sq, hx].map(r => r.join(' ')).join(' | '); }
CEK = [1, 0, 0]; CEM = [1, 0, 0]; drawCode(); drawGlue(); drawDef(); drawThr(); drawDual(); drawFab(); drawCen(); drawSeed(); setTimeout(() => turnSeed(1), 700); drawSha(); drawPar();
'''


def main():
    need(COS, '-ε * ∑ P ∈ cells n A, bfun n P ≤ ∑ c ∈ A, XX x c', 'def XX {n : ℕ} (x : Fin n → ℝ) (c : Chord) : ℝ := under c x - ((c.2 - c.1).choose 2 : ℝ)', '((P.card : ℝ) - 2) * (n - ((P.card : ℝ) - 2))')
    need(AMP, 'br a b c ^ 2 / (br Y a b * br Y b c * br Y c a)', 'Matrix.of fun a I => ((a : ℕ) : ℝ) ^ (I : ℕ)')
    need(ASS, '∑ F ∈ faces (n + 1), (q - 1) ^ F.dim = ∫ θ in (0 : ℝ)..π, rotEnergy q θ ^ n * haar θ')
    code = {'__TNN__': N.block(AMP, 'def TNN'), '__POS__': N.block(AMP, 'def PosData'), '__AMP__': N.block(AMP, 'def amplituhedron'), '__CUTS__': N.block(WAV, 'def cuts'), '__PSI__': N.block(WAV, 'def psi').split('\n  termination_by')[0],
            '__AMPL__': N.block(WAV, 'def amp '), '__COS__': N.block(COS, 'def cosmohedron')}
    N.build('amplituhedron', 'The amplituhedron and its relatives', CITED, BODY, SCRIPT, [('def-s', 'The amplituhedron'), ('poly-s', 'A polygon'), ('wave-s', 'The wavefunction'), ('cos-s', 'The cosmohedron'), ('ass-s', 'Counting faces'), ('code-s', 'The binary code'), ('glue-s', 'Gluing two legs'), ('cdef-s', 'The defect under a code'), ('thr-s', 'The throat over a lattice'), ('dual-s', 'The duality'), ('fab-s', 'The duality on the fabric'), ('cen-s', 'The duality of SU(2)'), ('sha-s', 'The two shadows'), ('par-s', 'Two parities'), ('one-s', 'One transform'), ('open-s', 'What is missing'),
            ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
