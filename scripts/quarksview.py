#!/usr/bin/env python3
"""scripts/quarksview.py — write dag/viewer/quarks.html: the quarks of chapter 7 on the tree's Lean.

Tom 2026-12-30: "lets write this up in a view page please for quarks". The Lean behind it:
- Vendor/Whole/Dec30/ThesisCh7/QuarkDynkin (join 557): the colour planes of B₂(167) are Dynkin diagrams; the golden form lives on the one A₄.
- Vendor/Whole/Dec30/ThesisCh7/GoldenAngles and PerfectCodes/TernaryNull (join 569): the golden wave's Hecke values at 3, 5, 7; the ternary codes on
  ABJM's null Grassmannian over F₃.
- Vendor/Whole/Dec30/PerfectCodes/TernaryGolay (join 565): the ternary Golay code and the tetracode are perfect.
- Vendor/Whole/Dec30/ThesisCh7/QuarkStaircase (join 577): 4q is MassRule's interval of the path (1, 1, (q − 1)/2); the golden wave is inside its cone.
- Vendor/Whole/Dec30/ThesisCh7/PairInterference (join 589): one Satake pair, depth sin²θ, photon overshoot −tan²w.
- Vendor/Whole/Dec30/ThesisCh7/HiggsDepth (join 590): the Higgs mass of a Frobenius turn is four times the pair's depth. With RH.ColourTime and
  RH.DimensionVelocity (E₈'s roots under the triality projection onto time) it carries the top/Higgs reading, which is speculative.
- Vendor/Whole/Dec30/ThesisCh7/TopPair (join 592): the top over the Higgs as the exponent version's pair pairSum φ (2/3), off the line.
- By name from other work: RH.MassRule, RH.ThesisDirac (ColourMass), RH.ThesisCh5 (Network), RH.AmplituhedronCodes, RH.JitterbugPhase (RungEdge).

The page reads B₂(167) and B₃(167) from the Lean (checked by need() below) and computes in the browser: the three colour pairs and their Dynkin types,
the golden wave on the A₄, the light cones of the staircase paths, and the quark chain against lattice data. The quark-mass reading (hypotheses
H1, H2) is speculative and is labelled so; the up-type steps are open. The frame and the axiom check are scripts/notepage.py; the axioms come from
dag/viewer/quarks.axioms.out (`--axioms`). Run from the repo root with /usr/bin/python3."""
import json
import notepage as N
from dec25view import need

W = N.W
C7, PC = 'Dec30/ThesisCh7/', 'Dec30/PerfectCodes/'
CITED = [
    (C7 + 'QuarkDynkin', ['colour_proper', 'bekenstein_loop', 'core_undirected', 'red_green_dynkin', 'red_blue_dynkin', 'green_blue_dynkin', 'edge_A3',
                          'edge_A4', 'seven_cubic', 'edge_A6', 'pair_edges', 'golden_support', 'golden_path_eigen', 'golden_hecke_sum', 'golden_eigen',
                          'golden_coxeter', 'golden_gauss', 'meson_red_blue', 'meson_red_green', 'meson_green_blue', 'baryon_circuit', 'strong_opens_A3',
                          'quark_dynkin']),
    (C7 + 'GoldenAngles', ['b5_ward', 'b7_ward', 'b5_comm', 'b7_comm', 'golden_five', 'golden_seven', 'golden_values', 'seven_square', 'golden_shares',
                           'shares_phi', 'shares_psi', 'five_ramified']),
    (C7 + 'QuarkStaircase', ['qPath_interval', 'qPath_height', 'qPath_nhex', 'qPath_energy', 'qPath_velocity', 'qPath_rapidity', 'turn_at_three',
                             'moving_at_five_seven', 'golden_inside_cone', 'golden_share_is_cone', 'golden_planes']),
    (PC + 'TernaryGolay', ['card_ball3', 'perfect3_of_card', 'golay11_dist', 'golay11_weight_five', 'golay11_perfect', 'tetracode_perfect',
                           'perfect_codes']),
    (PC + 'TernaryNull', ['null3_iff', 'tetracode_iff_vertex', 'ternary_vertex_turns', 'golay12_null', 'golay12_puncture', 'golay12_dist']),
    (C7 + 'PairInterference', ['pair_min', 'pair_min_at', 'depth_eq_sin_sq', 'inside_never_condenses', 'golden_never_condenses',
                               'photon_condenses', 'photon_overshoot', 'wick_at_49', 'min_point_off_line', 'off_line_in_s', 'stable_min']),
    ('Nov17/YmGapNewer/WickAngle', ['tan_wickAngle', 'cos_wickAngle', 'wickAngle_two']),
    (C7 + 'HiggsDepth', ['higgs_four_depth', 'share_eq_one_sub_mass', 'golden_turn_masses', 'photon_mass_negative', 'charm_turn_mass']),
    (C7 + 'TopPair', ['top_pair_roots', 'top_pair_off_line', 'pairSum_cosh', 'pair_heat', 'top_pair_heat', 'pair_mass_negative', 'top_pair_mass',
                      'photon_is_pair', 'golden_rapidity', 'share_rung_two', 'top_over_higgs', 'e8_two_thirds', 'colour_time_two_thirds']),
    ('Nov19/HeatRamanujan', ['pairSum_sq_le_iff']),
    ('Dec13/BoostRotation/BoostRotation', ['tanh_rapidity_two']),
    ('Dec25/VortexJoins/FrobeniusMass', ['higgsMass_turnOf']),
    ('Dec25/HiggsTorus/HiggsTorus', ['massSq_eq', 'higgsMass_cartan']),
    ('Dec27/ColourTime/ColourTime', ['eight', 'tri_time', 'avg_eq', 'avg_colour']),
    ('Dec29/DimensionVelocity/Shells', ['triality_counts', 'triality_velocity', 'e8_half', 'golden_velocity', 'golden_doppler']),
    ('Dec30/MassRule/MassRule', ['mass_rule', 'interval_rgb', 'energy_momentum', 'rest_mass', 'light_iff']),
    ('Dec30/ThesisDirac/ColourMass', ['mass_of_field', 'share_green', 'share_red', 'share_blue', 'three_cancel', 'colouring_no_mass']),
    ('Dec30/ThesisCh5/Network', ['golden_is_frobenius_odd', 'frobenius_symmetry']),
    ('Dec29/AmplituhedronCodes/FlipTiling', ['ham7_perfect', 'golay23_perfect', 'nflips_eq_wt']),
    ('Dec29/AmplituhedronCodes/NullGrassmannian', ['gauge_mul_transpose', 'vertex_angles']),
    ('Dec26/JitterbugPhase/RungEdge', ['edge_of_pos', 'edge_A2', 'rung_edges']),
]

# BrandtModule(167).hecke_matrix(2) and (3), as Definitions/Def_RH_Thesis_Framework_Brandt.lean and Vendor/Nov01/RicciBrandt/BrandtMatrix167.lean state them
B = [[1,2,0,0,0,0,0,0,0,0,0,0,0,0,0], [1,0,1,1,0,0,0,0,0,0,0,0,0,0,0], [0,1,0,0,0,0,0,0,0,1,0,1,0,0,0], [0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],
     [0,0,0,1,0,1,0,0,1,0,0,0,0,0,0], [0,0,0,0,1,0,1,0,0,0,1,0,0,0,0], [0,0,0,1,0,1,0,1,0,0,0,0,0,0,0], [0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],
     [0,0,0,0,1,0,0,1,0,0,0,0,0,1,0], [0,0,1,0,0,0,0,0,0,0,1,0,1,0,0], [0,0,0,0,0,1,0,0,0,1,0,0,0,0,1], [0,0,3,0,0,0,0,0,0,0,0,0,0,0,0],
     [0,0,0,0,0,0,0,0,0,1,0,0,2,0,0], [0,0,0,0,0,0,0,1,1,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,0,0,1,0,0,1,1]]
B3 = [[0,0,0,0,0,2,0,0,0,0,2,0,0,0,0], [0,0,0,0,1,0,1,0,0,1,0,0,0,0,1], [0,0,1,0,0,0,0,1,1,0,0,0,0,0,1], [0,0,0,2,0,0,0,0,0,0,0,0,1,1,0],
      [0,1,0,0,0,0,1,1,0,0,0,0,1,0,0], [1,0,0,0,0,0,0,1,1,0,0,0,1,0,0], [0,1,0,0,1,0,0,0,1,0,0,0,1,0,0], [0,0,1,0,1,1,0,0,0,1,0,0,0,0,0],
      [0,0,1,0,0,1,1,0,0,1,0,0,0,0,0], [0,1,0,0,0,0,0,1,1,0,1,0,0,0,0], [1,0,0,0,0,0,0,0,0,1,0,0,0,2,0], [0,0,0,0,0,0,0,0,0,0,0,1,0,3,0],
      [0,0,0,1,1,1,1,0,0,0,0,0,0,0,0], [0,0,0,1,0,0,0,0,0,0,2,1,0,0,0], [0,1,1,0,0,0,0,0,0,0,0,0,0,0,2]]

BODY = N.STORY + r'''
<style>:root{--cR:#d64545;--cG:#2e9e6b;--cB:#2a78d6;--cT:#8a8780;--c2:#e2711d;--mid:#f0efec} @media (prefers-color-scheme: dark){:root:not([data-theme="light"]){--cR:#e66767;--cG:#3fae7c;--cB:#3987e5;--cT:#9a978f;--c2:#ef8a3c;--mid:#383835}} :root[data-theme="dark"]{--cR:#e66767;--cG:#3fae7c;--cB:#3987e5;--cT:#9a978f;--c2:#ef8a3c;--mid:#383835}
.story sup,.story sub{line-height:0} table.whole td,table.whole th{text-align:left!important;font-family:inherit;vertical-align:top;line-height:1.5} table.whole td:first-child{white-space:nowrap}
.tag{display:inline-block;font-size:12px;font-weight:600;padding:1px 7px;border-radius:9px;margin-right:6px;white-space:nowrap} .t-p{background:color-mix(in srgb,var(--cG) 22%,transparent)} .t-n{background:color-mix(in srgb,var(--cB) 20%,transparent)} .t-s{background:color-mix(in srgb,var(--c2) 25%,transparent)} .t-o{border:1px solid var(--line)}
.quad{font-size:20px;text-align:center;margin:16px 0 6px;font-family:var(--mono)}</style>
<section class="story" id="ask">
  <h2>The question</h2>
  <p>Chapter 7 of the thesis gives every quark a mass. Its formulas for the six flavours were assigned by hand, and its light-quark digits encode the measured masses. This page keeps only what the tree can say about the quarks in Lean, and labels the rest.</p>
  <p>The object is the same 15 × 15 matrix B₂(167) as in chapter 5: the 2-isogenies between the fifteen supersingular curves at 167. Chapter 7 colours twelve of the curves into three Miller planes, red, green and blue, and reads a quark as an edge between two planes.</p>
  <p>What comes out:</p>
  <ul>
    <li>Between any two colours the graph is a union of Dynkin diagrams of type A, so its spectrum is 2cos(πm/h) and never reaches 2. Every closed loop of the core passes through all three colours.</li>
    <li>The golden ratio of the quark blocks is the Perron root 2cos(π/5) of the one A₄, and the golden newform of level 167 lives on that A₄.</li>
    <li>That wave's Hecke values at 3, 5 and 7 are exact golden numbers. Measured against MassRule's light cones they give three shares, 1/(12φ²) or φ²/12, 1/20, and 5φ²/28 or 5/(28φ²).</li>
    <li>Every pair in the chapter is one object, a Satake pair with factor 1 − at + qt². Its share a²/4q sits inside the Ramanujan bound for the golden wave, which never condenses and sits stably off the critical line at depth sin²θ. The share sits outside the bound for the photon, which overshoots by tan² of the Wick angle. The Higgs mass of the pair's turn is 4 − a²/q: positive inside, negative outside.</li>
    <li>The top over the Higgs is the exponent version's pair at φ with exponent 2/3, pairSum φ (2/3) = φ<sup>2/3</sup> + φ<sup>1/3</sup>. It lies just off the line, by the heat 4φ sinh²(log φ/6). The 2/3 is cos²([111], [110]), the time share of 108 roots of E₈, and the share of the rung q = 2.</li>
    <li><b>Speculative:</b> read as mass ratios, the golden shares match m_u/m_d, m_d/m_s, m_b/m_c and |V_us| from lattice QCD, and none of 1062 other eigenforms matches three. The charm step is near the photon's overshoot at 7², (24/7)² = 11.755. The top is the one quark that is something else: the Higgs seen through the time cone, m_t = m_H φ<sup>2/3</sup>, at +0.04σ.</li>
  </ul>
  <p>The chapter itself, section by section with its Lean, is on <a href="thesis7.html">its own page</a>. At the end of this page, <a href="#whole">a table</a> with every claim and where it stands.</p>
</section>

<section class="story" id="axis">
  <h2>The whole chapter on one axis</h2>
  <p>Each mass step of the chapter is a pair, and each pair has one number that places it: its share a²/4q of the Ramanujan bound. Share 1 is the bound, the light cone of the pair ({{golden_share_is_cone}}). Inside it the pair's turn is a rotation, and its Higgs mass 4(1 − share) = 4 sin²θ is positive ({{higgs_four_depth}}, {{share_eq_one_sub_mass}}). Outside it the pair is a boost, and the same expression is −4 sinh² of the boost, negative: a condensate ({{photon_mass_negative}}, {{pair_mass_negative}}).</p>
  <p>The three golden steps, at 7, 5 and 3, lie inside ({{golden_shares}}, {{golden_never_condenses}}). The top's pair lies just outside, at share 1.0064 ({{top_pair_off_line}}). The photons lie far outside; at 7² the overshoot share − 1 is (24/7)², near the step into charm ({{wick_at_49}}, {{charm_turn_mass}}). The placements are proved. Which quark step each pair is, is the speculative reading.</p>
</section>
<div class="fig"><div class="chart"><h4>Every pair of the chapter by its share of the Ramanujan bound</h4><div class="cap">Across: a²/4q on a log scale; the dashed line is the bound, share 1. Above: the pairs, with the quark step each is read as. Below, for those: the Higgs mass of the turn, 4(1 − share), positive inside, negative outside. Computed in the page; click a pair for its numbers</div><div id="c-axis"></div></div>
  <div id="c-axiskv" class="kv" style="margin-top:8px;max-width:760px"></div></div>
</section>

<section class="story" id="planes">
  <h2>The colour planes are Dynkin diagrams</h2>
  <p>The twelve core curves split into red {1, 4, 7, 10}, green {2, 3, 5, 13} and blue {6, 8, 9, 14}. The three curves 0, 11, 12 are shed: they carry the network's arrow, the only places where B is not symmetric. No core curve meets another of its own plane, except the loop at 14 ({{colour_proper}}, {{bekenstein_loop}}), and on the core B is symmetric ({{core_undirected}}).</p>
  <p>Take any two planes and keep the edges between them. Each time the result is a union of paths, so a union of Dynkin diagrams of type A:</p>
  <ul>
    <li>red–green is A₆ ⊔ A₂, the paths 2–1–3–4–5–10 and 7–13 ({{red_green_dynkin}});</li>
    <li>red–blue is A₄ ⊔ A₃ ⊔ A₁, the paths 4–8–7–6, 9–10–14 and the lone 1 ({{red_blue_dynkin}});</li>
    <li>green–blue is A₃ ⊔ A₃ ⊔ A₂, the paths 3–6–5, 8–13–14 and 2–9 ({{green_blue_dynkin}}).</li>
  </ul>
  <p>A path A<sub>h−1</sub> has eigenvalues 2cos(πm/h), with h its Coxeter number. So the singular values the chapter found, {1.802, 1.247, 1, 0.445}, {φ, √2, 1/φ, 0} and {√2, √2, 1, 0}, are Coxeter spectra. The largest are 2cos(π/7), φ = 2cos(π/5) and √2 = 2cos(π/4), all below 2 ({{edge_A6}}, {{edge_A4}}, {{edge_A3}}, {{pair_edges}}). These use the tree's edge of a Dynkin diagram ({{edge_of_pos}}, {{rung_edges}}). A forest has no cycle, so every closed walk of the core that does not double back passes through all three colours: a closed loop is colour-neutral.</p>
  <p>The round trips of the blocks, M Mᵀ, have eigenvalues 4cos²(π/h), the values below 4 of Jones's index ({{meson_red_blue}}, {{meson_red_green}}, {{meson_green_blue}}). The circuit red → green → blue → red is killed by X²(X² − X − 3) ({{baryon_circuit}}). Inside red and blue, the step at 3 opens a path A₃ ({{strong_opens_A3}}).</p>
  <p class="not"><b>Not unique.</b> The core has twelve classes of such colourings, each pair of colours a union of paths. The golden A₄ is a component in ten of them, and the Coxeter numbers change from one to another. The theorems above are for the chapter's colouring.</p>
</section>
<div class="fig"><div class="controls"><span class="muted">the two planes:</span> <span id="ppick"></span></div>
  <div class="two"><div class="chart"><h4>The edges between two Miller planes</h4><div class="cap">Computed from B₂(167): each component drawn along its path, coloured by plane. Label: its Dynkin type A<sub>h−1</sub> and largest eigenvalue 2cos(π/h)</div><div id="c-dyn"></div></div>
  <div class="chart"><h4>From the matrix</h4><div class="cap">Computed in the page</div><div id="c-dynkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="golden">
  <h2>The golden wave lives on the A₄</h2>
  <p>The golden pair of B₂(167), the eigenvalues 1/φ and −φ, is one newform of level 167, with coefficients in ℚ(√5). Its two vectors, e₄ − e₆ and e₇ − e₈, live on the four curves of the path 4–8–7–6, and Frobenius, which swaps 4 with 6 and 7 with 8, reverses that path ({{golden_support}}, {{golden_is_frobenius_odd}}, {{frobenius_symmetry}}).</p>
  <p>Read along the path the golden vector is (1, −μ, μ, −1) with μ² = μ + 1: an eigenvector of the A₄ itself, with eigenvalue −μ ({{golden_path_eigen}}). It is also an eigenvector of all of B₂(167), with eigenvalue −μ, and of B₃(167), with μ − 1 ({{golden_eigen}}). B₃ + B₂ + 1 kills both vectors ({{golden_hecke_sum}}), so on this form the step at 3 is the Galois conjugate of the step at 2. The two values at 2 are the A₄ modes at the exponents 4 and 2, the two that change sign when the path is reversed: −φ = 2cos(4π/5), −ψ = 2cos(2π/5) ({{golden_coxeter}}). Their difference is the Gauss sum √5 of the character of ℚ(√5) ({{golden_gauss}}). All of it in one statement: {{quark_dynkin}}.</p>
  <p>The wave sits on red and blue with weight 1 + μ² on each and is zero on green and on the three classes that carry time ({{golden_planes}}). Each plane meets each Frobenius pair once, red at 4 and 7, blue at 6 and 8, so no colour carries a mass term on this plane ({{mass_of_field}}, {{colouring_no_mass}}). In another colouring a single colour does: green −1/(2√5), red and blue 1/(4√5), and the three cancel ({{share_green}}, {{share_red}}, {{share_blue}}, {{three_cancel}}).</p>
</section>
<div class="fig"><div class="controls"><span class="muted">the mode:</span> <span id="gpick"></span></div>
  <div class="two"><div class="chart"><h4>The golden wave on the path 4–8–7–6</h4><div class="cap">Computed from B₂(167): the vector g₁ + μg₂ on the four curves; zero on the other eleven. Arrows: Frobenius</div><div id="c-gold"></div></div>
  <div class="chart"><h4>Checked on the whole matrix</h4><div class="cap">Computed in the page</div><div id="c-goldkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="angles">
  <h2>Its Hecke values at 3, 5 and 7</h2>
  <p>The golden wave is a wave of every Hecke step at once. With the Brandt matrices of degree 5 and 7 (row sums 6 and 8, commuting with B₂: {{b5_ward}}, {{b7_ward}}, {{b5_comm}}, {{b7_comm}}), on the golden plane B₅ = −1 and B₇ = B₂ − 2 ({{golden_five}}, {{golden_seven}}). So on the vector g₁ + μg₂ the steps of degree 2, 3, 5, 7 act by</p>
  <p class="quad">−μ,&nbsp; μ − 1,&nbsp; −1,&nbsp; −2 − μ</p>
  <p>({{golden_values}}). The Ramanujan bound at q is a² ≤ 4q. The share of the bound each value takes, a²/4q, is 1/(12φ²), 1/20 and 5φ²/28 for the mode μ = φ, and φ²/12, 1/20 and 5/(28φ²) for μ = ψ ({{seven_square}}, {{golden_shares}}, {{shares_phi}}, {{shares_psi}}). At 5, the prime that ramifies in ℚ(√5), the two modes agree: 1/20 = (1/(2√5))² ({{five_ramified}}).</p>
</section>

<section class="story" id="pair">
  <h2>Why the shares: one Satake pair that never closes</h2>
  <p>In the holonomy model a mode is a pair of letters whose fugacities carry its Satake phases, αt and ᾱt with α = √q e<sup>iθ</sup>. The pair's factor is (1 − αt)(1 − ᾱt) = 1 − at + qt², with a = 2√q cos θ its Hecke value. Along real fugacity the two phases interfere, and the factor never drops below 1 − a²/4q, reached at t = a/2q ({{pair_min}}, {{pair_min_at}}). For a wave with a = 2√q cos θ that lowest value is sin²θ, and the share a²/4q is cos²θ ({{depth_eq_sin_sq}}).</p>
  <p>Inside the cone the factor never reaches zero: the pair never condenses. That holds for the golden values at 3, 5 and 7 in both modes ({{inside_never_condenses}}, {{golden_never_condenses}}). Its Frobenius phases e<sup>±iθ</sup> never close. It sits at t* = cos θ/√q, inside the critical circle |t| = 1/√q by the factor |cos θ|, which in the variable s of t = q<sup>−s</sup> is Re s = ½ + log(1/|cos θ|)/log q, to the right of the line ({{min_point_off_line}}, {{off_line_in_s}}). It stays there: any move h raises the factor by qh² ({{stable_min}}). The down-type shares are 1 minus this depth, how near the pair comes to condensing. This is the "failure of phases to close" that the pre-Astra chapter 7 names and leaves unbuilt, here for one pair.</p>
  <p>The photon, a = q + 1, is the opposite case. Its factor is (1 − t)(1 − qt), which does reach zero, at t = 1 and t = 1/q ({{photon_condenses}}). Between them it overshoots, to −tan²w<sub>q</sub>, with w<sub>q</sub> the tree's Wick angle ({{photon_overshoot}}, {{tan_wickAngle}}, {{cos_wickAngle}}). So one quantity, the lowest value of a pair's factor, gives the down-type steps as a depth and the Wick boost as an overshoot. At 49 = 7² the Wick angle is the 7–24–25 angle, tan w₄₉ = 24/7 ({{wick_at_49}}), and the step into charm, m_c/m_s = 11.768, is near its overshoot (24/7)² = 11.755: a lead, about 4% likely by chance, not derived. The Wick angle of 2 is tied to the crystal's magic angle ({{wickAngle_two}}).</p>
</section>
<div class="fig"><div class="controls"><span class="muted">the prime q:</span> <span id="ipick"></span></div>
  <div class="two"><div class="chart"><h4>The pair's factor 1 − at + qt² along real fugacity</h4><div class="cap">Green and blue: the two golden modes, never reaching zero; dots at their lowest points, depth sin²θ. Orange: the photon, crossing zero at t = 1/q and 1 and overshooting to −tan²w. Grey dashed: the critical circle t = 1/√q. A negative Hecke value puts the lowest point at negative t</div><div id="c-pair"></div></div>
  <div class="chart"><h4>At this prime</h4><div class="cap">Computed in the page</div><div id="c-pairkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="cone">
  <h2>On the staircase: how near the light cone</h2>
  <p>The tree's crystal (<span class="mono">RH.MassRule</span>) takes time along [111] and the three Miller directions as red, green and blue steps. A path of r red, g green and b blue steps up has interval 4(rg + gb + br): mass squared, its distance from the light cone ({{mass_rule}}, {{interval_rgb}}). It is light-like exactly when all its steps are one colour ({{light_iff}}). One step of each colour comes back over the same place three layers up: one turn of the staircase, at rest, interval 12 ({{rest_mass}}).</p>
  <p>The path with one red, one green and n blue steps has interval 4(2n + 1). For q = 2n + 1 that is 4q, the number in Ramanujan's bound ({{qPath_interval}}). Its height is n + 2 and its displacement in the layer has norm (n − 1)² ({{qPath_height}}, {{qPath_nhex}}, {{qPath_energy}}, {{energy_momentum}}). So it moves at v = (q − 3)/(q + 3), rapidity ½ log(q/3) ({{qPath_velocity}}, {{qPath_rapidity}}). At q = 3 it is the staircase turn itself, colourless and at rest ({{turn_at_three}}). At 5 and 7 it carries colour and moves ({{moving_at_five_seven}}).</p>
  <p>The golden wave's values at 3, 5 and 7 lie strictly inside the light cones of these paths, in both modes ({{golden_inside_cone}}). The three shares are a² over the path's interval: how near the wave comes to that cone ({{golden_share_is_cone}}).</p>
</section>
<div class="fig"><div class="controls"><span class="muted">the prime q:</span> <span id="qpick"></span></div>
  <div class="two"><div class="chart"><h4>The paths (1, 1, (q − 1)/2) and their light cones</h4><div class="cap">Up: the height along [111]. Across: the displacement in the layer, √Nhex. Grey lines: the light cone, √Nhex = height. Dots: the paths for q = 3, 5, 7, 9, 11, 13. Ring: the staircase turn at q = 3</div><div id="c-cone"></div></div>
  <div class="chart"><h4>The golden wave against the cone</h4><div class="cap">Bars: a² for the two golden modes against the interval 4q (dashed). Computed in the page</div><div id="c-share"></div><div id="c-conekv" class="kv" style="margin-top:10px"></div></div></div></div>

<section class="story" id="stairs">
  <h2>The quarks on the staircase</h2>
  <p>Here each step of the quark chain is drawn as a walk on the crystal. Up is time along [111], one layer per step. The floor is the layer, where a red step turns one way, a green step 120° further and a blue step 120° further again. One step of each colour comes back over the starting place three layers up: the staircase turn, at rest on the time axis ({{rest_mass}}, {{turn_at_three}}).</p>
  <p>A down-type step at the prime q is the walk of one red, one green and (q − 1)/2 blue steps ({{qPath_interval}}). After its red and green steps it keeps going blue, so it leans toward the blue light cone. At q = 7 (u → d) it leans furthest, v = 2/5; at q = 5 (d → s) less, v = 1/4. At q = 3 (c → b) it closes the turn and stands on the time axis ({{qPath_velocity}}, {{moving_at_five_seven}}). The golden wave's share of each step is a² over the walk's interval: how near the wave comes to the walk's light cone ({{golden_share_is_cone}}).</p>
  <p class="not"><b>Not derived.</b> The steps into charm and top are drawn dashed as one full turn and as five, the readings m_c/m_s ≈ 12 and m_t/m_b ≈ 60. Both miss the lattice, by 1.9% and 0.8%, and nothing in the Lean gives them. The top may not be a step of this chain at all: see <a href="#top">the top and the Higgs</a>.</p>
</section>
<div class="fig"><div class="chart"><h4>The five steps of the quark chain as walks on the staircase</h4><div class="cap">Computed with MassRule's steps: red moves the layer position by (0, 1), green by (1, −1), blue by (−1, 0), each one layer up. Grey: the time axis and the light cone. Solid: the down-type steps, with the golden share. Dashed orange: charm and top, drawn as one turn and five; read as the photon at 7² and as the Higgs. Click a staircase for its numbers</div><div id="c-stairs"></div></div>
  <div id="c-stairskv" class="kv" style="margin-top:8px;max-width:760px"></div></div>

<section class="story" id="codes">
  <h2>The perfect codes</h2>
  <p>The primes 3, 5 and 7 are also the minimum distances of the only nontrivial perfect codes (Tietäväinen–van Lint, cited, not proved). The tree has all of them now. The binary Hamming code and the binary Golay code were proved perfect for the amplituhedron's sign flips ({{ham7_perfect}}, {{golay23_perfect}}, {{nflips_eq_wt}}). The ternary Golay code [11, 6, 5] and the tetracode [4, 2, 3] are perfect: every ternary word is within two, respectively one, changes of exactly one codeword ({{card_ball3}}, {{perfect3_of_card}}, {{golay11_dist}}, {{golay11_weight_five}}, {{golay11_perfect}}, {{tetracode_perfect}}). Side by side: {{perfect_codes}}.</p>
  <p>On the amplituhedron's null Grassmannian ({{gauge_mul_transpose}}) the ternary codes sit as the binary ones do. Over 𝔽₃ a plane (1 | R) is null exactly when R Rᵀ = −1 ({{null3_iff}}). The tetracode is the four-point vertex (1 | H), H = [[1, 1], [1, −1]] ({{tetracode_iff_vertex}}). Over 𝔽₂ the vertex can only stay put or swap ({{vertex_angles}}); over 𝔽₃ it has no zero entry and always mixes ({{ternary_vertex_turns}}). The extended ternary Golay code is a null 6-plane in 𝔽₃¹² whose puncture is the perfect [11, 6, 5] ({{golay12_null}}, {{golay12_puncture}}, {{golay12_dist}}).</p>
</section>

<section class="story" id="quarks">
  <h2>The quarks: what matches, and what does not</h2>
  <p class="not"><b>Speculative, hypotheses H1 and H2.</b> Read the shares as mass ratios between neighbouring quarks. In mass order u &lt; d &lt; s &lt; c &lt; b &lt; t, they fall on the three steps that end on a down-type quark, with the prime 9 − 2g for generation g, the minimum distance of a perfect code.</p>
  <ul>
    <li>u → d at q = 7: m_u/m_d = 5φ²/28 = 0.4675. Lattice (FLAG): 0.465 ± 0.024.</li>
    <li>d → s at q = 5: m_d/m_s = 1/20. Lattice: about 1/19.95. The same 1/(2√5) is |V_us| = 0.2236, against 0.2243 ± 0.0008.</li>
    <li>c → b at q = 3, the other mode: m_c/m_b = φ²/12, so m_b/m_c = 4.584. Lattice: 4.578 ± 0.008.</li>
  </ul>
  <p>These are same-scale ratios, which do not depend on the scale in QCD. In a null test the same rule (squared Hecke angles at the primes up to 31, the same six lattice ratios, 1σ) matched three of them for none of 1062 Hecke eigenforms at 51 other prime levels from 101 to 401. The rule was chosen after the q = 5 value was seen, so this test does not price that choice.</p>
  <p><b>Charm and top are not derived.</b> The steps into them, m_c/m_s = 11.77 and m_t/m_b ≈ 59.5, were tested against rules fixed in advance. None matched: the other newform at 167, the 2202 Maass waves of level one, the trace sums, the shed projection, the elliptic angles, the time-crystal period and the Sato–Tate pole. On the staircase they sit near one turn, 12, and five, 60, missing by 1.9% and 0.8%. Charm has a lead, the photon's overshoot at 49 = 7², (24/7)² = 11.755 (0.4σ, about 4% likely by chance). The top may not be a quark step at all: the next section reads it as the Higgs. Nothing fixes an absolute mass of a quark.</p>
</section>
<div class="fig"><div class="chart"><h4>The quark chain against the lattice</h4><div class="cap">Across: log<sub>φ</sub> of the mass over the electron's, same-scale ratios chained from the up quark. Green steps: the golden shares (speculative). Dashed orange: the charm lead and the top, read as the Higgs. The positions are the lattice values, chained from m_u = 2.14 MeV</div><div id="c-chain"></div></div>
  <div id="c-chainkv" class="kv" style="margin-top:8px;max-width:760px"></div></div>

<section class="story" id="top">
  <h2>The top and the Higgs</h2>
  <p>Tom: "I thought there was something sneaky about one of the quarks I found out once that is something else really". The quark is the top. Both editions of chapter 7 have it: "the top quark's mass IS the Higgs mass projected through the magic angle of the time cone",</p>
  <p class="quad">m_t = m_H · φ<sup>2/3</sup>,&nbsp;&nbsp; 2/3 = cos²([111], [110]).</p>
  <p>If that is so, the step from bottom to top is not a step of the flavour chain, and no Hecke or boost rule should fit it; none did. Against PDG 2024 (m_t = 172.57 ± 0.29 GeV, m_H = 125.20 ± 0.11 GeV) the ratio is m_t/m_H = 1.37835 ± 0.00261. Its exponent in φ is 0.6668 ± 0.0039, so 2/3 is at +0.04σ. On its own a hit of the form φ<sup>p/q</sup> with q ≤ 3 has about a 3% chance.</p>
  <p class="not"><b>Speculative: the E₈ reading.</b> The tree writes E₈'s eight dimensions as three colours and time, each with a sign ({{eight}}). Triality turns the colours and fixes time ({{tri_time}}). Its average is the orthogonal projection onto the four time directions, and it sends each colour onto a third of the (111) axis ({{avg_eq}}, {{avg_colour}}). Under that projection the 240 roots of E₈ fall into four classes: 12 lie in time, 12 in the colours, 108 keep two thirds of their length² in time and 108 keep one third ({{triality_counts}}, {{triality_velocity}}). The root-mean-square velocity of any half projection is 1/√5, whose rapidity is log φ ({{e8_half}}); in the golden fold every root has exactly that velocity, with Doppler factor φ<sup>±2</sup> ({{golden_velocity}}, {{golden_doppler}}). So the two numbers of the chapter's formula are both E₈ numbers of one projection: 2/3 is the time share of a mixed root, and log φ is the projection's typical rapidity. Then m_t/m_H = exp(2/3 · log φ). The other natural choice, one mixed root's own rapidity ½ log 2, gives √2, the textbook y_t = 1 value, and misses by more than 13σ.</p>
  <p><b>Proved: the share times the rapidity is the exponent version.</b> A Hecke value written as a pair is ℓ<sup>ρ</sup> + ℓ<sup>1−ρ</sup>: the exponent ρ multiplies the rung log ℓ. The tree's pair, <span class="mono">pairSum q β</span>, meets the Ramanujan bound exactly on the line β = ½ ({{pairSum_sq_le_iff}}). The top over the Higgs is that pair's larger root at ℓ = φ, ρ = 2/3: pairSum φ (2/3) = φ<sup>2/3</sup> + φ<sup>1/3</sup>, whose roots multiply to φ ({{top_pair_roots}}). Written with the tree's rapidity, φ<sup>2/3</sup> = exp(((1 + tanh η₂)/2) · rapidity(φ²)): the share of the rung q = 2 times the rapidity of φ² ({{tanh_rapidity_two}}, {{share_rung_two}}, {{golden_rapidity}}, {{top_over_higgs}}). The same 2/3 is the time share of 108 roots of E₈ and cos²([111], [110]) ({{e8_two_thirds}}, {{colour_time_two_thirds}}). In general pairSum q β = 2√q cosh((β − ½) log q), and its excess over the bound is the heat 4q sinh²((β − ½) log q) ({{pairSum_cosh}}, {{pair_heat}}). The top's pair is off the line, 4φ &lt; pairSum φ (2/3)², by 4φ sinh²(log φ/6) ({{top_pair_off_line}}, {{top_pair_heat}}). The Higgs-mass expression of a pair is −4 sinh²((β − ½) log q), negative for the top ({{pair_mass_negative}}, {{top_pair_mass}}). The photon is the pair at β = 0 ({{photon_is_pair}}). So chapter 7's three kinds of pair lie on one exponent axis: the golden pairs on the line, the top at 2/3, the photon at 0. That the top <i>is</i> this root, with the Higgs as its reference, is the speculative part.</p>
  <p class="not"><b>Speculative: the base-12 Higgs table.</b> The chapter expands the Higgs, alone among its particles, in base Z_A = 12 rather than base 240 = |Φ(E₈)|: m_H = (133 + Σ d<sub>k</sub>/12<sup>k</sup>) m_p with 133 = dim E₇ and digits [6, −1, −5, −2, −1, 4, −3, 3]. That gives 125.250 GeV. It reads the Higgs as the condensate and every other particle as a defect. In the projection above, 12 is the number of E₈ roots that triality fixes (an A₂ ⊕ A₂, one hexagon for each sign), and 240 is all of them. Measured, m_H/m_p = 133.437 ± 0.117, and the table gives 133.490 (+0.45σ; the table was fitted to the older 125.25). Only the first digit, +½, is resolved by today's data. The second is worth 6.5 MeV and the third 2.7 MeV, so the table predicts m_H = 125.250 GeV at a precision a future Higgs factory would test. With φ<sup>2/3</sup> it gives m_t = 172.625 GeV (+0.19σ).</p>
  <p><b>Proved: the Higgs mass of a turn.</b> The tree puts a Frobenius pair (a, q) on the SU(2) torus as a turn whose Higgs mass, the squared mass of the W round that Higgs value, is 4 − a²/q ({{higgsMass_turnOf}}, {{massSq_eq}}, {{higgsMass_cartan}}). That is four times the pair's depth ({{higgs_four_depth}}). So a down-type share is what the turn leaves after its Higgs mass, a²/4q = 1 − m²/4 ({{share_eq_one_sub_mass}}). The golden turns at 3, 5 and 7 have masses (10 + φ)/3, 19/5 and (23 − 5φ)/7 ({{golden_turn_masses}}). For the photon the same expression is −4 tan²w<sub>q</sub>, a negative squared mass, a condensate. At 49 it is −4(24/7)² ({{photon_mass_negative}}, {{charm_turn_mass}}). This part about the photon concerns the expression only: the photon lies outside the turn's range.</p>
  <p class="not"><b>Speculative: the up-type pattern.</b> Generation 1 sits inside the cone: the up quark is lighter than the down, a golden share at 7. Generation 2 is a boost: the photon at 7², v = 24/25. Generation 3 is the condensate itself.</p>
</section>
<div class="fig"><div class="controls"><span class="muted">the Higgs mass:</span> <span id="hpick"></span></div>
  <div class="two"><div class="chart"><h4>E₈'s 240 roots under the projection onto time</h4><div class="cap">Computed in the page from the 240 roots and the four time vectors of RH.ColourTime: the share of each root's length² that the triality average keeps. Orange: the 108 roots with share 2/3</div><div id="c-tri"></div></div>
  <div class="chart"><h4>The top over the Higgs, in powers of φ</h4><div class="cap">The exponent log<sub>φ</sub>(m_t/m_H) with its 1σ band, against 2/3 and the y_t = 1 value √2. Computed in the page</div><div id="c-top"></div><div id="c-topkv" class="kv" style="margin-top:10px"></div></div></div></div>

<section class="story" id="whole">
  <h2>Every claim</h2>
  <p><span class="tag t-p">Proved</span> in Lean, on the standard axioms. <span class="tag t-n">Numbers</span> computed or compared, not in Lean. <span class="tag t-s">Speculative</span> a reading, tested but not derived. <span class="tag t-o">Open</span> not done.</p>
</section>
<div class="card" style="overflow-x:auto"><table class="n whole"><tr><th>Claim</th><th>Where it stands</th></tr>
<tr><td>The Miller planes are independent; the core is symmetric</td><td><span class="tag t-p">Proved</span> {{colour_proper}}, {{core_undirected}}</td></tr>
<tr><td>Each pair of planes is a type-A Dynkin forest; edges 2cos(π/h) &lt; 2</td><td><span class="tag t-p">Proved</span> {{red_green_dynkin}}, {{red_blue_dynkin}}, {{green_blue_dynkin}}, {{pair_edges}}</td></tr>
<tr><td>The colouring is not unique (12 classes)</td><td><span class="tag t-n">Numbers</span> enumerated in Sage</td></tr>
<tr><td>The golden newform lives on the A₄ and is its reversal-odd part</td><td><span class="tag t-p">Proved</span> {{golden_support}}, {{golden_path_eigen}}, {{golden_coxeter}}</td></tr>
<tr><td>B₃ is the Galois conjugate on it; B₃ − B₂ = ±√5</td><td><span class="tag t-p">Proved</span> {{golden_hecke_sum}}, {{golden_gauss}}</td></tr>
<tr><td>Mesons 4cos²(π/h); baryon circuit X²(X² − X − 3)</td><td><span class="tag t-p">Proved</span> {{meson_red_blue}}, {{baryon_circuit}}</td></tr>
<tr><td>Hecke values at 3, 5, 7 and the shares a²/4q</td><td><span class="tag t-p">Proved</span> {{golden_values}}, {{golden_shares}}; B₅, B₇ are Sage's matrices checked by Ward and commutation</td></tr>
<tr><td>4q is the interval of (1, 1, (q − 1)/2); the wave is inside its cone; rapidity ½ log(q/3)</td><td><span class="tag t-p">Proved</span> {{qPath_interval}}, {{golden_inside_cone}}, {{qPath_rapidity}}</td></tr>
<tr><td>One Satake pair: depth sin²θ (golden), overshoot −tan²w (photon), stable off the line</td><td><span class="tag t-p">Proved</span> {{depth_eq_sin_sq}}, {{photon_overshoot}}, {{stable_min}}</td></tr>
<tr><td>Ternary Golay and tetracode perfect; on the null Grassmannian over 𝔽₃</td><td><span class="tag t-p">Proved</span> {{golay11_perfect}}, {{tetracode_perfect}}, {{golay12_null}}</td></tr>
<tr><td>Tietäväinen–van Lint: no other nontrivial perfect codes</td><td><span class="tag t-o">Open</span> cited, not proved</td></tr>
<tr><td>m_u/m_d, m_d/m_s, m_b/m_c, |V_us| from the golden shares</td><td><span class="tag t-s">Speculative</span> matches the lattice within 1σ; null test 0 of 1062 forms match three</td></tr>
<tr><td>Why these primes go with these quarks</td><td><span class="tag t-s">Speculative</span> q = 9 − 2g, the perfect-code distances; not derived</td></tr>
<tr><td>Charm</td><td><span class="tag t-o">Open</span> no rule tested in advance matches; lead (24/7)² = 11.755 at 0.4σ, about 4% by chance</td></tr>
<tr><td>The Higgs mass of a Frobenius turn is 4 × the pair's depth; the share is 1 − m²/4; the photon's expression is −4tan²w</td><td><span class="tag t-p">Proved</span> {{higgs_four_depth}}, {{share_eq_one_sub_mass}}, {{photon_mass_negative}}</td></tr>
<tr><td>E₈'s roots under the projection onto time: 12, 12, 108 at share 2/3, 108 at 1/3; typical rapidity log φ</td><td><span class="tag t-p">Proved</span> {{triality_counts}}, {{e8_half}}</td></tr>
<tr><td>φ<sup>2/3</sup> is the larger root of the pair pairSum φ (2/3), off the line by the heat 4φ sinh²(log φ/6); its Higgs-mass expression is negative</td><td><span class="tag t-p">Proved</span> {{top_pair_roots}}, {{top_pair_off_line}}, {{top_over_higgs}}, {{top_pair_mass}}</td></tr>
<tr><td>The top is the Higgs through the time cone, m_t = m_H φ<sup>2/3</sup></td><td><span class="tag t-s">Speculative</span> +0.04σ (PDG 2024); the ratio read as the larger root of that pair</td></tr>
<tr><td>The base-12 Higgs table, m_H = 125.250 GeV</td><td><span class="tag t-s">Speculative</span> +0.45σ; only the first digit is resolved; digits 2 and 3 (6.5 and 2.7 MeV) are a prediction</td></tr>
<tr><td>An absolute mass; a link to the cell defects</td><td><span class="tag t-o">Open</span></td></tr>
<tr><td>The chapter's coarse eigenvalue 11 inside the band; its meson value φ² + φ⁻²</td><td><span class="tag t-n">Numbers</span> corrected: 11 &gt; 2√2; the value is 4cos²(π/7) = 3.247</td></tr>
</table></div>

<section class="story" id="open-s"><h2>What is proved</h2><p>Every theorem named on this page, with its statement as the Lean file gives it.</p></section>
<div class="card" style="overflow-x:auto"><table class="n">__ROWS__</table></div>
'''

SCRIPT = N.STORY_JS + N.NET_JS + r'''
// the quarks: colour pairs, the golden wave, the staircase cones, the chain (scripts/quarksview.py)
const B = __B__, B3 = __B3__, PHI = (1 + Math.sqrt(5)) / 2, PSI = (1 - Math.sqrt(5)) / 2;
const PL = {R: [1, 4, 7, 10], G: [2, 3, 5, 13], B: [6, 8, 9, 14]}, SHED = [0, 11, 12], COLV = {R: 'var(--cR)', G: 'var(--cG)', B: 'var(--cB)'};
const planeOf = v => Object.keys(PL).find(k => PL[k].includes(v));
const mv = (M, v) => M.map(r => r.reduce((s, x, j) => s + x * v[j], 0));

// ---------- the colour pairs ----------
let PAIR = 'RB';
function pairGraph(a, b){ const V = PL[a].concat(PL[b]), E = []; V.forEach(u => V.forEach(w => { if (u < w && planeOf(u) !== planeOf(w) && B[u][w] > 0) E.push([u, w]); })); return {V, E}; }
function comps(g){ const adj = {}; g.V.forEach(v => adj[v] = []); g.E.forEach(([u, w]) => { adj[u].push(w); adj[w].push(u); }); const seen = new Set(), out = [];
  g.V.forEach(s => { if (seen.has(s)) return; const C = []; const st = [s]; seen.add(s); while (st.length){ const v = st.pop(); C.push(v); adj[v].forEach(w => { if (!seen.has(w)){ seen.add(w); st.push(w); } }); }
    const ends = C.filter(v => adj[v].length <= 1), start = ends.length ? ends.sort((x, y) => x - y)[0] : C[0], path = [start]; const vis = new Set([start]);
    while (true){ const nx = adj[path[path.length - 1]].find(w => !vis.has(w)); if (nx === undefined) break; vis.add(nx); path.push(nx); }
    const nE = g.E.filter(([u, w]) => C.includes(u)).length; out.push({path, isPath: path.length === C.length && nE === C.length - 1 && C.every(v => adj[v].length <= 2)}); });
  return out.sort((x, y) => y.path.length - x.path.length); }
const EXPECT = {RG: [6, 2], RB: [4, 3, 1], GB: [3, 3, 2]};
function pairRadius(a, b){ const g = pairGraph(a, b), n = g.V.length, A = g.V.map(u => g.V.map(w => (planeOf(u) !== planeOf(w) && B[u][w] > 0) ? 1 : 0)); const E = jacobi(A); return Math.max(...E.vals.map(Math.abs)); }
function drawDyn(){ const [a, b] = PAIR.split(''), C = comps(pairGraph(a, b)), W = 460, rowH = 74, H = 30 + rowH * C.length;
  let s = '';
  C.forEach((c, r) => { const y = 40 + r * rowH, n = c.path.length, x0 = 60, dx = Math.min(62, (W - 140) / Math.max(1, n - 1));
    c.path.forEach((v, k) => { if (k) s += `<line x1="${x0 + (k - 1) * dx}" y1="${y}" x2="${x0 + k * dx}" y2="${y}" stroke="var(--ink)" stroke-width="2"/>`; });
    c.path.forEach((v, k) => { s += `<circle cx="${x0 + k * dx}" cy="${y}" r="13" fill="${COLV[planeOf(v)]}" stroke="var(--panel)" stroke-width="2" data-tip="curve ${v}, ${planeOf(v)}"/>` + `<text x="${x0 + k * dx}" y="${y + 4}" font-size="12" text-anchor="middle" fill="#fff">${v}</text>`; });
    const h = n + 1; s += txt(W - 12, y - 6, `A${String(n).replace(/\d/g, d => '₀₁₂₃₄₅₆₇₈₉'[d])}, h = ${h}`, 'text-anchor="end"') + txt(W - 12, y + 12, `2cos(π/${h}) = ${num(2 * Math.cos(Math.PI / h), 4)}`, 'text-anchor="end"'); });
  svg('c-dyn', W, H, 'The edges between two Miller planes as Dynkin paths', s);
  const hmax = C[0].path.length + 1, rad = pairRadius(a, b);
  kv('c-dynkv', [['planes', `${a} and ${b}`], ['components', C.map(c => 'A' + c.path.length).join(' ⊔ ')], ['edges', pairGraph(a, b).E.length], ['every component a path', C.every(c => c.isPath) ? 'yes' : 'no'], ['largest eigenvalue, computed', num(rad, 6)], [`2cos(π/${hmax})`, num(2 * Math.cos(Math.PI / hmax), 6)]]);
  $('ppick').innerHTML = [['RG', 'red–green'], ['RB', 'red–blue'], ['GB', 'green–blue']].map(([k, l]) => `<button class="btn sm${k === PAIR ? ' on' : ''}" data-p="${k}">${l}</button>`).join(' ');
  $('ppick').querySelectorAll('[data-p]').forEach(bt => bt.onclick = () => { PAIR = bt.dataset.p; drawDyn(); });
  $('c-dyn').dataset.ok = Object.keys(EXPECT).every(k => { const [x, y] = k.split(''), cc = comps(pairGraph(x, y)); return cc.every(c => c.isPath) && cc.map(c => c.path.length).join() === EXPECT[k].join() && Math.abs(pairRadius(x, y) - 2 * Math.cos(Math.PI / (EXPECT[k][0] + 1))) < 1e-9; })
    && [PL.R, PL.G, PL.B].every(P => P.every(u => P.every(w => u === w || B[u][w] === 0))); }

// ---------- the golden wave ----------
let MU = PHI;
const gvec = mu => { const v = Array(15).fill(0); v[4] = 1; v[6] = -1; v[7] = mu; v[8] = -mu; return v; };
function drawGold(){ const v = gvec(MU), Bv = mv(B, v), B3v = mv(B3, v), lam2 = Bv[4] / v[4], lam3 = B3v[4] / v[4], path = [4, 8, 7, 6], W = 460, H = 310, x0 = 70, dx = 100, yc = 150, sc = 52;
  let s = `<line x1="40" x2="${W - 20}" y1="${yc}" y2="${yc}" stroke="var(--line)"/>`;
  path.forEach((c, k) => { if (k) s += `<line x1="${x0 + (k - 1) * dx}" y1="${yc + 90}" x2="${x0 + k * dx}" y2="${yc + 90}" stroke="var(--ink)" stroke-width="2"/>`; });
  path.forEach((c, k) => { const x = x0 + k * dx, val = v[c]; s += `<rect x="${x - 16}" y="${val > 0 ? yc - val * sc : yc}" width="32" height="${Math.abs(val) * sc}" fill="${COLV[planeOf(c)]}" fill-opacity=".85" data-tip="curve ${c} (${planeOf(c)}): ${num(val, 4)}"/>`
    + `<circle cx="${x}" cy="${yc + 90}" r="13" fill="${COLV[planeOf(c)]}" stroke="var(--panel)" stroke-width="2"/><text x="${x}" y="${yc + 94}" font-size="12" text-anchor="middle" fill="#fff">${c}</text>`; });
  s += `<path d="M${x0},${yc + 112} Q${x0 + 1.5 * dx},${yc + 136} ${x0 + 3 * dx},${yc + 112}" fill="none" stroke="var(--c2)" stroke-width="1.6" stroke-dasharray="4 3"/>` + txt(x0 + 1.5 * dx, yc + 150, 'Frobenius: 4 ↔ 6, 8 ↔ 7', 'text-anchor="middle" style="fill:var(--c2)"');
  svg('c-gold', W, H, 'The golden wave on the four curves of the A4 path', s);
  const eig = Bv.every((x, i) => Math.abs(x - lam2 * v[i]) < 1e-12), eig3 = B3v.every((x, i) => Math.abs(x - lam3 * v[i]) < 1e-12);
  kv('c-goldkv', [['μ', MU === PHI ? 'φ' : 'ψ'], ['B₂ eigenvalue −μ', num(lam2, 6)], ['as 2cos(2πk/5)', MU === PHI ? '2cos(4π/5)' : '2cos(2π/5)'], ['B₃ eigenvalue μ − 1', num(lam3, 6)], ['B₃ − B₂', num(lam3 - lam2, 6)], ['eigenvector of all of B₂, B₃', eig && eig3 ? 'yes' : 'no'], ['weight on green and time', num([...PL.G, ...SHED].reduce((s, i) => s + v[i] ** 2, 0))], ['red, blue', `${num(v[4] ** 2 + v[7] ** 2, 4)}, ${num(v[6] ** 2 + v[8] ** 2, 4)}`]]);
  $('gpick').innerHTML = [[PHI, 'B₂ = −φ'], [PSI, 'B₂ = 1/φ']].map(([m, l], k) => `<button class="btn sm${m === MU ? ' on' : ''}" data-g="${k}">${l}</button>`).join(' ');
  $('gpick').querySelectorAll('[data-g]').forEach(bt => bt.onclick = () => { MU = +bt.dataset.g ? PSI : PHI; drawGold(); });
  $('c-gold').dataset.ok = [PHI, PSI].every(mu => { const w = gvec(mu), a = mv(B, w), c = mv(B3, w); return a.every((x, i) => Math.abs(x + mu * w[i]) < 1e-12) && c.every((x, i) => Math.abs(x - (mu - 1) * w[i]) < 1e-12); })
    && Math.abs(-PHI - 2 * Math.cos(4 * Math.PI / 5)) < 1e-12 && Math.abs(-PSI - 2 * Math.cos(2 * Math.PI / 5)) < 1e-12; }

// ---------- the staircase cones ----------
let QQ = 5;
const AQ = {3: [PHI - 1, PSI - 1], 5: [-1, -1], 7: [-2 - PHI, -2 - PSI]};
const rgbI = (r, g, b) => 4 * (r * g + g * b + b * r), nhex = (p1, p2) => p1 * p1 + p1 * p2 + p2 * p2;
function drawCone(){ const W = 460, H = 320, top = 9, X = x => 50 + x / top * (W - 80), Y = y => H - 40 - y / top * (H - 70), qs = [3, 5, 7, 9, 11, 13];
  let s = '<g class="ax">' + [0, 3, 6, 9].map(v => `<line x1="44" x2="${W - 20}" y1="${Y(v)}" y2="${Y(v)}"/>` + txt(38, Y(v) + 4, v, 'text-anchor="end"')).join('') + '</g>';
  s += `<line x1="${X(0)}" y1="${Y(0)}" x2="${X(top)}" y2="${Y(top)}" stroke="var(--cT)" stroke-width="2"/>` + txt(X(top) - 10, Y(top) + 34, 'light cone', 'text-anchor="end"');
  s += `<line x1="${X(0)}" y1="${Y(0)}" x2="${X(0)}" y2="${Y(top)}" stroke="var(--line)" stroke-dasharray="3 4"/>` + txt(X(0) + 6, Y(top) + 12, 'rest, along [111]', '');
  qs.forEach(q => { const n = (q - 1) / 2, h = n + 2, d = Math.sqrt(nhex(1 - n, 0)); s += `<line x1="${X(0)}" y1="${Y(0)}" x2="${X(d)}" y2="${Y(h)}" stroke="${q === QQ ? 'var(--c2)' : 'var(--line)'}" stroke-width="${q === QQ ? 2 : 1}"/>`
    + `<circle cx="${X(d)}" cy="${Y(h)}" r="${q === QQ ? 7 : 5}" fill="${q === 3 ? 'var(--panel)' : (q === QQ ? 'var(--c2)' : 'var(--cB)')}" stroke="${q === 3 ? 'var(--ink)' : 'var(--panel)'}" stroke-width="2" data-tip="q = ${q}: path (1, 1, ${n}), height ${h}, √Nhex = ${num(d, 3)}, interval ${rgbI(1, 1, n)}"/>` + txt(X(d) + 9, Y(h) + 4, 'q = ' + q, ''); });
  s += [0, 3, 6, 9].map(v => txt(X(v), H - 18, v, 'text-anchor="middle"')).join('');
  svg('c-cone', W, H, 'The staircase paths and their light cones', s);
  const n = (QQ - 1) / 2, I = rgbI(1, 1, n), v = (n - 1) / (n + 2), Wb = 460, Hb = 170, a = AQ[QQ] || null;
  let b = '';
  if (a){ const Xb = x => 60 + x / (4 * QQ) * (Wb - 90); b += `<line x1="${Xb(4 * QQ)}" x2="${Xb(4 * QQ)}" y1="20" y2="${Hb - 30}" stroke="var(--ink)" stroke-dasharray="5 4"/>` + txt(Xb(4 * QQ) - 4, 16, `4q = ${4 * QQ}`, 'text-anchor="end"');
    a.forEach((x, k) => { const y = 40 + k * 50; b += `<rect x="${Xb(0)}" y="${y}" width="${Xb(x * x) - Xb(0)}" height="26" fill="${k ? 'var(--cG)' : 'var(--cB)'}" fill-opacity=".8" data-tip="a² = ${num(x * x, 5)}"/>` + txt(Xb(0) - 6, y + 17, k ? 'μ = ψ' : 'μ = φ', 'text-anchor="end"') + txt(Xb(x * x) + 6, y + 17, `a²/4q = ${num(x * x / (4 * QQ), 5)}`, ''); }); }
  else b += txt(20, 80, 'The golden values are computed here at q = 3, 5, 7 only.', '');
  svg('c-share', Wb, Hb, 'The golden Hecke values against the interval 4q', b);
  kv('c-conekv', [['q', QQ], ['path', `(1, 1, ${n})`], ['interval 4(rg + gb + br)', I], ['4q', 4 * QQ], ['velocity (q − 3)/(q + 3)', num(v, 5)], ['rapidity ½ log(q/3)', num(Math.atanh(v), 5)], ['energy–momentum 3I = 4(h² − Nhex)', `${3 * I} = ${4 * ((n + 2) ** 2 - nhex(1 - n, 0))}`]]);
  $('qpick').innerHTML = [3, 5, 7, 9, 11, 13].map(q => `<button class="btn sm${q === QQ ? ' on' : ''}" data-q="${q}">${q}</button>`).join(' ');
  $('qpick').querySelectorAll('[data-q]').forEach(bt => bt.onclick = () => { QQ = +bt.dataset.q; drawCone(); });
  $('c-cone').dataset.ok = [3, 5, 7, 9, 11, 13].every(q => { const m = (q - 1) / 2; return rgbI(1, 1, m) === 4 * q && 3 * rgbI(1, 1, m) === 4 * ((m + 2) ** 2 - nhex(1 - m, 0)) && Math.abs(Math.atanh((m - 1) / (m + 2)) - .5 * Math.log(q / 3)) < 1e-12; })
    && [3, 5, 7].every(q => AQ[q].every(x => x * x < 4 * q)) && Math.abs((2 + PHI) ** 2 - 5 * PHI ** 2) < 1e-12; }

// ---------- the chain ----------
const LAT = {ud: [0.465, 0.024], sd: [19.95, 0.33], bc: [4.578, 0.008], cs: [11.768, 0.034], tb: [59.5, 0.7], mu: [2.14, 0.08], vus: [0.2243, 0.0008]};
function drawChain(){ const lg = x => Math.log(x) / Math.log(PHI), me = 0.51099895;
  const H1 = {ud: 5 * PHI ** 2 / 28, ds: 1 / 20, cb: PHI ** 2 / 12};
  const lat = [['u', 1], ['d', 1 / LAT.ud[0]], ['s', LAT.sd[0]], ['c', LAT.cs[0]], ['b', LAT.bc[0]], ['t', LAT.tb[0]]];
  let d = lg(LAT.mu[0] / me); const depth = lat.map(([q, r], k) => { if (k) d += lg(r); return [q, d]; });
  const W = 760, H = 200, x0 = 30, X = v => x0 + v / 30 * (W - 60), y = 110;
  let s = `<line x1="${X(0)}" x2="${X(30)}" y1="${y}" y2="${y}" stroke="var(--line)"/>` + [0, 5, 10, 15, 20, 25, 30].map(v => txt(X(v), H - 12, v, 'text-anchor="middle"')).join('');
  const steps = [['ud', 'u→d', lg(1 / H1.ud), 'q = 7', 'g'], ['ds', 'd→s', lg(1 / H1.ds), 'q = 5', 'g'], ['sc', 's→c', lg((24 / 7) ** 2), 'photon 7²', 'l'], ['cb', 'c→b', lg(1 / H1.cb), 'q = 3', 'g'], ['bt', 'b→t', null, 'the Higgs', 'h']];
  steps.forEach(([k, l, inc, qq, kind], i) => { const a = depth[i][1], b = depth[i + 1][1], col = kind === 'g' ? 'var(--cG)' : 'var(--c2)';
    const tip = kind === 'g' ? 'golden share gives ' + num(inc, 3) + ', lattice ' + num(b - a, 3) : kind === 'l' ? 'a lead: the photon overshoot (24/7)² gives ' + num(inc, 3) + ', lattice ' + num(b - a, 3) : 'not a chain step: the top is the Higgs, m_t = m_H φ^(2/3)';
    s += `<path d="M${X(a)},${y} Q${(X(a) + X(b)) / 2},${y - 50 - 8 * (i % 2)} ${X(b)},${y}" fill="none" stroke="${col}" stroke-width="2.4" ${kind === 'g' ? '' : 'stroke-dasharray="6 4"'} data-tip="${l}: ${tip}"/>` + txt((X(a) + X(b)) / 2, y - 58 - 8 * (i % 2), `${l} ${qq}`, `text-anchor="middle" style="fill:${col}"`); });
  depth.forEach(([q, v]) => { s += `<circle cx="${X(v)}" cy="${y}" r="9" fill="var(--panel)" stroke="var(--ink)" stroke-width="2"/>` + txt(X(v), y + 4, q, 'text-anchor="middle" style="fill:var(--ink);font-weight:600"') + txt(X(v), y + 26, num(v, 2), 'text-anchor="middle"'); });
  svg('c-chain', W, H, 'The quark chain on the golden ladder', s);
  const z = (x, [c, e]) => num(Math.abs(x - c) / e, 2) + 'σ';
  kv('c-chainkv', [['m_u/m_d = 5φ²/28', `${num(H1.ud, 5)} (${z(H1.ud, LAT.ud)})`], ['m_s/m_d = 20', `20 (${z(20, LAT.sd)})`], ['m_b/m_c = 12/φ²', `${num(1 / H1.cb, 4)} (${z(1 / H1.cb, LAT.bc)})`], ['|V_us| = 1/(2√5)', `${num(1 / (2 * Math.sqrt(5)), 5)} (${z(1 / (2 * Math.sqrt(5)), LAT.vus)})`], ['m_c/m_s ≈ (24/7)² = 11.755', `a lead (${z((24 / 7) ** 2, LAT.cs)}); lattice ${LAT.cs[0]}`], ['m_t', 'not a chain step: m_H φ^(2/3), see the top and the Higgs']]);
  $('c-chain').dataset.ok = Math.abs(H1.ud - 0.4675) < 1e-4 && Math.abs(1 / H1.cb - 4.5836) < 1e-4 && Math.abs(H1.ud - LAT.ud[0]) <= LAT.ud[1] && Math.abs(20 - LAT.sd[0]) <= LAT.sd[1] && Math.abs(1 / H1.cb - LAT.bc[0]) <= LAT.bc[1] && Math.abs(1 / (2 * Math.sqrt(5)) - LAT.vus[0]) <= LAT.vus[1]; }


// ---------- the quarks on the staircase ----------
let SQ = 'ud';
const STEP = {ud: {lab: 'u → d', q: 7, walk: 'RGBBB', share: 5 * PHI ** 2 / 28}, ds: {lab: 'd → s', q: 5, walk: 'RGBB', share: 1 / 20}, cb: {lab: 'c → b', q: 3, walk: 'RGB', share: PHI ** 2 / 12},
  sc: {lab: 's → c', walk: 'RGB', open: true, read: '≈ 12, one turn', note: 'lead: (24/7)², photon at 7²'}, bt: {lab: 'b → t', walk: 'RGBRGBRGBRGBRGB', open: true, read: '≈ 60, five turns', note: 'the Higgs, m_H φ^(2/3)'}};
const DIRS = {R: [0, 1], G: [1, -1], B: [-1, 0]}, CSTEP = {R: 'var(--cR)', G: 'var(--cG)', B: 'var(--cB)'};
const hexXY = (p1, p2) => [p1 + p2 / 2, p2 * Math.sqrt(3) / 2];
function walkPts(w){ let p = [0, 0], h = 0; const out = [[0, 0, 0, null]]; for (const c of w){ p = [p[0] + DIRS[c][0], p[1] + DIRS[c][1]]; h += 1; out.push([p[0], p[1], h, c]); } return out; }
function drawStairs(){ const order = ['ud', 'ds', 'sc', 'cb', 'bt'], PW = 184, W = PW * 5, H = 560, base = H - 76, S = 30, hmax = 15, Hs = (H - 120) / hmax;
  let s = '';
  order.forEach((k, idx) => { const st = STEP[k], pts = walkPts(st.walk), cx = PW * idx + PW / 2, P = (p1, p2, h) => { const [x, y] = hexXY(p1, p2); return [cx + S * x, base - Hs * h - S * .42 * y]; }, o = P(0, 0, 0), top = P(0, 0, hmax);
    s += `<rect x="${PW * idx + 3}" y="6" width="${PW - 6}" height="${H - 12}" rx="10" fill="${k === SQ ? 'var(--mid)' : 'transparent'}" stroke="var(--line)" data-s="${k}" style="cursor:pointer"/>`;
    s += `<line x1="${o[0]}" y1="${o[1]}" x2="${top[0]}" y2="${top[1]}" stroke="var(--cT)" stroke-dasharray="4 4" pointer-events="none"/>`;
    const hc = pts[pts.length - 1][2], rc = Math.min(hc, 2.7); s += `<ellipse cx="${P(0, 0, hc)[0]}" cy="${P(0, 0, hc)[1]}" rx="${S * rc}" ry="${S * .42 * rc}" fill="none" stroke="var(--cT)" stroke-opacity=".6" pointer-events="none"/>`;
    for (let i = 1; i < pts.length; i++){ const [a1, b1, h1] = pts[i - 1], [a2, b2, h2, c] = pts[i], A = P(a1, b1, h1), Bp = P(a2, b2, h2);
      s += `<line x1="${A[0].toFixed(1)}" y1="${A[1].toFixed(1)}" x2="${Bp[0].toFixed(1)}" y2="${Bp[1].toFixed(1)}" stroke="${st.open ? 'var(--c2)' : CSTEP[c]}" stroke-width="${st.open ? 2.2 : 3.6}" stroke-linecap="round" ${st.open ? 'stroke-dasharray="5 4"' : ''} pointer-events="none"/>`
        + `<circle cx="${Bp[0].toFixed(1)}" cy="${Bp[1].toFixed(1)}" r="3.2" fill="${CSTEP[c]}" stroke="var(--panel)" stroke-width="1.2" pointer-events="none"/>`; }
    s += `<circle cx="${o[0]}" cy="${o[1]}" r="4" fill="var(--panel)" stroke="var(--ink)" stroke-width="2" pointer-events="none"/>`;
    s += txt(cx, H - 44, st.lab, `text-anchor="middle" style="fill:var(--ink);font-weight:600;font-size:14px"`) + txt(cx, H - 26, st.open ? st.read : `q = ${st.q}, share ${num(st.share, 4)}`, `text-anchor="middle" style="fill:${st.open ? 'var(--c2)' : 'var(--muted)'}"`)
      + txt(cx, H - 10, st.open ? st.note : `v = ${num((st.q - 3) / (st.q + 3), 3)}`, 'text-anchor="middle"'); });
  svg('c-stairs', W, H, 'The five steps of the quark chain as walks on the staircase', s);
  $('c-stairs').querySelectorAll('[data-s]').forEach(el => el.onclick = () => { SQ = el.dataset.s; drawStairs(); });
  const st = STEP[SQ], r = [...st.walk].filter(c => c === 'R').length, g = [...st.walk].filter(c => c === 'G').length, b = [...st.walk].filter(c => c === 'B').length, I = rgbI(r, g, b), h = r + g + b, N = nhex(g - b, r - g);
  const rows = [['step', st.lab], ['walk (red, green, blue)', `(${r}, ${g}, ${b})`], ['layers climbed', h], ['position in the layer', `(${g - b}, ${r - g})`], ['interval 4(rg + gb + br)', I], ['velocity √Nhex / height', num(Math.sqrt(N) / h, 4)]];
  if (st.open) rows.push(['drawn as', st.read], ['reading', st.note], ['status', 'speculative; not a staircase step']); else rows.push(['the prime q', st.q], ['4q', 4 * st.q], ['golden share a²/4q', num(st.share, 5)], ['inside the cone', N < h * h ? 'yes' : 'no']);
  kv('c-stairskv', rows);
  $('c-stairs').dataset.ok = ['ud', 'ds', 'cb'].every(k => { const w = STEP[k].walk, R = [...w].filter(c => c === 'R').length, G = [...w].filter(c => c === 'G').length, Bb = [...w].filter(c => c === 'B').length, ep = walkPts(w).pop();
      return rgbI(R, G, Bb) === 4 * STEP[k].q && ep[0] === G - Bb && ep[1] === R - G && nhex(ep[0], ep[1]) < ep[2] ** 2; })
    && (() => { const ep = walkPts('RGB').pop(); return ep[0] === 0 && ep[1] === 0 && ep[2] === 3 && rgbI(1, 1, 1) === 12; })(); }


// ---------- one Satake pair: depth and overshoot ----------
let IQ = 5;
function drawPair(){ const q = IQ, a = AQ[q], W = 460, H = 320, t0 = -.65, tm = 1.15, X = t => 50 + (t - t0) / (tm - t0) * (W - 70), lo = -Math.max(1.2, (q - 1) ** 2 / (4 * q) + .2), hi = 1.6, Y = v => H - 40 - (v - lo) / (hi - lo) * (H - 70);
  const f = (aa, t) => 1 - aa * t + q * t * t;
  let s = `<line x1="44" x2="${W - 16}" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--ink)" stroke-opacity=".5"/>` + txt(40, Y(0) + 4, '0', 'text-anchor="end"');
  s += `<line x1="${X(1 / Math.sqrt(q))}" x2="${X(1 / Math.sqrt(q))}" y1="20" y2="${H - 40}" stroke="var(--cT)" stroke-dasharray="4 4"/>` + txt(X(1 / Math.sqrt(q)) + 4, 30, 't = 1/√q', '');
  const curves = [[a[0], 'var(--cB)', 'μ = φ'], [a[1], 'var(--cG)', 'μ = ψ'], [q + 1, 'var(--c2)', 'photon']];
  curves.forEach(([aa, col, lab]) => { const pts = []; for (let i = 0; i <= 300; i++){ const t = t0 + (tm - t0) * i / 300; pts.push([t, Math.max(lo, Math.min(hi, f(aa, t)))]); }
    s += `<path d="${line(pts, X, Y)}" fill="none" stroke="${col}" stroke-width="2.4"/>`;
    const ts = aa / (2 * q); if (ts > t0 && ts < tm) s += `<circle cx="${X(ts)}" cy="${Y(f(aa, ts))}" r="5.5" fill="${col}" stroke="var(--panel)" stroke-width="1.5" data-tip="${lab}: lowest value ${num(f(aa, ts), 5)} at t = ${num(ts, 4)}"/>`; });
  s += `<line x1="${X(0)}" x2="${X(0)}" y1="20" y2="${H - 40}" stroke="var(--line)"/>` + [-.5, 0, .5, 1].map(t => txt(X(t), H - 18, num(t), 'text-anchor="middle"')).join('');
  svg('c-pair', W, H, 'The pair factor along real fugacity, golden and photon', s);
  const sq = x => x * x, tw2 = sq((q - 1) / (2 * Math.sqrt(q)));
  kv('c-pairkv', [['q', q], ['golden a (φ, ψ)', `${num(a[0], 4)}, ${num(a[1], 4)}`], ['depth sin²θ (φ, ψ)', `${num(1 - sq(a[0]) / (4 * q), 5)}, ${num(1 - sq(a[1]) / (4 * q), 5)}`], ['share cos²θ (φ, ψ)', `${num(sq(a[0]) / (4 * q), 5)}, ${num(sq(a[1]) / (4 * q), 5)}`], ['photon overshoot −tan²w', num(1 - sq(q + 1) / (4 * q), 5)], ['tan²w_q = (q − 1)²/4q', num(tw2, 5)], ['t* = cos θ/√q (φ)', num(a[0] / (2 * q), 4)]]);
  $('ipick').innerHTML = [3, 5, 7].map(x => `<button class="btn sm${x === IQ ? ' on' : ''}" data-i="${x}">${x}</button>`).join(' ');
  $('ipick').querySelectorAll('[data-i]').forEach(bt => bt.onclick = () => { IQ = +bt.dataset.i; drawPair(); });
  $('c-pair').dataset.ok = [3, 5, 7].every(qq => AQ[qq].every(aa => { const ts = aa / (2 * qq), m = 1 - aa * ts + qq * ts * ts; return Math.abs(m - (1 - aa * aa / (4 * qq))) < 1e-12 && m > 0 && [-.3, .1, .4, .9].every(t => 1 - aa * t + qq * t * t >= m - 1e-12); }))
    && Math.abs((1 - 50 * 50 / 196) + (24 / 7) ** 2) < 1e-12 && [3, 5, 7].every(qq => Math.abs((1 - (qq + 1) ** 2 / (4 * qq)) + ((qq - 1) / (2 * Math.sqrt(qq))) ** 2) < 1e-12); }


// ---------- the top and the Higgs: E₈'s roots under the projection onto time ----------
const MH = {pdg: [125.20, 0.11, 'PDG 2024'], atlas: [125.11, 0.11, 'ATLAS'], cms: [125.35, 0.15, 'CMS']}, MT = [172.57, 0.29], MP = 0.93827208816;
let HSRC = 'pdg';
function e8Roots(){ const R = []; for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) for (const a of [2, -2]) for (const b of [2, -2]){ const v = Array(8).fill(0); v[i] = a; v[j] = b; R.push(v); }
  for (let m = 0; m < 256; m++){ const v = [...Array(8)].map((_, k) => (m >> k) & 1 ? -1 : 1); if (v.reduce((x, y) => x + y, 0) % 4 === 0) R.push(v); } return R; }
const TIMEV = [[-2, 0, 0, -2, 0, 0, 0, 0], [2, 0, 4, -2, 0, 0, 0, 0], [0, 0, 0, 0, 0, -2, 2, 0], [0, 0, 0, 0, 0, 2, 2, -4]];
const dot8 = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
function triCounts(){ const R = e8Roots(), c = {}; R.forEach(y => { const kept = TIMEV.reduce((s, u) => s + dot8(y, u) ** 2 / dot8(u, u), 0), sh = Math.round(kept / 8 * 3); c[sh] = (c[sh] || 0) + 1; }); return {R, c}; }
const DIG = [6, -1, -5, -2, -1, 4, -3, 3];
function drawTop(){ const {R, c} = triCounts(), W = 460, H = 250, X = sh => 70 + sh * 110, Y = n => H - 40 - n / 120 * (H - 80);
  let s = '<g class="ax">' + [0, 40, 80, 120].map(v => `<line x1="40" x2="${W - 20}" y1="${Y(v)}" y2="${Y(v)}"/>` + txt(34, Y(v) + 4, v, 'text-anchor="end"')).join('') + '</g>';
  [0, 1, 2, 3].forEach(sh => { const n = c[sh] || 0, col = sh === 2 ? 'var(--c2)' : (sh === 3 ? 'var(--cT)' : (sh === 0 ? 'var(--cB)' : 'var(--cG)'));
    s += `<rect x="${X(sh) - 30}" y="${Y(n)}" width="60" height="${Y(0) - Y(n)}" fill="${col}" fill-opacity=".85" data-tip="time share ${['0', '1/3', '2/3', '1'][sh]}: ${n} roots"/>` + txt(X(sh), Y(n) - 6, n, 'text-anchor="middle" style="fill:var(--ink);font-weight:600"')
      + txt(X(sh), H - 22, ['0 (colour)', '1/3', '2/3', '1 (time)'][sh], 'text-anchor="middle"'); });
  s += txt(W / 2, H - 4, 'share of length² kept in time', 'text-anchor="middle"');
  svg('c-tri', W, H, 'Time shares of the 240 roots of E8 under the triality projection', s);
  const ms = Object.entries(c).reduce((t, [sh, n]) => t + n * ((2 * sh / 3 - 1) ** 2), 0) / R.length;
  const [mh, dmh, lab] = MH[HSRC], r = MT[0] / mh, dr = r * Math.hypot(MT[1] / MT[0], dmh / mh), L = Math.log(PHI), e = Math.log(r) / L, de = dr / r / L;
  const W2 = 460, H2 = 150, lo = .6, hi = .75, X2 = x => 30 + (x - lo) / (hi - lo) * (W2 - 60), y2 = 70;
  let t = `<line x1="${X2(lo)}" x2="${X2(hi)}" y1="${y2}" y2="${y2}" stroke="var(--line)"/>` + [.6, .65, .7, .75].map(v => txt(X2(v), H2 - 14, num(v, 2), 'text-anchor="middle"')).join('');
  t += `<rect x="${X2(e - de)}" y="${y2 - 14}" width="${X2(e + de) - X2(e - de)}" height="28" fill="var(--cB)" fill-opacity=".25"/>` + `<circle cx="${X2(e)}" cy="${y2}" r="6" fill="var(--cB)" data-tip="${lab}: ${num(e, 4)} ± ${num(de, 4)}"/>`;
  [[2 / 3, '2/3', 'var(--c2)'], [Math.log(Math.SQRT2) / L, '√2 (y_t = 1)', 'var(--cR)']].forEach(([x, l, col]) => { t += `<line x1="${X2(x)}" x2="${X2(x)}" y1="${y2 - 34}" y2="${y2 + 22}" stroke="${col}" stroke-width="2"/>` + txt(X2(x), y2 - 40, l, `text-anchor="middle" style="fill:${col}"`); });
  svg('c-top', W2, H2, 'The exponent of the top over the Higgs in powers of phi', t);
  const tab = 133 + DIG.reduce((t, d, k) => t + d / 12 ** (k + 1), 0);
  kv('c-topkv', [['Higgs mass used', `${mh} ± ${dmh} GeV (${lab})`], ['m_t/m_H', `${num(r, 5)} ± ${num(dr, 5)}`], ['log_φ(m_t/m_H)', `${num(e, 4)} ± ${num(de, 4)}`], ['pull from 2/3', num((e - 2 / 3) / de, 2) + 'σ'], ['pull from √2', num((Math.log(Math.SQRT2) / L - e) / de, 1) + 'σ'],
    ['roots: share 0, 1/3, 2/3, 1', [0, 1, 2, 3].map(k => c[k] || 0).join(', ')], ['mean square velocity', num(ms, 6)], ['base-12 table: 133 + Σ dₖ/12ᵏ', num(tab, 6)], ['its m_H', num(tab * MP, 4) + ' GeV'], ['measured m_H/m_p', `${num(mh / MP, 3)} ± ${num(dmh / MP, 3)}`], ['top from the table, × φ^(2/3)', num(tab * MP * PHI ** (2 / 3), 3) + ' GeV'], ['pairSum φ (2/3)² against 4φ', `${num((PHI ** (2 / 3) + PHI ** (1 / 3)) ** 2, 5)} > ${num(4 * PHI, 5)}`], ['heat 4φ sinh²(log φ/6)', num(4 * PHI * Math.sinh(Math.log(PHI) / 6) ** 2, 5)]]);
  $('hpick').innerHTML = Object.entries(MH).map(([k, v]) => `<button class="btn sm${k === HSRC ? ' on' : ''}" data-h="${k}">${v[2]}</button>`).join(' ');
  $('hpick').querySelectorAll('[data-h]').forEach(bt => bt.onclick = () => { HSRC = bt.dataset.h; drawTop(); });
  const rp = MT[0] / MH.pdg[0], ep = Math.log(rp) / L, dep = rp * Math.hypot(MT[1] / MT[0], MH.pdg[1] / MH.pdg[0]) / rp / L;
  $('c-tri').dataset.ok = R.length === 240 && c[0] === 12 && c[1] === 108 && c[2] === 108 && c[3] === 12 && Math.abs(ms - 1 / 5) < 1e-12 && TIMEV.every((u, i) => TIMEV.every((w, j) => i === j || dot8(u, w) === 0));
  $('c-top').dataset.ok = Math.abs(ep - 2 / 3) < dep && Math.abs(tab - 133.490063) < 1e-6 && Math.abs(tab * MP - 125.2500) < 1e-3 && Math.abs((4 - 50 * 50 / 49) + 4 * (24 / 7) ** 2) < 1e-12 && Math.abs((Math.log(Math.SQRT2) / L - ep) / dep) > 10 && Math.abs((PHI ** (2 / 3) + PHI ** (1 / 3)) ** 2 - 4 * PHI - 4 * PHI * Math.sinh(Math.log(PHI) / 6) ** 2) < 1e-12; }

// ---------- the whole chapter on one axis ----------
let AXK = 'tp';
const PAIRS = [{k: 'g3a', lab: 'golden at 3, μ = φ', q: 3, a: PHI - 1, read: '', kind: 'g'}, {k: 'g3b', lab: 'golden at 3, μ = ψ', q: 3, a: PSI - 1, read: 'c → b', kind: 'g'},
  {k: 'g5', lab: 'golden at 5', q: 5, a: -1, read: 'd → s', kind: 'g'}, {k: 'g7a', lab: 'golden at 7, μ = φ', q: 7, a: -2 - PHI, read: 'u → d', kind: 'g'}, {k: 'g7b', lab: 'golden at 7, μ = ψ', q: 7, a: -2 - PSI, read: '', kind: 'g'},
  {k: 'tp', lab: 'pairSum φ (2/3)', q: PHI, a: PHI ** (2 / 3) + PHI ** (1 / 3), read: 't over the Higgs', kind: 't'},
  {k: 'p3', lab: 'photon at 3', q: 3, a: 4, read: '', kind: 'p'}, {k: 'p5', lab: 'photon at 5', q: 5, a: 6, read: '', kind: 'p'}, {k: 'p7', lab: 'photon at 7', q: 7, a: 8, read: '', kind: 'p'},
  {k: 'p49', lab: 'photon at 7²', q: 49, a: 50, read: 's → c (lead)', kind: 'p'}];
const shareOf = P => P.a * P.a / (4 * P.q);
const LIFT = {g3a: 40, g7b: 92, g5: 66, g3b: 118, g7a: 40, tp: 150, p3: 66, p5: 118, p7: 40, p49: 92};
function drawAxis(){ const W = 760, H = 340, lo = Math.log10(0.02), hi = Math.log10(20), X = v => 40 + (Math.log10(v) - lo) / (hi - lo) * (W - 80), ya = 210;
  const COLK = {g: 'var(--cG)', t: 'var(--c2)', p: 'var(--cR)'};
  let s = `<rect x="${X(0.02)}" y="20" width="${X(1) - X(0.02)}" height="${H - 60}" fill="var(--cG)" fill-opacity=".06"/><rect x="${X(1)}" y="20" width="${X(20) - X(1)}" height="${H - 60}" fill="var(--cR)" fill-opacity=".06"/>`;
  s += txt(X(0.02) + 8, 34, 'inside the bound: a rotation, Higgs mass 4 sin²θ > 0', '') + txt(X(20) - 8, 34, 'outside: a boost, −4 sinh² < 0', 'text-anchor="end"');
  s += `<line x1="${X(0.02)}" x2="${X(20)}" y1="${ya}" y2="${ya}" stroke="var(--ink)" stroke-opacity=".6"/><line x1="${X(1)}" x2="${X(1)}" y1="24" y2="${H - 40}" stroke="var(--ink)" stroke-dasharray="5 4"/>` + txt(X(1) - 6, ya + 78, 'share 1: the bound', 'text-anchor="end"');
  [0.02, 0.05, 0.1, 0.2, 0.5, 1, 2, 5, 10, 20].forEach(v => { s += `<line x1="${X(v)}" x2="${X(v)}" y1="${ya}" y2="${ya + 5}" stroke="var(--ink)"/>` + txt(X(v), ya + 18, v, 'text-anchor="middle"'); });
  const sorted = PAIRS.slice().sort((p, q) => shareOf(p) - shareOf(q));
  let mrow = 0;
  sorted.forEach((P, i) => { const sh = shareOf(P), x = X(sh), lift = LIFT[P.k], col = P.read ? COLK[P.kind] : 'var(--cT)', on = P.k === AXK;
    s += `<line x1="${x}" x2="${x}" y1="${ya}" y2="${ya - lift}" stroke="${col}" stroke-opacity=".6"/>`
      + `<circle cx="${x}" cy="${ya - lift}" r="${on ? 8 : 6}" fill="${col}" stroke="var(--panel)" stroke-width="2" data-ax="${P.k}" style="cursor:pointer" data-tip="${P.lab}: share ${num(sh, 4)}, Higgs mass ${num(4 * (1 - sh), 4)}"/>`
      + txt(x + 9, ya - lift + 4, P.read || P.lab, `style="fill:${col};${P.read ? 'font-weight:600' : ''}"`)
      + (P.read ? txt(x, ya + 34 + 13 * (mrow++ % 2), num(4 * (1 - sh), 2), `text-anchor="middle" style="fill:${col}"`) : ''); });
  s += txt(40, ya + 34, 'mass:', 'text-anchor="end"');
  svg('c-axis', W, H, 'Every pair of chapter 7 by its share of the Ramanujan bound', s);
  $('c-axis').querySelectorAll('[data-ax]').forEach(el => el.onclick = () => { AXK = el.dataset.ax; drawAxis(); });
  const P = PAIRS.find(p => p.k === AXK), sh = shareOf(P);
  const status = P.kind === 'g' ? 'placement proved; the quark reading speculative' : P.kind === 't' ? 'off the line proved (TopPair); the top reading speculative' : (P.k === 'p49' ? 'overshoot (24/7)² proved; the charm reading a lead' : 'proved: the photon overshoots by tan²w');
  kv('c-axiskv', [['pair', P.lab], ['q', num(P.q, 5)], ['Hecke value a', num(P.a, 5)], ['share a²/4q', num(sh, 6)], ['Higgs mass 4(1 − share)', num(4 * (1 - sh), 6)], ['side of the bound', sh < 1 ? 'inside: a rotation' : 'outside: a boost'],
    ...(P.kind === 'p' ? [['overshoot share − 1 = tan²w', num(sh - 1, 6)]] : []), ...(P.kind === 't' ? [['heat 4φ sinh²(log φ/6) / 4φ', num(Math.sinh(Math.log(PHI) / 6) ** 2, 6)]] : []), ['read as', P.read || 'no quark step'], ['status', status]]);
  const sh0 = k => shareOf(PAIRS.find(p => p.k === k)), st = sh0('tp');
  $('c-axis').dataset.ok = ['g3a', 'g3b', 'g5', 'g7a', 'g7b'].every(k => sh0(k) < 1) && Math.abs(sh0('g3a') - 1 / (12 * PHI ** 2)) < 1e-12 && Math.abs(sh0('g3b') - PHI ** 2 / 12) < 1e-12 && Math.abs(sh0('g5') - 1 / 20) < 1e-12
    && Math.abs(sh0('g7a') - 5 * PHI ** 2 / 28) < 1e-12 && Math.abs(sh0('g7b') - 5 / (28 * PHI ** 2)) < 1e-12 && st > 1 && st < 1.01 && Math.abs(4 * (1 - st) + 4 * Math.sinh(Math.log(PHI) / 6) ** 2) < 1e-12
    && ['p3', 'p5', 'p7', 'p49'].every(k => sh0(k) > 1) && Math.abs(sh0('p49') - 1 - (24 / 7) ** 2) < 1e-12; }

function drawAll(){ drawAxis(); drawDyn(); drawGold(); drawPair(); drawCone(); drawStairs(); drawChain(); drawTop(); }
drawAll();
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', drawAll);
'''


def main():
    lean_matrix = '!![' + ';\n     '.join(','.join(map(str, r)) for r in B) + ']'
    need('Definitions/Def_RH_Thesis_Framework_Brandt.lean', 'def B167 : Matrix (Fin 15) (Fin 15) ℤ :=', lean_matrix)
    lean_b3 = '!![' + ';\n     '.join(','.join(map(str, r)) for r in B3) + ']'
    need('Vendor/Nov01/RicciBrandt/BrandtMatrix167.lean', 'def B3_167 : Matrix (Fin 15) (Fin 15) ℤ :=', lean_b3)
    need(W + C7 + 'QuarkStaircase.lean', 'def qPath (n : ℤ) : Disp := rgb 1 1 n')
    need(W + C7 + 'QuarkDynkin.lean', 'def colour : Fin 15 → Fin 4 := ![3, 0, 1, 1, 0, 1, 2, 0, 2, 2, 0, 3, 3, 1, 2]')
    N.build('quarks', 'The quarks (thesis chapter 7)', CITED, BODY, SCRIPT.replace('__B__', json.dumps(B)).replace('__B3__', json.dumps(B3)),
            [('axis', 'One axis'), ('planes', 'Colour planes'), ('golden', 'The golden wave'), ('angles', 'Hecke values'), ('pair', 'One Satake pair'), ('cone', 'The light cones'), ('stairs', 'On the staircase'), ('codes', 'Perfect codes'),
             ('quarks', 'The quarks'), ('top', 'The top and the Higgs'), ('whole', 'Every claim'), ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
