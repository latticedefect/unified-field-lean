#!/usr/bin/env python3
"""scripts/thesis5view.py — write dag/viewer/thesis5.html: the thesis's chapter 5, the Brandt Hamiltonian, section by section.

Tom 2026-12-30: "read the chapter I want you to under the theory", "Chapter 5 page first / Build the chapter 5 viewer page before committing". The Lean
behind it:
- Vendor/Whole/Dec30/ThesisCh5, joins 533 and 537: the hopping as the exponent object inverted and as the AdS black hole's inverse temperature; the
  holonomy Hessian as the slope of the off-shell free energy; the tower margin; the free energy per twisted sector.
- The thesis's own Substrate files (HagedornGibbsBias, SpinlessBootstrap): the quartic coefficient, the backtrack family, the ordered saddle, the
  Frobenius-odd sector.
- The explicit matrix (Definitions/Def_RH_Thesis_Framework_Brandt.lean) and its traces (Vendor/Nov01/RicciBrandt/BrandtMatrix167.lean).

The page reads B₂(167) from the Lean (checked by need() below). Its spectrum, eigenvectors, Hecke traces, point counts, horizons, hoppings and the
holonomy model's curves are all computed in the page. The frame and the axiom check are scripts/notepage.py; the axioms come from
dag/viewer/thesis5.axioms.out (`--axioms`). Run from the repo root with /usr/bin/python3."""
import json
import notepage as N
from dec25view import need

W, D = N.W, 'Dec30/ThesisCh5/'
SUB = 'Nov17/ThesisFinalLean/Framework/Substrate/'
CITED = [
    ('Vendor/Nov01/RicciBrandt/BrandtMatrix167', ['b167_photon_eigenvector', 'b167_trace', 'b167_sq_trace', 'b167_cube_trace', 'b167_four_trace',
                                                  'b167_five_trace', 'b167_six_trace', 'b167_chiral_1728', 'b167_chiral_0', 'b167_not_symmetric', 'nb6_is_144',
                                                  'b3_167_trace', 'b3_167_sq_trace']),
    (D + 'Hop', ['pencil_split', 'hop_exponent', 'hop_symm', 'hop_le', 'hop_edge', 'hop_photon', 'critical_hop', 'photon_first', 'pencil_pos']),
    (D + 'Hagedorn', ['photon_first_tower', 'cusp_free_energy', 'hagedorn_free_energy']),
    (D + 'Family', ['family_band', 'photon_first_family', 'family_never_condenses', 'photon_first_167']),
    (D + 'EveryLevel', ['photon_first_every_level']),
    (D + 'Readings', ['hop_eq_inv_hecke', 'rung_dimension', 'offShell_slope_is_hessian', 'condenses_iff_horizon', 'no_condensation_below_edge', 'hop_edge_iff',
                      'photon_two_horizons', 'two_horizons_one_hopping', 'hop_sech', 'hop_band', 'margin_is_kerr', 'hop_ads5_on_shell', 'one_quadratic']),
    (D + 'Network', ['same_matrix', 'is_isogeny_graph', 'phi_two_correspondence', 'frobenius_symmetry', 'golden_is_frobenius_odd', 'cusp_in_band',
                     'hagedorn_margin_network', 'network', 'family_is_network', 'photon_first_network']),
    (SUB + 'HagedornGibbsBias', ['quartic_closed_form', 'hyper_quartic_closed_form', 'bartholdi_ihara_end', 'bartholdi_golden', 'golden_hagedorn_quartic',
                                 'backtrack_eisenstein_factor', 'b_line_degree_three', 'ordered_saddle', 'ordered_radial_eisenstein', 'hp_landau_derivative',
                                 'hp_perfect_square', 'plancherel_is_haar_times_adjoint_letter', 'golden_pair_swap',
                                 'wilson_temporal_transfer_is_horizon_equation', 'wilson_transfer_invariant_form']),
    (SUB + 'SpinlessBootstrap', ['frobenius_odd_hop', 'frobenius_odd_eigenvectors', 'no_conjugate_edge_no_phi', 'two_pair_odd_sector', 'golden_hecke_ladder',
                                 'band_relation_is_hecke', 'deligne_gap_is_extremality', 'photon_past_tip']),
    ('Dec31/ThesisCh5/GraphTriple', ['brandt_dstar_mul_incid', 'brandt_dirac_sq_vertex', 'grading_anticomm', 'real_structure_dirac', 'real_structure_sq', 'order_one']),
    ('Dec31/ThesisCh5/DiracKernel', ['card_edge', 'connected', 'ker_dE', 'rank_dE', 'finrank_ker_dstarE', 'dirac_zero_modes']),
    ('Dec31/ThesisCh5/VacuumPrime', ['genus_167', 'genus_163', 'genus_shortlist', 'cavity_lock']),
    ('Dec31/ThesisCh5/FlipOrbits', ['walks_are_orbit_sums', 'prime_orbits_167']),
]

# BrandtModule(167).hecke_matrix(2), as Definitions/Def_RH_Thesis_Framework_Brandt.lean states it (checked by need() in main)
B = [[1,2,0,0,0,0,0,0,0,0,0,0,0,0,0], [1,0,1,1,0,0,0,0,0,0,0,0,0,0,0], [0,1,0,0,0,0,0,0,0,1,0,1,0,0,0], [0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],
     [0,0,0,1,0,1,0,0,1,0,0,0,0,0,0], [0,0,0,0,1,0,1,0,0,0,1,0,0,0,0], [0,0,0,1,0,1,0,1,0,0,0,0,0,0,0], [0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],
     [0,0,0,0,1,0,0,1,0,0,0,0,0,1,0], [0,0,1,0,0,0,0,0,0,0,1,0,1,0,0], [0,0,0,0,0,1,0,0,0,1,0,0,0,0,1], [0,0,3,0,0,0,0,0,0,0,0,0,0,0,0],
     [0,0,0,0,0,0,0,0,0,1,0,0,2,0,0], [0,0,0,0,0,0,0,1,1,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,0,0,1,0,0,1,1]]

BODY = N.STORY + r'''
<style>:root{--c1:#2a78d6;--c2:#e2711d;--c3:#2e9e6b;--c0:#8a8780;--neg:#e34948;--mid:#f0efec} @media (prefers-color-scheme: dark){:root:not([data-theme="light"]){--c1:#3987e5;--c2:#ef8a3c;--c3:#3fae7c;--c0:#9a978f;--neg:#e66767;--mid:#383835}} :root[data-theme="dark"]{--c1:#3987e5;--c2:#ef8a3c;--c3:#3fae7c;--c0:#9a978f;--neg:#e66767;--mid:#383835}
.story sup,.story sub{line-height:0} table.whole td,table.whole th{text-align:left!important;font-family:inherit;vertical-align:top;line-height:1.5} table.whole td:first-child{white-space:nowrap} table.whole td:nth-child(2){min-width:180px}
@media (max-width:820px){table.whole td:nth-child(2){min-width:0;width:26%} table.whole td:first-child{white-space:normal;width:15%}} #whole+.card{margin:6px 0 26px}
.tag{display:inline-block;font-size:12px;font-weight:600;padding:1px 7px;border-radius:9px;margin-right:6px;white-space:nowrap} .t-p{background:color-mix(in srgb,var(--c3) 22%,transparent)} .t-c{background:color-mix(in srgb,var(--c2) 25%,transparent)} .t-n{background:color-mix(in srgb,var(--c1) 20%,transparent)} .t-r{background:var(--mid)} .t-o{border:1px solid var(--line)}
.quad{font-size:21px;text-align:center;margin:18px 0 6px;font-family:var(--mono)} table.read td{text-align:left!important;font-family:inherit;vertical-align:top} table.read td:first-child{font-weight:600}</style>
<section class="story" id="ask">
  <h2>The question</h2>
  <p class="lede"><b>New to this chapter? Read its story first: <a href="chapter5.html">Why does anything move?</a></b> This page is the chapter in full, section by section.</p>
  <p>Chapter 5 of the thesis is about its Hamiltonian. It takes the fifteen supersingular elliptic curves at the prime 167 and counts the isogenies of degree 2 between them in a 15 × 15 matrix B. It sets H = 3I − B and reads the rest of the thesis’s physics off this one operator: the photon, the golden ratio, matter, the coupling, the masses.</p>
  <p>Read whole, the chapter’s theory comes down to one quadratic. A mode with Hecke eigenvalue λ at the prime q enters through its local factor</p>
  <p class="quad">1 − λt + qt²,&nbsp;&nbsp; λ = q<sup>s</sup> + q<sup>1−s</sup></p>
  <p>The chapter reads this one factor six ways: as a Hecke factor, as the condition for a mode of a gauge theory to condense, as the horizon equation of an anti-de Sitter black hole, as the characteristic polynomial of Frobenius on a modular curve, as a step of Wilson’s lattice in time, and as the band of a conformal bootstrap. Its energy physics sits at two points of the quadratic: λ = 2√q, where the discriminant vanishes, and λ = q + 1, the photon. The rest sits in the window between them.</p>
  <p>This page goes through the chapter with the tree’s Lean. B is read from the Lean file that defines it, and its spectrum, sectors and traces are computed here. The hopping, the horizon and the margin are joins 533 and 537. The holonomy model is the thesis’s own Lean. At the end there is <a href="#whole">a table with every section of the chapter</a> and where it stands.</p>
</section>

<section class="story" id="graph">
  <h2>The operator</h2>
  <p>The fifteen curves are the ideal classes of a maximal order in the quaternion algebra ramified at 167 and ∞ (Deuring). B<sub>ij</sub> counts the 2-isogenies from the i-th curve to the j-th. In the tree this is a theorem on the actual curves. Row i counts the neighbours of the i-th supersingular j-invariant under the modular polynomial Φ₂ over 𝔽₁₆₇[i], and Φ₂(j<sub>i</sub>, Y) = ∏<sub>j</sub> (Y − j<sub>j</sub>)<sup>B<sub>ij</sub></sup> ({{is_isogeny_graph}}, {{phi_two_correspondence}}). The tree’s several frozen copies of the matrix are one ({{same_matrix}}). Every row sums to 3, so the constant vector is an eigenvector with eigenvalue 3 ({{b167_photon_eigenvector}}). B is not symmetric. At the curve j = 1728 (vertex 0) it has 2 against 1, and at j = 0 (vertex 11) it has 3 against 1 ({{b167_chiral_1728}}, {{b167_chiral_0}}, {{b167_not_symmetric}}). Those two curves have extra automorphisms, 4 and 6 instead of 2. With the weights w = 2 and 3 there, B<sub>ij</sub>w<sub>j</sub> = B<sub>ji</sub>w<sub>i</sub>, so B is self-adjoint for ⟨f, g⟩ = Σ f<sub>i</sub>g<sub>i</sub>/w<sub>i</sub>. The total weight Σ 1/w<sub>i</sub> is Eichler’s mass (p − 1)/12 = 83/6.</p>
  <p>The traces of the powers of B, the closed walks, are proved on the matrix itself: 4, 50, 34, 278, 284, 1844 ({{b167_trace}}, {{b167_sq_trace}}, {{b167_cube_trace}}, {{b167_four_trace}}, {{b167_five_trace}}, {{b167_six_trace}}). The chapter’s 144 is the trace of T₆₄ = B⁶ − 10B⁴ + 24B² − 8, the Hecke operator of 2⁶ ({{nb6_is_144}}). That is a Hecke trace, not a count of 144 closed walks without backtracking.</p>
  <p>Below, the graph. Colour the curves by a mode. The photon is the same on every curve. The two golden modes live on four curves only and vanish on the other eleven. The matter modes spread over all of them.</p>
</section>
<div class="fig"><div class="controls"><span class="muted">colour by the mode:</span> <span id="mpick"></span></div>
  <div class="two"><div class="chart"><h4>The 2-isogeny graph at 167</h4><div class="cap">Numbers on edges: more than one isogeny. Small rings: isogenies from a curve to itself. Ringed vertices: the curves j = 1728 (0) and j = 0 (11). Green ring: the four curves Frobenius moves. Fill: the mode’s amplitude, blue positive, orange negative</div><div id="c-graph"></div></div>
  <div class="chart"><h4>From the matrix</h4><div class="cap">Computed in the page</div><div id="c-graphkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="sectors">
  <h2>Three sectors, and what they are</h2>
  <p>The characteristic polynomial factors as (T − 3)(T² + T − 1)Q<sub>b</sub>(T), with Q<sub>b</sub> of degree 12. The three factors are the photon, the golden pair {1/φ, −φ} and twelve matter modes. Removing the factor T − 3 leaves the Hecke polynomial of T₂ on the weight-two cusp forms of level 167 (Eichler; Jacquet–Langlands). There are 14 of them, the genus of X₀(167).</p>
  <p>The sectors are arithmetic, not a choice.</p>
  <ul>
    <li>The golden pair is one newform. Its coefficients lie in ℚ(√5), its root number is −1, and its L-function has a forced zero at the centre. Its abelian surface has real multiplication by ℤ[φ] and, on the computed derivative, rank 2 (Kolyvagin–Logachev).</li>
    <li>The twelve matter modes are one Galois orbit, with group S₁₂ and root number +1.</li>
  </ul>
  <p>So photon, golden and matter are the Eisenstein series, the forms of one Fricke sign and the forms of the other. Two conditions in the chapter already force the prime: genus 14 and p ≡ 11 (mod 12) give 167 alone (Theorem 1.6.L, proved there by the genus formula).</p>
  <p>H = 3I − B is the chapter’s Hamiltonian. Its gap is 3 minus the largest cusp eigenvalue, 0.360673, above Deligne’s floor (√2 − 1)² = 0.171573. Read as the Hessian of the holonomy model at its Hagedorn point, it is (3 − B)/3. There every cusp mode keeps a Hessian 1 − a/3 of at least 1 − 2√2/3 = 0.0572 ({{photon_first}}). That bound is the best possible over the whole tower of levels ({{photon_first_tower}}). On the 167 network itself graph RH puts every cusp eigenvalue in the band, |λ| ≤ 2√2 ({{cusp_in_band}}). So the margin holds there as an operator inequality: (3I − A)/3 is at least 1 − 2√2/3 on the cusp space ({{hagedorn_margin_network}}, {{network}}), and {{photon_first}} applies by name ({{photon_first_network}}).</p>
  <p>None of this is special to 167. The tree's framework for these networks is the half-step family: classes with q + 1 half-steps each, counts balanced for the masses, and the Ramanujan bound as a quadratic form. The 167 network is one family ({{family_is_network}}). For every Ramanujan family, every mode other than the vacuum is in the band ({{family_band}}). It keeps the margin at the photon's point ({{photon_first_family}}) and never condenses at a real hopping ({{family_never_condenses}}). Level 167 is an instance ({{photon_first_167}}), and the families of the every-level Ramanujan theorem give the same statement at every prime level ({{photon_first_every_level}}).</p>
</section>
<div class="fig"><div class="chart"><h4>The fifteen eigenvalues of B₂(167)</h4><div class="cap">Orange: the photon at 3. Green: the golden pair 1/φ and −φ. Blue: the twelve matter modes. Shaded: Deligne’s band [−2√2, 2√2]</div><div id="c-spec"></div></div>
  <div class="two"><div class="chart"><h4>The Hessians at the Hagedorn point</h4><div class="cap">1 − a/3 for the fourteen cusp modes. Dashed: the margin 1 − 2√2/3 that holds at every level</div><div id="c-hess"></div></div>
  <div class="chart"><h4>The gap</h4><div class="cap">Computed in the page</div><div id="c-speckv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="golden">
  <h2>Why φ: the Frobenius flip</h2>
  <p>Frobenius, j ↦ j<sup>167</sup>, fixes eleven curves and moves four, in two pairs. Here they are (4, 6) and (7, 8), the j-invariants 88 ± 22i and 79 ± 27i outside 𝔽₁₆₇, and Frobenius is a symmetry of B ({{frobenius_symmetry}}). They form a path 4 — 8 — 7 — 6 whose middle edge joins a curve to its own conjugate. On the vectors that change sign under the flip, B acts as (x, y) ↦ (y, x − y) ({{frobenius_odd_hop}}). The −y is the middle edge read through the flip. So B² + B = 1, and the eigenvalues are 1/φ and −φ. The eigenvectors carry φ, respectively −1/φ, times as much on the outer pair as on the inner ({{frobenius_odd_eigenvectors}}). On the actual matrix, e₄ − e₆ and e₇ − e₈ are odd under Frobenius, B maps them as above, and B² + B − 1 kills both ({{golden_is_frobenius_odd}}).</p>
  <p>Cut the middle edge and the hop is (x, y) ↦ (y, x), whose eigenvalues are ±1: no φ ({{no_conjugate_edge_no_phi}}). For any two pairs, the golden polynomial appears exactly when one conjugate edge joins the pairs with coupling ±1 ({{two_pair_odd_sector}}). That is why the golden sector is the sector of Fricke sign −1. It is the form whose central zero the sign forces.</p>
  <p>The other Hecke operators act on the same two vectors: a₃ = −1 − a₂, the other golden root, then a₅ = −1, a₇ = a₂ − 2, a₁₁ = 0 and a₁₃ = −3 − a₂ ({{golden_hecke_ladder}}, {{golden_pair_swap}}). The quark transition a₃ − a₂ of chapter 7 squares to 5.</p>
</section>
<div class="fig"><div class="controls"><button class="btn sm" id="cut">cut the conjugate edge</button></div>
  <div class="two"><div class="chart"><h4>The four curves Frobenius moves</h4><div class="cap">Green: the edge 8 — 7 joining a curve to its conjugate. Arrows: Frobenius. Bars: the two golden modes of B on these curves, computed from the whole matrix</div><div id="c-gold"></div></div>
  <div class="chart"><h4>B on the odd vectors</h4><div class="cap">In the basis e₄ − e₆, e₇ − e₈, computed from the matrix</div><div id="c-goldkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="hop">
  <h2>The hopping: the exponent object, inverted</h2>
  <p>§5.5.5 puts one Polyakov loop of a large-N gauge theory on each curve and letters on the isogenies, with weight z per letter. This is the holonomy model of Sundborg and of Aharony and coauthors, on the isogeny quiver. A mode of eigenvalue a goes soft when 1 − za vanishes. Written in the pencil variable t, the hopping at which that happens is z = hop(q, t) = t/(1 + qt²). Then (1 + qt²)(1 − a·hop) = 1 − at + qt² ({{pencil_split}}).</p>
  <p>At t = q<sup>−s</sup> the hopping is 1/(q<sup>s</sup> + q<sup>1−s</sup>), the exponent object inverted, and it is unchanged under s ↦ 1 − s ({{hop_exponent}}, {{hop_symm}}). Real t never gives more than 1/(2√q) ({{hop_le}}). That value is reached only at t = 1/√q, which is s = ½ ({{hop_edge}}, {{hop_edge_iff}}). The photon, a = q + 1, goes soft at 1/(q + 1), from t = 1/q and from t = 1 ({{hop_photon}}). Every cusp mode has a below 2√q, so 1/a lies above the highest real hopping. Its t is complex, on the circle |t| = 1/√q ({{critical_hop}}). The photon condenses first, and it is the only mode that condenses at a real hopping.</p>
</section>
<div class="fig"><div class="controls"><label for="ss">s = <b id="ssv"></b></label> <input id="ss" type="range" min="50" max="300" value="160" style="flex:1;min-width:180px"></div>
  <div class="two"><div class="chart"><h4>hop(2, t) = t/(1 + 2t²)</h4><div class="cap">Across: t. Orange: the photon’s 1/3, met at t = ½ and t = 1. Blue lines: 1/a for the cusp modes with a &gt; 2 (the others are higher still), all above the curve. Dots: t = 2<sup>−s</sup> and its mirror 2<sup>s−1</sup></div><div id="c-hop"></div></div>
  <div class="chart"><h4>At this s</h4><div class="cap">Computed in the page</div><div id="c-hopkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="horizon">
  <h2>The Hessian is the black hole’s slope</h2>
  <p>Item (xxiii) of the chapter reads the same quadratic as gravity. A Schwarzschild black hole in anti-de Sitter space with boundary dimension d and horizon radius ρ (in units of the AdS radius) has temperature 4πRT = dρ + (d − 2)/ρ. Divided by d − 2, that is qρ + 1/ρ with q = d/(d − 2). So the horizon equation is 1 − λρ + qρ² = 0, with λ the temperature in Hecke units. The tree had this since December (<span class="mono">RH.HorizonHecke</span>). Every rung q &gt; 1 has its dimension d = 2q/(q − 1), and (q − 1)(d − 2) = 2 ({{rung_dimension}}). It is a whole number only at q = 2 (d = 4) and q = 3 (d = 3).</p>
  <p>Join 537 identifies the two readings. The hopping is the inverse temperature of the black hole of radius ρ, hop(q, ρ) = 1/λ(ρ) ({{hop_eq_inv_hecke}}). So the holonomy Hessian of a mode with eigenvalue a is, up to a positive factor, the slope of the black hole’s off-shell free energy at temperature a ({{offShell_slope_is_hessian}}). The mode condenses exactly where ρ is a horizon of that temperature, which is exactly where the free energy is stationary ({{condenses_iff_horizon}}).</p>
  <p>Below the Ramanujan edge, a &lt; 2√q, the Hessian is positive at every real ρ and the free energy is monotone ({{no_condensation_below_edge}}). Deligne’s bound for a cusp mode is therefore three statements at once: it never condenses at real hopping, its free energy has no stationary point, and its temperature is below T<sub>min</sub>, where black holes are first born. The photon’s 1/(q + 1) comes from the two black holes at the Hawking–Page temperature, ρ = 1 and ρ = 1/q ({{photon_two_horizons}}, {{two_horizons_one_hopping}}). At λ = 3 the free energy of AdS₅ is a perfect square, ¾[ρ(1 − ρ)]² ({{hp_landau_derivative}}, {{hp_perfect_square}}).</p>
  <p>Wilson’s lattice in time has the same step: the D₄ temporal transfer is 1 − (3 + am)z + 2z², the horizon equation at λ = 3 + am. Its transfer preserves a form that is positive exactly when λ² &lt; 8 ({{wilson_temporal_transfer_is_horizon_equation}}, {{wilson_transfer_invariant_form}}). At q = 2 the tree’s cleared identity says hop(2, t)·λ = 1 on shell ({{hop_ads5_on_shell}}). Everything above is in one statement in {{one_quadratic}}.</p>
</section>
<div class="fig"><div class="controls"><label for="lm">λ = 2πRT = <b id="lmv"></b></label> <input id="lm" type="range" min="50" max="450" value="300" style="flex:1;min-width:160px"> <span id="lpick"></span></div>
  <div class="two"><div class="chart"><h4>The off-shell free energy of AdS₅ at temperature λ</h4><div class="cap">Across: the horizon radius ρ. F(ρ) = (ρ² + ρ⁴)/2 − λρ³/3. Dots: where it is stationary</div><div id="c-free"></div></div>
  <div class="chart"><h4>The holonomy Hessian 1 − λ·hop(2, ρ)</h4><div class="cap">Across: ρ. It vanishes exactly where the free energy is stationary</div><div id="c-hessr"></div></div></div>
  <div id="c-horkv" class="kv" style="margin-top:8px;max-width:760px"></div></div>

<section class="story" id="ordered">
  <h2>Where H comes from: the ordered phase</h2>
  <p>Whether the transition is first order is decided by the sign of the quartic coefficient b of the Polyakov loop, and eigenvalue data alone do not fix it. The chapter computed it from scratch, reproducing the paper’s su(2) entry by three routes.</p>
  <ul>
    <li>With k letters on one curve, b = −(1 − 1/k²) G̃² ({{quartic_closed_form}}).</li>
    <li>With one hypermultiplet per isogeny pair, b = −(d + 1)/(d²(d − 1)) G̃² per vertex of a d-regular graph: −2/9 on every 3-regular graph tried, including the thesis’s four levels on a cover ({{hyper_quartic_closed_form}}).</li>
  </ul>
  <p>The Lean is the closed form, given the one-loop functions. The functions themselves are exact rational computations on 21 graphs, not Lean. So the degree fixes where the transition is (1/(q + 1)), its order (first) and its strength. The arithmetic fixes only the spectrum of what does not condense.</p>
  <p>Charging each backtrack a weight t joins the thesis’s two series. The family’s determinant is det(I − zB + (1 − t)(2 + t)z²) (Bartholdi). At t = 1 it counts all walks, the traces of Bᵏ. At t = 0 it is Ihara’s zeta, whose Eisenstein factor is (1 − z)(1 − 2z) ({{bartholdi_ihara_end}}). Between the two ends the Hagedorn point runs from 1/3 to 1/2, as 1/(d − 1 + t) ({{backtrack_eisenstein_factor}}). At t = 1/φ the coefficient is exactly 1 and the Hagedorn point is 1/φ² ({{bartholdi_golden}}, {{golden_hagedorn_quartic}}). The quartic is negative on the whole open line and vanishes at both ends ({{b_line_degree_three}}).</p>
  <p>Past the transition the Polyakov loops take a common modulus, with 12zr(1 − r) = 1 ({{ordered_saddle}}), and the radial Eisenstein Hessian is non-negative ({{ordered_radial_eisenstein}}). The phases are an XY model on the isogeny graph, and their stiffness matrix is exactly H = 3I − B, at every z. So H is not postulated. It is the stiffness of the relative phases: the photon is the zero mode of the centre symmetry, massless with no tuning, and matter is the fourteen relative phases.</p>
</section>
<div class="fig"><div class="two"><div class="chart"><h4>The quartic along the backtrack line, d = 3</h4><div class="cap">Across: the backtrack weight t, from Ihara (0) to free (1). Blue: b(t) = −(log t)² t(2 + t)(1 + 4t + t²)/(27(1 + 2t)). Orange: the Hagedorn point 1/(2 + t), scale on the right</div><div id="c-bline"></div></div>
  <div class="chart"><h4>The ordered phase on B₂(167)</h4><div class="cap">Across: z from the transition 1/3. Grey: the common modulus r(z). Lines: the stiffness z·r²·(3 − λ) of each mode. Orange: the photon, zero throughout</div><div id="c-ord"></div></div></div></div>

<section class="story" id="frob">
  <h2>The holonomy is Frobenius</h2>
  <p>Item (xxvi): since 2 does not divide 167, Eichler and Shimura give det(I − tB + 2t²) = (1 − t)(1 − 2t)·L(t). Here L(t) is the characteristic polynomial of Frobenius on H¹ of the modular curve X₀(167) over 𝔽₂, of degree 28. The pencil is Frobenius on the whole cohomology, and its expansion counts the curve’s points: #X₀(167)(𝔽<sub>2<sup>k</sup></sub>) = 2(1 + 2ᵏ) − (N<sub>k</sub> − 2N<sub>k−2</sub>), with N<sub>k</sub> the trace of T<sub>2<sup>k</sup></sub>. The page computes them from B: 2, 20, 8, 36, 42, 62, 114, 356, and so on.</p>
  <p>In the black-hole reading a horizon radius is the inverse of a Frobenius eigenvalue.</p>
  <ul>
    <li>H⁰, eigenvalue 1, is the large black hole at R.</li>
    <li>H², eigenvalue 2, is the small one at R/2.</li>
    <li>H¹ is the fourteen matter modes, with complex horizons e<sup>∓iθ</sup>R/√2, all on one circle.</li>
  </ul>
  <p>Poincaré duality is the exchange of the small and large holes. Weil’s theorem that H¹ is pure of weight one is the Ramanujan bound. The tree’s Plancherel measure is the matrix model of SU(2) with one adjoint letter of fugacity 1/p ({{plancherel_is_haar_times_adjoint_letter}}).</p>
  <p class="not"><b>Cited, not Lean.</b> The Eichler–Shimura relation and Weil’s theorem for the curve are standard and are not in the tree. The page checks their consequences on the counts. That Frobenius is a thermal holonomy is an analogy of forms: its dual group is SU(2), with no large N.</p>
</section>
<div class="fig"><div class="two"><div class="chart"><h4>The horizons in the complex ρ-plane, q = 2</h4><div class="cap">Circle: |ρ| = 1/√2, where black holes are born. Blue dots: the 28 complex horizons of the matter modes (H¹); green: the golden pair. Orange: the photon’s two real horizons, R and R/2 (H⁰ and H²)</div><div id="c-plane"></div></div>
  <div class="chart"><h4>Points of X₀(167) over 𝔽<sub>2<sup>k</sup></sub>, from B</h4><div class="cap">Across: k. Up: (#X − 2ᵏ − 1)/(28·2<sup>k/2</sup>). Weil: it stays in [−1, 1]</div><div id="c-weil"></div></div></div></div>

<section class="story" id="tower">
  <h2>The margin over the tower, three ways</h2>
  <p>The margin of join 533, (√q − 1)²/(q + 1), is the greatest lower bound of the cusp Hessians at the photon’s point over every level ({{photon_first_tower}}). It reads three ways.</p>
  <ul>
    <li>It is the window 1 − T<sub>min</sub>/T<sub>HP</sub> of the AdS hole of degree q.</li>
    <li>In Ramanujan units the hopping is a hyperbolic secant, 2√q·hop = sech(η<sub>q</sub> + log ρ), with η<sub>q</sub> = ½ log q ({{hop_sech}}). At ρ = q<sup>−s</sup> this is the spinless bootstrap’s band relation ({{hop_band}}, {{band_relation_is_hecke}}). The margin is then 1 − sech η<sub>q</sub>, and the photon lies past the tip ({{photon_past_tip}}).</li>
    <li>For the Kerr hole of the rung, M = (q + 1)/4 and a = √q/2, the photon’s hopping is 1/(4M) and the margin is 1 − a/M, the hole’s distance from extremality ({{margin_is_kerr}}, {{deligne_gap_is_extremality}}).</li>
  </ul>
  <p>In the limit of large level, Serre’s law gives the Gaussian free energy of one twisted sector at hopping hop(q, t) in closed form: log(1 + qt²) + ((q − 1)/2)·log(1 − t²) ({{cusp_free_energy}}, {{pencil_pos}}). It is finite at the photon’s point, log(3√3/4) at q = 2 ({{hagedorn_free_energy}}).</p>
</section>
<div class="fig"><div class="controls"><span class="muted">the prime q:</span> <span id="qpick"></span></div>
  <div class="two"><div class="chart"><h4>The margin</h4><div class="cap">Across: q. One curve, computed three ways: (√q − 1)²/(q + 1), 1 − sech(½ log q), and 1 − a/M. Dots: the primes</div><div id="c-marg"></div></div>
  <div class="chart"><h4>Free energy of one twisted sector</h4><div class="cap">Across: t up to 1/√q. Dot: the photon’s point t = 1/q</div><div id="c-fe"></div></div></div>
  <div id="c-towkv" class="kv" style="margin-top:8px;max-width:760px"></div></div>

<section class="story" id="dirac">
  <h2>H has a square root: Dirac’s operator on the network</h2>
  <p>Why 3 − B, and not some other shift of B? Because B is reversible. Give each curve its photon weight, and as much flows from i to j as from j to i. Take a function on the curves and write on every one-way road the difference between its two ends. That is d. Do it back again, with the flow as the weight of each road, and out comes exactly
  3 − B ({{brandt_dstar_mul_incid}}). So H is the Laplacian of the network, and the 3 is the photon’s own eigenvalue.</p>
  <p>A Laplacian that is d*d has a square root. Put the curves and the roads side by side and let d carry one to the other and d* carry it back. This is Dirac’s operator on the network: its square on the curves is H ({{brandt_dirac_sq_vertex}}), it is odd for the grading that tells curves from roads ({{grading_anticomm}}), turning
  every road round is a real structure it commutes with ({{real_structure_dirac}}, {{real_structure_sq}}), and it obeys Connes’s first-order condition ({{order_one}}).</p>
  <p>It lives in 15 + 38 = 53 dimensions ({{card_edge}}). The network is in one piece ({{connected}}), so the only function with no differences is the constant one, the photon ({{ker_dE}}, {{rank_dE}}). On the roads 24 more modes are silent ({{finrank_ker_dstarE}}), 25 in all ({{dirac_zero_modes}}). The other 28 come in pairs, ±√(3 − λ), two for each of the fourteen
  cusp modes.</p>
</section>
<div class="fig"><div class="chart"><h4>The 53 levels of Dirac’s operator on the network</h4><div class="cap">Each cusp mode λ of B gives a level at √(3 − λ) and its mirror. Green: the golden pair. The column in the middle is the 25 zero modes: orange the photon, grey the 24 on the roads</div><div id="c-dirac"></div></div></div>

<section class="story" id="tension">
  <h2>What the chapter leaves open</h2>
  <p>The hopping has two readings, and they disagree on which way is hot. As a fugacity, z = e<sup>−βE</sup>, small z is cold. The leptons, at z &lt; 1/3, are then in the confined phase, and the α saddle is deep inside it. As the length of the thermal circle, z = β/2πR, small z is hot. The leptons are then large black holes: the muon at r₊ = 103R, the α saddle at 68.5R.</p>
  <p>The two readings agree only at z = 1/3. The chapter’s working vacuum, the ordered phase past the transition, follows the gravitational reading. That makes the leptons probes in it, and a probe that hops needs link variables the holonomy model does not have. The chapter states this precisely and leaves it open. Join 537 does not decide it either.</p>
</section>

<section class="story" id="whole">
  <h2>Every section of the chapter</h2>
  <p><span class="tag t-p">Proved</span> in Lean, on the standard axioms, for what the words in the row say. <span class="tag t-n">Numbers</span> computed, cited or compared, not in Lean. <span class="tag t-c">Corrected</span> a reading that has to change. <span class="tag t-r">Reading</span> an identification. <span class="tag t-o">Not here</span> this page does not touch it.</p>
</section>
<div class="card" style="overflow-x:auto"><table class="n whole"><tr><th>Section</th><th>What it is about</th><th>Where it stands</th></tr>
<tr><td>5.0</td><td>The Brandt matrix as the Hamiltonian</td><td><span class="tag t-r">Reading</span> The thesis’s physics read off one operator.</td></tr>
<tr><td>5.1.1–5.1.4</td><td>Deuring, Pizer; the explicit matrix</td><td><span class="tag t-p">Proved</span> B₂(167) as the Φ₂-correspondence on the 15 supersingular j-invariants over 𝔽₁₆₇[i] ({{phi_two_correspondence}}, {{is_isogeny_graph}}); its row sums and traces ({{b167_photon_eigenvector}}, {{b167_six_trace}}).</td></tr>
<tr><td>5.1.5–5.1.7</td><td>3-regularity, the multiplicity symmetry, the multigraph, the bridge, the cycle double cover</td><td><span class="tag t-p">Proved</span> the asymmetry at the two special curves ({{b167_not_symmetric}}). <span class="tag t-n">Numbers</span> the weights, the bridge and the double cover, computed in this page and in the chapter.</td></tr>
<tr><td>5.2.1–5.2.3</td><td>Eichler–Deuring; the Dirac residue mod 12; the fifteen j-invariants</td><td><span class="tag t-n">Numbers</span> 15 = 13 + 2, eleven in 𝔽₁₆₇. <span class="tag t-r">Reading</span> the named residues.</td></tr>
<tr><td>5.2.4</td><td>15 = 1 + 2 + 12 and the first mode of ℂP³</td><td><span class="tag t-r">Reading</span> A dimension match; the chapter itself notes one degenerate eigenvalue against fifteen distinct ones.</td></tr>
<tr><td>5.2.4b, 5.2.5</td><td>240 = 15 × 16; the Petersen graph</td><td><span class="tag t-r">Reading</span> The partition of E₈ is uniform (4(J − I)) and is not B; Petersen is the chapter’s own aside.</td></tr>
<tr><td>5.3.1–5.3.5</td><td>The factorisation; photon, golden, wild; S₁₂</td><td><span class="tag t-n">Numbers</span> the factorisation and the three sectors, computed in this page; S₁₂ is a theorem, by Dedekind’s argument mod 5, 11 and 13 (<span class="mono">RH.DedekindGalois.Qb.galois_S12</span>).</td></tr>
<tr><td>5.3.3</td><td>The golden pair as an RM abelian surface; period; BSD</td><td><span class="tag t-n">Numbers</span> root number −1, L′ ≠ 0 numerically, rank 2 on it; the period 7.3327. <span class="tag t-p">Proved</span> why the pair is golden: the Frobenius-odd hop ({{frobenius_odd_hop}}, {{two_pair_odd_sector}}), and on the actual matrix the golden vectors are the Frobenius-odd ones ({{golden_is_frobenius_odd}}).</td></tr>
<tr><td>5.3.6–5.3.6c</td><td>Projections; Hecke universality at q = 2, 3, 5, 7; phase tables</td><td><span class="tag t-p">Proved</span> the golden Hecke ladder ({{golden_hecke_ladder}}); the q = 3 traces ({{b3_167_trace}}, {{b3_167_sq_trace}}). <span class="tag t-r">Reading</span> forces at primes and the angle tables (the chapter itself separates orbit traces from Satake angles).</td></tr>
<tr><td>5.3.7–5.3.10</td><td>The four-level tower; walk counts; the sector decomposition; chirality</td><td><span class="tag t-p">Proved</span> the walk counts ({{b167_four_trace}}), and the walks as sums over prime orbits ({{walks_are_orbit_sums}}, {{prime_orbits_167}}). <span class="tag t-c">Corrected</span> 144 is the trace of T₆₄, not 144 non-backtracking walks; the Lean docstring of <span class="mono">alpha_leading_is_nb6_minus_b</span> still says the latter. <span class="tag t-r">Reading</span> the named integers.</td></tr>
<tr><td>5.4.1–5.4.3</td><td>Theorem 1.6.L: why 167</td><td><span class="tag t-p">Proved</span> the genus is 14 at 167 and 13 at 163 ({{genus_167}}, {{genus_163}}); 173 and 181 have genus 14 too, and tr T₆₄ = 144, 159, 141 tells the three apart ({{genus_shortlist}}, {{cavity_lock}}). The Galois group S₁₂ is proved as well (<span class="mono">RH.DedekindGalois.Qb.galois_S12</span>). <span class="tag t-r">Reading</span> that nature imposes those criteria.</td></tr>
<tr><td>5.4.4–5.4.6</td><td>Borcherds–Heegner; the golden cascade, a₄₇ = 7; the curve route E₁₉₇; the geodesic rule</td><td><span class="tag t-n">Numbers</span> the exhaustive Hasse windows, a₄₇ = 7. <span class="tag t-r">Reading</span> the cross-chapter meanings.</td></tr>
<tr><td>5.5.1–5.5.4</td><td>H = 3I − B; the Ramanujan–Deligne gap; the Wilson kernel</td><td><span class="tag t-p">Proved</span> the margin at the Hagedorn point and its sharpness over the tower ({{photon_first}}, {{photon_first_tower}}), for every Ramanujan half-step family and at every prime level ({{photon_first_family}}, {{photon_first_every_level}}); on the 167 network, every cusp eigenvalue in the band and the margin as an operator inequality ({{cusp_in_band}}, {{hagedorn_margin_network}}). <span class="tag t-n">Numbers</span> the gap 0.360673.</td></tr>
<tr><td>5.5.5 1.6.K</td><td>The local Hecke determinant; the primon gas; the graph RH corollary</td><td><span class="tag t-p">Proved</span> the pencil as the linear kernel ({{pencil_split}}); the critical circle ({{critical_hop}}). <span class="tag t-n">Numbers</span> the directed Euler product.</td></tr>
<tr><td>5.5.5 (i)–(xi)</td><td>The holonomy model; the Hagedorn point; twisted-sector stability</td><td><span class="tag t-p">Proved</span> the hopping as the exponent object inverted ({{hop_exponent}}), the photon first ({{photon_first}}), the free energy per sector ({{cusp_free_energy}}).</td></tr>
<tr><td>5.5.5 (xii)–(xix)</td><td>The quartic; the ordered phase; the backtrack line; the single edge</td><td><span class="tag t-p">Proved</span> the closed forms ({{quartic_closed_form}}, {{hyper_quartic_closed_form}}, {{backtrack_eisenstein_factor}}, {{ordered_saddle}}). <span class="tag t-n">Numbers</span> the one-loop functions on 21 graphs; d-dependence observed for d = 2 to 6.</td></tr>
<tr><td>5.5.5 (xx)–(xxii)</td><td>Three relations, three resolvents; the other chapters; isogeny words</td><td><span class="tag t-n">Numbers</span> the preprojective counts. <span class="tag t-r">Reading</span> the all-primes model is a proposal.</td></tr>
<tr><td>5.5.5 (xxiii)</td><td>The AdS₅ horizon equation is the Hecke factor</td><td><span class="tag t-p">Proved</span> the identification and its consequences ({{hop_eq_inv_hecke}}, {{offShell_slope_is_hessian}}, {{condenses_iff_horizon}}, {{no_condensation_below_edge}}, {{photon_two_horizons}}). The black-hole formulas are inputs. <span class="tag t-o">Open</span> which way is hot.</td></tr>
<tr><td>5.5.5 (xxiv)–(xxv)</td><td>Letters of dimension zero; the near-BPS limit</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>5.5.5 (xxvi)</td><td>The holonomy is Frobenius</td><td><span class="tag t-p">Proved</span> the Plancherel measure as one adjoint letter ({{plancherel_is_haar_times_adjoint_letter}}). <span class="tag t-n">Numbers</span> the point counts, computed here from B; Eichler–Shimura cited.</td></tr>
<tr><td>5.5.5 (xxvii)–(xxix)</td><td>Z₃ and first order; colour and clock; the quark operators as phase stiffness</td><td><span class="tag t-p">Proved</span> the golden swap ({{golden_pair_swap}}). <span class="tag t-r">Reading</span> the colour assignments.</td></tr>
<tr><td>5.5.5 (xxx)</td><td>Wilson’s lattice: the temporal step is the horizon equation</td><td><span class="tag t-p">Proved</span> ({{wilson_temporal_transfer_is_horizon_equation}}, {{wilson_transfer_invariant_form}}).</td></tr>
<tr><td>5.5.5 (xxxi)</td><td>The spinless bootstrap on AdS₃</td><td><span class="tag t-p">Proved</span> the band relation is the Hecke relation ({{band_relation_is_hecke}}, {{hop_band}}). <span class="tag t-n">Numbers</span> the paper’s theorems are cited, not checked.</td></tr>
<tr><td>5.5.6–5.5.7</td><td>The 42-dimensional module; the Atkin–Lehner table</td><td><span class="tag t-n">Numbers</span> 42 = 1 + 28 + 13, the split 1 − h(p) by p mod 8; the table as class numbers (Deuring).</td></tr>
<tr><td>5.5.8–5.5.9</td><td>The closure dichotomy; the velocity spectrum</td><td><span class="tag t-r">Reading</span> The chapter marks both as proposals; the derived potential is the ordered phase of (xiii).</td></tr>
<tr><td>5.5.10</td><td>The real graph spectral triple</td><td><span class="tag t-p">Proved</span> H = d*d, Dirac’s operator, the real structure and the first-order condition ({{brandt_dstar_mul_incid}}, {{real_structure_dirac}}, {{order_one}}); 53 dimensions with 25 zero modes ({{dirac_zero_modes}}). It is a commutative triple, not the Standard Model’s. <span class="tag t-n">Numbers</span> intersection determinant 9.</td></tr>
<tr><td>5.6–5.8</td><td>Forward connections; summary; remaining work</td><td>The chapter’s own tiers: the arithmetic established, the physical assignments hypotheses.</td></tr>
</table></div>

<section class="story" id="open-s">
  <h2>What is proved, and what is our way of speaking</h2>
  <p class="not"><b>Proved in Lean.</b> The photon first for every Ramanujan half-step family and at every prime level. The matrix as the Φ₂-correspondence on the 15 supersingular j-invariants; its row sums, asymmetry and traces, and the Hecke trace 144; Frobenius as its symmetry, the golden pair as the Frobenius-odd sector, every cusp eigenvalue in the band and the Hagedorn margin on the network itself. The hopping as the exponent object inverted, and the photon first by a margin that is exact over the tower. The free energy per twisted sector. The hopping as the AdS black hole’s inverse temperature, the holonomy Hessian as the slope of its free energy, condensation exactly at a horizon, none below the Ramanujan edge, the photon’s two horizons. The secant and band forms and the Kerr reading of the margin. The Frobenius-odd hop and why it gives φ. The quartic closed forms, the backtrack line and the ordered saddle. The Wilson step as the horizon equation.</p>
  <p class="not"><b>Computed in this page.</b> The spectrum and eigenvectors of B, the three sectors, the gap, the odd-sector matrix, the hoppings, the free energies, the quartic along the line, the stiffness of the ordered phase, the horizons, and the point counts of X₀(167) with their Weil bound.</p>
  <p class="not"><b>Numbers, not Lean.</b> The RM surface, its period and rank; the one-loop functions behind the quartic; Eichler–Shimura and Weil, cited.</p>
  <p class="not"><b>Our way of speaking.</b> That the Eisenstein mode is the photon, the golden pair a chirality channel and the wild orbit matter; that the hopping is a temperature of the vacuum, and in which direction.</p>
  <details class="card"><summary>The theorems on this page</summary><p class="note">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer.</p><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + N.NET_JS + r'''
// chapter 5: the Brandt matrix, its sectors, the Frobenius flip, the hopping, the horizon, the ordered phase, Frobenius, the margin (scripts/thesis5view.py)
const B = __B__, NV = 15, WT = B.map((_, i) => i === 0 ? 2 : i === 11 ? 3 : 1), PHI = (1 + Math.sqrt(5)) / 2, R2 = 2 * Math.SQRT2;
const EIG = jacobi(B.map((r, i) => r.map((b, j) => b * Math.sqrt(WT[j] / WT[i]))));
const kind = l => Math.abs(l - 3) < 1e-7 ? 'photon' : Math.abs(l * l + l - 1) < 1e-7 ? 'golden' : 'wild';
const MODES = EIG.vals.map((l, k) => ({lam: l, kind: kind(l), vec: EIG.vecs[k].map((x, i) => x * Math.sqrt(WT[i]))})).sort((a, b) => b.lam - a.lam);
const CUSP = MODES.filter(m => m.kind !== 'photon'), WILD = MODES.filter(m => m.kind === 'wild'), AMAX = Math.max(...CUSP.map(m => m.lam)), GAP = 3 - AMAX, COL = {photon: 'var(--c2)', golden: 'var(--c3)', wild: 'var(--c1)'};
const mmul = (X, Y) => X.map(r => Y[0].map((_, j) => r.reduce((s, x, k) => s + x * Y[k][j], 0))), tr = X => X.reduce((s, r, i) => s + r[i], 0), I15 = B.map((r, i) => r.map((_, j) => +(i === j)));
const POW = [I15]; for (let k = 1; k <= 6; k++) POW.push(mmul(POW[k - 1], B));
const PK = [I15, B], NB = [15, 4]; for (let k = 2; k <= 18; k++){ const P = mmul(B, PK[k - 1]).map((r, i) => r.map((x, j) => x - 2 * PK[k - 2][i][j])); PK.push(P); NB.push(tr(P)); }
const count = k => 2 * (1 + 2 ** k) - (NB[k] - 2 * (k >= 2 ? NB[k - 2] : 0)), hop = (q, t) => t / (1 + q * t * t), tick = v => num(v, 3);

// ---------- the graph, coloured by a mode ----------
const POS = spring(B, .35), GOLD1 = MODES.find(m => Math.abs(m.lam - 1 / PHI) < 1e-7), GOLD2 = MODES.find(m => Math.abs(m.lam + PHI) < 1e-7);
const CHOICES = [['photon, 3', MODES[0]], ['golden, 1/φ', GOLD1], ['golden, −φ', GOLD2], ['softest matter', WILD[0]], ['hardest matter', WILD[WILD.length - 1]]];
let MI = 1;
function drawGraph(){ const W = 520, H = 460, X = x => W / 2 + x * (W / 2 - 46), Y = y => H / 2 - y * (H / 2 - 46), m = CHOICES[MI][1], mx = Math.max(...m.vec.map(Math.abs)), moved = [4, 6, 7, 8];
  let s = '';
  for (let i = 0; i < NV; i++) for (let j = i + 1; j < NV; j++){ const a = B[i][j], b = B[j][i]; if (!a && !b) continue; const conj = (i === 7 && j === 8), x1 = X(POS[i][0]), y1 = Y(POS[i][1]), x2 = X(POS[j][0]), y2 = Y(POS[j][1]);
    s += `<line x1="${x1.toFixed(1)}" y1="${y1.toFixed(1)}" x2="${x2.toFixed(1)}" y2="${y2.toFixed(1)}" stroke="${conj ? 'var(--c3)' : 'var(--c0)'}" stroke-width="${conj ? 3.4 : 1.8}" stroke-opacity="${conj ? 1 : .7}" data-tip="B[${i}][${j}] = ${a}, B[${j}][${i}] = ${b}"/>`;
    if (Math.max(a, b) > 1) s += `<circle cx="${((x1 + x2) / 2).toFixed(1)}" cy="${((y1 + y2) / 2).toFixed(1)}" r="9" fill="var(--panel)" stroke="var(--c0)"/>` + txt((x1 + x2) / 2, (y1 + y2) / 2 + 4, Math.max(a, b), 'text-anchor="middle" style="fill:var(--ink);font-weight:600" font-size="11"'); }
  for (let i = 0; i < NV; i++){ if (!B[i][i]) continue; const nx = POS[i][0], ny = POS[i][1], nn = Math.hypot(nx, ny) || 1, cx = X(POS[i][0]) + 19 * nx / nn, cy = Y(POS[i][1]) - 19 * ny / nn;
    s += `<circle cx="${cx.toFixed(1)}" cy="${cy.toFixed(1)}" r="9" fill="none" stroke="var(--c0)" stroke-width="1.8" data-tip="${B[i][i]} isogen${B[i][i] > 1 ? 'ies' : 'y'} from curve ${i} to itself"/>` + (B[i][i] > 1 ? txt(cx + 12 * nx / nn, cy - 12 * ny / nn + 4, B[i][i], 'text-anchor="middle" font-size="11" style="fill:var(--ink)"') : ''); }
  for (let i = 0; i < NV; i++){ const v = m.vec[i] / mx, x = X(POS[i][0]), y = Y(POS[i][1]), zero = Math.abs(v) < 1e-9, sp = i === 0 ? 'j = 1728, w = 2' : i === 11 ? 'j = 0, w = 3' : 'w = 1';
    if (moved.includes(i)) s += `<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="18" fill="none" stroke="var(--c3)" stroke-width="2.6"/>`;
    s += `<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="13" fill="${zero ? 'var(--panel)' : v > 0 ? 'var(--c1)' : 'var(--c2)'}" fill-opacity="${zero ? 1 : (.18 + .82 * Math.abs(v)).toFixed(3)}" stroke="${i === 0 || i === 11 ? 'var(--ink)' : 'var(--c0)'}" stroke-width="${i === 0 || i === 11 ? 2.6 : 1.2}" data-tip="curve ${i} (${sp}); amplitude ${num(m.vec[i], 4)}"/>` + txt(x, y + 4, i, 'text-anchor="middle" font-size="11" style="fill:var(--ink);font-weight:600;paint-order:stroke;stroke:var(--panel);stroke-width:3px"'); }
  svg('c-graph', W, H, 'The 2-isogeny graph of the 15 supersingular curves at 167, coloured by a mode of B', s);
  const support = m.vec.filter(x => Math.abs(x) > 1e-9).length, rows = B.every(r => r.reduce((a, b) => a + b, 0) === 3), bal = B.every((r, i) => r.every((b, j) => b * WT[j] === B[j][i] * WT[i])), mass = WT.reduce((a, b) => a + 1 / b, 0);
  kv('c-graphkv', [['the mode', `λ = ${num(m.lam, 6)} (${m.kind})`], ['curves it lives on', support + ' of 15'], ['every row sums to 3', rows ? 'yes' : 'no'], ['B_ij w_j = B_ji w_i', bal ? 'yes' : 'no'], ['Σ 1/w (Eichler mass)', num(mass, 5) + ' = 83/6'], ['Tr Bᵏ, k = 1…6', [1, 2, 3, 4, 5, 6].map(k => tr(POW[k])).join(', ')], ['Tr T₂ᵏ, k = 0…6', NB.slice(0, 7).join(', ')], ['loops', '1, 2, 1 at curves 0, 12, 14']]);
  $('mpick').innerHTML = CHOICES.map((c, k) => `<button class="btn sm${k === MI ? ' on' : ''}" data-m="${k}">${c[0]}</button>`).join(' '); $('mpick').querySelectorAll('[data-m]').forEach(b => b.onclick = () => { MI = +b.dataset.m; drawGraph(); });
  const goldSupp = v => v.every((x, i) => (Math.abs(x) > 1e-9) === moved.includes(i));
  $('c-graph').dataset.ok = rows && bal && Math.abs(mass - 83 / 6) < 1e-12 && [1, 2, 3, 4, 5, 6].map(k => tr(POW[k])).join() === '4,50,34,278,284,1844' && NB[6] === 144 && goldSupp(GOLD1.vec) && goldSupp(GOLD2.vec) && MODES[0].vec.every(x => Math.abs(x - MODES[0].vec[0]) < 1e-9); }

// ---------- the spectrum, the gap, the Hessians ----------
function drawSpec(){ const W = 940, H = 170, lo = -3.25, hi = 3.75, X = x => 40 + (x - lo) / (hi - lo) * (W - 70), y0 = 96;
  let s = `<rect x="${X(-R2)}" y="${y0 - 34}" width="${X(R2) - X(-R2)}" height="68" fill="var(--c1)" fill-opacity=".08"/><line x1="${X(lo)}" x2="${X(hi)}" y1="${y0}" y2="${y0}" stroke="var(--line)"/>`;
  [-3, -2, -1, 0, 1, 2, 3].forEach(v => { s += `<line x1="${X(v)}" x2="${X(v)}" y1="${y0 - 4}" y2="${y0 + 4}" stroke="var(--muted)"/>` + txt(X(v), y0 + 52, num(v), 'text-anchor="middle"'); });
  s += txt(X(-R2), y0 - 40, '−2√2', 'text-anchor="middle"') + txt(X(R2), y0 - 40, '2√2', 'text-anchor="middle"');
  MODES.forEach((m, k) => { const dy = m.kind === 'wild' ? (k % 2 ? -14 : 14) : 0; s += `<circle cx="${X(m.lam).toFixed(1)}" cy="${y0 + dy}" r="${m.kind === 'wild' ? 6 : 8}" fill="${COL[m.kind]}" stroke="var(--panel)" stroke-width="1.5" data-tip="${m.kind}: λ = ${num(m.lam, 6)}"/>`; });
  s += txt(X(1 / PHI), y0 - 16, '1/φ', 'text-anchor="middle" style="fill:var(--c3);font-weight:600"') + txt(X(-PHI), y0 - 16, '−φ', 'text-anchor="middle" style="fill:var(--c3);font-weight:600"') + txt(X(3), y0 - 16, 'photon', 'text-anchor="middle" style="fill:var(--c2);font-weight:600"');
  s += `<path d="M${X(AMAX)},${y0 + 30}H${X(3)}" stroke="var(--ink)" stroke-width="1.6"/><line x1="${X(AMAX)}" x2="${X(AMAX)}" y1="${y0 + 25}" y2="${y0 + 35}" stroke="var(--ink)"/><line x1="${X(3)}" x2="${X(3)}" y1="${y0 + 25}" y2="${y0 + 35}" stroke="var(--ink)"/>` + txt(X(3) + 12, y0 + 34, 'gap ' + num(GAP, 4), 'style="fill:var(--ink)"');
  svg('c-spec', W, H, 'The fifteen eigenvalues of B2(167) against the Deligne band', s);
  const Hw = 460, Hh = 280, mg = 1 - R2 / 3, C = CUSP.slice().sort((a, b) => b.lam - a.lam), bw = (Hw - 70) / C.length, top = 1.85, Yb = v => Hh - 34 - v / top * (Hh - 60);
  let q = '<g class="ax">' + [0, .5, 1, 1.5].map(v => `<line x1="44" x2="${Hw - 14}" y1="${Yb(v)}" y2="${Yb(v)}"/>` + txt(38, Yb(v) + 4, num(v), 'text-anchor="end"')).join('') + '</g>';
  C.forEach((m, k) => { const h = 1 - m.lam / 3, x = 50 + k * bw; q += `<rect x="${(x + 2).toFixed(1)}" y="${Yb(h).toFixed(1)}" width="${(bw - 4).toFixed(1)}" height="${(Yb(0) - Yb(h)).toFixed(1)}" rx="2" fill="${COL[m.kind]}" data-tip="a = ${num(m.lam, 5)}: Hessian ${num(h, 5)}"/>`; });
  q += `<line x1="44" x2="${Hw - 14}" y1="${Yb(mg)}" y2="${Yb(mg)}" stroke="var(--c2)" stroke-width="2" stroke-dasharray="6 4"/>` + txt(52, Yb(1.72), 'dashed: 1 − 2√2/3 = ' + num(mg, 4), 'style="fill:var(--c2)"');
  svg('c-hess', Hw, Hh, 'The Hessians of the cusp modes at the Hagedorn point', q);
  kv('c-speckv', [['sectors', `${MODES.filter(m => m.kind === 'photon').length} + ${MODES.filter(m => m.kind === 'golden').length} + ${WILD.length}`], ['largest cusp eigenvalue', num(AMAX, 6)], ['gap 3 − λ', num(GAP, 9)], ['Deligne’s floor (√2 − 1)²', num((Math.SQRT2 - 1) ** 2, 6)], ['smallest Hessian 1 − λ/3', num(1 - AMAX / 3, 6)], ['margin at every level', num(mg, 6)], ['sum of all eigenvalues', num(MODES.reduce((a, m) => a + m.lam, 0), 9) + ' = Tr B']]);
  $('c-spec').dataset.ok = MODES.filter(m => m.kind === 'golden').length === 2 && WILD.length === 12 && Math.abs(GAP - 0.360673320508573) < 1e-9 && CUSP.every(m => Math.abs(m.lam) < R2) && 1 - AMAX / 3 > mg && Math.abs(MODES.reduce((a, m) => a + m.lam, 0) - 4) < 1e-9; }

// ---------- the Frobenius-odd sector ----------
let CUT = false;
function drawGold(){ const W = 460, H = 320, xs = {4: 70, 8: 175, 7: 285, 6: 390}, y = 92, ap = v => B.map(r => r.reduce((s, b, j) => s + b * v[j], 0)), e = i => B.map((_, k) => +(k === i));
  const v = e(4).map((x, k) => x - e(6)[k]), u = e(7).map((x, k) => x - e(8)[k]), Bv = ap(v), Bu = ap(u), M = [[Bv[4], Bu[4]], [Bv[7], Bu[7]]], res = (w, a, b) => w.every((x, k) => Math.abs(x - (a * v[k] + b * u[k])) < 1e-12);
  const closed = res(Bv, M[0][0], M[1][0]) && res(Bu, M[0][1], M[1][1]), trM = M[0][0] + M[1][1], detM = M[0][0] * M[1][1] - M[0][1] * M[1][0];
  let s = `<path d="M${xs[4]},${y - 18} C${xs[4] + 40},${y - 74} ${xs[6] - 40},${y - 74} ${xs[6]},${y - 18}" fill="none" stroke="var(--muted)" stroke-dasharray="4 4" marker-end="url(#fa)" marker-start="url(#fa)"/><path d="M${xs[8]},${y - 18} C${xs[8] + 25},${y - 50} ${xs[7] - 25},${y - 50} ${xs[7]},${y - 18}" fill="none" stroke="var(--muted)" stroke-dasharray="4 4" marker-end="url(#fa)" marker-start="url(#fa)"/>`;
  s += txt((xs[4] + xs[6]) / 2, y - 60, 'Frobenius', 'text-anchor="middle"');
  [[4, 8], [8, 7], [7, 6]].forEach(([a, b]) => { const c = a === 8; if (c && CUT) return; s += `<line x1="${xs[a]}" y1="${y}" x2="${xs[b]}" y2="${y}" stroke="${c ? 'var(--c3)' : 'var(--c0)'}" stroke-width="${c ? 4 : 2.2}"/>`; });
  [4, 8, 7, 6].forEach(i => { s += `<circle cx="${xs[i]}" cy="${y}" r="15" fill="var(--panel)" stroke="var(--c3)" stroke-width="2.4"/>` + txt(xs[i], y + 4, i, 'text-anchor="middle" style="fill:var(--ink);font-weight:600"'); });
  const rowY = [184, 274], G = [GOLD1, GOLD2];
  G.forEach((g, r) => { const mx = Math.max(...[4, 6, 7, 8].map(i => Math.abs(g.vec[i]))); s += txt(18, rowY[r] - 22, CUT ? (r ? 'eigenvalue −1' : 'eigenvalue 1') : (r ? 'λ = −φ' : 'λ = 1/φ'), 'style="fill:var(--ink);font-weight:600"');
    [4, 8, 7, 6].forEach(i => { let a = g.vec[i] / mx; if (CUT){ const inner = i === 7 || i === 8, sign = i === 4 || i === 8 ? 1 : -1; a = (r ? (inner ? -sign : sign) : sign) * (1 / Math.SQRT2); } const h = 36 * a; s += `<rect x="${xs[i] - 14}" y="${(h > 0 ? rowY[r] - h : rowY[r]).toFixed(1)}" width="28" height="${Math.abs(h).toFixed(1)}" rx="2" fill="${a > 0 ? 'var(--c1)' : 'var(--c2)'}" data-tip="curve ${i}: ${num(a, 4)}"/>`; });
    s += `<line x1="40" x2="${W - 20}" y1="${rowY[r]}" y2="${rowY[r]}" stroke="var(--line)"/>`; });
  svg('c-gold', W, H, 'The four curves moved by Frobenius and the golden modes on them', '<defs><marker id="fa" viewBox="0 0 10 10" refX="5" refY="5" markerWidth="5" markerHeight="5" orient="auto-start-reverse"><path d="M0,0L10,5L0,10z" fill="var(--muted)"/></marker></defs>' + s);
  const ratio = g => g.vec[4] / g.vec[8], lin = (a, b) => [[a, '(e₄ − e₆)'], [b, '(e₇ − e₈)']].filter(([c]) => c !== 0).map(([c, e], k) => (c < 0 ? (k ? ' − ' : '−') : (k ? ' + ' : '')) + (Math.abs(c) === 1 ? '' : num(Math.abs(c))) + e).join('') || '0', cp = (t, d) => 'λ²' + (t === 0 ? '' : (t < 0 ? ' + ' : ' − ') + (Math.abs(t) === 1 ? '' : num(Math.abs(t))) + 'λ') + (d === 0 ? '' : (d < 0 ? ' − ' : ' + ') + num(Math.abs(d)));
  kv('c-goldkv', [['B(e₄ − e₆)', lin(M[0][0], M[1][0])], ['B(e₇ − e₈)', lin(M[0][1], M[1][1])], ['closed under B', closed ? 'yes' : 'no'], ['characteristic polynomial', cp(trM, detM)], ['outer over inner, at 1/φ', num(Math.abs(ratio(GOLD1)), 6) + ' = φ'], ['outer over inner, at −φ', num(Math.abs(ratio(GOLD2)), 6) + ' = 1/φ'], ['with the edge cut', 'hop (x, y) ↦ (y, x): eigenvalues ±1']]);
  $('cut').textContent = CUT ? 'restore the conjugate edge' : 'cut the conjugate edge';
  $('c-gold').dataset.ok = closed && trM === -1 && detM === -1 && Math.abs(Math.abs(ratio(GOLD1)) - PHI) < 1e-9 && Math.abs(Math.abs(ratio(GOLD2)) - 1 / PHI) < 1e-9; }
$('cut').addEventListener('click', () => { CUT = !CUT; drawGold(); });

// ---------- the hopping ----------
function drawHop(){ const sv = +$('ss').value / 100, t1 = 2 ** (-sv), t2 = 2 ** (sv - 1), W = 460, H = 300, tm = 4.2, X = t => 46 + t / tm * (W - 64), top = .5, Y = v => H - 40 - v / top * (H - 64); $('ssv').textContent = num(sv);
  let s = '<g class="ax">' + [0, .1, .2, .3, .4, .5].map(v => `<line x1="40" x2="${W - 14}" y1="${Y(v)}" y2="${Y(v)}"/>` + txt(34, Y(v) + 4, num(v), 'text-anchor="end"')).join('') + '</g>';
  CUSP.filter(m => m.lam > 1 / top).forEach(m => { s += `<line x1="40" x2="${W - 14}" y1="${Y(1 / m.lam)}" y2="${Y(1 / m.lam)}" stroke="${COL[m.kind]}" stroke-opacity=".55" stroke-width="1.4" data-tip="1/a = ${num(1 / m.lam, 4)} for a = ${num(m.lam, 4)}"/>`; });
  const pts = []; for (let i = 0; i <= 400; i++){ const t = tm * i / 400; pts.push([t, hop(2, t)]); }
  s += `<line x1="40" x2="${W - 14}" y1="${Y(1 / 3)}" y2="${Y(1 / 3)}" stroke="var(--c2)" stroke-width="2.2"/><path d="${line(pts, X, Y)}" fill="none" stroke="var(--ink)" stroke-width="2.6"/>`;
  s += `<circle cx="${X(.5)}" cy="${Y(1 / 3)}" r="5.5" fill="var(--c2)" data-tip="t = 1/2: the small hole at the Hawking–Page point"/><circle cx="${X(1)}" cy="${Y(1 / 3)}" r="5.5" fill="var(--c2)" data-tip="t = 1: the large hole"/>`;
  s += `<circle cx="${X(Math.SQRT1_2)}" cy="${Y(1 / R2)}" r="5" fill="var(--panel)" stroke="var(--ink)" stroke-width="2" data-tip="the peak: t = 1/√2, hop = 1/(2√2)"/>`;
  [t1, t2].forEach((t, k) => { s += `<circle cx="${X(t)}" cy="${Y(hop(2, t))}" r="6.5" fill="var(--c1)" stroke="var(--panel)" stroke-width="2" data-tip="${k ? 't = 2^(s−1)' : 't = 2^(−s)'}: hop = ${num(hop(2, t), 5)}"/>`; });
  s += txt(X(1) + 8, Y(1 / 3) - 8, '1/3, the photon', 'style="fill:var(--c2)"') + [0, 1, 2, 3, 4].map(t => txt(X(t), H - 18, t, 'text-anchor="middle"')).join('');
  svg('c-hop', W, H, 'The hopping t/(1 + 2t^2) against the photon and the cusp modes', s);
  const lam = 2 ** sv + 2 ** (1 - sv);
  kv('c-hopkv', [['t = 2^(−s)', num(t1, 5)], ['mirror 2^(s−1)', num(t2, 5)], ['hop at both', `${num(hop(2, t1), 6)}, ${num(hop(2, t2), 6)}`], ['1/(2ˢ + 2¹⁻ˢ)', num(1 / lam, 6)], ['the eigenvalue λ = 2ˢ + 2¹⁻ˢ', num(lam, 5)], ['highest real hopping 1/(2√2)', num(1 / R2, 6)], ['lowest 1/a of a cusp mode', num(1 / AMAX, 6)]]);
  $('c-hop').dataset.ok = Math.abs(hop(2, t1) - 1 / lam) < 1e-12 && Math.abs(hop(2, t2) - 1 / lam) < 1e-12 && Math.abs(hop(2, .5) - 1 / 3) < 1e-12 && Math.abs(hop(2, 1) - 1 / 3) < 1e-12 && 1 / AMAX > 1 / R2 && pts.every(p => p[1] <= 1 / R2 + 1e-12); }
$('ss').addEventListener('input', drawHop);

// ---------- the horizon: F(ρ) = (ρ² + ρ⁴)/2 − λρ³/3 (offShell 4 λ ρ) and the Hessian 1 − λ·hop(2, ρ) ----------
const offS = (lam, r) => (r * r + r ** 4) / 2 - lam * r ** 3 / 3;
const LPICK = [['softest matter', null], ['T_min, 2√2', R2], ['photon, 3', 3]];
function drawHor(){ const lam = +$('lm').value / 100, W = 460, H = 280; $('lmv').textContent = num(lam, 3);
  const disc = lam * lam - 8, roots = disc >= 0 ? [(lam - Math.sqrt(disc)) / 4, (lam + Math.sqrt(disc)) / 4] : [];
  const rM = 1.5, fp = []; for (let i = 0; i <= 300; i++){ const r = rM * i / 300; fp.push([r, offS(lam, r)]); } const fl = Math.min(0, ...fp.map(p => p[1])), fh = Math.max(...fp.map(p => p[1])) * 1.05 + 1e-3;
  const X = r => 46 + r / rM * (W - 64), Y = v => H - 40 - (v - fl) / (fh - fl) * (H - 64);
  let s = `<line x1="40" x2="${W - 14}" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--line)"/><path d="${line(fp, X, Y)}" fill="none" stroke="var(--c1)" stroke-width="2.6"/>`;
  roots.forEach((r, k) => { if (r <= rM) s += `<circle cx="${X(r)}" cy="${Y(offS(lam, r))}" r="6" fill="var(--c2)" stroke="var(--panel)" stroke-width="2" data-tip="${k ? 'large' : 'small'} hole: ρ = ${num(r, 4)}"/>`; });
  s += [0, .5, 1, 1.5].map(r => txt(X(r), H - 18, num(r), 'text-anchor="middle"')).join('') + txt(44, Y(fh) + 12, 'F', '');
  svg('c-free', W, H, 'The off-shell free energy of the AdS5 black hole', s);
  const r2M = 3, hp = []; for (let i = 0; i <= 300; i++){ const r = r2M * i / 300; hp.push([r, 1 - lam * hop(2, r)]); } const hl = Math.min(...hp.map(p => p[1])) - .05, hh = 1.05, X2 = r => 46 + r / r2M * (W - 64), Y2 = v => H - 40 - (v - hl) / (hh - hl) * (H - 64);
  let q = `<line x1="40" x2="${W - 14}" y1="${Y2(0)}" y2="${Y2(0)}" stroke="var(--ink)" stroke-opacity=".5"/><path d="${line(hp, X2, Y2)}" fill="none" stroke="var(--c3)" stroke-width="2.6"/>`;
  roots.forEach(r => { q += `<circle cx="${X2(r)}" cy="${Y2(0)}" r="6" fill="var(--c2)" stroke="var(--panel)" stroke-width="2" data-tip="ρ = ${num(r, 4)}: the mode condenses here"/>`; });
  q += [0, 1, 2, 3].map(r => txt(X2(r), H - 18, r, 'text-anchor="middle"')).join('') + txt(X2(2.95), Y2(0) - 6, '0', 'text-anchor="end"');
  svg('c-hessr', W, H, 'The holonomy Hessian against the horizon radius', q);
  const th = disc < 0 ? Math.acos(lam / R2) : null;
  kv('c-horkv', [['λ', num(lam, 4)], ['regime', lam < R2 ? 'below T_min: no real horizon, nothing condenses' : lam < 3 ? 'between T_min and T_HP: two holes, the gas wins' : 'above T_HP: the large hole wins'], ['horizons', roots.length ? roots.map(r => num(r, 5)).join(' and ') : `complex, e^(±iθ)/√2 with θ = ${num(th, 4)}`], ['hop at them', roots.length ? roots.map(r => num(hop(2, r), 5)).join(', ') + ' = 1/λ' : '—']]);
  $('lpick').innerHTML = LPICK.map(([a, v], k) => `<button class="btn sm" data-l="${k}">${a}</button>`).join(' '); $('lpick').querySelectorAll('[data-l]').forEach(b => b.onclick = () => { const v = LPICK[+b.dataset.l][1] ?? AMAX; $('lm').value = Math.round(v * 100); drawHor(); });
  const dF = r => (offS(lam, r + 1e-6) - offS(lam, r - 1e-6)) / 2e-6, okSlope = [.3, .7, 1.1, 1.6].every(r => Math.abs(dF(r) - r * (1 + 2 * r * r) * (1 - lam * hop(2, r))) < 1e-6);
  const sq = [.2, .5, .9, 1.3].every(r => Math.abs(offS(3, r) - (r * (1 - r)) ** 2 / 2) < 1e-12);
  $('c-free').dataset.ok = okSlope && sq && roots.every(r => Math.abs(1 - lam * hop(2, r)) < 1e-9) && (lam >= R2 || hp.every(p => p[1] > 0)); }
$('lm').addEventListener('input', drawHor);

// ---------- the ordered phase and the backtrack line ----------
const bLine = t => -(Math.log(t) ** 2) * t * (2 + t) * (1 + 4 * t + t * t) / (27 * (1 + 2 * t)), rStar = z => (1 + Math.sqrt(1 - 1 / (3 * z))) / 2;
function drawOrd(){ const W = 460, H = 300, X = t => 46 + t * (W - 100), lo = -.062, Y = v => H - 40 - (v - lo) / (0 - lo) * (H - 70), Yz = z => H - 40 - (z - .3) / .23 * (H - 70);
  let s = '<g class="ax">' + [-.06, -.04, -.02, 0].map(v => `<line x1="40" x2="${W - 54}" y1="${Y(v)}" y2="${Y(v)}"/>` + txt(34, Y(v) + 4, num(v), 'text-anchor="end"')).join('') + '</g>';
  const bp = [], zp = []; for (let i = 1; i <= 400; i++){ const t = i / 400; bp.push([t, bLine(t)]); zp.push([t, 1 / (2 + t)]); } bp.unshift([0, 0]); zp.unshift([0, .5]);
  let mn = bp[0]; bp.forEach(p => { if (p[1] < mn[1]) mn = p; });
  s += `<path d="${line(zp, X, Yz)}" fill="none" stroke="var(--c2)" stroke-width="2" stroke-dasharray="6 4"/><path d="${line(bp, X, Y)}" fill="none" stroke="var(--c1)" stroke-width="2.6"/>`;
  s += `<circle cx="${X(mn[0])}" cy="${Y(mn[1])}" r="5.5" fill="var(--c1)" data-tip="deepest: t = ${num(mn[0], 3)}, b = ${num(mn[1], 4)}, with G̃ = −log t"/>` + txt(X(mn[0]) + 8, Y(mn[1]) + 16, `b = ${num(mn[1], 4)} at t = ${num(mn[0], 3)}`, '');
  const tg = 1 / PHI; s += `<line x1="${X(tg)}" x2="${X(tg)}" y1="${Y(0)}" y2="${H - 40}" stroke="var(--c3)" stroke-dasharray="3 4"/>` + txt(X(tg) + 4, Y(0) + 14, 't = 1/φ', 'style="fill:var(--c3)"');
  [.3, .4, .5].forEach(z => { s += txt(W - 50, Yz(z) + 4, num(z), 'style="fill:var(--c2)"'); }); s += [0, .25, .5, .75, 1].map(t => txt(X(t), H - 18, num(t), 'text-anchor="middle"')).join('') + txt(X(0), H - 4, 'Ihara', '') + txt(X(1), H - 4, 'free', 'text-anchor="end"');
  svg('c-bline', W, H, 'The quartic coefficient along the backtrack line, and the Hagedorn point', s);
  const z0 = 1 / 3, z1 = 1, Xo = z => 46 + (z - z0) / (z1 - z0) * (W - 64), top = 4.2, Yo = v => H - 40 - v / top * (H - 70);
  let q = '<g class="ax">' + [0, 1, 2, 3, 4].map(v => `<line x1="40" x2="${W - 14}" y1="${Yo(v)}" y2="${Yo(v)}"/>` + txt(34, Yo(v) + 4, v, 'text-anchor="end"')).join('') + '</g>';
  const rp = []; for (let i = 0; i <= 200; i++){ const z = z0 + (z1 - z0) * i / 200; rp.push([z, rStar(z) * 4]); } q += `<path d="${line(rp, Xo, Yo)}" fill="none" stroke="var(--c0)" stroke-width="2" stroke-dasharray="2 4"/>` + txt(Xo(.95), Yo(rStar(.95) * 4) - 8, 'r(z) × 4', 'text-anchor="end"');
  MODES.forEach(m => { const pts = []; for (let i = 0; i <= 120; i++){ const z = z0 + (z1 - z0) * i / 120; pts.push([z, z * rStar(z) ** 2 * (3 - m.lam)]); } q += `<path d="${line(pts, Xo, Yo)}" fill="none" stroke="${COL[m.kind]}" stroke-width="${m.kind === 'photon' ? 3 : 1.6}" stroke-opacity="${m.kind === 'wild' ? .7 : 1}"><title>λ = ${num(m.lam, 4)}</title></path>`; });
  q += [1 / 3, .5, .75, 1].map(z => txt(Xo(z), H - 18, z === 1 / 3 ? '1/3' : num(z), 'text-anchor="middle"')).join('');
  svg('c-ord', W, H, 'The phase stiffness of each mode in the ordered phase', q);
  $('c-bline').dataset.ok = Math.abs(mn[0] - .213) < .005 && Math.abs(mn[1] + .0556) < 5e-4 && Math.abs(bLine(.999) / Math.log(.999) ** 2 + 2 / 9) < 1e-3 && [.34, .5, .8, 1].every(z => Math.abs(12 * z * rStar(z) * (1 - rStar(z)) - 1) < 1e-12) && Math.abs((1 - tg) * (2 + tg) - 1) < 1e-12; }

// ---------- Frobenius: the complex horizons and the point counts ----------
function drawFrob(){ const W = 460, H = 360, sc = 210, cx = 190, cy = H / 2, X = x => cx + x * sc, Y = y => cy - y * sc, r0 = Math.SQRT1_2;
  let s = `<line x1="20" x2="${W - 10}" y1="${cy}" y2="${cy}" stroke="var(--line)"/><line x1="${cx}" x2="${cx}" y1="14" y2="${H - 14}" stroke="var(--line)"/><circle cx="${cx}" cy="${cy}" r="${r0 * sc}" fill="none" stroke="var(--c0)" stroke-width="1.6"/>`;
  let okRoots = true;
  CUSP.forEach(m => { const th = Math.acos(m.lam / R2); [1, -1].forEach(sg => { const re = Math.cos(th) * r0, im = sg * Math.sin(th) * r0, t2r = re * re - im * im, t2i = 2 * re * im, fr = 1 - m.lam * re + 2 * t2r, fi = -m.lam * im + 2 * t2i; okRoots = okRoots && Math.hypot(fr, fi) < 1e-12;
    s += `<circle cx="${X(re).toFixed(1)}" cy="${Y(im).toFixed(1)}" r="${m.kind === 'golden' ? 6.5 : 5}" fill="${COL[m.kind]}" stroke="var(--panel)" stroke-width="1.4" data-tip="a = ${num(m.lam, 4)}: ρ = e^(±iθ)/√2, θ = ${num(th, 4)}"/>`; }); });
  [[1, 'R (H⁰)'], [.5, 'R/2 (H²)']].forEach(([r, l]) => { s += `<circle cx="${X(r)}" cy="${cy}" r="7" fill="var(--c2)" stroke="var(--panel)" stroke-width="2" data-tip="the photon's ${l}"/>` + txt(X(r), cy + 22, l, 'text-anchor="middle" style="fill:var(--c2)"'); });
  s += txt(X(r0 * .72), Y(r0 * .72) - 8, '|ρ| = 1/√2', '');
  svg('c-plane', W, H, 'The complex horizons of the modes of B2(167)', s);
  const K = 16, E = []; for (let k = 1; k <= K; k++) E.push([k, (count(k) - 2 ** k - 1) / (28 * 2 ** (k / 2))]);
  const W2 = 460, H2 = 300, X2 = k => 46 + (k - .5) / K * (W2 - 64), Y2 = v => H2 - 40 - (v + 1.15) / 2.3 * (H2 - 64);
  let q = `<rect x="40" y="${Y2(1)}" width="${W2 - 54}" height="${Y2(-1) - Y2(1)}" fill="var(--c1)" fill-opacity=".08"/>` + [-1, -.5, 0, .5, 1].map(v => `<line x1="40" x2="${W2 - 14}" y1="${Y2(v)}" y2="${Y2(v)}" stroke="var(--line)"/>` + txt(34, Y2(v) + 4, num(v), 'text-anchor="end"')).join('');
  q += `<path d="${line(E, X2, Y2)}" fill="none" stroke="var(--c1)" stroke-width="1.6" stroke-opacity=".6"/>` + E.map(([k, v]) => `<circle cx="${X2(k).toFixed(1)}" cy="${Y2(v).toFixed(1)}" r="5" fill="var(--c1)" data-tip="k = ${k}: ${count(k)} points over 𝔽_${2 ** k}"/>`).join('') + [1, 4, 8, 12, 16].map(k => txt(X2(k), H2 - 18, k, 'text-anchor="middle"')).join('');
  svg('c-weil', W2, H2, 'The normalised point counts of X0(167) over the fields of 2^k elements', q);
  $('c-plane').dataset.ok = okRoots && [1, 2, 3, 4, 5, 6, 7, 8].map(count).join() === '2,20,8,36,42,62,114,356' && E.every(p => Math.abs(p[1]) <= 1) && tr(B) + count(1) === 6; }

// ---------- the margin and the free energy ----------
let QT = 2;
const margin = q => (Math.sqrt(q) - 1) ** 2 / (q + 1), mSech = q => 1 - 1 / Math.cosh(Math.log(q) / 2), mKerr = q => 1 - (Math.sqrt(q) / 2) / ((q + 1) / 4), fe = (q, t) => Math.log(1 + q * t * t) + (q - 1) / 2 * Math.log(1 - t * t);
function drawTow(){ const W = 460, H = 280, X = q => 46 + (q - 1) / 13 * (W - 64), top = .5, Y = v => H - 40 - v / top * (H - 64), P = [2, 3, 5, 7, 11, 13];
  let s = '<g class="ax">' + [0, .1, .2, .3, .4, .5].map(v => `<line x1="40" x2="${W - 14}" y1="${Y(v)}" y2="${Y(v)}"/>` + txt(34, Y(v) + 4, num(v), 'text-anchor="end"')).join('') + '</g>';
  const pts = []; for (let i = 0; i <= 300; i++){ const q = 1 + 13 * i / 300; pts.push([q, margin(q)]); } s += `<path d="${line(pts, X, Y)}" fill="none" stroke="var(--c1)" stroke-width="2.6"/>`;
  P.forEach(q => { s += `<circle cx="${X(q)}" cy="${Y(margin(q))}" r="${q === QT ? 7 : 5}" fill="${q === QT ? 'var(--c2)' : 'var(--c1)'}" stroke="var(--panel)" stroke-width="1.5" data-tip="q = ${q}: ${num(margin(q), 5)}"/>` + txt(X(q), H - 18, q, 'text-anchor="middle"'); });
  svg('c-marg', W, H, 'The margin over the tower as a function of q', s);
  const tm = 1 / Math.sqrt(QT) * .999, fp = []; for (let i = 0; i <= 300; i++){ const t = tm * i / 300; fp.push([t, fe(QT, t)]); } const fh = Math.max(...fp.map(p => p[1])) * 1.1, fl = Math.min(0, ...fp.map(p => p[1])), Xf = t => 46 + t / (1 / Math.sqrt(QT)) * (W - 64), Yf = v => H - 40 - (v - fl) / (fh - fl) * (H - 64);
  let q = `<line x1="40" x2="${W - 14}" y1="${Yf(0)}" y2="${Yf(0)}" stroke="var(--line)"/><path d="${line(fp, Xf, Yf)}" fill="none" stroke="var(--c3)" stroke-width="2.6"/><circle cx="${Xf(1 / QT)}" cy="${Yf(fe(QT, 1 / QT))}" r="6.5" fill="var(--c2)" stroke="var(--panel)" stroke-width="2" data-tip="t = 1/${QT}: ${num(fe(QT, 1 / QT), 6)}"/>`;
  q += txt(36, Yf(0) + 4, '0', 'text-anchor="end"') + txt(36, Yf(Math.max(...fp.map(p => p[1]))) + 4, num(Math.max(...fp.map(p => p[1])), 2), 'text-anchor="end"') + txt(Xf(0), H - 18, '0', 'text-anchor="middle"') + txt(Xf(1 / Math.sqrt(QT)), H - 18, '1/√' + QT, 'text-anchor="middle"') + txt(Xf(1 / QT), H - 18, '1/' + QT, 'text-anchor="middle" style="fill:var(--c2)"');
  svg('c-fe', W, H, 'The free energy of one twisted sector', q);
  kv('c-towkv', [['q', QT], ['(√q − 1)²/(q + 1)', num(margin(QT), 6)], ['1 − sech(½ log q)', num(mSech(QT), 6)], ['1 − a/M, Kerr', num(mKerr(QT), 6)], ['photon’s hopping 1/(4M)', num(1 / (QT + 1), 6)], ['free energy at t = 1/q', num(fe(QT, 1 / QT), 6)]]);
  $('qpick').innerHTML = P.slice(0, 4).map(p => `<button class="btn sm${p === QT ? ' on' : ''}" data-q="${p}">${p}</button>`).join(' '); $('qpick').querySelectorAll('[data-q]').forEach(b => b.onclick = () => { QT = +b.dataset.q; drawTow(); });
  $('c-marg').dataset.ok = P.every(q => Math.abs(margin(q) - mSech(q)) < 1e-12 && Math.abs(margin(q) - mKerr(q)) < 1e-12) && Math.abs(fe(2, .5) - Math.log(3 * Math.sqrt(3) / 4)) < 1e-12 && Math.abs(margin(2) - (1 - R2 / 3)) < 1e-12; }

// ---------- Dirac's operator: ±√(3 − λ) for the cusp modes, and 25 zero modes on 15 + 38 dimensions ----------
function drawDirac(){ const W = 940, H = 250, X = x => W / 2 + x / 2.5 * (W / 2 - 24), y0 = 196, edges = B.reduce((s, r, i) => s + r.filter((b, j) => b && i !== j).length, 0), zero = 15 + edges - 2 * CUSP.length; let s = `<line x1="16" x2="${W - 16}" y1="${y0}" y2="${y0}" stroke="var(--line)"/>` + [-2, -1, 0, 1, 2].map(v => txt(X(v), y0 + 20, v, 'text-anchor="middle"')).join('');
  CUSP.forEach(m => { const e = Math.sqrt(3 - m.lam); [e, -e].forEach(x => s += `<line x1="${X(x).toFixed(1)}" x2="${X(x).toFixed(1)}" y1="${y0}" y2="${y0 - 62}" stroke="${COL[m.kind]}" stroke-width="3.4" data-tip="${x < 0 ? '−' : ''}√(3 − ${num(m.lam, 4)}) = ${num(x, 4)}"/><circle cx="${X(x).toFixed(1)}" cy="${y0 - 62}" r="4.6" fill="${COL[m.kind]}"/>`); });
  for (let k = 0; k < zero; k++) s += `<rect x="${X(0) - 15}" y="${y0 - 7 * (k + 1)}" width="30" height="5.4" rx="2" fill="${k ? 'var(--c0)' : COL.photon}" data-tip="${k ? 'a silent mode on the roads' : 'the photon'}"/>`;
  s += txt(X(0) + 26, y0 - 7 * zero + 10, `${zero} at zero`, 'style="fill:var(--ink)"') + txt(20, 20, `${15 + edges} levels: 15 curves, ${edges} one-way roads`, 'style="fill:var(--ink)"'); svg('c-dirac', W, H, 'the levels of the Dirac operator of the network at 167', s); $('c-dirac').dataset.ok = edges === 38 && zero === 25; }

function drawAll(){ drawDirac(); drawGraph(); drawSpec(); drawGold(); drawHop(); drawHor(); drawOrd(); drawFrob(); drawTow(); }
drawAll();
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', drawAll);
'''


def main():
    lean_matrix = '!![' + ';\n     '.join(','.join(map(str, r)) for r in B) + ']'
    need('Definitions/Def_RH_Thesis_Framework_Brandt.lean', 'def B167 : Matrix (Fin 15) (Fin 15) ℤ :=', lean_matrix)
    need(W + D + 'Hop.lean', 'def hop (q t : ℝ) : ℝ := t / (1 + q * t ^ 2)')
    need(W + 'Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean', 'def offShell (d lam ρ : ℝ) : ℝ := (ρ ^ (d - 2) + ρ ^ d) / (d - 2) - lam * ρ ^ (d - 1) / (d - 1)')
    need(W + 'Dec30/ThesisCh9/AdsDim.lean', 'def adsDim (q : ℝ) : ℝ := 2 * q / (q - 1)')
    need(W + SUB + 'HagedornGibbsBias.lean', 'theorem b_line_degree_three (t : R) :', 'theorem ordered_saddle (z c : R) (h : 3 * z * c ^ 2 = 3 * z - 1) :')
    N.build('thesis5', 'The Brandt Hamiltonian (thesis chapter 5)', CITED, BODY, SCRIPT.replace('__B__', json.dumps(B)),
            [('graph', 'The operator'), ('sectors', 'Three sectors'), ('golden', 'Why φ'), ('hop', 'The hopping'), ('horizon', 'The horizon'),
             ('ordered', 'The ordered phase'), ('frob', 'Frobenius'), ('tower', 'The margin'), ('dirac', 'Dirac’s operator'), ('tension', 'Open'), ('whole', 'Every section'),
             ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
