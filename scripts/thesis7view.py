#!/usr/bin/env python3
"""scripts/thesis7view.py — write dag/viewer/thesis7.html: the thesis's chapter 7, the mass spectrum, section by section against the Lean.

Tom 2026-12-30: "yes quarks should have a chapter 7", "bring it current … make amazing". The chapter is thesis_final's 07_mass_spectrum, Astra edition
(chapter_astra_version.md, 4515 lines), read whole on 2026-12-30. The Lean behind it is Vendor/Whole/Dec30/ThesisCh7 (joins 557, 569, 577, 589, 590, 592)
and Dec30/PerfectCodes (join 565). The figures and computed details of the quark sector are on dag/viewer/quarks.html; this page is the chapter: every
section with what the tree proves of it, what is a number, a reading, a speculation or a correction, and what this page does not touch. The two pictures
are computed in the page: the status of every part of the chapter, counted from the table below, and the exponent axis of the chapter's pairs.
The frame and the axiom check are scripts/notepage.py; the axioms come from dag/viewer/thesis7.axioms.out (`--axioms`). Run from the repo root with
/usr/bin/python3."""
import notepage as N

W, C7, PC = N.W, 'Dec30/ThesisCh7/', 'Dec30/PerfectCodes/'
CITED = [
    (C7 + 'QuarkDynkin', ['colour_proper', 'core_undirected', 'red_green_dynkin', 'red_blue_dynkin', 'green_blue_dynkin', 'pair_edges', 'golden_support',
                          'golden_path_eigen', 'golden_hecke_sum', 'golden_coxeter', 'golden_gauss', 'meson_red_blue', 'baryon_circuit', 'quark_dynkin']),
    (C7 + 'GoldenAngles', ['golden_values', 'golden_shares', 'five_ramified']),
    (C7 + 'QuarkStaircase', ['qPath_interval', 'qPath_rapidity', 'turn_at_three', 'golden_inside_cone', 'golden_share_is_cone']),
    (C7 + 'PairInterference', ['pair_min', 'depth_eq_sin_sq', 'inside_never_condenses', 'golden_never_condenses', 'photon_condenses', 'photon_overshoot',
                               'wick_at_49', 'min_point_off_line', 'stable_min']),
    (C7 + 'HiggsDepth', ['higgs_four_depth', 'share_eq_one_sub_mass', 'golden_turn_masses', 'photon_mass_negative']),
    (C7 + 'TopPair', ['top_pair_roots', 'top_pair_off_line', 'pairSum_cosh', 'pair_heat', 'top_pair_heat', 'pair_mass_negative', 'top_pair_mass',
                      'photon_is_pair', 'golden_rapidity', 'share_rung_two', 'top_over_higgs', 'e8_two_thirds', 'colour_time_two_thirds']),
    (PC + 'TernaryGolay', ['golay11_perfect', 'tetracode_perfect', 'perfect_codes']),
    ('Nov19/HeatRamanujan', ['pairSum_sq_le_iff']),
    ('Dec13/BoostRotation/BoostRotation', ['tanh_rapidity_two']),
    ('Dec29/DimensionVelocity/Shells', ['triality_counts', 'e8_half']),
]

BODY = N.STORY + r'''
<style>:root{--c1:#2a78d6;--c2:#e2711d;--c3:#2e9e6b;--c4:#d64545;--c0:#8a8780;--mid:#f0efec} @media (prefers-color-scheme: dark){:root:not([data-theme="light"]){--c1:#3987e5;--c2:#ef8a3c;--c3:#3fae7c;--c4:#e66767;--c0:#9a978f;--mid:#383835}} :root[data-theme="dark"]{--c1:#3987e5;--c2:#ef8a3c;--c3:#3fae7c;--c4:#e66767;--c0:#9a978f;--mid:#383835}
.story sup,.story sub{line-height:0} table.whole td,table.whole th{text-align:left!important;font-family:inherit;vertical-align:top;line-height:1.5} table.whole td:first-child{white-space:nowrap} table.whole td:nth-child(2){min-width:180px}
@media (max-width:820px){table.whole td:nth-child(2){min-width:0;width:26%} table.whole td:first-child{white-space:normal;width:15%}} #whole+.card{margin:6px 0 26px}
.tag{display:inline-block;font-size:12px;font-weight:600;padding:1px 7px;border-radius:9px;margin-right:6px;white-space:nowrap} .t-p{background:color-mix(in srgb,var(--c3) 22%,transparent)} .t-c{background:color-mix(in srgb,var(--c4) 22%,transparent)} .t-n{background:color-mix(in srgb,var(--c1) 20%,transparent)} .t-s{background:color-mix(in srgb,var(--c2) 25%,transparent)} .t-r{background:var(--mid)} .t-o{border:1px solid var(--line)}
.quad{font-size:20px;text-align:center;margin:16px 0 6px;font-family:var(--mono)}</style>

<section class="story" id="ask">
  <h2>The chapter</h2>
  <p class="lede"><b>New to this chapter? Read its story first: <a href="chapter7.html">What makes things heavy?</a></b> This page is the chapter in full, section by section.</p>
  <p>Chapter 7 of the thesis is the mass spectrum: one engine for every particle, the hadrons and the electroweak bosons, the lepton tower, the magnetic moments, the mixing angles, and the quarks. Tom on 2026-12-30: "start with quarks they should be clean", and of the digit tables, "ignore the proton for now". This page reads the chapter section by section against the tree's Lean. The quark sector, chapter 7.7, is where the Lean is: <a href="quarks.html">the quarks page</a> has its figures and computations.</p>
  <p>What the tree proves of the chapter, in one paragraph. The chapter's Miller planes are three independent classes of supersingular curves at 167, and between two of them the 2-isogeny graph is a forest of type-A Dynkin diagrams, with edges 2cos(π/h) ({{colour_proper}}, {{red_green_dynkin}},
  {{red_blue_dynkin}}, {{green_blue_dynkin}}, {{pair_edges}}, {{quark_dynkin}}). The golden newform lives on the one A₄ ({{golden_support}}, {{golden_coxeter}}). Its Hecke values at 3, 5 and 7 have exact golden shares of the Ramanujan bound ({{golden_values}}, {{golden_shares}}), and these sit
  inside the light cones of MassRule's staircase ({{qPath_interval}}, {{golden_inside_cone}}). As one Satake pair it never condenses and sits stably off the critical line, while the photon overshoots by tan² of the Wick angle ({{inside_never_condenses}}, {{stable_min}}, {{photon_overshoot}}). The
  Higgs mass of a pair's turn is four times its depth ({{higgs_four_depth}}). The top over the Higgs is the exponent version's pair at φ with exponent 2/3, off the line ({{top_pair_roots}}, {{top_pair_off_line}}).</p>
  <p>What is speculative, and labelled so: the golden shares as the down-type quark steps, the charm step near the photon's overshoot at 7², and the top as the Higgs seen through the time cone. Most of the rest of the chapter assigns its numbers. Its digit tables restate the measured masses, and its formulas for the hadrons, the mixing angles and the heavy quarks are chosen to fit. <a href="#whole">The table at the end</a> marks every section.</p>
</section>
<div class="fig"><div class="chart"><h4>Where each part of the chapter stands</h4><div class="cap">Counted in the page from the table at the end: each mark in a row counts once. Green: proved in Lean. Blue: numbers. Orange: speculative. Red: corrected. Grey: a reading. Outline: not touched here</div><div id="c-status"></div></div>
  <div id="c-statuskv" class="kv" style="margin-top:8px;max-width:760px"></div></div>

<section class="story" id="engine">
  <h2>7.1–7.2: the engine and the hadron tables</h2>
  <p>The chapter's master equation writes every mass as a backbone, an integer of B₂(167), plus eight digits in base 240 through one invertible 8 × 8 map of determinant −768. Its own Conjecture C3, that the eight channel values come from the defect's data, is open in the chapter. Its worked example is the proton. The first two digits are those of the measured m_p/m_e in base 240. The next six are not: the eight together end at 1836.1526709, and the measured number is 1836.1526734. The other hadron and boson tables are of the same kind, and this page does not take them up.</p>
  <p class="not"><b>The one table kept: the Higgs, in base 12.</b> The Higgs alone is expanded in base Z_A = 12, not 240, with backbone 133 = dim E₇ and digits [6, −1, −5, −2, −1, 4, −3, 3]. That gives m_H = 125.250 GeV. Tom: "base-12 digit table don't be so quick to dismiss". Measured m_H/m_p = 133.437 ± 0.117 against the table's 133.490 (+0.45σ). Only the first digit is resolved today; the next two (6.5 and 2.7 MeV) are a prediction. In E₈'s triality frame, 12 is the number of roots that triality fixes ({{triality_counts}}), and the chapter reads the Higgs as the condensate, every other particle as a defect.</p>
</section>

<section class="story" id="leptons">
  <h2>7.3–7.6: leptons, magnetic moments, mixing</h2>
  <p>The lepton tower is the golden ladder m = m_e φ<sup>n</sup>, and the chapter reads mass as "the failure of golden closure". The remainder of the characteristic polynomial of B₂(p) modulo T² + T − 1 is zero at 167, where the golden pair closes, and grows with the lepton levels 197, 263 and 349.
  The ladder's depths, 144/13 for the muon and 305/18 for the tau, are not integer rungs, and the arithmetic home (the golden abelian surface, its Néron–Tate height and its Heegner points, whose Kohnen coefficients the chapter checks to 10⁻¹⁷) gives only integer rungs. What makes the depths
  fractional is open. Koide's 2/3 as computed tests nothing, since the masses carry the measured digits, but the 2/3 itself is the crystal's time–colour angle cos²([111], [110]) ({{colour_time_two_thirds}}), the same 2/3 as the top's exponent below.</p>
  <p>Two things here are number theory. The chiral-vertex count of chapter 7.4 is 2 when j = 0 is supersingular plus 2 when j = 1728 is, so it is a function of p mod 12: 4 at 167 and 263, 2 at 197, 0 at 349, a reason the chapter pairs 167 with 263. And of the mixing angles, which the chapter fits with framework integers, one has a structural form, sin²θ₁₂ as a ratio of determinants, and one is a golden share: |V_us| = 1/(2√5), the share at the prime 5, which ramifies in ℚ(√5) ({{five_ramified}}), at 0.9σ (speculative). The magnetic moments' digits are, by the chapter's own test, not forced.</p>
</section>

<section class="story" id="quarks">
  <h2>7.7: the quarks</h2>
  <p>The chapter reads a quark as an edge between two Miller planes. That is real structure: every in-plane block of B₂(167) is zero ({{colour_proper}}), and between two planes the graph is A₆ ⊔ A₂, A₄ ⊔ A₃ ⊔ A₁ or A₃ ⊔ A₃ ⊔ A₂. The R–B block's singular values are φ, √2, 1/φ and 0, the edges
  2cos(π/h) ({{pair_edges}}); the round trips are mesons with eigenvalues 4cos²(π/h) ({{meson_red_blue}}); the three-block product is X²(X² − X − 3) for every ordering ({{baryon_circuit}}). Two corrections: the coarse eigenvalue 11 lies outside the band 2√2, and the meson value is 4cos²(π/7), not φ²
  + φ⁻². The chapter's Δ = B₃ − B₂ is ±√5 on the golden pair, the Gauss sum of χ₅ ({{golden_hecke_sum}}, {{golden_gauss}}).</p>
  <p>Its "mass is the failure of phases to close" is built here for one pair: the golden pair's phases never close, so it never condenses, and it sits stably off the critical line at depth sin²θ ({{pair_min}}, {{depth_eq_sin_sq}}, {{golden_never_condenses}}, {{min_point_off_line}}, {{stable_min}}). The photon's phases close, at t = 1 and 1/q, and it overshoots by tan²w ({{photon_condenses}}, {{photon_overshoot}}). The chapter's "Euler–Noether" masses at chosen complex times, its curvature-period rule and its Atkin–Lehner selection (t·W(t) = −1/167 holds for every t) do not select anything, and its four mass regimes are assigned by hand.</p>
  <p class="not"><b>Speculative: the identification.</b> In mass order u &lt; d &lt; s &lt; c &lt; b &lt; t, the golden shares at 7, 5 and 3 match the three steps into the down-type quarks: m_u/m_d = 5φ²/28, m_d/m_s = 1/20, m_b/m_c = 12/φ², each within 1σ of lattice QCD. None of 1062 other eigenforms matches three. The primes 9 − 2g are the minimum distances of the perfect codes ({{perfect_codes}}). The step into charm sits near the photon's overshoot at 7², (24/7)² = 11.755 ({{wick_at_49}}). The top is the one quark that is something else: the Higgs, seen through the time cone.</p>
</section>

<section class="story" id="top">
  <h2>The top: the Higgs through the time cone</h2>
  <p>Both editions of the chapter, and the master table of the derivation chain, have m_t = m_H φ<sup>2/3</sup> with 2/3 = cos²([111], [110]). Against PDG 2024 the exponent is 0.6668 ± 0.0039, so 2/3 is at +0.04σ. The tree already had every piece. The exponent version writes a Hecke value as the pair q<sup>β</sup> + q<sup>1−β</sup>, which meets the Ramanujan bound exactly on the line β = ½ ({{pairSum_sq_le_iff}}). The top over the Higgs is that pair's larger root at q = φ, β = 2/3 ({{top_pair_roots}}):</p>
  <p class="quad">pairSum φ (2/3) = φ<sup>2/3</sup> + φ<sup>1/3</sup>,&nbsp;&nbsp; φ<sup>2/3</sup> · φ<sup>1/3</sup> = φ.</p>
  <p>Written with the tree's rapidity it is the share of the rung q = 2 times the rapidity of φ², φ<sup>2/3</sup> = exp(((1 + tanh η₂)/2) · rapidity(φ²)) ({{tanh_rapidity_two}}, {{share_rung_two}}, {{golden_rapidity}}, {{top_over_higgs}}). The 2/3 is also the time share of 108 of E₈'s 240 roots
  under the triality projection ({{e8_two_thirds}}), and log φ the typical rapidity of every half projection of E₈ ({{e8_half}}). In general the pair is 2√q cosh((β − ½) log q), and its excess over the bound is the heat 4q sinh²((β − ½) log q) ({{pairSum_cosh}}, {{pair_heat}}). The top's pair is off
  the line by 4φ sinh²(log φ/6) ({{top_pair_off_line}}, {{top_pair_heat}}), and its Higgs-mass expression is negative, a condensate ({{pair_mass_negative}}, {{top_pair_mass}}). The photon is the pair at β = 0 ({{photon_is_pair}}).</p>
  <p>So the chapter's three kinds of pair lie on one exponent axis. The golden pairs are on the line, with no heat and a depth instead. The top is at 2/3, just off it. The photon is at 0, far off. The figure draws the heat of each against its exponent.</p>
</section>
<div class="fig"><div class="controls"><span class="muted">show the photons at:</span> <span id="xpick"></span></div>
  <div class="two"><div class="chart"><h4>The heat of a pair against its exponent</h4><div class="cap">Across: the exponent β of the pair q<sup>β</sup> + q<sup>1−β</sup>. Up: its heat sinh²((β − ½) log q), log scale; zero exactly on the line β = ½, where the golden pairs sit (green band). Orange: q = φ, with the top at β = 2/3. Red: the photons, at β = 0 and 1, where the heat is tan²w<sub>q</sub>. Computed in the page</div><div id="c-exp"></div></div>
  <div class="chart"><h4>The three kinds of pair</h4><div class="cap">Computed in the page</div><div id="c-expkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="rest">
  <h2>7.8–7.11: the scoreboard and what is open</h2>
  <p>The chapter's scoreboard reads its masses off the digit encoding, so it measures the encoding, and its nineteen integer mass identities were found by search. Its own list of closure tasks stands: Conjecture C3, the electron's place among the Heegner points, a rule that selects the quarks, the g − 2 digits, the leptoquarks' mass scale, and Yukawa matrices from Brandt data. Of these the quark selection now has a speculative rule for the down-type steps and the top, and charm has a lead. Nothing in the tree yet fixes an absolute mass.</p>
</section>

<section class="story" id="whole">
  <h2>Every section</h2>
  <p><span class="tag t-p">Proved</span> in Lean, on the standard axioms, for what the words in the row say. <span class="tag t-n">Numbers</span> computed or compared, not in Lean. <span class="tag t-s">Speculative</span> a reading, tested with numbers but not derived. <span class="tag t-c">Corrected</span> the chapter's statement has to change. <span class="tag t-r">Reading</span> an identification. <span class="tag t-o">Not here</span> this page does not touch it.</p>
</section>
<div class="card" style="overflow-x:auto"><table class="n whole" id="t-whole"><tr><th>§</th><th>Section</th><th>Where it stands</th></tr>
<tr data-part="7.1–7.2"><td>7.0</td><td>The question</td><td><span class="tag t-r">Reading</span> One engine for every mass; the chapter's own marks of computation and identification are kept.</td></tr>
<tr data-part="7.1–7.2"><td>7.1.1–7.1.2</td><td>The master equation; eight channels, one invertible map</td><td><span class="tag t-n">Numbers</span> The 8 × 8 map has determinant −768, so the digits are whatever the eight channel values give.</td></tr>
<tr data-part="7.1–7.2"><td>7.1.3</td><td>The proton</td><td><span class="tag t-c">Corrected</span> The first two digits are those of the measured m_p/m_e in base 240; all eight end at 1836.1526709, against 1836.1526734.</td></tr>
<tr data-part="7.1–7.2"><td>7.1.4–7.1.5</td><td>Conjecture C3; reproducibility</td><td><span class="tag t-o">Not here</span> C3 is open in the chapter itself.</td></tr>
<tr data-part="7.1–7.2"><td>7.2.1–7.2.4</td><td>The backbones and their selection rule</td><td><span class="tag t-r">Reading</span> The backbones are integers of B₂(167); which goes with which particle is assigned.</td></tr>
<tr data-part="7.1–7.2"><td>7.2.5–7.2.11</td><td>Sum rules, the exceptional chain, frustration, the light hadrons, the strange sector, the master table</td><td><span class="tag t-o">Not here</span> Tom: "ignore the proton for now"; the tables are of the proton's kind.</td></tr>
<tr data-part="7.1–7.2"><td>7.2.12</td><td>The electroweak bosons and the Higgs</td><td><span class="tag t-s">Speculative</span> The Higgs's base-12 table: +0.45σ; its second and third digits are a prediction; 12 is the number of E₈ roots that triality fixes ({{triality_counts}}). <span class="tag t-o">Not here</span> the Z and W tables.</td></tr>
<tr data-part="7.1–7.2"><td>7.2.13–7.2.14</td><td>Vacuum-digit fine structure; channel consistency</td><td><span class="tag t-o">Not here</span></td></tr>
<tr data-part="7.3–7.4"><td>7.3.1</td><td>The golden ladder; mass as the failure of golden closure</td><td><span class="tag t-n">Numbers</span> The remainder of the characteristic polynomial modulo T² + T − 1 is zero at 167 and grows at 197, 263, 349. <span class="tag t-r">Reading</span> mass² as the matter-place height.</td></tr>
<tr data-part="7.3–7.4"><td>7.3.1b–7.3.1c</td><td>The arithmetic home; Heegner checks</td><td><span class="tag t-n">Numbers</span> Kohnen's coefficients equal the Heegner multipliers out to |D| = 420. <span class="tag t-c">Corrected</span> picking the leptons from the coefficient list fails: the largest ratio is 105, not 206.8.</td></tr>
<tr data-part="7.3–7.4"><td>7.3.2–7.3.3</td><td>Banach corrections; no fourth generation</td><td><span class="tag t-o">Not here</span></td></tr>
<tr data-part="7.3–7.4"><td>7.3.4</td><td>Koide K = 2/3 as an output</td><td><span class="tag t-c">Corrected</span> As computed it tests nothing: the masses carry the measured digits. <span class="tag t-p">Proved</span> the 2/3 is cos²([111], [110]) ({{colour_time_two_thirds}}).</td></tr>
<tr data-part="7.3–7.4"><td>7.3.5</td><td>The four subtractive particles and β₁ = 102</td><td><span class="tag t-r">Reading</span> Integer bookkeeping.</td></tr>
<tr data-part="7.3–7.4"><td>7.4</td><td>The Dirac resonance: why 167 and 263 are paired</td><td><span class="tag t-n">Numbers</span> The chiral-vertex count depends on p mod 12: 4 at 167 and 263, 2 at 197, 0 at 349.</td></tr>
<tr data-part="7.5–7.6"><td>7.5</td><td>The anomalous magnetic moments</td><td><span class="tag t-c">Corrected</span> By the chapter's own test the digits are not forced. <span class="tag t-o">Not here</span> the Banach polynomials.</td></tr>
<tr data-part="7.5–7.6"><td>7.6.1–7.6.3</td><td>The solar angle, the Weinberg angle, the strong coupling</td><td><span class="tag t-r">Reading</span> Ratios of framework integers chosen to fit; sin²θ₁₂ as a ratio of determinants is the one with a structural form.</td></tr>
<tr data-part="7.5–7.6"><td>7.6.4</td><td>The CKM matrix</td><td><span class="tag t-s">Speculative</span> |V_us| = 1/(2√5), the golden share at the ramified prime 5 ({{five_ramified}}), 0.9σ.</td></tr>
<tr data-part="7.7"><td>7.7</td><td>Four mass regimes for the quarks</td><td><span class="tag t-c">Corrected</span> The regime formulas are assigned by hand.</td></tr>
<tr data-part="7.7"><td>7.7.1–7.7.1b</td><td>Quarks are the inter-plane edges</td><td><span class="tag t-p">Proved</span> the planes are independent and each pair of them is a type-A Dynkin forest ({{colour_proper}}, {{core_undirected}}, {{red_green_dynkin}}, {{quark_dynkin}}). <span class="tag t-c">Corrected</span> the coarse eigenvalue 11 lies outside the band 2√2.</td></tr>
<tr data-part="7.7"><td>7.7.1c</td><td>The inter-plane block matrices</td><td><span class="tag t-p">Proved</span> edges 2cos(π/h), mesons 4cos²(π/h), the baryon circuit X²(X² − X − 3) ({{pair_edges}}, {{meson_red_blue}}, {{baryon_circuit}}). <span class="tag t-c">Corrected</span> the meson value is 4cos²(π/7), not φ² + φ⁻².</td></tr>
<tr data-part="7.7"><td>7.7.1d</td><td>The compression ladder</td><td><span class="tag t-n">Numbers</span> in-plane edges 0, 10, 18, 14, 24, 50 at q = 2 … 13. <span class="tag t-p">Proved</span> 4q is the interval of the staircase path (1, 1, (q − 1)/2) ({{qPath_interval}}, {{turn_at_three}}).</td></tr>
<tr data-part="7.7"><td>7.7.1e</td><td>The quark is the Hecke transition Δ = B₃ − B₂</td><td><span class="tag t-p">Proved</span> Δ = ±√5 on the golden pair, the Gauss sum of χ₅ ({{golden_hecke_sum}}, {{golden_gauss}}).</td></tr>
<tr data-part="7.7"><td>7.7.1f–7.7.1h</td><td>Entropy and curvature; masses from complex time</td><td><span class="tag t-c">Corrected</span> The universal Casimir differences do not occur, and the complex times were found by scanning.</td></tr>
<tr data-part="7.7"><td>7.7.1h2–7.7.1h3</td><td>Mass is the failure to close: Wick closure, Euler–Noether</td><td><span class="tag t-p">Proved</span> for one pair: the golden pair never closes and sits stably off the line; the photon closes and overshoots by tan²w ({{inside_never_condenses}}, {{stable_min}}, {{photon_overshoot}}). <span class="tag t-c">Corrected</span> the masses at chosen times are fits.</td></tr>
<tr data-part="7.7"><td>7.7.1h4–7.7.1i</td><td>The curvature-period formula; the Atkin–Lehner fixed point</td><td><span class="tag t-c">Corrected</span> The period rule fails for the heavy quarks, and t·W(t) = −1/167 holds for every t, so it selects nothing.</td></tr>
<tr data-part="7.7"><td>7.7.1j–7.7.1k0b</td><td>The golden spiral, perfect squares, the Leech photon sphere, the Fano centre</td><td><span class="tag t-r">Reading</span></td></tr>
<tr data-part="7.7"><td>7.7.1k0c</td><td>Three throats make the time cone</td><td><span class="tag t-p">Proved</span> cos²([111], [110]) = 2/3, and 108 roots of E₈ keep 2/3 of their length in time ({{colour_time_two_thirds}}, {{e8_two_thirds}}).</td></tr>
<tr data-part="7.7"><td>7.7.1k0d</td><td>The Dirac spinor: contraction against expansion</td><td><span class="tag t-n">Numbers</span> The two Dirac blocks have determinants −2 and −3, ratio 2/3. <span class="tag t-p">Proved</span> 2/3 is the share of the rung q = 2 ({{share_rung_two}}).</td></tr>
<tr data-part="7.7"><td>7.7.1k0f–7.7.1k0h3</td><td>240 = 15 × 16; backbones from M₁; complex-time coordinates</td><td><span class="tag t-r">Reading</span> one generation per curve. <span class="tag t-c">Corrected</span> the backbone identities are post hoc, and the spiral misses the times by 5–83%, as the chapter says.</td></tr>
<tr data-part="7.7"><td>7.7.1k0h</td><td>The level tower: a uniform gap</td><td><span class="tag t-n">Numbers</span> the gaps sit above Deligne's floor at 40 of 40 primes; the floor itself is proved in the tree (<a href="thesis9.html">chapter 9</a>).</td></tr>
<tr data-part="7.7"><td>7.7.1k</td><td>The Kerr throat spiral</td><td><span class="tag t-r">Reading</span></td></tr>
<tr data-part="7.7"><td>7.7.2</td><td>The light quarks</td><td><span class="tag t-s">Speculative</span> m_u/m_d = 5φ²/28 and m_d/m_s = 1/20 from the golden shares at 7 and 5 ({{golden_shares}}), null test 0 of 1062. <span class="tag t-c">Corrected</span> the chapter's own light-quark formulas carry digit corrections.</td></tr>
<tr data-part="7.7"><td>7.7.3</td><td>The heavy quarks: the E₈ → E₇ × A₁ tower</td><td><span class="tag t-s">Speculative</span> m_b/m_c = 12/φ²; charm near (24/7)² ({{wick_at_49}}); the top as the Higgs through the time cone, +0.04σ. <span class="tag t-p">Proved</span> φ<sup>2/3</sup> is the larger root of pairSum φ (2/3), off the line, with a negative Higgs-mass expression ({{top_pair_roots}}, {{top_pair_off_line}}, {{top_over_higgs}}, {{top_pair_mass}}). <span class="tag t-c">Corrected</span> m_c = 12 m_μ + m_π/19 takes the measured m_μ and m_π as inputs.</td></tr>
<tr data-part="7.7"><td>7.7.4–7.7.5</td><td>The quark sector encodes the forces; the gauge group and three generations</td><td><span class="tag t-o">Not here</span> One generation in each weight of the outside SU(3) is on <a href="thesis8.html">chapter 8</a>.</td></tr>
<tr data-part="7.7"><td>7.7.6</td><td>Leptoquarks</td><td><span class="tag t-n">Numbers</span> 60 roots in the bifundamental; the mass scale is open.</td></tr>
<tr data-part="7.7"><td>—</td><td>The Higgs mass of a pair's turn (new here)</td><td><span class="tag t-p">Proved</span> four times the pair's depth, so a share is 1 − m²/4, and negative for the photon ({{higgs_four_depth}}, {{share_eq_one_sub_mass}}, {{golden_turn_masses}}, {{photon_mass_negative}}).</td></tr>
<tr data-part="7.7"><td>—</td><td>The perfect codes behind 3, 5, 7 (new here)</td><td><span class="tag t-p">Proved</span> the ternary Golay code and the tetracode are perfect ({{golay11_perfect}}, {{tetracode_perfect}}). <span class="tag t-s">Speculative</span> that their distances pick the primes.</td></tr>
<tr data-part="7.8–7.11"><td>7.8–7.8.2</td><td>The prediction table and the scoreboard</td><td><span class="tag t-c">Corrected</span> The masses come from the digit encoding.</td></tr>
<tr data-part="7.8–7.11"><td>7.8.3–7.8.3c</td><td>Mass identities; Connes–Chamseddine–Marcolli; the Yukawa bridge</td><td><span class="tag t-c">Corrected</span> the nineteen identities were found by search. <span class="tag t-r">Reading</span> the spectral-action comparisons.</td></tr>
<tr data-part="7.8–7.11"><td>7.9–7.11</td><td>Forward; what is established; closure tasks</td><td><span class="tag t-o">Not here</span> The chapter's open list stands: C3, the electron among the Heegner points, quark selection, the g − 2 digits, leptoquarks, Yukawa matrices.</td></tr>
</table></div>

<section class="story" id="open-s"><h2>What is proved</h2><p>Every theorem named on this page, with its statement as the Lean file gives it.</p></section>
<div class="card" style="overflow-x:auto"><table class="n">__ROWS__</table></div>
'''

SCRIPT = N.STORY_JS + r'''
// chapter 7: the status of its parts and the exponent axis of its pairs (scripts/thesis7view.py)
const PHI = (1 + Math.sqrt(5)) / 2;
const TAGS = [['t-p', 'proved', 'var(--c3)'], ['t-n', 'numbers', 'var(--c1)'], ['t-s', 'speculative', 'var(--c2)'], ['t-c', 'corrected', 'var(--c4)'], ['t-r', 'reading', 'var(--c0)'], ['t-o', 'not here', 'var(--muted)']];
function statusCounts(){ const rows = [...document.querySelectorAll('#t-whole tr[data-part]')], parts = [...new Set(rows.map(r => r.dataset.part))], C = {};
  parts.forEach(p => { C[p] = {rows: 0}; TAGS.forEach(([t]) => C[p][t] = 0); });
  rows.forEach(r => { const p = r.dataset.part; C[p].rows++; TAGS.forEach(([t]) => { C[p][t] += r.querySelectorAll('.tag.' + t).length; }); });
  return {rows, parts, C}; }
function drawStatus(){ const {rows, parts, C} = statusCounts(), W = 760, rowH = 46, H = 40 + rowH * parts.length + 30, x0 = 110, wMax = W - x0 - 30;
  const tot = p => TAGS.reduce((s, [t]) => s + C[p][t], 0), mx = Math.max(...parts.map(tot));
  let s = '';
  parts.forEach((p, i) => { const y = 30 + i * rowH; let x = x0; s += txt(x0 - 10, y + 20, '§' + p, 'text-anchor="end" style="fill:var(--ink);font-weight:600"');
    TAGS.forEach(([t, lab, col]) => { const n = C[p][t]; if (!n) return; const w = n / mx * wMax;
      s += `<rect x="${x}" y="${y}" width="${w}" height="28" fill="${col}" fill-opacity="${t === 't-o' ? .3 : .8}" stroke="var(--panel)" data-tip="§${p}: ${n} ${lab}"/>` + (w > 16 ? txt(x + w / 2, y + 19, n, 'text-anchor="middle" style="fill:#fff;font-weight:600"') : ''); x += w; });
    s += txt(x + 6, y + 19, `${C[p].rows} rows`, ''); });
  let lx = x0; TAGS.forEach(([t, lab, col]) => { s += `<rect x="${lx}" y="${H - 22}" width="12" height="12" fill="${col}" fill-opacity="${t === 't-o' ? .35 : .8}"/>` + txt(lx + 16, H - 12, lab, ''); lx += 100; });
  svg('c-status', W, H, 'Status of every part of chapter 7', s);
  const all = {}; TAGS.forEach(([t]) => all[t] = parts.reduce((s, p) => s + C[p][t], 0));
  kv('c-statuskv', [['sections in the table', rows.length], ...TAGS.map(([t, lab]) => [lab, all[t]]), ['rows with a proved mark', rows.filter(r => r.querySelector('.tag.t-p')).length]]);
  $('c-status').dataset.ok = rows.length > 30 && rows.every(r => r.querySelector('.tag')) && parts.every(p => C[p].rows > 0) && all['t-p'] >= 10; }

// the exponent axis: heat sinh²((β − ½) log q)
let XQ = 49;
function drawExp(){ const W = 460, H = 330, X = b => 50 + b * (W - 80), lo = -3, hi = Math.log10(20), Y = v => H - 40 - (Math.log10(Math.max(v, 1e-3)) - lo) / (hi - lo) * (H - 70);
  const heat = (q, b) => Math.sinh((b - .5) * Math.log(q)) ** 2;
  let s = '<g class="ax">' + [-3, -2, -1, 0, 1].map(e => `<line x1="44" x2="${W - 20}" y1="${Y(10 ** e)}" y2="${Y(10 ** e)}"/>` + txt(40, Y(10 ** e) + 4, e === 0 ? '1' : '10' + (e < 0 ? '⁻' : '') + '⁰¹²³'[Math.abs(e)], 'text-anchor="end"')).join('') + '</g>';
  s += `<rect x="${X(.5) - 5}" y="20" width="10" height="${H - 60}" fill="var(--c3)" fill-opacity=".25"/>` + txt(X(.5), H - 26, 'β = ½: the golden pairs', 'text-anchor="middle" style="fill:var(--c3)"');
  const curve = (q, col, w) => { const L = [], R = []; for (let i = 0; i <= 400; i++){ const b = i / 400, v = heat(q, b); if (v > 1e-3) (b < .5 ? L : R).push([b, v]); }
    return [L, R].filter(P => P.length > 1).map(P => `<path d="${line(P, X, Y)}" fill="none" stroke="${col}" stroke-width="${w}"/>`).join(''); };
  [3, 5, 7].forEach(q => { s += curve(q, 'var(--line)', 1.2); });
  s += curve(XQ, 'var(--c4)', 2.2) + curve(PHI, 'var(--c2)', 2.4);
  const tb = 2 / 3, th = heat(PHI, tb);
  s += `<circle cx="${X(tb)}" cy="${Y(th)}" r="7" fill="var(--c2)" stroke="var(--panel)" stroke-width="2" data-tip="top over Higgs: q = φ, β = 2/3, heat ${num(th, 5)}"/>` + txt(X(tb) + 10, Y(th) - 8, 'top: φ at 2/3', 'style="fill:var(--c2);font-weight:600"');
  [0, 1].forEach(b => { const v = heat(XQ, b); s += `<circle cx="${X(b)}" cy="${Y(v)}" r="7" fill="var(--c4)" stroke="var(--panel)" stroke-width="2" data-tip="photon at ${XQ}: heat tan²w = ${num(v, 5)}"/>`; });
  s += txt(X(0) + 10, Y(heat(XQ, 0)) + 16, `photon at ${XQ}`, 'style="fill:var(--c4);font-weight:600"');
  s += [0, .25, .5, .75, 1].map(b => txt(X(b), H - 8, num(b, 2), 'text-anchor="middle"')).join('');
  svg('c-exp', W, H, 'Heat of a pair against its exponent, chapter 7', s);
  const tw2 = q => ((q - 1) / (2 * Math.sqrt(q))) ** 2, pair = PHI ** (2 / 3) + PHI ** (1 / 3);
  kv('c-expkv', [['golden pairs', 'on the line, β = ½: no heat; depth sin²θ instead'], ['top / Higgs', 'q = φ, β = 2/3'], ['  its roots', `${num(PHI ** (2 / 3), 5)}, ${num(PHI ** (1 / 3), 5)} (product ${num(PHI ** (2 / 3) * PHI ** (1 / 3), 5)})`],
    ['  pairSum² against 4φ', `${num(pair * pair, 5)} > ${num(4 * PHI, 5)}`], ['  heat sinh²(log φ/6)', num(th, 6)], [`photon at ${XQ}`, 'β = 0: pairSum = 1 + q'], ['  heat = tan²w', num(heat(XQ, 0), 5)], ['  (q − 1)²/4q', num(tw2(XQ), 5)]]);
  $('xpick').innerHTML = [3, 5, 7, 49].map(q => `<button class="btn sm${q === XQ ? ' on' : ''}" data-x="${q}">${q === 49 ? '7²' : q}</button>`).join(' ');
  $('xpick').querySelectorAll('[data-x]').forEach(bt => bt.onclick = () => { XQ = +bt.dataset.x; drawExp(); });
  $('c-exp').dataset.ok = [3, 5, 7, 49].every(q => Math.abs(heat(q, 0) - tw2(q)) < 1e-9 && Math.abs(heat(q, 1) - tw2(q)) < 1e-9) && Math.abs(pair * pair - 4 * PHI - 4 * PHI * th) < 1e-12
    && Math.abs(heat(PHI, .5)) < 1e-15 && Math.abs(tw2(49) - (24 / 7) ** 2) < 1e-12; }

function drawAll(){ drawStatus(); drawExp(); }
drawAll();
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', drawAll);
'''


def main():
    N.build('thesis7', 'The mass spectrum and the quarks (thesis chapter 7)', CITED, BODY, SCRIPT,
            [('engine', 'The engine'), ('leptons', 'Leptons, moments, mixing'), ('quarks', 'The quarks'), ('top', 'The top'), ('rest', 'The scoreboard'),
             ('whole', 'Every section'), ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
