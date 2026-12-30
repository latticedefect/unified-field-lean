#!/usr/bin/env python3
"""scripts/hysteresisview.py — write dag/viewer/hysteresis.html: hysteresis and condensation on the band (2√q, q + 1).

Tom 2026-12-28: "this all seems to be a histeroris", "chase this historsis in other wireing areas", "and the bose condesnation", "Prove both
and join". The five files of Vendor/Whole/Dec28/Hysteresis/: the two wells of the hole's free energy (DoubleWell), the band on the fold
ladder and the gauge side (Ladder), the three condensations at its edges (Bose), the network averaged over every Z₂ flux (FluxAverage) and
Heilmann and Lieb's theorem on its roots (HeilmannLieb). B₂(167) is copied from Definitions/Def_RH_Thesis_Framework_Brandt.lean on every
run. The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py. Run from the repo root with /usr/bin/python3;
`--axioms` asks Lean again."""
import json, re, sys
import notepage as N
from dec25view import need, src

W = N.W
H = W + 'Dec28/Hysteresis/'
DW, LA, BO, FA, HL = (H + x + '.lean' for x in ('DoubleWell', 'Ladder', 'Bose', 'FluxAverage', 'HeilmannLieb'))
HFE, BR, HP, HW = (W + 'Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean', 'Definitions/Def_RH_Thesis_Framework_Brandt.lean', W + 'Nov16/HawkingPage.lean',
                   W + 'Nov16/HorizonWindow.lean')
CITED = [('Dec27/PastExtremal/Root', ['every_level_root']), ('Dec28/Hysteresis/DoubleWell', ['single_well', 'double_well', 'bistable_iff', 'isLocalMin_iff', 'metastable_iff', 'stable_iff', 'coexistence', 'band_eq', 'band_width',
                                          'window_is_strip', 'hasDerivAt_branch', 'latent', 'not_differentiableAt', 'ramanujan_one_well']),
         ('Dec28/Hysteresis/Ladder', ['rungTemp_eq_hecke', 'rung_band', 'rh_iff_band_rungs', 'confined_well_iff', 'rung_confined_iff', 'ladder_loop', 'photon_rung', 'kerr_ladder',
                                      'cusp_one_well_167']),
         ('Dec28/Hysteresis/Bose', ['small_eq', 'large_eq', 'gas_condenses_at_barrier', 'force_mul_gas', 'gas_strip', 'onset_in_band_iff', 'vacuum_condenses', 'vacuum_purity',
                                    'rate_eq_band_ratio', 'hagedorn_bose']),
         ('Dec28/Hysteresis/FluxAverage', ['mu_erase', 'mu_neg', 'sum_noninvolution', 'prod_flip_involution', 'flux_average']),
         ('Dec28/Hysteresis/HeilmannLieb', ['halfPlane', 'real_roots', 'bound', 'root_bound', 'no_hole', 'pos_above_edge', 'band_free', 'no_condensate', 'brandt167_deg',
                                            'brandt167_no_hole']),
         ('Dec30/HalfBoost/HalfBoost', ['boost_sq_add_twist_sq', 'boost_s', 'half_boost_threshold', 'half_boost_closed', 'twist_lt_iff', 'at_threshold', 'boost_boltzmann', 'half_boost_hagedorn'])]

BODY = r'''
<section>
  <h2>Hysteresis on the spectral gap</h2>
  <p class="lede">The free energy of a black hole in anti-de Sitter space, held at a temperature λ, has one well or two. In the Hecke units of the tree its slope is the Hecke factor
  ρ<sup>d−3</sup>(1 − λρ + qρ²), q = d/(d − 2), so the two wells are separated by the two roots of a Hecke polynomial. The five files of 28 December hold __NT__ theorems, and Hysteresis/Axioms.lean prints the axioms of every one.
  The second well appears exactly at Ramanujan's bound 2√q and becomes the lower one exactly at the trivial eigenvalue q + 1. Between the two, the system keeps the phase it came from: the
  width of the hysteresis loop is the spectral gap (q + 1) − 2√q.</p>
  <p class="lede">The same band then turns up in four more places. On the fold ladder it is the corner where the Riemann hypothesis is decided. In the gauge theory on S³ the confined well dies at its
  top. Three condensations sit on its edges. And averaged over every Z₂ flux, which is strong coupling, a network has all its roots below the band, by Heilmann and Lieb's theorem.</p>
  <p class="not"><b>What is not claimed.</b> The page proves the shape of the landscape and the joins. That no wave sits inside the band is Ramanujan's bound, or the Riemann hypothesis, and
  both are theorems of the tree, proved elsewhere and not used here. The pictures are computed in this page from the definitions below.</p>
  <div class="two"><div class="card"><pre class="lean">__OFF__</pre><pre class="lean">__BR__</pre><pre class="lean">__LO__</pre></div>
  <div class="card"><dl class="f"><dt>offShell d λ ρ</dt><dd>the free energy of the hole of radius ρ at the temperature λ, measured from thermal AdS, which is 0 (HorizonFreeEnergy, 14 December)</dd>
  <dt>q = degree d = d/(d − 2)</dt><dd>3 for AdS₄, 2 for AdS₅, 3/2 for AdS₇</dd><dt>small d λ, large d λ</dt><dd>the two roots (λ ∓ √(λ² − 4q))/(2q) of 1 − λρ + qρ², the barrier and the hole</dd>
  <dt>branch, lower</dt><dd>the free energy at the large hole, and of the lower of the two wells</dd></dl></div></div>
</section>

<section id="well-s">
  <h2>One well or two</h2>
  <p class="lede">Below Ramanujan's bound the free energy rises for every ρ &gt; 0, and only thermal AdS is there ({{single_well}}). Above it, it rises to the small hole, falls to the large hole and rises
  again ({{double_well}}). So there is a well at some ρ &gt; 0 exactly when λ &gt; 2√q ({{bistable_iff}}), and the hole of radius ρ at its own temperature is one exactly when qρ² &gt; 1 ({{isLocalMin_iff}}).
  Every λ with |λ| ≤ 2√q leaves one well ({{ramanujan_one_well}}).</p>
  <p class="lede">The large hole lies above thermal AdS exactly when λ &lt; q + 1 ({{metastable_iff}}), below it exactly when λ &gt; q + 1 ({{stable_iff}}), and level with it at λ = q + 1, where ρ₊ = 1
  ({{coexistence}}).</p>
  <div class="controls"><div class="ctl"><label for="wd">space</label><select id="wd"><option value="3">AdS₄: d = 3, q = 3</option><option value="4" selected>AdS₅: d = 4, q = 2</option><option value="6">AdS₇: d = 6, q = 3/2</option></select></div>
  <div class="ctl"><label for="wl">temperature λ = <b id="wlv"></b></label><input id="wl" type="range" min="2.6" max="3.4" step="0.002" value="2.93"></div></div>
  <div class="two"><div class="chart"><h4>The free energy against the radius of the hole</h4><div id="well"></div></div><div class="card" id="wellf"></div></div>
</section>

<section id="band-s">
  <h2>The band is the spectral gap</h2>
  <p class="lede">The temperatures with two wells, the hole's the higher, are exactly 2√q &lt; λ &lt; q + 1 ({{band_eq}}). Heated, thermal AdS stays in its well through the band; cooled, the hole stays in its
  well down to 2√q, where its two horizons merge. The band is (√q − 1)² wide ({{band_width}}), the floor of the spectral gap.</p>
  <p class="lede">Write λ = q<sup>s</sup> + q<sup>1−s</sup> with s &gt; ½. Then the large hole is q<sup>s−1</sup>, a well, and it is metastable exactly when s &lt; 1 ({{window_is_strip}}). In the spectral
  parameter the band is ½ &lt; s &lt; 1, the right half of the critical strip: on the critical line the hole's well is born, at the pole s = 1 the two wells are level.</p>
  <p class="lede">Along the large hole the free energy falls at the rate ρ₊<sup>d−1</sup>/(d − 1) ({{hasDerivAt_branch}}). The lower well has slope 0 below q + 1 and −1/(d − 1) above it ({{latent}}), so it has a
  corner there ({{not_differentiableAt}}). The transition at Hawking and Page's point is of first order, and the jump in the slope is the entropy term of the hole at ρ = 1.</p>
  <div class="two"><div class="chart"><h4>The two phases against the temperature</h4><div class="cap">Solid: the lower well. Dashed: the hole while it is the higher one. The two vertical lines are 2√q and q + 1.</div><div id="phase"></div>
  <div class="key"><span><svg viewBox="0 0 12 12"><rect y="5" width="12" height="2" fill="var(--s1)"/></svg>the lower well, min(0, branch)</span><span><svg viewBox="0 0 12 12"><rect y="5" width="12" height="2" fill="var(--s2)"/></svg>the large hole, branch</span></div></div>
  <div class="card" id="phasef"></div></div>
</section>

<section id="lad-s">
  <h2>The ladder and the gauge side</h2>
  <p class="lede">Rung D of the fold ladder has the temperature 2<sup>D/4</sup> + 2<sup>1−D/4</sup> at the place 2, which is the AdS₅ hole ρ = 2<sup>D/4−1</sup> ({{rungTemp_eq_hecke}}). For D &gt; 2 that
  hole is the large hole of its temperature, a well, and metastable exactly when D &lt; 4 ({{rung_band}}). The corner 2 &lt; D ≤ 4, where the tree's rh_iff_corner decides the Riemann hypothesis, is
  therefore the band and its upper edge: RH holds exactly when every rung D &gt; 2 whose hole is not the stable phase is definite ({{rh_iff_band_rungs}}).</p>
  <p class="lede">In gravity thermal AdS never loses its well. In N = 4 Yang–Mills on S³ at weak coupling it does. The confined phase is the minimum u = 0 of the Landau potential m u² − B u⁴, a well
  exactly when m &gt; 0 ({{confined_well_iff}}), with m the mass squared of the Polyakov loop. On the rungs m = √(D − 1)(4 − D)/2, so the confined well dies at D = 4 ({{rung_confined_iff}}). For D &gt; 2
  both wells are there exactly when D &lt; 4 ({{ladder_loop}}). The lower edge D = 2 is the critical line σ = ½, where the hole's two horizons merge. The upper edge D = 4 is the pole σ = 1. There
  the two wells are level and the Polyakov loop is massless ({{photon_rung}}).</p>
  <p class="lede">The Kerr ladder of HawkingRungs reads rung D as the hole of radius (D − 2)/2. There the rung is a well exactly when D &gt; 2 + √2, and metastable exactly when also D &lt; 4 ({{kerr_ladder}}).
  At level 167 every cusp eigenvalue of B₂(167) and B₃(167) leaves one well in AdS₅ and AdS₄ ({{cusp_one_well_167}}), by the kernel-checked bounds of GapSurvival.</p>
  <p class="lede"><b>The threshold is one half.</b> The fold ladder also has a spinning hole on rung D, of mass D/4. Measure the pull and the turning at its horizon against the horizon's size, and they are the two sides of a right triangle with hypotenuse 1 ({{boost_sq_add_twist_sq}}). The pull is
  κ = 1 − 2/D ({{boost_s}}). It passes ½ exactly at D = 4, where the hole in AdS₅ becomes the stable phase and the Polyakov loop's mass squared turns negative ({{half_boost_threshold}}). From that rung on the confined well is gone ({{half_boost_closed}}), so past it nothing is left to fall back to. The turning falls below √3/2 there ({{twist_lt_iff}}).
  On the gauge side κ = 2y/(1 + y²), with y the Boltzmann factor of one letter ({{boost_boltzmann}}), and κ = ½ is Hagedorn's value y = 2 − √3 ({{half_boost_hagedorn}}, {{at_threshold}}).</p>
  <div class="controls"><div class="ctl"><label for="rd">rung D = <b id="rdv"></b></label><input id="rd" type="range" min="2.02" max="5" step="0.01" value="3"></div></div>
  <div class="two"><div class="chart"><h4>The mass of the Polyakov loop on the rungs</h4><div class="cap">m = √(D − 1)(4 − D)/2; the confined well is there while m &gt; 0</div><div id="lad"></div></div><div class="card" id="ladf"></div></div>
</section>

<section id="bose-s">
  <h2>Bose condensation at the edges</h2>
  <p class="lede">The tree has three condensations, proved on different days, and each sits on an edge of the band. The two holes of the double well are the reciprocals of the Frobenius roots,
  ρ₋ = 1/α and ρ₊ = 1/β ({{small_eq}}, {{large_eq}}). The charged primon gas of λ ≥ 2√q converges exactly while its fugacity is below the small hole, so it condenses when the fugacity reaches the
  barrier between the wells ({{gas_condenses_at_barrier}}). On the thermal side of the barrier the gas is the reciprocal of the hole's force, F′(ρ) · Σ gas = ρ<sup>d−3</sup> ({{force_mul_gas}}).</p>
  <p class="lede">The gas of the wave at σ ≥ ½ with fugacity q<sup>−s</sup> converges exactly for s &gt; σ: it condenses at its own spectral parameter ({{gas_strip}}). The onset lies inside (½, 1) exactly
  when the hole at that temperature is metastable ({{onset_in_band_iff}}). So a wave whose gas condensed inside the strip would be a wave whose hole has a well above thermal AdS.</p>
  <p class="lede">A network whose spectrum is the vacuum q + 1 and h − 1 eigenvalues within Ramanujan's bound condenses onto the vacuum as it cools. At the period n its uncondensed fraction is at most
  (h − 1)(2√q/(q + 1))<sup>2n</sup> ({{vacuum_condenses}}), and its purity defect at most twice that ({{vacuum_purity}}). The rate 2√q/(q + 1) is T<sub>min</sub>/T<sub>HP</sub>, the ratio of the band's two
  ends ({{rate_eq_band_ratio}}). Last, the Bose factor 1/(1 − z) of the winding mode on S³ is 2/(√(D − 1)(4 − D)) on the rungs and grows without bound as D → 4 ({{hagedorn_bose}}): the gauge theory
  condenses at the top edge.</p>
  <div class="two"><div class="chart"><h4>The uncondensed fraction, at most (h − 1)(2√q/(q + 1))<sup>2n</sup></h4><div class="cap">h = 15 states, the supersingular classes at level 167</div><div id="bose"></div>
  <div class="key"><span><svg viewBox="0 0 12 12"><rect y="5" width="12" height="2" fill="var(--s1)"/></svg>q = 2, B₂(167)</span><span><svg viewBox="0 0 12 12"><rect y="5" width="12" height="2" fill="var(--s2)"/></svg>q = 3, B₃(167)</span></div></div>
  <div class="card" id="bosef"></div></div>
</section>

<section id="flux-s">
  <h2>Every flux averaged</h2>
  <p class="lede">The centre flips of the Yang–Mills box act on a network as Z₂ fluxes through its cycles, a sign ±1 on every edge. Averaging over all of them is strong coupling. With zero diagonal,
  over any commutative ring, the average of det(x − signed a t) is the matching polynomial μ ({{flux_average}}, after Godsil and Gutman). A permutation that is not an involution uses some edge exactly
  once, and the flux through that edge cancels its terms in pairs ({{sum_noninvolution}}). An involution uses each of its edges twice, so the flux squares away ({{prod_flip_involution}}). μ obeys
  Heilmann and Lieb's deletion recursion ({{mu_erase}}) and has the parity of its vertex count ({{mu_neg}}).</p>
  <div class="two"><div class="card"><pre class="lean">__FAC__</pre><pre class="lean">__TERM__</pre><pre class="lean">__INV__</pre><pre class="lean">__MU__</pre><pre class="lean">__FLIP__</pre><pre class="lean">__SGN__</pre></div>
  <div class="card"><div class="controls" style="margin-bottom:8px"><div class="ctl"><label for="fg">graph</label><select id="fg"><option value="k4">K₄: 4 vertices, 6 edges</option><option value="cube" selected>the cube: 8 vertices, 12 edges</option><option value="pet">Petersen: 10 vertices, 15 edges</option></select></div></div><div id="fluxf"></div></div></div>
  <p class="lede">For real symmetric weights the roots of μ are real. For Im z &gt; 0, μ(L, z) ≠ 0 and Im(μ(L, z)/μ(L − v, z)) &gt; 0 at every vertex ({{halfPlane}}); the other half-plane follows by
  conjugation ({{real_roots}}). This is the Lee–Yang theorem of the monomer–dimer gas. For 0/1 weights of degree at most k + 1 and x &gt; 2√k, μ(L, x) &gt; 0 ({{bound}}), so every real root has |x| ≤ 2√k
  ({{root_bound}}).</p>
  <p class="lede">Joined to the band: for a network of degree at most q + 1, every complex root of the flux average is real, lies in [−2√q, 2√q], and leaves the hole one well ({{no_hole}}). Above
  Ramanujan's bound the average is positive ({{pos_above_edge}}), so it has no root in the band ({{band_free}}) and none at the vacuum ({{no_condensate}}). At level 167 the simple graph under B₂(167) has
  degree at most 3 = q + 1, checked by decide ({{brandt167_deg}}), and every root of its flux average is real, inside [−2√2, 2√2], with one well in AdS₅ ({{brandt167_no_hole}}).</p>
  <div class="two"><div class="chart"><h4>Level 167: the flux average and the network</h4><div class="cap">Dashed: ±2√2 and the vacuum 3; the band (2√2, 3) between the last two</div><div id="b167"></div>
  <div class="key"><span><svg viewBox="0 0 12 12"><circle cx="6" cy="6" r="5" fill="var(--s1)"/></svg>roots of μ of the graph under B₂(167)</span><span><svg viewBox="0 0 12 12"><circle cx="6" cy="6" r="5" fill="var(--s2)"/></svg>eigenvalues of B₂(167)</span></div></div>
  <div class="card" id="b167f"></div></div>
  <p class="lede">So strong coupling, every flux averaged, is the monomer–dimer gas, and Heilmann and Lieb put every one of its roots inside the band edge with no arithmetic input: no condensate and
  no metastable hole. The vacuum, and anything that would sit in the band, can only come from the cycles, the sector with no flux.</p>
</section>

<section id="open-s">
  <h2>The band is empty, and what is missing</h2>
  <p class="lede"><b>No eigenvalue sits in the band.</b> For the networks that is Ramanujan's bound, a theorem of the tree at every prime level ({{every_level_root}}). On the ladder it is the Riemann hypothesis, also a theorem. This page proves where the band is and what it does; those two proofs stand elsewhere in the tree.</p>
  <ul class="open">
    <li><b>Motion.</b> The dynamics of the jump and the motion through the loop are not here, and neither are holes that are not spherical.</li>
    <li><b>The coupling on the rungs.</b> The quartic coupling B of the theory on S³ separates the transition (m = B/4) from the birth of the large holes (m = B/2), in HawkingPage's
    transition_windows. It is not put on the rungs.</li>
    <li><b>The network as the box.</b> The Yang–Mills gap asks for an uncondensed fraction below 1/320 of a box of SU(N) links, not of a Brandt network. The multi-trace product of the theory on S³ over
    all windings is not here.</li>
    <li><b>Between the average and the network.</b> On the gauge-coupling path from the flux average to the network, with a bias w on every link, the roots stayed real at levels 167, 197 and 263 and
    only the vacuum left the band. That was observed numerically. Marcus, Spielman and Srivastava's interlacing families are not in Lean. Weighted multigraphs, where Heilmann and Lieb's bound needs
    the weighted degree, are not either.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the hysteresis page (scripts/hysteresisview.py)
const B167 = __B167__;
const hov = 'transparent';
const on = (ids, f) => { ids.forEach(i => $(i).addEventListener('input', f)); f(); };
const SUP = n => String(n).replace(/-/, '⁻').replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);

// ---- the double well: offShell d λ ρ = (ρ^(d−2) + ρ^d)/(d − 2) − λρ^(d−1)/(d − 1), q = d/(d − 2), holes (λ ∓ √(λ² − 4q))/(2q)
const dim = () => { const d = +$('wd').value, q = d / (d - 2); return {d, q, e: 2 * Math.sqrt(q), v: q + 1}; };
const F = (d, l, r) => (r ** (d - 2) + r ** d) / (d - 2) - l * r ** (d - 1) / (d - 1);
const holes = (q, l) => { const D = l * l - 4 * q, s = Math.sqrt(Math.max(D, 0)); return [D, (l - s) / (2 * q), (l + s) / (2 * q)]; };
function range(){ const {e, v} = dim(), w = $('wl'); w.min = (e - 0.25).toFixed(3); w.max = (v + 0.45).toFixed(3); w.value = ((e + v) / 2).toFixed(3); }
$('wd').addEventListener('change', () => { range(); drawWell(); drawPhase(); });
function drawWell(){ const {d, q, e, v} = dim(), l = +$('wl').value; $('wlv').textContent = l.toFixed(3);
  const [D, sm, lg] = holes(q, l), xm = Math.max(1.3, 1.2 * holes(q, v + 0.45)[2]), f = r => F(d, l, r);
  const all = Array.from({length: 241}, (_, i) => [xm * i / 240, f(xm * i / 240)]), lo = Math.min(...all.map(p => p[1]));
  const top = D > 0 ? Math.max(2.4 * f(sm), 1.1 * Math.abs(Math.min(0, f(lg))), 1e-4) : 2.4 * f(1 / Math.sqrt(q)), bot = Math.min(-0.2 * top, 1.3 * lo), pts = all.filter(p => p[1] <= top);
  const S = [{pts, line: true, r: 0, color: 'var(--s1)'}, {pts: [[0, 0, 'thermal AdS: free energy 0']], r: 5.5, color: 'var(--ink)'}];
  if (D > 0) S.push({pts: [[sm, f(sm), `the barrier, the small hole ρ₋ = ${sm.toFixed(3)}: ${f(sm).toPrecision(3)}`]], r: 5, color: 'var(--muted)'}, {pts: [[lg, f(lg), `the large hole ρ₊ = ${lg.toFixed(3)}: ${f(lg).toPrecision(3)}`]], r: 6.5, color: 'var(--s2)'});
  plot($('well'), {w: 620, h: 300, x: {min: 0, max: xm, label: 'radius ρ of the hole'}, y: {min: bot, max: top, label: 'free energy', fmt: y => +y.toPrecision(2)}, aria: 'the free energy of the hole at this temperature', series: S, hlines: [{y: 0, label: '', color: 'var(--line)'}]});
  const lev = Math.abs(l - v) < 1.5e-3, phase = l <= e ? 'one well: only thermal AdS' : lev ? 'two wells, level: coexistence' : l < v ? 'two wells; the hole is metastable, above thermal AdS' : 'two wells; the hole is the stable phase';
  const s = D > 0 ? 1 + Math.log(lg) / Math.log(q) : null;
  $('wellf').dataset.v = [D > 0, l < v].join(); $('wellf').innerHTML = `<div class="kv"><span>Ramanujan's bound</span><b>2√q = ${e.toFixed(4)}</b><span>the vacuum</span><b>q + 1 = ${v.toFixed(2)}</b><span>at λ = ${l.toFixed(3)}</span><b>${phase}</b>${D > 0 ? `<span>the holes</span><b>ρ₋ = ${sm.toFixed(4)}, ρ₊ = ${lg.toFixed(4)}</b><span>qρ₊²</span><b>${(q * lg * lg).toFixed(4)} &gt; 1: a well</b><span>F at the hole</span><b>${f(lg).toPrecision(4)}</b><span>in the strip</span><b>s = ${s.toFixed(4)}, from ρ₊ = q^(s − 1)</b>` : ''}</div>
    <p class="note" style="margin:10px 0 0">Slide across 2√q and q + 1: the second well appears at Ramanujan's bound and drops below thermal AdS at the vacuum. In between, the system keeps the phase it came from.</p>`; }

// ---- the phases against λ: branch = F at the large hole, lower = min(0, branch); slope −ρ₊^(d−1)/(d − 1)
function drawPhase(){ const {d, q, e, v} = dim(), l = +$('wl').value, x0 = +$('wl').min, x1 = +$('wl').max, br = t => F(d, t, holes(q, t)[2]);
  const B = [], L = []; for (let i = 0; i <= 300; i++){ const t = x0 + (x1 - x0) * i / 300; L.push([t, t <= e ? 0 : Math.min(0, br(t))]); if (t >= e) B.push([t, br(t)]); }
  const ys = B.map(p => p[1]), top = Math.max(...ys) * 1.5, bot = Math.max(Math.min(...ys) * 1.1, -3.5 * top), ln = (x, c) => ({pts: [[x, bot], [x, top]], line: true, r: 0, dash: true, color: c});
  const cur = l <= e ? [[l, 0, `λ = ${l.toFixed(3)}: one well, F = 0`]] : [[l, Math.min(0, br(l)), `λ = ${l.toFixed(3)}: the lower well`], [l, br(l), `the hole: ${br(l).toPrecision(3)}`]];
  plot($('phase'), {w: 620, h: 300, x: {min: x0, max: x1, label: 'temperature λ'}, y: {min: bot, max: top, label: 'free energy', fmt: y => +y.toPrecision(2)}, aria: 'the lower well and the large hole against the temperature',
    series: [ln(e, 'var(--muted)'), ln(v, 'var(--muted)'), {pts: B.filter(p => p[0] < v), line: true, r: 0, dash: true, color: 'var(--s2)'}, {pts: L, line: true, r: 0, color: 'var(--s1)'}, {pts: cur, r: 5.5, color: 'var(--s2)'}]});
  const lg = holes(q, Math.max(l, e))[2], sl = l > e ? -(lg ** (d - 1)) / (d - 1) : 0;
  $('phasef').dataset.v = sl; $('phasef').innerHTML = `<div class="kv"><span>the band</span><b>(${e.toFixed(4)}, ${v.toFixed(2)}), width ${(v - e).toFixed(4)} = (√q − 1)²</b><span>slope of branch at λ</span><b>${l > e ? sl.toFixed(4) : 'no hole'}</b><span>slope of lower below q + 1</span><b>0</b><span>slope of lower above q + 1</span><b>−1/(d − 1) = ${(-1 / (d - 1)).toFixed(4)}</b><span>T<sub>min</sub>/T<sub>HP</sub></span><b>2√q/(q + 1) = ${(e / v).toFixed(4)}</b></div>
    <p class="note" style="margin:10px 0 0">The solid curve has a corner at q + 1. Its slope just above is the slope of the dashed curve there, −ρ₊^(d−1)/(d − 1) with ρ₊ = 1.</p>`; }

// ---- the rungs: λ = 2^(D/4) + 2^(1−D/4), ρ = 2^(D/4 − 1) in AdS₅; m = √(D − 1)(4 − D)/2; the Kerr hole r = (D − 2)/2
on(['rd'], () => { const D = +$('rd').value, m = x => Math.sqrt(x - 1) * (4 - x) / 2; $('rdv').textContent = D.toFixed(2);
  const P = Array.from({length: 301}, (_, i) => { const x = 2.001 + 2.999 * i / 300; return [x, m(x)]; });
  plot($('lad'), {w: 620, h: 280, x: {min: 2, max: 5, label: 'rung D', ticks: [2, 2.5, 3, 3.5, 4, 4.5, 5]}, y: {min: -1.2, max: 1.2, label: 'm'}, aria: 'the mass of the Polyakov loop on the rungs',
    series: [{pts: [[4, -1.2], [4, 1.2]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: [[2 + Math.SQRT2, -1.2], [2 + Math.SQRT2, 1.2]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: P, line: true, r: 0, color: 'var(--s1)'}, {pts: [[D, m(D), `D = ${D.toFixed(2)}: m = ${m(D).toFixed(4)}`]], r: 6, color: 'var(--s2)'}], hlines: [{y: 0, label: '', color: 'var(--line)'}]});
  const l = 2 ** (D / 4) + 2 ** (1 - D / 4), r = 2 ** (D / 4 - 1), f = F(4, l, r), r2 = (D - 2) / 2;
  $('ladf').dataset.v = [f > 0, m(D) > 0].join(); $('ladf').innerHTML = `<div class="kv"><span>σ = D/4</span><b>${(D / 4).toFixed(3)}</b><span>rung temperature</span><b>λ = ${l.toFixed(4)}</b><span>its hole in AdS₅</span><b>ρ = ${r.toFixed(4)}, F = ${f.toPrecision(3)}: ${Math.abs(D - 4) < 0.006 ? 'level with thermal AdS' : f > 0 ? 'metastable' : 'the stable phase'}</b><span>the confined well</span><b>${m(D) > 1e-9 ? 'there, m = ' + m(D).toFixed(4) : Math.abs(D - 4) < 0.006 ? 'massless loop' : 'gone, m &lt; 0'}</b><span>the spinning hole, pull and turning</span><b>κ = ${(1 - 2 / D).toFixed(4)}, Ω = ${(2 * Math.sqrt(D - 1) / D).toFixed(4)}</b><span>both wells</span><b>${D < 4 ? 'yes: inside the loop' : 'no'}</b><span>Bose factor 1/m</span><b>${D < 4 ? (1 / m(D)).toFixed(3) : 'none'}</b><span>Kerr ladder, r = ${r2.toFixed(3)}</span><b>${D > 2 + Math.SQRT2 ? (D < 4 ? 'a well, metastable' : 'a well') : 'a barrier, below 2 + √2'}</b></div>
    <p class="note" style="margin:10px 0 0">Dashed: D = 4, the pole, where the hole's two wells are level and the confined well dies; and D = 2 + √2, where the Kerr rungs turn from barriers into wells.</p>`; });

// ---- the network condensing: (h − 1)(2√q/(q + 1))^(2n)
{ const h = 15, Q = [2, 3], C = ['var(--s1)', 'var(--s2)'], fr = (q, n) => (h - 1) * (2 * Math.sqrt(q) / (q + 1)) ** (2 * n), N = 120;
  const S = []; Q.forEach((q, i) => { S.push({pts: Array.from({length: N + 1}, (_, n) => [n, fr(q, n)]), line: true, r: 0, color: C[i]}, {pts: Array.from({length: N / 6 + 1}, (_, k) => [6 * k, fr(q, 6 * k), `q = ${q}, n = ${6 * k}: ${fr(q, 6 * k).toExponential(2)}`]), r: 7, color: hov}); });
  plot($('bose'), {w: 620, h: 300, x: {min: 0, max: N, label: 'period n'}, y: {min: 1e-6, max: 20, log: true, label: 'uncondensed fraction', ticks: [1e-6, 1e-4, 1e-2, 1], fmt: v => v === 1 ? '1' : '10' + SUP(Math.round(Math.log10(v)))}, aria: 'the uncondensed fraction against the period', series: S, hlines: [{y: 1, label: '', color: 'var(--line)'}]});
  const need = q => Math.ceil(Math.log(0.01 / (h - 1)) / (2 * Math.log(2 * Math.sqrt(q) / (q + 1))));
  $('bosef').innerHTML = `<div class="kv">${Q.map(q => `<span>q = ${q}: rate</span><b>2√q/(q + 1) = ${(2 * Math.sqrt(q) / (q + 1)).toFixed(4)}</b><span>below 1% from</span><b>n = ${need(q)}</b>`).join('')}</div>
    <p class="note" style="margin:10px 0 0">The colder the network, the larger n and the purer. The narrower the band, the closer the rate is to 1 and the slower: q = 2 has the narrower band, (√2 − 1)² = 0.172 against 0.536 for q = 3.</p>`; }

// ---- the flux average checked: Σ over the 2^|E| signings of the edges of det(x − signed A), divided by 2^|E|, against μ(x) = Σ (−1)^k m_k x^(n−2k)
const GR = {k4: [4, [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]], cube: [8, [[0, 1], [1, 3], [3, 2], [2, 0], [4, 5], [5, 7], [7, 6], [6, 4], [0, 4], [1, 5], [2, 6], [3, 7]]],
  pet: [10, [[0, 1], [1, 2], [2, 3], [3, 4], [4, 0], [0, 5], [1, 6], [2, 7], [3, 8], [4, 9], [5, 7], [7, 9], [9, 6], [6, 8], [8, 5]]]};
function matchings(n, E){ const m = new Array(Math.floor(n / 2) + 1).fill(0); (function go(k, used, s){ if (k === E.length){ m[s]++; return; } go(k + 1, used, s); const [i, j] = E[k]; if (!(used >> i & 1) && !(used >> j & 1)) go(k + 1, used | 1 << i | 1 << j, s + 1); })(0, 0, 0); return m; }
const muAt = (n, m, x) => m.reduce((a, c, k) => a + (k % 2 ? -1 : 1) * c * x ** (n - 2 * k), 0);
function det(M){ const n = M.length, A = M.map(r => r.slice()); let d = 1; for (let c = 0; c < n; c++){ let p = c; for (let r = c + 1; r < n; r++) if (Math.abs(A[r][c]) > Math.abs(A[p][c])) p = r; if (Math.abs(A[p][c]) < 1e-12) return 0; if (p !== c){ [A[p], A[c]] = [A[c], A[p]]; d = -d; } d *= A[c][c]; for (let r = c + 1; r < n; r++){ const f = A[r][c] / A[c][c]; for (let k = c; k < n; k++) A[r][k] -= f * A[c][k]; } } return d; }
function drawFlux(){ const [n, E] = GR[$('fg').value], m = matchings(n, E), X = [0, 1, 2, 3], tot = X.map(() => 0), T = 1 << E.length;
  for (let t = 0; t < T; t++) X.forEach((x, k) => { const M = Array.from({length: n}, (_, i) => Array.from({length: n}, (_, j) => i === j ? x : 0)); E.forEach(([i, j], e) => { const s = t >> e & 1 ? -1 : 1; M[i][j] -= s; M[j][i] -= s; }); tot[k] += det(M); });
  const avg = tot.map(v => v / T), ok = X.every((x, k) => Math.abs(avg[k] - muAt(n, m, x)) < 1e-6 * Math.max(1, Math.abs(muAt(n, m, x))));
  const poly = m.map((c, k) => c ? `${k ? (k % 2 ? ' − ' : ' + ') : ''}${c === 1 && n - 2 * k ? '' : c}${n - 2 * k ? 'x' + (n - 2 * k > 1 ? SUP(n - 2 * k) : '') : ''}` : '').join('');
  $('fluxf').dataset.ok = ok; $('fluxf').innerHTML = `<table class="n"><tr><th>x</th><th>average of the ${T.toLocaleString('en-US')} determinants</th><th>μ(x)</th></tr>${X.map((x, k) => `<tr><td>${x}</td><td>${Math.round(avg[k] * 1e6) / 1e6}</td><td>${muAt(n, m, x)}</td></tr>`).join('')}</table>
    <div class="kv" style="margin-top:10px"><span>μ</span><b>${poly}</b><span>the two agree</span><b>${ok ? 'at every x checked' : 'NO'}</b></div><p class="note" style="margin:10px 0 0">The theorem sums over every t : Sym2 V → Bool, pairs with no edge included. A sign on a pair with no edge multiplies 0, so the average over the 2^|E| signings of the edges is the same.</p>`; }
on(['fg'], drawFlux);

// ---- level 167: the graph under B₂(167) and the network. Roots of μ by Durand–Kerner; eigenvalues of B₂(167) by symmetrizing with the weights w_i B_ij = w_j B_ji, then Jacobi
{ const n = 15, E = []; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) if (B167[i][j] || B167[j][i]) E.push([i, j]);
  const deg = Array.from({length: n}, (_, v) => E.filter(e => e.includes(v)).length), m = matchings(n, E), c = new Array(n + 1).fill(0); m.forEach((x, k) => { c[2 * k] = (k % 2 ? -1 : 1) * x; });
  const ev = (z) => { let re = 0, im = 0; c.forEach(a => { const r = re * z[0] - im * z[1] + a, s = re * z[1] + im * z[0]; re = r; im = s; }); return [re, im]; };
  let Z = Array.from({length: n}, (_, k) => [Math.cos(2 * Math.PI * k / n + .4) * 2.5, Math.sin(2 * Math.PI * k / n + .4) * 2.5]);
  for (let it = 0; it < 800; it++) Z = Z.map((z, i) => { let d = [1, 0]; Z.forEach((w, j) => { if (j !== i){ const a = z[0] - w[0], b = z[1] - w[1]; d = [d[0] * a - d[1] * b, d[0] * b + d[1] * a]; } }); const p = ev(z), q = d[0] * d[0] + d[1] * d[1]; return [z[0] - (p[0] * d[0] + p[1] * d[1]) / q, z[1] - (p[1] * d[0] - p[0] * d[1]) / q]; });
  const roots = Z.map(z => z[0]).sort((a, b) => a - b), imax = Math.max(...Z.map(z => Math.abs(z[1])));
  const w = new Array(n).fill(0); w[0] = 1; const st = [0]; while (st.length){ const i = st.pop(); for (let j = 0; j < n; j++) if (B167[i][j] && !w[j]){ w[j] = w[i] * B167[i][j] / B167[j][i]; st.push(j); } }
  let S = B167.map((r, i) => r.map((b, j) => Math.sqrt(w[i] / w[j]) * b)), asym = 0; S.forEach((r, i) => r.forEach((s, j) => { asym = Math.max(asym, Math.abs(s - S[j][i])); }));
  for (let sw = 0; sw < 60; sw++) for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ if (Math.abs(S[p][q]) < 1e-14) continue; const th = (S[q][q] - S[p][p]) / (2 * S[p][q]), t = Math.sign(th || 1) / (Math.abs(th) + Math.sqrt(th * th + 1)), cs = 1 / Math.sqrt(t * t + 1), sn = t * cs;
    for (let k = 0; k < n; k++){ const a = S[k][p], b = S[k][q]; S[k][p] = cs * a - sn * b; S[k][q] = sn * a + cs * b; } for (let k = 0; k < n; k++){ const a = S[p][k], b = S[q][k]; S[p][k] = cs * a - sn * b; S[q][k] = sn * a + cs * b; } }
  const eig = S.map((r, i) => r[i]).sort((a, b) => a - b), e = 2 * Math.SQRT2, ln = x => ({pts: [[x, -0.6], [x, 1.6]], line: true, r: 0, dash: true, color: 'var(--muted)'});
  plot($('b167'), {w: 620, h: 220, x: {min: -3.2, max: 3.2, label: 'x', ticks: [-3, -2, -1, 0, 1, 2, 3]}, y: {min: -0.6, max: 1.6, label: '', ticks: [0, 1], fmt: v => v ? 'μ' : 'B₂(167)'}, aria: 'the roots of the flux average and the eigenvalues of B₂(167)',
    series: [ln(-e), ln(e), ln(3), {pts: roots.map(x => [x, 1, `root of μ: ${x.toFixed(4)}`]), r: 5.5, color: 'var(--s1)'}, {pts: eig.map(x => [x, 0, `eigenvalue: ${x.toFixed(4)}`]), r: 5.5, color: 'var(--s2)'}]});
  const inb = eig.filter(x => x > e + 1e-9 && x < 3 - 1e-9).length;
  $('b167f').dataset.v = [imax < 1e-8, Math.max(...roots.map(Math.abs)) < e, Math.abs(eig[n - 1] - 3) < 1e-9, inb].join(); $('b167f').innerHTML = `<div class="kv"><span>the graph</span><b>15 vertices, ${E.length} edges, degrees ${[...new Set(deg)].sort().join(', ')}</b><span>matchings</span><b>${m.join(', ')}</b><span>largest |Im| of a root of μ</span><b>${imax.toExponential(1)}</b><span>largest |root|</span><b>${Math.max(...roots.map(Math.abs)).toFixed(4)} &lt; 2√2 = ${e.toFixed(4)}</b><span>B₂(167): the vacuum</span><b>${eig[n - 1].toFixed(4)}</b><span>its second eigenvalue</span><b>${eig[n - 2].toFixed(4)}</b><span>eigenvalues in the band</span><b>${inb}</b></div>
    <p class="note" style="margin:10px 0 0">Computed in this page from B₂(167) as the Lean defines it (symmetry after the weights: ${asym.toExponential(0)}). The top row is the theorem's object; the bottom row is the network itself, whose vacuum at 3 comes from its cycles.</p>`; }
range(); on(['wl'], () => { drawWell(); drawPhase(); });
'''


def b167():
    m = re.search(r'def B167[^!]*!!\[(.*?)\]', src(BR), re.S)
    if not m:
        sys.exit('hysteresis: no B167 in ' + BR)
    rows = [[int(x) for x in r.split(',')] for r in m.group(1).replace('\n', '').replace(' ', '').split(';')]
    if len(rows) != 15 or any(len(r) != 15 or sum(r) != 3 for r in rows):
        sys.exit('hysteresis: B167 is not 15 by 15 with rows of sum 3')
    return rows


def main():
    need(HFE, 'noncomputable def offShell (d lam ρ : ℝ) : ℝ := (ρ ^ (d - 2) + ρ ^ d) / (d - 2) - lam * ρ ^ (d - 1) / (d - 1)')
    need(DW, 'def large (d lam : ℝ) : ℝ := (lam + √(lam ^ 2 - 4 * degree d)) / (2 * degree d)', 'def lower (d lam : ℝ) : ℝ := min 0 (branch d lam)')
    need(HW, 'noncomputable def rungTemp (D : ℝ) : ℝ := (2 : ℝ) ^ (D / 4) + (2 : ℝ) ^ (1 - D / 4)')
    need(HP, '1 - z (yRung D) = Real.sqrt (D - 1) * (4 - D) / 2')
    need(BO, '((Fintype.card ι - 1) * (2 * √q / (q + 1)) ^ (2 * n))', '1 / (1 - RH.HawkingPage.z (RH.HawkingPage.yRung D)) = 2 / (√(D - 1) * (4 - D))')
    need(FA, 'def signed (a : V → V → R) (t : Sym2 V → Bool) : Matrix V V R := Matrix.of fun i j => flip t s(i, j) * a i j',
         '(Fintype.card (Sym2 V → Bool) : R) * mu a univ x')
    need(HL, 'def brandt167 (i j : Fin 15) : ℝ := if i ≠ j ∧ (B167 i j ≠ 0 ∨ B167 j i ≠ 0) then 1 else 0')
    code = {'__OFF__': N.block(HFE, 'noncomputable def offShell'), '__BR__': N.block(DW, 'def large') + '\n\n' + N.block(DW, 'def branch'), '__LO__': N.block(DW, 'def lower'),
            '__FAC__': N.block(FA, 'def fac'), '__TERM__': N.block(FA, 'def term'), '__INV__': N.block(FA, 'def invol'), '__MU__': N.block(FA, 'def mu'), '__FLIP__': N.block(FA, 'def flip'), '__SGN__': N.block(FA, 'def signed')}
    files = [DW, LA, BO, FA, HL]
    nt = sum(len(re.findall(r'^(?:theorem|lemma) ', src(f), re.M)) for f in files)
    na = len(re.findall(r'^#print axioms ', src(H + 'Axioms.lean'), re.M))
    if nt != na:
        sys.exit(f'hysteresis: {nt} theorems in the five files, {na} lines in Hysteresis/Axioms.lean')
    N.build('hysteresis', 'Hysteresis and condensation', CITED, BODY.replace('__NT__', str(nt)), SCRIPT.replace('__B167__', json.dumps(b167())),
            [('well-s', 'Two wells'), ('band-s', 'The band'), ('lad-s', 'Ladder and gauge'), ('bose-s', 'Condensation'), ('flux-s', 'Every flux'), ('open-s', 'What is missing'),
             ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
