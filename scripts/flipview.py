#!/usr/bin/env python3
"""scripts/flipview.py — write dag/viewer/flip.html: the flip as a half spin, and the two speeds of light round a spinning hole as the shape of its torus.

Tom 2026-12-31: "update the viewr with that". The Lean behind it is Vendor/Whole/Dec30/ShannonGravity/{FlipIsJ, QuantumFlip, Hands, MirrorRing, TwoBoosts, BoostedCircle, Travel} (joins 604, 608, 609, 612, 613; the note is paper/two_speeds_2026-12-31.md)
on Vendor/Whole/Dec24/GravityLaw/{KerrTorus, KerrWhole, HoleLimit} (24 December). The story is the storyboard's (scripts/explainer/STORYBOARD_3B1B.md, III.4, IV.3, V.2).

The page computes in the browser: the two rates as the roots of Kerr's metric on ∂_t + w ∂_φ, compared there with the theorems' formulas; the split of the pair ±½; the sums of
half quanta of a ring with the flip and without. The frame and the axiom check are scripts/notepage.py; the axioms come from dag/viewer/flip.axioms.out (`--axioms`).
Run from the repo root with /usr/bin/python3."""
import notepage as N

SG, GL = 'Dec30/ShannonGravity/', 'Dec24/GravityLaw/'
CITED = [
    (SG + 'MirrorRing', ['light_every_latitude', 'light_is_the_shape', 'bwd_sign', 'rates_meet', 'home_first', 'debt_iff', 'debt_runs_back', 'debt_is_paid', 'backward_owes', 'lowest_pair_split', 'split_is_flips']),
    (SG + 'BoostedCircle', ['boosted_circle', 'frame_rate', 'carter_is_strip_speed', 'inside_is_a_turn', 'flip_swaps_the_boosts']),
    (GL + 'KerrGeodesic/Carter', ['carter_const']),
    (SG + 'TwoBoosts', ['two_boosts', 'mean_is_plaquette', 'horizon_iff', 'shell_iff', 'orbit_iff_peak_fwd', 'orbit_iff_peak_bwd', 'clock_does_not_close']),
    ('Dec25/WeakCoupling/GluedHole', ['temperature_is_plaquettes', 'every_glue_is_a_hole']),
    (GL + 'KerrTorus', ['kerr_killing_form', 'drag_rp', 'drag_rm', 'kerr_interior_torus', 'kerrShape_eq_gowdyPt']),
    (GL + 'KerrWhole', ['kerr_whole_fieldEquations']),
    (GL + 'HoleLimit', ['kerr_hypotheses_met']),
    ('Dec30/EinsteinLimit/__EL__', ['einstein_limit_rate']),
    (SG + 'FlipIsJ', ['flip_is_J', 'two_values', 'turn_round', 'round_is_half_h', 'code_rests_iff', 'e8_rests']),
    (SG + 'Hands', ['once_round_is_the_flip', 'quanta_spin', 'two_hands', 'lowest_pair']),
    (SG + 'QuantumFlip', ['whole_flips', 'flip_lifts_the_vacuum', 'lift_is_an_eighth']),
    (SG + 'Travel', ['speed_of_light']),
]

BODY = N.STORY + r'''
<style>.big{font-size:20px;text-align:center;margin:18px 0;font-family:var(--mono)} .gold{color:#b9820a} table.whole td,table.whole th{text-align:left!important;font-family:inherit;vertical-align:top;line-height:1.5} table.whole td:first-child{min-width:200px}
.tag{display:inline-block;font-size:12px;font-weight:600;padding:1px 7px;border-radius:9px;margin-right:6px;white-space:nowrap} .t-p{background:color-mix(in srgb,#2e9e6b 22%,transparent)} .t-k{border:1px solid var(--line)} .t-o{background:color-mix(in srgb,#d9a21b 25%,transparent)}</style>
<section class="story" id="ask">
  <h2>The question</h2>
  <p>Lead light round a spinning black hole, both ways, with a ring of mirrors. One flash goes with the spin, the other against it. How fast does each go round?</p>
  <p>There are exactly two speeds, one for each way ({{light_every_latitude}}). Follow them in from far away. They draw together, and at the horizon they are one. Inside, no light goes round at all, and the two speeds become a point and its mirror image. That point is the <b>shape</b> of the hole there, the same quantity that the quantum lattice of this project carries at each point of space ({{light_is_the_shape}}).</p>
  <p class="not"><b>What this is and is not.</b> The two speeds are textbook physics, and so is the fact that a two-dimensional metric is known, up to its size, from the directions of light in it. What is done here is the proof in Lean from Kerr’s metric, and the join to the lattice and to the flip. It predicts no number that could be measured today.</p>
</section>

<section class="story" id="ring">
  <h2>Two speeds become one shape</h2>
  <p>Lower the ring toward the hole. On the left you look down on the spin axis; on the right are the two speeds themselves.</p>
</section>
<div class="fig"><div class="controls"><label class="muted">far <input type="range" id="fall" min="0" max="1000" value="140" style="width:300px"> inner horizon</label> <label class="muted">spin a/M <input type="range" id="spin" min="600" max="995" value="900"> <b id="aval"></b></label> <span id="stops"></span></div>
  <div class="two"><div class="chart"><h4 id="top-h"></h4><div class="cap">Seen from above the pole. Blue: the flash that goes with the spin. Orange: the one sent against it. Radii on a square-root scale</div><div id="c-top"></div></div>
  <div class="chart"><h4>The two speeds</h4><div class="cap">Angle per unit of far-off time, in units of 1/M, as numbers in the plane. Thin line: the whole way in</div><div id="c-plane"></div><div id="c-kv" class="kv" style="margin-top:10px"></div></div></div>
  <p class="cap2" id="say"></p></div>

<section class="story">
  <p>Far out the two are nearly opposite. The hole drags space round with it, so the flash against the spin is held back. At r = 2M it stands still, and closer in it is carried forward too ({{bwd_sign}}). At the horizon both speeds are the hole’s own ({{rates_meet}}, {{drag_rp}}).</p>
  <p>Outside 2M the flash that goes with the spin is home first, by</p>
  <p class="big">8πJ / (r − 2M)</p>
  <p>of far-off time, J being the hole’s spin ({{home_first}}). Inside 2M a flash can carry less than nothing in energy, and only a backward one ({{debt_iff}}, {{debt_runs_back}}). If the hole swallows it, the hole loses energy and spin, but its area does not shrink ({{debt_is_paid}}). That is Penrose’s way of mining a hole.</p>
  <p>Between the horizons the metric on the sheet spanned by time and angle is that of a torus of shape z, a point of the upper half-plane ({{kerr_interior_torus}}). The two speeds are then −z and −z̄ ({{light_is_the_shape}}). The real part of z is the drag of space, with a minus sign. The shapes together solve the field equations that the lattice is built on ({{kerr_whole_fieldEquations}}, {{kerrShape_eq_gowdyPt}}). <a href="torus.html#own">The way through the inside, on the table of shapes</a>.</p>
</section>

<section class="story" id="boosts">
  <h2>It is relativity, and the mean is a holonomy</h2>
  <p>Read each flash as a speed on the rim √(r² + a²). Far out the two are 1 and −1, the speed of light. Closer in they are what Einstein’s rule for adding speeds gives. The hole’s spin has one speed, a/√(r² + a²), and light adds its own to it, forward or backward ({{two_boosts}}). In rapidities, which simply add, the forward flash has η + ζ and the backward one η − ζ: η from the spin, ζ from light.</p>
  <p>The reason is one line. Every circle round the hole, at any latitude, is a flat strip seen by someone running along it ({{boosted_circle}}). The spin is the running. The mass only slows the strip’s clock. With no mass the running could not be seen at all, since a boost changes nothing in flat space. The mass makes it show, and that is frame dragging. The full write-up is <a href="../../paper/two_speeds_2026-12-31.md">a note in the repository</a>.</p>
</section>
<div class="fig"><div class="two"><div class="chart"><h4>The orbits are where a speed peaks</h4><div class="cap">Angle per unit of far-off time against r, for the spin chosen above. Dots: where light goes round with no mirrors</div><div id="c-peaks"></div></div>
  <div class="chart"><h4>Two boosts, and the turn of the plaquette</h4><div class="cap">Top: the rapidities. Bottom: the plaquette (r + ia)/√(r² + a²), and its angle ψ</div><div id="c-dial"></div></div></div><p class="cap2" id="boostsay"></p></div>
<section class="story">
  <ul>
    <li><b>The horizon</b> is where light has nothing to add: ζ = 0 ({{horizon_iff}}).</li>
    <li><b>The edge of the ergosphere</b>, r = 2M in this plane, is where the two are equal, ζ = η, so the backward flash stands still ({{shell_iff}}).</li>
    <li><b>The two orbits of light</b> are where a speed stops changing with r: the inner one for the forward flash, the outer one for the backward ({{orbit_iff_peak_fwd}}, {{orbit_iff_peak_bwd}}).</li>
    <li><b>The holonomy.</b> Half the sum of the two rapidities is η. On the lattice a square of links, a plaquette, comes back turned by an angle, and this project reads each plane in which a hole spins as one plaquette ({{temperature_is_plaquettes}}, {{every_glue_is_a_hole}}). Its angle ψ is η after the Wick rotation: sin ψ = tanh η ({{mean_is_plaquette}}).</li>
    <li><b>Carter’s constant</b>, the fourth number a falling body keeps ({{carter_const}}), is for light its speed along the sphere in the running frame, squared, times Σ = r² + a² cos² θ ({{carter_is_strip_speed}}).</li>
    <li><b>Beyond the horizon</b> light’s part ζ becomes imaginary: the boost turns into a rotation, and the spin’s part stays as it was ({{inside_is_a_turn}}).</li>
    <li><b>The flip</b> exchanges η between the two horizons, and the two plaquettes’ angles add up to a quarter turn ({{flip_swaps_the_boosts}}).</li>
    <li><b>Time does not close.</b> Go once round, keeping to what a clock at rest calls the same time, and far-off time has slipped by 4πJ/(r − 2M). The two flashes miss each other by twice that ({{clock_does_not_close}}).</li>
  </ul>
  <p class="not"><b>By reading.</b> That a plane of spin is a plaquette is this project’s dictionary. The numbers agree exactly; no theorem says that a hole turns a lattice.</p>
</section>

<section class="story" id="lap">
  <h2>One lap is the flip</h2>
  <p>Now the flip, z ↦ −1/z. As a matrix it is (0, −1; 1, 0), and that is −i times 2J, where J is a spin with the two values ½ and −½ ({{flip_is_J}}, {{two_values}}). A thing with such a spin comes back upside down after one lap, and right again after two ({{turn_round}}).</p>
</section>
<div class="fig"><div class="controls"><label class="muted">carry the arrow round <input type="range" id="lap" min="0" max="720" value="250" style="width:320px"></label> <button class="btn sm" id="lapgo">Play</button></div>
  <div class="two"><div class="chart"><h4>An arrow that turns half as fast as it travels</h4><div class="cap">Grey: where it started. Heavy: where it is now</div><div id="c-lap"></div></div><div class="chart"><h4 id="lap-h"></h4><div class="cap">Units with ħ = 1, so h = 2π</div><div id="c-lapkv" class="kv" style="margin-top:14px"></div></div></div></div>
<section class="story">
  <p>Put the flip into one link of a ring of N springs, and make the ring quantum. Moving everything on by one cell, N times, is then the flip of every cell ({{once_round_is_the_flip}}). Three things follow:</p>
  <ul>
    <li>Its energy comes in whole flips: each quantum adds h/2 times the rate at which a cell is flipped ({{whole_flips}}). Planck’s rule is proved here for this ring, not assumed.</li>
    <li>Each quantum has a half spin, k + ½ ({{quanta_spin}}).</li>
    <li>The waves come in pairs, one each way round, at the same energy ({{two_hands}}). The lowest pair has the spins ½ and −½ ({{lowest_pair}}).</li>
  </ul>
  <p>Codes have a place here too. The flip leaves the state of a binary code alone, up to a factor, exactly when the code is its own dual ({{code_rests_iff}}). The sixteen words behind the lattice E₈ are such a code ({{e8_rests}}).</p>
</section>

<section class="story" id="split">
  <h2>The hole tells the two hands apart</h2>
  <p>On a bare ring the two hands cost the same. Round a spinning hole they do not. A wave that winds m times has m times the speed for its frequency, so the pair ±½ is split by exactly the drag of space ({{lowest_pair_split}}). In energy that is h/2 for every half turn that the dragged space makes ({{split_is_flips}}).</p>
</section>
<div class="fig"><div class="two"><div class="chart"><h4>The lowest pair as the ring is lowered</h4><div class="cap">Frequency, for the spin chosen above. Blue: spin ½. Orange: spin −½. Between them: the drag. Left end: the horizon</div><div id="c-pair"></div></div>
  <div class="chart"><h4 id="lev-h"></h4><div class="cap">Across: the spin of the wave. Up: its frequency. Without spin the two sides would match</div><div id="c-lev"></div></div></div><p class="cap2" id="pairsay"></p></div>
<section class="story"><p>Inside 2M the backward hand’s frequency, seen from far off, is below zero ({{backward_owes}}). It is the same debt as Penrose’s.</p></section>

<section class="story" id="vacuum">
  <h2>The flip lifts the vacuum</h2>
  <p>Take every wave off the ring. Half a quantum is left in each, and with the flip in the ring those halves add up to more ({{flip_lifts_the_vacuum}}). On a fine ring the difference is h/8 for every time light goes round in a unit of time ({{lift_is_an_eighth}}). It is the known difference between the Casimir energies of a circle with a sign and without one, here exact on the lattice.</p>
</section>
<div class="fig"><div class="controls"><label class="muted">cells N <input type="range" id="nsl" min="1" max="60" value="8"> <b id="nval"></b></label></div>
  <div class="two"><div class="chart"><h4>The frequencies of the ring</h4><div class="cap">Each dot is one wave. Blue: with the flip. Hollow: without</div><div id="c-vac"></div></div><div class="chart"><h4>Half a quantum in each</h4><div class="cap">Summed in the page, in units of ħc</div><div id="c-vackv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="lean">
  <h2>The statement in Lean</h2>
  <p>Kerr’s metric is the project’s own (<span class="mono">kerr M a r θ dt dr dθ dφ</span>). On the sheet of time and angle it splits as in {{kerr_killing_form}}, and the drag is read off there.</p>
</section>
<div class="card"><pre class="lean">__DRAG__</pre><pre class="lean">__SHAPEX__</pre><pre class="lean">__SHAPEY__</pre><pre class="lean">__EVERY__</pre><pre class="lean">__SHAPE__</pre><pre class="lean">__BOOSTS__</pre><pre class="lean">__SPIN__</pre></div>

<section class="story" id="weigh">
  <h2>How much is new</h2>
  <p><span class="tag t-k">Known</span> means in the textbooks. <span class="tag t-p">Proved</span> means in Lean on the standard axioms. The literature has not been searched for the joins.</p>
</section>
<div class="card" style="overflow-x:auto"><table class="n whole"><tr><th>Claim</th><th>Where it stands</th></tr>
<tr><td>The two speeds and the delay</td><td><span class="tag t-k">Known</span><span class="tag t-p">Proved</span> from Kerr’s metric ({{light_every_latitude}}, {{home_first}})</td></tr>
<tr><td>The two speeds are the shape</td><td><span class="tag t-p">Proved</span> {{light_is_the_shape}}. A few lines of algebra once both are written down. Its use is that the lattice’s variable is now something light does</td></tr>
<tr><td>The two speeds are two boosts</td><td><span class="tag t-k">Known</span> in its parts. <span class="tag t-p">Proved</span> as one statement: horizon, ergosphere, both orbits and the delay from one pair of rapidities, whose mean is the plaquette ({{two_boosts}}, {{mean_is_plaquette}})</td></tr>
<tr><td>A half spin changes sign in one lap</td><td><span class="tag t-k">Known</span><span class="tag t-p">Proved</span> {{turn_round}}</td></tr>
<tr><td>The quantum ring with the flip</td><td><span class="tag t-k">Known</span> as an oscillator. <span class="tag t-p">Proved</span> its energies in whole flips and its half spins ({{whole_flips}}, {{quanta_spin}}). That these are all its levels is textbook and not in Lean</td></tr>
<tr><td>The pair ±½ split by the drag</td><td><span class="tag t-p">Proved</span> for light on a ring of mirrors ({{lowest_pair_split}})</td></tr>
<tr><td>The quantum lattice inside the hole</td><td><span class="tag t-p">Proved</span> the lattice follows every periodic solution of this kind as ħ → 0, while its points stay in one copy of the table ({{einstein_limit_rate}}), and there is a spinning hole with a piece of its inside where that holds ({{kerr_hypotheses_met}}). <span class="tag t-o">Open</span> the step between: extending a piece of the hole’s inside to a periodic solution</td></tr>
<tr><td>What ħ does to the two speeds</td><td><span class="tag t-o">Open</span> a correction from the lattice would be a prediction; none is computed</td></tr></table></div>

<section class="story" id="open-s"><h2>The theorems on this page</h2></section>
<div class="card" style="overflow-x:auto"><table class="thm">__ROWS__</table></div>
'''

SCRIPT = N.STORY_JS + r'''
// the two rates of light round Kerr's hole, the split of the pair, the ring's half quanta (scripts/flipview.py)
let A = .9, T = 140, NC = 8, LAP = 250, clock = 0, last = 0;
const M = 1, H1 = a => { const k = Math.sqrt(M * M - a * a); return [M + k, M - k]; }, still = matchMedia('(prefers-reduced-motion: reduce)').matches;
// Kerr's metric on ∂_t, ∂_φ at the latitude th; the rates are the roots w of g_φφ w² + 2 g_tφ w + g_tt = 0, as complex numbers
const met = (a, r, th) => { const S = r * r + (a * Math.cos(th)) ** 2, s2 = Math.sin(th) ** 2; return [-(1 - 2 * M * r / S), -2 * M * r * a * s2 / S, s2 * (r * r + a * a + 2 * M * r * a * a * s2 / S)]; };
const roots = (a, r, th = Math.PI / 2) => { const [tt, tf, ff] = met(a, r, th), d = tf * tf - tt * ff, q = Math.sqrt(Math.abs(d)) / ff, m = -tf / ff; return d >= 0 ? {f: [m + q, 0], b: [m - q, 0], drag: m, out: true} : {f: [m, q], b: [m, -q], drag: m, out: false}; };
const RMAX = 8, HZ = 640;                                     // the slider: 0..HZ from RMAX to the outer horizon, then on to the inner one
const rOf = t => { const [p, m] = H1(A); return t <= HZ ? p + (RMAX - p) * (1 - t / HZ) ** 2 : p + (m - p) * (t - HZ) / (1000 - HZ); };
const tOf = r => { const [p] = H1(A); return HZ * (1 - Math.sqrt(Math.max(0, (r - p) / (RMAX - p)))); };
const SX = .42;
function drawTop(){ const W = 440, H = 400, cx = W / 2, cy = H / 2, R = r => 186 * Math.sqrt(r / RMAX), r = rOf(T), [p, m] = H1(A), w = roots(A, r), P = (rad, an) => [cx + rad * Math.cos(an), cy - rad * Math.sin(an)], c = (rad, o) => `<circle cx="${cx}" cy="${cy}" r="${rad.toFixed(1)}" ${o}/>`;
  let s = c(R(2 * M), 'fill="var(--s1)" fill-opacity=".07" stroke="var(--muted)" stroke-dasharray="4 5"') + c(R(p), `fill="#0a0c0f" fill-opacity="${w.out ? 1 : .3}" stroke="var(--ink)" stroke-width="1.6"`) + c(R(m), `fill="#0a0c0f" fill-opacity="${w.out ? 0 : 1}" stroke="${w.out ? 'none' : 'var(--ink)'}"`);
  s += c(R(r), `fill="none" stroke="${w.out ? 'var(--ink)' : '#d9a21b'}" stroke-width="${w.out ? 1.2 : 2.6}" stroke-opacity="${w.out ? .5 : 1}"`);
  if (w.out){ for (let k = 0; k < 12; k++){ const q = P(R(r), k * Math.PI / 6); s += `<circle cx="${q[0].toFixed(1)}" cy="${q[1].toFixed(1)}" r="2.2" fill="var(--muted)"/>`; }
    [[w.f[0], 'var(--s1)', 7], [w.b[0], 'var(--s2)', -7]].forEach(([v, col, off]) => { const rad = R(r) + off, an = Math.PI / 2 + v * clock, n = 26; let d = ''; for (let i = 0; i <= n; i++){ const q = P(rad, Math.PI / 2 + v * clock * i / n); d += (i ? 'L' : 'M') + q[0].toFixed(1) + ',' + q[1].toFixed(1); } const e = P(rad, an);
      s += `<path d="${d}" fill="none" stroke="${col}" stroke-width="3" stroke-opacity=".45"/><circle cx="${e[0].toFixed(1)}" cy="${e[1].toFixed(1)}" r="7" fill="${col}" stroke="var(--panel)" stroke-width="1.6"/>`; });
    const st = P(R(r), Math.PI / 2); s += `<line x1="${cx}" x2="${cx}" y1="${st[1] - 15}" y2="${st[1] + 15}" stroke="var(--ink)" stroke-width="1.4"/>`; }
  s += txt(cx + R(2 * M) * .71 + 6, cy + R(2 * M) * .71 + 14, 'r = 2M') + txt(cx, H - 6, w.out ? 'the spin is counterclockwise' : 'no light goes round here', 'text-anchor="middle"');
  svg('c-top', W, H, 'The ring round the hole, from above, with two flashes', s);
  $('top-h').textContent = w.out ? (Math.abs(r - p) < 1e-9 ? 'At the horizon' : `The ring at r = ${num(r, 2)} M`) : `Between the horizons, r = ${num(r, 2)} M`; }
function drawPlane(){ const [p, m] = H1(A), W = 480, H = 300, x1 = A / (2 * M * m) * 1.12, x0 = -.24, ym = Math.max(.16, ...Array.from({length: 60}, (_, i) => roots(A, p + (m - p) * (i + .5) / 60).f[1])) * 1.25, sc = Math.min((W - 40) / (x1 - x0), (H - 60) / (2 * ym)), sx = x => 24 + (x - x0) * sc, sy = y => H / 2 - 6 - y * sc, r = rOf(T), w = roots(A, r), Op = A / (2 * M * p), Om = A / (2 * M * m);
  let s = `<line x1="10" x2="${W - 10}" y1="${sy(0)}" y2="${sy(0)}" stroke="var(--line)" stroke-width="1.4"/><line x1="${sx(0)}" x2="${sx(0)}" y1="22" y2="${H - 34}" stroke="var(--line)"/>`;
  const up = [], dn = []; for (let i = 0; i <= 160; i++){ const q = roots(A, p + (m - p) * Math.min(.99999, Math.max(.00001, i / 160))); up.push(q.f); dn.push(q.b); }
  s += `<path d="${line(up, sx, sy)}" fill="none" stroke="#d9a21b" stroke-width="1.8"/><path d="${line(dn, sx, sy)}" fill="none" stroke="#d9a21b" stroke-width="1.8" stroke-dasharray="4 4"/>`;
  const F = []; for (let i = 0; i <= 200; i++) F.push(roots(A, rOf(HZ * i / 200))); const fm = Math.max(...F.map(q => q.f[0])); s += `<line x1="${sx(F[0].b[0])}" x2="${sx(Op)}" y1="${sy(0) + 4}" y2="${sy(0) + 4}" stroke="var(--s2)" stroke-width="2"/><line x1="${sx(F[0].f[0])}" x2="${sx(fm)}" y1="${sy(0) - 4}" y2="${sy(0) - 4}" stroke="var(--s1)" stroke-width="2"/>`;
  [[Op, 'outer horizon'], [Om, 'inner horizon']].forEach(([x, t]) => { s += `<line x1="${sx(x)}" x2="${sx(x)}" y1="${sy(0) - 9}" y2="${sy(0) + 9}" stroke="var(--ink)" stroke-width="1.6"/>` + txt(sx(x), H - 14, t, 'text-anchor="middle"') + `<line x1="${sx(x)}" x2="${sx(x)}" y1="${sy(0) + 12}" y2="${H - 28}" stroke="var(--line)" stroke-dasharray="2 4"/>`; });
  s += txt(sx(0), 15, 'standing still', 'text-anchor="middle"');
  [[w.f, 'var(--s1)', w.out ? 'with' : '−z̄'], [w.b, 'var(--s2)', w.out ? 'against' : '−z']].forEach(([q, col, t], i) => { s += `<circle cx="${sx(q[0]).toFixed(1)}" cy="${sy(q[1]).toFixed(1)}" r="8" fill="${col}" stroke="var(--panel)" stroke-width="2"/>` + txt(sx(q[0]), sy(q[1]) + (w.out ? (i ? 26 : -16) : (i ? 24 : -14)), t, 'text-anchor="middle" style="fill:var(--ink);font-weight:600"'); });
  svg('c-plane', W, H, 'The two speeds of light in the complex plane', s);
  const cplx = q => Math.abs(q[1]) < 5e-7 ? num(q[0], 4) : `${num(q[0], 4)} ${q[1] < 0 ? '−' : '+'} ${num(Math.abs(q[1]), 4)}i`, out2 = r > 2 * M + 1e-9;
  kv('c-kv', [[w.out ? 'with the spin' : 'one', cplx(w.f)], [w.out ? 'sent against it' : 'its mirror image', cplx(w.b)], ['the drag, half their sum', num(w.drag, 4)], w.out ? ['home first by', out2 ? `${num(8 * Math.PI * M * A / (r - 2 * M), 2)} M` : 'both go the same way'] : ['the shape z', cplx([-w.f[0], Math.abs(w.f[1])])]]);
  $('say').textContent = !w.out ? 'Time has become a direction in space here. The sheet of time and angle has a shape z, and the two speeds are −z and −z̄.' : out2 ? 'The two flashes part. The one sent against the spin is the slower.' : r > p + 1e-6 ? 'Space is dragged so hard that both flashes go the same way.' : 'The two speeds are one: the speed at which the horizon turns.'; }
function drawPair(){ const [p] = H1(A), W = 480, H = 280, hi = .5 * Math.max(...Array.from({length: 200}, (_, i) => roots(A, p + (RMAX - p) * i / 199).f[0])) * 1.12, lo = -.5 * A / (2 * M * p) * 1.15, sx = r => 46 + (W - 62) * Math.sqrt((r - p) / (RMAX - p)), sy = v => 16 + (H - 50) * (hi - v) / (hi - lo), up = [], dn = [];
  for (let i = 0; i <= 200; i++){ const r = p + (RMAX - p) * (i / 200) ** 2, q = roots(A, r); up.push([r, .5 * q.f[0]]); dn.push([r, -.5 * q.b[0]]); }
  let s = `<path d="${line(up, sx, sy)}${line(dn.slice().reverse(), sx, sy).replace('M', 'L')}Z" fill="#d9a21b" fill-opacity=".16"/><line x1="46" x2="${W - 14}" y1="${sy(0)}" y2="${sy(0)}" stroke="var(--muted)"/>` + txt(40, sy(0) + 4, '0', 'text-anchor="end"');
  s += `<path d="${line(up, sx, sy)}" fill="none" stroke="var(--s1)" stroke-width="2.6"/><path d="${line(dn, sx, sy)}" fill="none" stroke="var(--s2)" stroke-width="2.6"/>`;
  s += `<line x1="${sx(2 * M)}" x2="${sx(2 * M)}" y1="16" y2="${H - 34}" stroke="var(--muted)" stroke-dasharray="4 5"/>` + txt(sx(2 * M), H - 16, 'r = 2M', 'text-anchor="middle"') + txt(46, H - 16, 'horizon') + txt(W - 14, H - 16, `${RMAX} M`, 'text-anchor="end"');
  const r = rOf(T); if (T <= HZ){ const q = roots(A, r); s += `<line x1="${sx(r)}" x2="${sx(r)}" y1="${sy(.5 * q.f[0])}" y2="${sy(-.5 * q.b[0])}" stroke="#d9a21b" stroke-width="3"/><circle cx="${sx(r)}" cy="${sy(.5 * q.f[0])}" r="6" fill="var(--s1)" stroke="var(--panel)" stroke-width="1.6"/><circle cx="${sx(r)}" cy="${sy(-.5 * q.b[0])}" r="6" fill="var(--s2)" stroke="var(--panel)" stroke-width="1.6"/>`; }
  svg('c-pair', W, H, 'The frequencies of the two hands as the ring is lowered', s);
  const rr = T <= HZ ? r : p, q = roots(A, rr), mm = [.5, 1.5, 2.5], W2 = 460, top = Math.max(2.5 * q.f[0], -2.5 * q.b[0], .1) * 1.14, bot = Math.min(0, -2.5 * q.b[0]) * 1.14, X = m => W2 / 2 + (W2 / 2 - 34) * m / 2.8, Y = v => 18 + (H - 58) * (top - v) / (top - bot); let u = `<line x1="16" x2="${W2 - 16}" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--muted)"/>`;
  mm.forEach((m, i) => [[m, m * q.f[0], 'var(--s1)'], [-m, -m * q.b[0], 'var(--s2)']].forEach(([mu, v, col]) => { const x = X(mu); u += `<line x1="${x - 24}" x2="${x + 24}" y1="${Y(v)}" y2="${Y(v)}" stroke="${col}" stroke-width="${i ? 3 : 5}" stroke-linecap="round"/><line x1="${x}" x2="${x}" y1="${Y(0)}" y2="${Y(v)}" stroke="${col}" stroke-opacity=".25"/>` + txt(x, H - 14, (mu < 0 ? '−' : '') + ['½', '3⁄2', '5⁄2'][i], 'text-anchor="middle"'); }));
  svg('c-lev', W2, H, 'The frequencies of the waves by their spin at this radius', u); $('lev-h').textContent = `The first six waves, ${rr > p + 1e-6 ? `at r = ${num(rr, 2)} M` : 'at the horizon'}`;
  $('pairsay').textContent = `At this radius the pair ±½ is split by ${num(.5 * q.f[0] + .5 * q.b[0], 4)}, and the drag is ${num(q.drag, 4)}. The dragged space makes a half turn in ${num(Math.PI / q.drag, 1)} M of time, and each is worth h/2.`; }
// light's own orbits, r (r − 3M)² = 4 a² M, and the two rapidities
const orbits = a => [-a, a].map(x => 2 * M * (1 + Math.cos(2 / 3 * Math.acos(x / M))));
const raps = (a, r) => [Math.asinh(a / r), Math.asinh(Math.sqrt(Math.max(0, r * r - 2 * M * r + a * a) / (2 * M * r)))];
function drawBoosts(){ const [p] = H1(A), W = 480, H = 300, r = Math.max(p, rOf(T)), [oi, oo] = orbits(A), P = Array.from({length: 241}, (_, i) => p + (RMAX - p) * (i / 240) ** 2), F = P.map(x => [x, roots(A, x).f[0]]), B = P.map(x => [x, roots(A, x).b[0]]), hi = Math.max(...F.map(q => q[1])) * 1.16, lo = Math.min(...B.map(q => q[1])) * 1.5, sx = x => 40 + (W - 56) * Math.sqrt((x - p) / (RMAX - p)), sy = v => 14 + (H - 50) * (hi - v) / (hi - lo);
  let s = `<line x1="40" x2="${W - 16}" y1="${sy(0)}" y2="${sy(0)}" stroke="var(--muted)"/>` + txt(34, sy(0) + 4, '0', 'text-anchor="end"') + `<path d="${line(F, sx, sy)}" fill="none" stroke="var(--s1)" stroke-width="2.6"/><path d="${line(B, sx, sy)}" fill="none" stroke="var(--s2)" stroke-width="2.6"/>`;
  s += `<line x1="${sx(2 * M)}" x2="${sx(2 * M)}" y1="14" y2="${H - 34}" stroke="var(--muted)" stroke-dasharray="4 5"/>` + txt(sx(2 * M), H - 16, 'ergosphere, 2M', 'text-anchor="middle"') + txt(28, H - 16, 'horizon') + txt(W - 14, H - 16, `${RMAX} M`, 'text-anchor="end"');
  [[oi, roots(A, oi).f[0], 'var(--s1)', 'inner orbit', -13], [oo, roots(A, oo).b[0], 'var(--s2)', 'outer orbit', 22]].forEach(([x, v, c, t, dy]) => { s += `<circle cx="${sx(x)}" cy="${sy(v)}" r="6.5" fill="${c}" stroke="var(--ink)" stroke-width="1.8"/>` + txt(sx(x) + 4, sy(v) + dy, `${t}, ${num(x, 2)} M`, 'style="fill:var(--ink);font-weight:600"'); });
  if (T <= HZ){ const q = roots(A, r); s += `<line x1="${sx(r)}" x2="${sx(r)}" y1="${sy(q.f[0])}" y2="${sy(q.b[0])}" stroke="#d9a21b" stroke-width="1.6"/>`; } svg('c-peaks', W, H, 'The two speeds against the radius, with light’s two orbits at their peaks', s);
  const [e, z] = raps(A, r), psi = Math.asin(Math.tanh(e)), W2 = 460, X = v => W2 / 2 + (W2 / 2 - 30) * Math.max(-1, Math.min(1, v / 2.4)), y0 = 62; let u = `<line x1="20" x2="${W2 - 20}" y1="${y0}" y2="${y0}" stroke="var(--line)" stroke-width="2"/><line x1="${X(0)}" x2="${X(0)}" y1="${y0 - 12}" y2="${y0 + 12}" stroke="var(--muted)"/>` + txt(X(0), y0 + 28, 'at rest', 'text-anchor="middle"');
  u += `<line x1="${X(e - z)}" x2="${X(e)}" y1="${y0}" y2="${y0}" stroke="var(--s2)" stroke-width="5"/><line x1="${X(e)}" x2="${X(e + z)}" y1="${y0}" y2="${y0}" stroke="var(--s1)" stroke-width="5"/><circle cx="${X(e - z)}" cy="${y0}" r="7" fill="var(--s2)"/><circle cx="${X(e + z)}" cy="${y0}" r="7" fill="var(--s1)"/><circle cx="${X(e)}" cy="${y0}" r="7" fill="#d9a21b" stroke="var(--panel)" stroke-width="2"/>`;
  u += txt(X(e), y0 - 16, 'η', 'text-anchor="middle" style="fill:var(--ink);font-weight:600"') + (z > .35 ? txt(X(e - z), y0 - 16, 'η − ζ', 'text-anchor="middle"') + txt(X(e + z), y0 - 16, 'η + ζ', 'text-anchor="middle"') : '');
  const cx = 130, cy = 210, R = 74, px = cx + R * Math.cos(psi), py = cy - R * Math.sin(psi); u += `<circle cx="${cx}" cy="${cy}" r="${R}" fill="none" stroke="var(--line)" stroke-width="1.6"/><line x1="${cx}" x2="${cx + R + 14}" y1="${cy}" y2="${cy}" stroke="var(--muted)"/><path d="M${cx + 26},${cy}A26,26 0 0 0 ${cx + 26 * Math.cos(psi)},${cy - 26 * Math.sin(psi)}" fill="none" stroke="#d9a21b" stroke-width="3"/><line x1="${cx}" y1="${cy}" x2="${px}" y2="${py}" stroke="#d9a21b" stroke-width="3.4"/><circle cx="${px}" cy="${py}" r="6" fill="#d9a21b"/>` + txt(cx + 34, cy - 10, 'ψ', 'style="fill:var(--ink);font-weight:600"');
  const row = (k, a, b) => txt(236, 156 + 22 * k, a) + txt(446, 156 + 22 * k, b, 'text-anchor="end" style="fill:var(--ink);font-weight:600"'); u += row(0, 'η, from the spin', num(e, 4)) + row(1, 'ζ, from light', num(z, 4)) + row(2, 'rim speed, forward', num(Math.tanh(e + z), 4)) + row(3, 'rim speed, backward', num(Math.tanh(e - z), 4)) + row(4, 'the plaquette’s angle ψ', num(psi * 180 / Math.PI, 2) + '°'); svg('c-dial', W2, 296, 'The two rapidities and the plaquette', u);
  $('boostsay').textContent = T > HZ ? 'Between the horizons light no longer goes round; the panels show the horizon.' : Math.abs(r - oi) < .02 ? 'Here the forward flash needs no mirrors: this is light’s inner orbit.' : Math.abs(r - oo) < .04 ? 'Here the backward flash needs no mirrors: this is light’s outer orbit.' : r < p + 1e-6 ? 'At the horizon ζ is 0: both flashes go at the speed of the spin.' : `At this radius far-off time slips by ${r > 2 * M + 1e-6 ? num(4 * Math.PI * A * M / (r - 2 * M), 2) + ' M for each lap.' : 'no fixed amount: nothing can stand still here.'}`; }
function drawHole(){ $('aval').textContent = num(A, 3); const r = rOf(T); drawTop(); drawPlane(); drawPair(); drawBoosts(); const [oi, oo] = orbits(A), S = [['far out', 0], ['outer orbit', tOf(oo)], ['r = 2M', tOf(2 * M)], ['inner orbit', tOf(oi)], ['horizon', HZ], ['inside', 820]].sort((x, y) => x[1] - y[1]); $('stops').innerHTML = S.map(([t, v]) => `<button class="btn sm${Math.abs(v - T) < 1.5 ? ' on' : ''}" data-t="${v}">${t}</button>`).join(' '); $('stops').querySelectorAll('[data-t]').forEach(b => b.onclick = () => { T = +b.dataset.t; $('fall').value = T; clock = 0; drawHole(); }); }
$('fall').oninput = e => { T = +e.target.value; clock = still ? 6 : 0; drawHole(); }; $('spin').oninput = e => { A = +e.target.value / 1000; clock = still ? 6 : 0; drawHole(); };
function tick(now){ const dt = Math.min(60, now - last); last = now; const r = rOf(T), w = roots(A, r); if (w.out && !document.hidden){ clock += dt * .0065; if (Math.max(Math.abs(w.f[0]), Math.abs(w.b[0])) * clock > 2 * Math.PI) clock = 0; drawTop(); } requestAnimationFrame(tick); }

// ---------- one lap ----------
function drawLap(){ const W = 440, H = 330, cx = W / 2, cy = H / 2, R = 116, g = LAP * Math.PI / 180, at = an => [cx + R * Math.sin(an), cy - R * Math.cos(an)], arr = (an, o, L = 30) => { const [x, y] = at(an), t = an / 2, dx = Math.sin(t), dy = -Math.cos(t), x1 = x - dx * L / 2, y1 = y - dy * L / 2, x2 = x + dx * L / 2, y2 = y + dy * L / 2, h = 8; return `<g ${o}><line x1="${x1.toFixed(1)}" y1="${y1.toFixed(1)}" x2="${x2.toFixed(1)}" y2="${y2.toFixed(1)}"/><path d="M${x2.toFixed(1)},${y2.toFixed(1)}l${(-dx * h - dy * h * .6).toFixed(1)},${(-dy * h + dx * h * .6).toFixed(1)}M${x2.toFixed(1)},${y2.toFixed(1)}l${(-dx * h + dy * h * .6).toFixed(1)},${(-dy * h - dx * h * .6).toFixed(1)}"/></g>`; };
  let s = `<circle cx="${cx}" cy="${cy}" r="${R}" fill="none" stroke="var(--line)" stroke-width="2"/>`; for (let d = 0; d < LAP; d += 24) s += arr(d * Math.PI / 180, `stroke="${d < 360 ? 'var(--s1)' : 'var(--s2)'}" stroke-opacity=".38" stroke-width="1.8" fill="none"`);
  s += arr(0, 'stroke="var(--muted)" stroke-width="4" fill="none"', 40) + arr(g, 'stroke="var(--ink)" stroke-width="4.4" fill="none"', 46); svg('c-lap', W, H, 'An arrow carried round a ring, turning half as fast as it travels', s);
  const laps = LAP / 360, whole = Math.abs(laps - Math.round(laps)) < 1e-9; $('lap-h').textContent = LAP === 360 ? 'One lap: upside down' : LAP === 720 ? 'Two laps: right again' : `${num(laps, 2)} laps`;
  kv('c-lapkv', [['laps', num(laps, 2)], ['the arrow has turned by', num(LAP / 2, 0) + '°'], ['the sign', whole ? (Math.round(laps) % 2 ? '−1, the flip' : '+1') : 'on the way'], ['the spin J', '½'], ['2πJ for each lap', num(Math.PI, 4) + ' = h/2'], ['so far', `${num(laps, 2)} × h/2`]]); }
$('lap').oninput = e => { LAP = +e.target.value; if (Math.abs(LAP - 360) < 5) LAP = 360; drawLap(); }; $('lapgo').onclick = () => { if (still){ LAP = LAP === 360 ? 720 : 360; $('lap').value = LAP; drawLap(); return; } LAP = 0; const go = () => { LAP = Math.min(720, LAP + 2.4); if (Math.abs(LAP - 720) < 1e-6) LAP = 720; $('lap').value = LAP; drawLap(); if (LAP < 720) requestAnimationFrame(go); }; go(); };

// ---------- the half quanta ----------
const freqs = (n, s) => Array.from({length: n}, (_, k) => 2 * Math.sin((2 * k + s) * Math.PI / (2 * n))), half = f => f.reduce((a, b) => a + b, 0) / 2;
function drawVac(){ const W = 480, H = 230, a = freqs(NC, 1), b = freqs(NC, 0), sx = x => 40 + (W - 60) * x, sy = v => H - 30 - (H - 56) * v / 2; let s = `<line x1="40" x2="${W - 20}" y1="${sy(0)}" y2="${sy(0)}" stroke="var(--muted)"/>` + txt(34, sy(2) + 4, '2c', 'text-anchor="end"') + txt(34, sy(0) + 4, '0', 'text-anchor="end"') + txt(W / 2, H - 8, 'the wave, by its angle from cell to cell: 0 to 2π', 'text-anchor="middle"');
  const cur = Array.from({length: 101}, (_, i) => [i / 100, 2 * Math.sin(Math.PI * i / 100)]); s += `<path d="${line(cur, sx, sy)}" fill="none" stroke="var(--line)" stroke-width="1.6"/>`; const rr = NC > 30 ? 3 : 5;
  b.forEach((v, k) => s += `<circle cx="${sx(k / NC).toFixed(1)}" cy="${sy(v).toFixed(1)}" r="${rr}" fill="var(--panel)" stroke="var(--muted)" stroke-width="1.6"/>`); a.forEach((v, k) => s += `<circle cx="${sx((2 * k + 1) / (2 * NC)).toFixed(1)}" cy="${sy(v).toFixed(1)}" r="${rr}" fill="var(--s1)"/>`);
  svg('c-vac', W, H, 'The frequencies of the ring with the flip and without', s); const d = half(a) - half(b); $('nval').textContent = NC;
  kv('c-vackv', [['with the flip', num(half(a), 5)], ['without', num(half(b), 5)], ['the flip adds', num(d, 6)], ['the theorem: tan(π/4N)', num(Math.tan(Math.PI / (4 * NC)), 6)], ['times N', num(d * NC, 6)], ['h/8, with ħ = 1', num(Math.PI / 4, 6)]]);
  let ok = true; for (let n = 1; n <= 60; n++) ok = ok && Math.abs(half(freqs(n, 1)) - half(freqs(n, 0)) - Math.tan(Math.PI / (4 * n))) < 1e-9 && Math.abs(half(freqs(n, 1)) - 1 / Math.sin(Math.PI / (2 * n))) < 1e-8; $('c-vac').dataset.ok = ok; }
$('nsl').oninput = e => { NC = +e.target.value; drawVac(); };

clock = still ? 6 : 0; drawHole(); drawLap(); drawVac(); if (!still) requestAnimationFrame(t => { last = t; tick(t); });
// the page's own check: the roots of the metric against the formulas of the theorems, at every latitude, inside and outside
(() => { let ok = true, n = 0, worst = 0; const near = (x, y) => { const e = Math.abs(x - y); worst = Math.max(worst, e); ok = ok && e < 1e-9; n++; };
  for (const a of [.3, .7, .95]) for (const th of [.4, 1, Math.PI / 2, 2.3]) for (const r of [.4, .9, 1.2, 1.6, 2, 2.6, 5]){ const S = r * r + (a * Math.cos(th)) ** 2, De = r * r - 2 * r + a * a, B = S * (r * r + a * a) + 2 * r * (a * Math.sin(th)) ** 2, dr = 2 * r * a / B, y = S * Math.sqrt(Math.abs(De)) / (B * Math.sin(th)), w = roots(a, r, th); ok = ok && w.out === (De >= 0); near(w.drag, dr); if (De >= 0){ near(w.f[0], dr + y); near(w.b[0], dr - y); } else { near(w.f[0], dr); near(w.f[1], y); near(w.b[1], -y); } }
  for (const a of [.3, .7, .95]) for (const r of [2.2, 3, 6]){ const w = roots(a, r); near(-2 * Math.PI / w.b[0] - 2 * Math.PI / w.f[0], 8 * Math.PI * a / (r - 2)); } for (const a of [.3, .7, .95]) for (const r of [2.2, 3, 6]){ const w = roots(a, r), [e, z] = raps(a, r), rho = Math.hypot(r, a); near(rho * w.f[0], Math.tanh(e + z)); near(rho * w.b[0], Math.tanh(e - z)); near(Math.sin(Math.atan2(a, r)), Math.tanh(e)); }
  for (const a of [.3, .7, .95]){ const [oi, oo] = orbits(a), h = 1e-5, d = (r, k) => (roots(a, r + h)[k][0] - roots(a, r - h)[k][0]) / (2 * h); ok = ok && Math.abs(d(oi, 'f')) < 1e-7 && Math.abs(d(oo, 'b')) < 1e-7; n += 2; } $('c-plane').dataset.ok = ok; $('c-plane').dataset.checked = n; })();
'''


def main():
    import glob, os, re
    el = [f for f in glob.glob(N.P('Vendor/Whole/Dec30/EinsteinLimit/*.lean')) if re.search(r'^theorem einstein_limit_rate\b', open(f, encoding='utf-8').read(), re.M)]
    cited = [(f.replace('__EL__', os.path.basename(el[0])[:-5]), n) for f, n in CITED]
    K, R, H = N.path_of(GL + 'KerrTorus'), N.path_of(SG + 'MirrorRing'), N.path_of(SG + 'Hands')
    code = {'__DRAG__': N.block(K, 'def drag'), '__SHAPEX__': N.block(K, 'def torusX'), '__SHAPEY__': N.block(K, 'def torusY'), '__EVERY__': N.statement(R, 'theorem light_every_latitude'),
            '__SHAPE__': N.statement(R, 'theorem light_is_the_shape'), '__SPIN__': N.statement(H, 'theorem quanta_spin'), '__BOOSTS__': N.statement(N.path_of(SG + 'TwoBoosts'), 'theorem two_boosts')}
    N.build('flip', 'The flip and the two hands of light', cited, BODY, SCRIPT,
            [('ring', 'Two speeds'), ('boosts', 'Relativity'), ('lap', 'One lap'), ('split', 'The split'), ('vacuum', 'The vacuum'), ('lean', 'In Lean'), ('weigh', 'How much is new'), ('open-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
