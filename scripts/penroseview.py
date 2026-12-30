#!/usr/bin/env python3
"""scripts/penroseview.py — write dag/viewer/penrose.html: eight ideas of Roger Penrose, and what the tree proves about each.

Tom 2026-12-28: "yeah a penrose one as well". Focusing, the energy of a spinning hole, the sky of a moving observer, the impossible figures, the
tilings, cyclic cosmology, the collapse of the wavefunction, and twistors. Each says whether it is a theorem of his, a reading, or a hypothesis. The
frame, the reading of the Lean and the check of the axioms are scripts/notepage.py. Run from the repo root with /usr/bin/python3; `--axioms` asks Lean
again."""
import notepage as N
from dec25view import need

W = N.W
FO, PP, SK, FI, TI, AE, CO = (W + x for x in ('Dec25/PenroseFocusing/Focusing.lean', 'Dec24/PenroseProcess/PenroseProcess.lean', 'Dec25/PenroseSky/Sky.lean', 'Dec25/PenroseFigures/ImpossibleStaircase.lean', 'Dec25/PenroseTiles/PenroseTiles.lean',
                                              'Dec25/AeonCurve/Length.lean', 'Dec25/PenroseCollapse/Collapse.lean'))
CITED = [('Dec25/PenroseFocusing/Focusing', ['penrose_focusing', 'twist_never_focuses', 'odd_always_focuses', 'trapped_iff', 'exists_trapped_iff', 'band_iff_no_trapped']),
         ('Dec24/PenroseProcess/PenroseProcess', ['kerr_dt_ergoregion', 'split_neg_iff', 'escape_le', 'christodoulou', 'extractable_le', 'extractable_extremal', 'area_grows_iff', 'penrose_step']),
         ('Dec25/PenroseSky/Sky', ['sky_moebius', 'ball_stays_round', 'boost_sky']),
         ('Dec25/PenroseFigures/ImpossibleStaircase', ['possible_iff', 'same_class_iff', 'tribar', 'staircase', 'kerr_impossible', 'full_spin_possible', 'print_gallery']),
         ('Dec25/PenroseTiles/PenroseTiles', ['inflate_eigen', 'no_periodic', 'loop_penrose']),
         ('Dec25/AeonCurve/Epochs', ['crossover_universe', 'dust_iff']), ('Dec25/AeonCurve/Length', ['aeon_length']), ('Dec25/AeonCurve/Crossover', ['epochPoint_crossover']),
         ('Dec25/PenroseCollapse/Collapse', ['two_places', 'energy_pos', 'energy_triangle', 'below_rest_energy']),
         ('Dec25/PenroseTwistor/KerrTwistor', ['kerr_theorem', 'complex_distance', 'kerr_dt_eq_re']), ('Dec25/PositiveGeometry/PenroseLightCone', ['share_ray_iff']),
         ('Dec30/TwinLink/ThinRhomb', ['thick_angles', 'thin_angles', 'areas_ratio', 'inflated_area', 'diagonals_unit', 'thin_rhomb_144']), ('Dec30/TwinLink/PentagramTurn', ['turns_eleven'])]

BODY = r'''
<style>#tile svg{border-radius:8px}</style>
<section>
  <h2>Eight ideas</h2>
  <p class="lede">Roger Penrose shared the Nobel prize in 2020 for showing that black holes are bound to form. He also drew staircases that cannot exist, found two tiles that cover the plane without ever repeating, and has proposed that the universe goes through one aeon after another. The tree has theorems about eight of his ideas. Some are his own theorems, proved again
  in Lean. Some take one of his hypotheses and prove what follows from it.</p>
  <p class="not"><b>Two of these are hypotheses about nature, and nothing here says they are true:</b> that gravity collapses the wavefunction, and that our universe followed an earlier one. His singularity theorem as a whole is not in the tree either. Its central step is.</p>
</section>

<section id="foc-s">
  <h2>Light that starts to converge must focus</h2>
  <p class="lede">This is the step at the heart of the 1965 paper. Follow a thin bundle of light rays. Gravity as we know it only pulls light together. So if the rays are converging at the start, at a rate θ, they meet within the distance 2/|θ| ({{penrose_focusing}}). The equation for the bundle, Raychaudhuri's, enters as a hypothesis.</p>
  <p class="lede">Rotation is the one way out. If the rays twist around each other, however slowly, they miss. The Lean proves this in empty space ({{twist_never_focuses}}). In an odd number of space dimensions a rotation always leaves an axis alone, and along it the rays do focus ({{odd_always_focuses}}).</p>
  <div class="controls"><label for="fc">converging</label> <input id="fc" type="range" min="0.05" max="1" step="0.01" value="0.5"> <label for="fw">twist</label> <input id="fw" type="range" min="0" max="0.5" step="0.01" value="0"> <label for="fr">matter</label> <input id="fr" type="range" min="0" max="1" step="0.02" value="0"></div>
  <div class="two"><div class="chart"><h4>The width of the bundle</h4><div class="cap">Dashed: Penrose's bound</div><div id="foc"></div></div><div class="card" id="focf"></div></div>
  <p class="lede">A surface from which light converges both inward and outward is called trapped. For the spinning black hole, light is trapped exactly between its two horizons ({{trapped_iff}}), and a hole with spin a and mass M traps light somewhere exactly when a &lt; M ({{exists_trapped_iff}}).</p>
</section>

<section id="mine-s">
  <h2>Mining a black hole</h2>
  <p class="lede">Outside the horizon of a spinning hole there is a region where nothing can stand still ({{kerr_dt_ergoregion}}). Penrose noticed in 1969 that a body which falls into it can break in two so that one piece has negative energy ({{split_neg_iff}}). That piece falls in, and the other comes out with more energy than went in, in the split the Lean treats, a body from rest far away that breaks into two rays of light at its turning point, up to 21 per cent more ({{escape_le}}). The hole pays
  with its spin.</p>
  <p class="lede">There is a limit. The area of the horizon can never shrink, and that ties the mass the hole loses to the spin it loses ({{area_grows_iff}}, {{penrose_step}}). The mass splits into a part that cannot be touched and a part that is rotation ({{christodoulou}}). At most 1 − 1/√2 of it, 29 per cent, can be taken out ({{extractable_le}}), and a hole at full spin gives that much
  ({{extractable_extremal}}).</p>
  <div class="controls"><label for="ma">spin a/M</label> <input id="ma" type="range" min="0" max="1" step="0.005" value="0.9"> <span id="mav" class="mono"></span></div>
  <div class="two"><div class="chart"><div id="hole"></div><div class="key"><span><svg viewBox="0 0 12 12"><circle cx="6" cy="6" r="5.5" fill="#08090b" stroke="var(--muted)"/></svg>inside the horizon</span><span><svg viewBox="0 0 12 12"><circle cx="6" cy="6" r="6" fill="var(--s2)" fill-opacity=".45"/></svg>nothing can stand still</span></div></div><div class="card" id="holef"></div></div>
</section>

<section id="sky-s">
  <h2>A moving ball still looks round</h2>
  <p class="lede">Moving bodies are shortened in the direction of motion, so a fast ball should look like an ellipse. In 1959 Penrose showed that it does not. When an observer sets off, the stars shift towards the point ahead, and the shift is a Möbius map of the sphere of the sky ({{sky_moebius}}). Such maps take circles to circles, so a round outline stays round ({{ball_stays_round}}).
  Towards a point ahead, the map is a plain zoom ({{boost_sky}}).</p>
  <div class="controls"><label for="sv">speed</label> <input id="sv" type="range" min="0" max="0.99" step="0.005" value="0.6"> <span id="svv" class="mono"></span></div>
  <div class="two"><div class="chart"><div class="cap">The whole sky, with the direction of motion in the middle and the point behind on the rim</div><div id="sky"></div></div><div class="card" id="skyf"></div></div>
</section>

<section id="imp-s">
  <h2>Impossible figures</h2>
  <p class="lede">Every corner of the tribar looks right. The trouble is only in going round. At each joint the drawing says how much farther away the next bar is, as a ratio. The bars make a real object exactly when the ratios multiply to 1 all the way round ({{possible_iff}}), and that one product is all there is to know: two figures with the same product differ only in how far away one
  imagines the pieces ({{same_class_iff}}). A tribar with one joint out of step is impossible ({{tribar}}), and so is a closed staircase that rises at every step ({{staircase}}). Penrose wrote this up in 1991 as a lesson in cohomology.</p>
  <div class="controls"><label>joint 1 <input id="j1" type="range" min="0.6" max="1.6" step="0.01" value="1"></label> <label>joint 2 <input id="j2" type="range" min="0.6" max="1.6" step="0.01" value="1"></label> <label>joint 3 <input id="j3" type="range" min="0.6" max="1.6" step="0.01" value="1.3"></label></div>
  <div class="two"><div class="chart"><div id="tri"></div></div><div class="card" id="trif"></div></div>
  <p class="lede"><b>A hole draws one too.</b> Light leaving a spinning black hole winds round it and grows, by the same factor on each turn. Call one turn a closed loop, and it is Penrose's staircase, at every spin below the maximum ({{kerr_impossible}}). At full spin, where the hole has temperature zero, it closes ({{full_spin_possible}}). Escher's <i>Print Gallery</i> is a picture that contains
  itself 256 times smaller after each turn. That factor belongs to a hole at three quarters of full spin ({{print_gallery}}). This is a remark about two formulas. Nobody claims that Escher drew a black hole.</p>
</section>

<section id="til-s">
  <h2>Tiles that never repeat</h2>
  <p class="lede">Penrose's two rhombs can each be cut into smaller copies of both. A thick one gives two thick and one thin, a thin one gives one of each. The number of tiles grows by φ² at every step, and there are φ thick ones to each thin one ({{inflate_eigen}}), with φ the golden ratio. Since φ is not a fraction, a pattern that repeats could not keep these proportions
  ({{no_periodic}}).</p>
  <div class="controls"><label for="tn">cut again</label> <input id="tn" type="range" min="0" max="6" step="1" value="4"> <span id="tnv" class="mono"></span></div>
  <div class="two"><div class="chart"><div id="tile"></div></div><div class="card" id="tilef"></div></div>
  <p class="lede">The Lean began with the counts. Now it has the two shapes as well. The thick rhomb has the angles 72° and 108° ({{thick_angles}}), the thin one 144° and 36° ({{thin_angles}}). Their areas are as φ to 1 ({{areas_ratio}}), and a patch of any tiles grows in area by φ² at each step, so the counts are those of a true enlargement by φ ({{inflated_area}}). The tiling as a set of shapes in the plane is still not in the tree.</p>
  <p class="lede"><b>The rhombs and E₈.</b> Take the diagonal that starts at the 72° corner of the thick rhomb, and the one that starts at the 144° corner of the thin. Their lengths are φ and 1/φ, and multiply to 1 ({{diagonals_unit}}). Now go one step along a side first, and then along the diagonal. The squared lengths are 1 + 2φ² and 1 + 2/φ², and they multiply to 11 ({{turns_eleven}}). In four dimensions there are twelve such steps of each kind, and they build the 17,280 points of a shell of E₈ ({{thin_rhomb_144}}). That shell is drawn on <a href="dec30.html#seed-s">the page for 30 December</a>.</p>
  <p class="lede">His spin networks are there through the number they give to a closed line: 2j + 1 up to a sign, for a line of spin j ({{loop_penrose}}).</p>
</section>

<section id="ccc-s">
  <h2>One aeon after another</h2>
  <p class="lede">In Penrose's cyclic cosmology the far future of one universe is the big bang of the next. When all mass has faded away nothing is left to measure size, and an infinitely large, cold universe is the same as an infinitely small, hot one. In formulas, the scale factor a of one aeon turns into −1/a in the next.</p>
  <p class="lede">For a universe with radiation and a cosmological constant this works. In suitable units −1/a solves Einstein's equations with the same constants ({{crossover_universe}}). Any amount of ordinary matter spoils it ({{dust_iff}}), which is why Penrose needs mass to fade out. In conformal time an aeon has a finite length, and size 1 is reached halfway ({{aeon_length}}).</p>
  <div class="controls"><label for="ck">curvature</label> <input id="ck" type="range" min="-3" max="1.9" step="0.05" value="0"> <span id="ckv" class="mono"></span> <label for="cm">matter</label> <input id="cm" type="range" min="0" max="3" step="0.05" value="0"> <span id="cmv" class="mono"></span></div>
  <div class="two"><div class="chart"><h4>Two aeons in conformal time</h4><div class="cap">Up: size, from 0 to infinity on a squeezed scale. Dashed: −1/a, continued into the next aeon</div><div id="ccc"></div></div><div class="card" id="cccf"></div></div>
  <p class="lede">The equation for a is also the equation of an elliptic curve, and the passage from one aeon to the next is the addition of a point of order two, the big bang ({{epochPoint_crossover}}). That is a fact about the equation. It is not evidence for the cosmology.</p>
</section>

<section id="col-s">
  <h2>Gravity and the wavefunction</h2>
  <p class="lede">A body in two places at once would make two different gravitational fields. Penrose proposes that nature cannot sustain this, and that the superposition decays after about ħ/E, where E is the gravitational energy of the difference between the two arrangements of mass. Lajos Diósi had a similar idea. The Lean takes E as defined and proves things about it. For one body at two places a distance d
  apart there is a formula ({{two_places}}). E is positive for any two different arrangements ({{energy_pos}}). Its square root is a distance between them, with a triangle inequality ({{energy_triangle}}). And for any body larger than its own black hole, E is less than its rest energy ({{below_rest_energy}}).</p>
  <div class="controls"><label for="cr">radius of a grain</label> <input id="cr" type="range" min="-9" max="0" step="0.05" value="-6"> <span id="crv" class="mono"></span></div>
  <div class="two"><div class="chart"><h4>How long Penrose's rule gives it</h4><div class="cap">A grain of rock, displaced by its own radius</div><div id="col"></div></div><div class="card" id="colf"></div></div>
  <p class="lede">That collapse happens at all is a hypothesis. An experiment under the Gran Sasso in 2020 excluded the simplest version of Diósi's model.</p>
</section>

<section id="twi-s">
  <h2>Twistors</h2>
  <p class="lede">Penrose's most far-reaching idea is to take light rays as the basic things and points as made of them. A point is the set of rays through it, and two points can be joined by light exactly when they share a ray ({{share_ray_iff}}). In this language the spinning black hole is simple. Any well-behaved function of rays, set to zero, gives a family of light rays that does not shear
  ({{kerr_theorem}}). For the hole the function is a quadric, and its discriminant is a perfect square: the hole is a point mass seen from a complex distance, r − ia cos θ ({{complex_distance}}). Put that distance into the formula for a hole at rest, take the real part, and the time component of the spinning hole's metric comes out ({{kerr_dt_eq_re}}).</p>
  <p class="lede">The project meets this quadratic again at every prime. Ramanujan's bound for an eigenvalue says that the hole with the same numbers traps no light ({{band_iff_no_trapped}}). It is the same discriminant read twice. It does not bring the bound any closer to a proof.</p>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>The singularity theorem.</b> The tree has focusing and trapped surfaces. The global part, which goes from there to the end of space-time, is not in Lean here.</li>
    <li><b>The equation behind focusing.</b> Raychaudhuri's equation is a hypothesis of the theorem. For the spinning hole's own rays it is checked.</li>
    <li><b>The other half of the Kerr theorem.</b> That every shear-free family of rays comes from such a function is not proved.</li>
    <li><b>Collapse and cycles.</b> No equation of motion for collapse, and no observation of either.</li>
    <li><b>What an eye sees.</b> The theorem about the ball is about directions on the sky. That light from the far side sets out earlier is Penrose's argument in words.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the Penrose page (scripts/penroseview.py)
const num = x => x.toLocaleString('en-US'), SUP = n => String(n).replace(/-/, '⁻').replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]), sci = x => { if (x === 0) return '0'; const e = Math.floor(Math.log10(Math.abs(x)) + 1e-9); return e > -3 && e < 5 ? String(+x.toPrecision(3)) : `${(x / 10 ** e).toFixed(1)} · 10${SUP(e)}`; };
const on = (ids, f) => { ids.forEach(i => $(i).addEventListener('input', f)); f(); };

// focusing: ρ = −J′/J, ρ′ = ρ² + R/2, ρ(0) = c + iω (θ = −2c); the width of the bundle is |J|
on(['fc', 'fw', 'fr'], () => { const c = +$('fc').value, w = +$('fw').value, R = +$('fr').value, k = Math.sqrt(R / 2), L = 1 / c, J = s => { const S = k ? Math.sin(k * s) / k : s, C = k ? Math.cos(k * s) : 1; return Math.hypot(C - c * S, w * S); }, hit = k ? Math.atan2(k, c) / k : L, mx = Math.max(4, Math.min(24, 1.5 * L)), pts = []; let lo = [0, 1]; for (let i = 0; i <= 300; i++){ const s = mx * i / 300, v = J(s); if (w === 0 && s > hit) break; if (v < lo[1]) lo = [s, v]; pts.push([s, v]); } if (w === 0) pts.push([hit, 0]);
  plot($('foc'), {aria: 'width of a bundle of light', x: {min: 0, max: mx, label: 'distance along the ray'}, y: {min: 0, max: 2, label: 'width'}, series: [{pts: [[L, 0], [L, 2]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: pts.filter(p => p[1] <= 2), line: true, r: 0, color: 'var(--s1)'}, ...(w === 0 ? [{pts: [[hit, 0, 'focus']], r: 5, color: 'var(--s2)'}] : [])]});
  $('focf').dataset.v = [hit <= L + 1e-12, lo[1] > 0 || w === 0].join(); $('focf').innerHTML = `<div class="kv"><span>starts at</span><b>θ = −${(2 * c).toFixed(2)}</b><span>bound 2/|θ|</span><b>${L.toFixed(3)}</b><span>${w === 0 ? 'focus at' : 'narrowest'}</span><b>${w === 0 ? hit.toFixed(3) + (R ? ', sooner than the bound' : ', at the bound') : `${lo[1].toFixed(3)} of the first width, at ${lo[0].toFixed(2)}. It never closes`}</b></div>`; });

// the hole in the plane of its axis: r₊ = M + √(M² − a²), the edge of the region where nothing stands still at r = M + √(M² − a² cos²θ)
on(['ma'], () => { const a = +$('ma').value, q = Math.sqrt(1 - a * a), rp = 1 + q, rm = 1 - q, irr = Math.sqrt(rp / 2), S = 360, k = 78, P = f => { let d = ''; for (let i = 0; i <= 120; i++){ const t = 2 * Math.PI * i / 120, r = f(t), R = Math.sqrt(r * r + a * a); d += (i ? 'L' : 'M') + (S / 2 + k * R * Math.sin(t)).toFixed(1) + ',' + (S / 2 - k * r * Math.cos(t)).toFixed(1); } return d + 'Z'; }; $('mav').textContent = a.toFixed(3);
  $('hole').innerHTML = `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="cross-section of a spinning hole"><path d="${P(t => 1 + Math.sqrt(1 - (a * Math.cos(t)) ** 2))}" fill="var(--s2)" fill-opacity=".45"/><path d="${P(() => rp)}" fill="#08090b" stroke="var(--muted)"/><line x1="${S / 2}" y1="8" x2="${S / 2}" y2="${S - 8}" stroke="var(--muted)" stroke-dasharray="4 4"/><text x="${S / 2 + 8}" y="18" font-size="12" fill="var(--muted)">axis</text></svg>`;
  const J = a, chk = irr ** 2 + J * J / (4 * irr ** 2); $('holef').dataset.v = [Math.abs(chk - 1) < 1e-12, 1 - irr].join(); $('holef').innerHTML = `<div class="kv"><span>outer horizon</span><b>${rp.toFixed(3)} M</b><span>inner horizon</span><b>${rm.toFixed(3)} M</b><span>mass that cannot be touched</span><b>${(100 * irr).toFixed(2)}%</b><span>mass that can be mined</span><b>${(100 * (1 - irr)).toFixed(2)}%</b><span>best gain in one event</span><b>${(100 * (Math.sqrt(2 / rp) - 1) / 2).toFixed(2)}%</b></div><p class="note" style="margin:10px 0 0">At full spin these are 29.29% and 20.71%. For comparison, fusing hydrogen into helium releases 0.7%.</p>`; });

// the sky: a point is w = tan(angle from ahead / 2) e^{iφ}; the boost of rapidity η is w ↦ e^{−η} w here, with w = 0 straight ahead
{ let s = 7; const rnd = () => { s = (s * 48271) % 2147483647; return s / 2147483647; }, ST = Array.from({length: 260}, () => { const z = 2 * rnd() - 1, f = 2 * Math.PI * rnd(); return [Math.acos(z), f, .6 + 1.5 * rnd() ** 3]; }), v3 = ([t, f]) => [Math.sin(t) * Math.cos(f), Math.sin(t) * Math.sin(f), Math.cos(t)];
  const balls = [[1.45, .5, .36], [2.2, 2.6, .42], [1.1, 4.2, .28]].map(([t, f, r]) => { const c = v3([t, f]), u = v3([t + Math.PI / 2, f]), w = [c[1] * u[2] - c[2] * u[1], c[2] * u[0] - c[0] * u[2], c[0] * u[1] - c[1] * u[0]]; return Array.from({length: 73}, (_, i) => { const g = 2 * Math.PI * i / 72, p = c.map((x, k) => Math.cos(r) * x + Math.sin(r) * (Math.cos(g) * u[k] + Math.sin(g) * w[k])); return [Math.acos(p[2]), Math.atan2(p[1], p[0])]; }); });
  on(['sv'], () => { const v = +$('sv').value, z = Math.sqrt((1 - v) / (1 + v)), mv = ([t, f]) => [2 * Math.atan(z * Math.tan(t / 2)), f], S = 400, xy = ([t, f]) => [S / 2 + 190 * t / Math.PI * Math.cos(f), S / 2 - 190 * t / Math.PI * Math.sin(f)]; $('svv').textContent = v.toFixed(3) + ' of light'; let h = `<circle cx="${S / 2}" cy="${S / 2}" r="190" fill="none" stroke="var(--line)"/><circle cx="${S / 2}" cy="${S / 2}" r="95" fill="none" stroke="var(--line)" stroke-dasharray="3 4"/>`;
    ST.forEach(q => { const [x, y] = xy(mv(q)); h += `<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="${q[2].toFixed(1)}" fill="var(--ink)" fill-opacity=".7"/>`; }); let off = 0; const rad = []; balls.forEach((B, i) => { const M = B.map(mv), V = M.map(v3); h += `<path d="M${M.map(q => xy(q).map(n => n.toFixed(1)).join(',')).join('L')}Z" fill="var(--s${1 + i % 2})" fill-opacity=".2" stroke="var(--s${1 + i % 2})" stroke-width="2"/>`;
      // a circle on the sphere is a plane section: take the plane of three points and see how far the others are off it
      const [p, q, r] = [V[0], V[24], V[48]], d1 = q.map((x, k) => x - p[k]), d2 = r.map((x, k) => x - p[k]), n = [d1[1] * d2[2] - d1[2] * d2[1], d1[2] * d2[0] - d1[0] * d2[2], d1[0] * d2[1] - d1[1] * d2[0]], l = Math.hypot(...n), dp = x => (x[0] * n[0] + x[1] * n[1] + x[2] * n[2]) / l; V.forEach(x => { off = Math.max(off, Math.abs(dp(x) - dp(p))); }); rad.push(Math.acos(Math.min(1, Math.abs(dp(p)))) * 180 / Math.PI); });
    $('sky').innerHTML = `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="the sky of a moving observer">${h}</svg>`; $('skyf').dataset.off = off; $('skyf').innerHTML = `<div class="kv"><span>everything moves ahead by</span><b>a zoom of ${(1 / z).toFixed(3)}</b><span>angular radius of the three balls</span><b>${rad.map(x => x.toFixed(1) + '°').join(', ')}</b><span>largest departure from a circle</span><b>${off < 1e-12 ? 'below 10⁻¹²' : off.toExponential(1)}</b></div><p class="note" style="margin:10px 0 0">The outlines look bent in this flat map of the whole sky. On the sphere they are exact circles, and the page checks 73 points on each. The dashed ring is 90° from the direction of motion.</p>`; }); }

// the tribar and its class
on(['j1', 'j2', 'j3'], () => { const d = ['j1', 'j2', 'j3'].map(i => +$(i).value), p = d[0] * d[1] * d[2], ok = Math.abs(p - 1) < 5e-3;
  $('tri').innerHTML = `<svg viewBox="0 0 360 330" role="img" aria-label="a tribar with the ratio at each joint">${tribar(['var(--s1)', 'var(--s2)', 'var(--muted)'], d)}</svg>`;
  $('trif').dataset.v = [p.toFixed(4), ok].join(); $('trif').innerHTML = `<div class="kv"><span>ratios at the joints</span><b>${d.map(x => x.toFixed(2)).join(' · ')}</b><span>product</span><b>${p.toFixed(3)}</b><span>can it be built?</span><b>${ok ? 'yes: distances ' + [1, d[0], d[0] * d[1]].map(x => x.toFixed(2)).join(', ') + ' agree at every joint' : `no: after one turn the first bar would be ${p.toFixed(3)} times as far away as itself`}</b><span>the hole with this class</span><b>${ok ? 'full spin, a = M' : `spin a/M = ${(2 * Math.PI / Math.hypot(2 * Math.PI, Math.log(p))).toFixed(4)}${p < 1 ? ', going round the other way' : ''}`}</b></div><p class="note" style="margin:10px 0 0">Escher's 256 gives a/M = ${(2 * Math.PI / Math.hypot(2 * Math.PI, Math.log(256))).toFixed(4)}.</p>`; });
function tribar(C, d){ // three congruent bars on a triangular grid (e₁ to the right, e₂ up and to the right), each a third of a turn from the last, around the hole a = 2, b = 2, a + b = 7
  const u = 34, q = Math.sqrt(3) / 2, X = ([a, b]) => [27 + u * (a + b / 2), 283 - u * b * q], bar = [[0, 1], [1, 0], [8, 0], [2, 6], [2, 5], [6, 1]], turn = ([a, b]) => [9 - a - b, a], B = [bar, bar.map(turn), bar.map(turn).map(turn)];
  return B.map((v, i) => `<path d="M${v.map(z => X(z).map(n => n.toFixed(1)).join(',')).join('L')}Z" fill="${C[i]}" fill-opacity=".75" stroke="var(--panel)" stroke-width="2.5" stroke-linejoin="round"/>`).join('')
    + [[318, 312, 'end'], [180, 32, 'middle'], [42, 312, 'start']].map(([x, y, t], i) => `<text x="${x}" y="${y}" text-anchor="${t}" font-size="14" fill="var(--ink)">joint ${i + 1}: × ${d[i].toFixed(2)}</text>`).join(''); }

// the rhombs, as half-rhombs (triangles): thin → thin + thick, thick → two thick + thin
{ const G = (1 + Math.sqrt(5)) / 2, mix = (p, q, t) => [p[0] + (q[0] - p[0]) * t, p[1] + (q[1] - p[1]) * t]; on(['tn'], () => { const n = +$('tn').value; let T = Array.from({length: 10}, (_, i) => { const a = (2 * i - 1) * Math.PI / 10, b = (2 * i + 1) * Math.PI / 10, B = [Math.cos(a), Math.sin(a)], C = [Math.cos(b), Math.sin(b)]; return i % 2 ? [0, [0, 0], B, C] : [0, [0, 0], C, B]; }); const H = [[0, 10]];
    for (let k = 0; k < n; k++){ const R = []; T.forEach(([c, A, B, C]) => { if (c === 0){ const P = mix(A, B, 1 / G); R.push([0, C, P, B], [1, P, C, A]); } else { const Q = mix(B, A, 1 / G), S = mix(B, C, 1 / G); R.push([1, S, C, A], [1, Q, S, B], [0, S, Q, A]); } }); T = R; H.push([T.filter(t => t[0]).length, T.filter(t => !t[0]).length]); } $('tnv').textContent = n; const S = 420, p = v => (S / 2 + 205 * v[0]).toFixed(1) + ',' + (S / 2 - 205 * v[1]).toFixed(1); let a = '', b = '', e = ''; T.forEach(([c, A, B, C]) => { const d = `M${p(A)}L${p(B)}L${p(C)}Z`; if (c) a += d; else b += d; e += `M${p(C)}L${p(A)}L${p(B)}`; });
    $('tile').innerHTML = `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="a Penrose tiling"><path d="${a}" fill="var(--s1)" stroke="var(--s1)" stroke-width=".6"/><path d="${b}" fill="var(--s2)" stroke="var(--s2)" stroke-width=".6"/><path d="${e}" fill="none" stroke="var(--panel)" stroke-width="${n > 5 ? .7 : 1.4}"/></svg>`;
    let m = [0, 10], ok = true; H.forEach((h, i) => { if (i) m = [2 * m[0] + m[1], m[0] + m[1]]; if (h[0] !== m[0] || h[1] !== m[1]) ok = false; }); $('tilef').dataset.ok = ok; $('tilef').innerHTML = `<table class="n"><tr><th>cuts</th><th>thick halves</th><th>thin halves</th><th>ratio</th></tr>${H.map((h, i) => `<tr><td>${i}</td><td>${h[0]}</td><td>${h[1]}</td><td>${h[0] ? (h[0] / h[1]).toFixed(4) : ''}</td></tr>`).join('')}</table><p class="note" style="margin:10px 0 0">Counted from the picture, half-rhombs on the rim included. The counts follow the matrix (2 1; 1 1), and the ratio goes to φ = 1.6180.</p>`; }); }

// aeons: a′² = a⁴ − K a² + μ a + 1 from the bang; with u = 1/a beyond a = 1 the time to infinity is ∫ du/√(1 − K u² + μ u³ + u⁴)
on(['ck', 'cm'], () => { const K = +$('ck').value, m = +$('cm').value; $('ckv').textContent = K.toFixed(2); $('cmv').textContent = m.toFixed(2); const N = 400, F = [0], Gt = [0], f = a => 1 / Math.sqrt(a ** 4 - K * a * a + m * a + 1), g = u => 1 / Math.sqrt(1 - K * u * u + m * u ** 3 + u ** 4), h = 1 / N, sm = (q, a) => h / 6 * (q(a) + 4 * q(a + h / 2) + q(a + h)); for (let i = 0; i < N; i++){ F.push(F[i] + sm(f, i * h)); Gt.push(Gt[i] + sm(g, i * h)); } const t1 = F[N], t2 = Gt[N], T = t1 + t2, y = a => 2 / Math.PI * Math.atan(a), P = []; for (let i = 0; i <= N; i += 4) P.push([F[i], y(i * h)]); for (let i = N; i >= 0; i -= 4) P.push([T - Gt[i], 1 - y(i * h)]);
  // a has a pole at T and is odd about it, so past the crossover −1/a(T + s) = 1/a(T − s): the first aeon read backwards in 1/a
  const nx = P.map(([t, v]) => [T + t, v]), rec = P.map(([t, v]) => [2 * T - t, 1 - v]).reverse();
  plot($('ccc'), {aria: 'two aeons', x: {min: 0, max: 2 * T, label: 'conformal time'}, y: {min: 0, max: 1, label: 'size a', ticks: [0, .5, 1], fmt: v => ['0', '1', '∞'][v * 2]}, series: [{pts: [[T, 0], [T, 1]], line: true, r: 0, color: 'var(--line)'}, {pts: P, line: true, r: 0, color: 'var(--s1)'}, {pts: nx, line: true, r: 0, color: 'var(--s1)'}, {pts: rec, line: true, r: 0, dash: true, color: 'var(--s2)'}, {pts: [[t1, .5, 'size 1']], r: 4.5, color: 'var(--s1)'}]});
  $('cccf').dataset.v = [t1, t2, T].join(); $('cccf').innerHTML = `<div class="kv"><span>from the bang to size 1</span><b>${t1.toFixed(5)}</b><span>from size 1 to infinity</span><b>${t2.toFixed(5)}</b><span>one aeon</span><b>${T.toFixed(5)}</b><span>${m === 0 ? 'the next aeon' : 'with matter'}</span><b>${m === 0 ? 'obeys the same equation: the dashed curve lies on the solid one' : 'the two halves differ, and −1/a no longer solves the equation'}</b></div>`; });

// Penrose's lifetime ħ/E_G for a ball of rock of radius ε displaced by ε, with two_places
{ const Gn = 6.674e-11, hb = 1.0546e-34, rho = 2700, E = r => { const M = 4 / 3 * Math.PI * r ** 3 * rho; return [M, 2 * Gn * M * M * (1 / r - 1 / Math.hypot(r, r))]; }, name = t => t > 3.15e7 * 1e3 ? sci(t / 3.156e7) + ' years' : t > 3.15e7 ? (t / 3.156e7).toFixed(1) + ' years' : t > 86400 ? (t / 86400).toFixed(1) + ' days' : t > 3600 ? (t / 3600).toFixed(1) + ' hours' : sci(t) + ' seconds'; const pts = []; for (let i = 0; i <= 90; i++){ const r = 10 ** (-9 + i / 10); pts.push([r, hb / E(r)[1]]); }
  on(['cr'], () => { const r = 10 ** +$('cr').value, [M, e] = E(r), t = hb / e; $('crv').textContent = sci(r * 1e6) + ' µm'; plot($('col'), {aria: 'lifetime of a superposition', x: {min: 1e-9, max: 1, log: true, label: 'radius in metres', ticks: [1e-9, 1e-7, 1e-5, 1e-3, .1], fmt: v => '10' + SUP(Math.round(Math.log10(v)))}, y: {min: 1e-30, max: 1e25, log: true, label: 'seconds', ticks: [1e-30, 1e-20, 1e-10, 1, 1e10, 1e20], fmt: v => v === 1 ? '1' : '10' + SUP(Math.round(Math.log10(v)))}, series: [{pts: pts.filter(p => p[1] > 1e-30 && p[1] < 1e25), line: true, r: 0, color: 'var(--s1)'}, {pts: [[r, t, name(t)]], r: 5, color: 'var(--s2)'}]});
    $('colf').dataset.v = e < M * 9e16; $('colf').innerHTML = `<div class="kv"><span>mass</span><b>${sci(M)} kg</b><span>energy E</span><b>${sci(e)} J</b><span>lifetime ħ/E</span><b>${name(t)}</b><span>its rest energy</span><b>${sci(M * 8.988e16)} J, far above E</b></div><p class="note" style="margin:10px 0 0">The lifetime falls as the fifth power of the radius, so there is a sharp border, near a thousandth of a millimetre, between things that could be in two places and things that could not. The constant in front of E varies between authors.</p>`; }); }
'''


def main():
    need(FO, 'HasDerivAt θ (-(θ s ^ 2) / 2 - 2 * σ s ^ 2 - R s) s', 'L < 2 / |θ 0|')
    need(PP, 'M - √(irrSq M a) ≤ (1 - 1 / √2) * M', '(1 + √(2 * M / r)) / 2 ≤ (1 + √2) / 2')
    need(FI, 'Possible d ↔ ∏ i, d i = 1', '2 * π / √(4 * π ^ 2 + Real.log 256 ^ 2)')
    need(TI, '!![2, 1; 1, 1]')
    need(AE, '1 / √(x ^ 4 - K * x ^ 2 + 1)')
    need(CO, '2 * G * m ^ 2 * (1 / ε - 1 / √(‖x - y‖ ^ 2 + ε ^ 2))')
    N.build('penrose', 'Penrose', CITED, BODY, SCRIPT, [('foc-s', 'Focusing'), ('mine-s', 'Mining a hole'), ('sky-s', 'The sky'), ('imp-s', 'Impossible figures'), ('til-s', 'Tiles'), ('ccc-s', 'Aeons'), ('col-s', 'Collapse'), ('twi-s', 'Twistors'), ('open-s', 'What is missing'),
            ('thm-s', 'The theorems')], {})


if __name__ == '__main__':
    main()
