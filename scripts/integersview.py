#!/usr/bin/env python3
"""scripts/integersview.py — write dag/viewer/integers.html: the integers as a flow, where two pieces of them meet, and the gauge groups the primes fill.

Tom 2026-12-31: "I need meet the intergers badly", "Match them", "keep going please and write up the discoveries explaintions". The words follow docs/record/integers.md.
The definitions and theorems are read from the Lean files on every run, the axioms from dag/viewer/integers.axioms.out, which `--axioms` rewrites (one Lean process under
scripts/memguard.sh). Every number in the pictures is computed in the page. No library, no network. Run from the repo root with /usr/bin/python3."""
import os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import notepage as N

M, S, L = 'Dec31/MeetIntegers/', 'Dec31/SU3Form/', 'Dec31/GLnLanglands/'
CITED = [(M + 'Orbits', ['orbit_product', 'orbit_exp', 'orbits_and_tones']),
         (M + 'PrimeMeasure', ['archTerm_eq', 'integral_primeMeasure', 'explicit_primeMeasure']),
         (M + 'Crossing', ['meetLen_eq_zeros', 'meetLen_eq_polar', 'meetLen_eq_polar_unconditional', 'meetLen_eq_places', 'turn_weight']),
         (M + 'Legs', ['degree_eq_length', 'primeMeasure_at_prime', 'degree_eq_measure']),
         (S + 'Character', ['eq_one_of_two', 'eq_one_of_sq']),
         (S + 'Monomial', ['not_monomial']),
         (S + 'Full', ['not_quadratic', 'loeffler_cube', 'loeffler_image', 'loeffler_equidistributed', 'loeffler_wilson', 'loeffler_energy']),
         (L + 'Reciprocity', ['reciprocity', 'waves_lift']),
         (L + 'Plaquettes', ['waves_independent', 'waves_wilson', 'waves_area_law']),
         ('Dec31/DistinctWaves/Sign', ['exists_sign']), ('Dec31/DistinctWaves/Rational', ['rat_trivial']),
         ('Dec31/DistinctWaves/Waves', ['apart_of_not_proportional', 'distinct_waves_area_law', 'area_law_from_the_billiard']),
         (L + 'Curves', ['curve_symPow_automorphic'])]

BODY = N.STORY + r'''
<section id="q-s">
  <h2>The question</h2>
  <div class="story">
  <p>What would the integers look like if they were a place? One answer is now a theorem elsewhere: they are a space that flows. This page says what that means, shows how it fits what this tree already had, and shows what the same source gives the gauge fields.</p>
  </div>
  <p class="note"><b>Proved, no hypothesis:</b> the length where two pieces of the integers meet is the Euler characteristic of the tree’s own surface, polarised. <b>Proved, with the closed loops as the hypothesis:</b> the degree of the shtuka is the length of the loops at its legs.
  <b>Proved on theorems of constantterm/gln that an outside check accepted:</b> the zeros are the notes of the flow; several waves are a sheet of independent plaquettes; and, with Loeffler’s published form, the primes of ℚ(√−7) fill SU(3).
  <b>Taken from their repository, not one of the 29 checked statements:</b> that the closed loops are the primes, and the formula for the length. <b>Not proved:</b> a map between their geometry and this one beyond the loops (<a href="themap.html">on the loops there is one</a>). Nothing here moves the mass gap.</p>
</section>

<section id="loops-s">
  <h2>The primes are loops</h2>
  <div class="story">
  <p>Slide along the line by <span class="mono">log p</span>. Almost everything changes, except what can be seen at the prime <span class="mono">p</span>. So at <span class="mono">p</span> the line closes into a loop, <span class="mono">log p</span> long. Those are the only closed loops there are, one for each prime from some point on.</p>
  <p>Give each loop of length <span class="mono">ℓ</span> the factor <span class="mono">1/(1 − e^{−sℓ})</span> and multiply. The product is the zeta function, without the finitely many primes left out ({{orbit_product}}). Below, every prime is given its loop, drawn at their true lengths, all through one point; add primes and watch the product close in on <span class="mono">ζ(s)</span>.</p>
  </div>
  <div class="fig"><div class="controls"><label>primes <input type="range" id="lk" min="1" max="60" value="12"></label><label>s <input type="range" id="ls" min="1.1" max="4" step="0.1" value="2"></label></div>
  <div class="chart"><div id="loops"></div></div><div class="card"><div class="kv" id="loopf"></div></div></div>
  <div class="story"><p>The flow also has notes: the values <span class="mono">s</span> at which something in it keeps its shape as it moves. They are the zeros of <span class="mono">ζ</span>, and the tree had met them already as the tones of the modular surface, the billiard of a universe near its singularity. {{orbits_and_tones}} puts the two readings side by side: <b>the primes are the loops of one flow, and the zeros are its notes.</b></p></div>
</section>

<section id="meet-s">
  <h2>Where two pieces meet</h2>
  <div class="story">
  <p>Cut two pieces out of the integers: a bump <span class="mono">ψ</span> on the left, a bump <span class="mono">ψ'</span> on the right. Slide one towards the other and they overlap. How much each distance counts is the <i>prime measure</i>: at the distance <span class="mono">log n</span>, <span class="mono">n</span> a power of <span class="mono">p</span>, the prime counts <span class="mono">log p</span>; and at every distance <span class="mono">ξ</span> the infinite place counts <span class="mono">1/(1 − e^{−2ξ})</span>.</p>
  </div>
  <div class="two"><div class="card"><pre class="lean">__PM__</pre></div><div class="card"><pre class="lean">__MA__</pre><pre class="lean">__ML__</pre></div></div>
  <div class="story"><p>The same number can be read off the zeros: poles minus a sum over zeros ({{meetLen_eq_zeros}}). Both sides are computed here, the left from the places, the right from the first thirty zeros. Move the pieces.</p></div>
  <div class="fig"><div class="controls"><label>distance <input type="range" id="md" min="2.1" max="4.6" step="0.05" value="3"></label><label>width <input type="range" id="mw" min="0.5" max="1" step="0.05" value="1"></label></div>
  <div class="chart"><div id="meet"></div></div><p class="cap2">Blue: how much the pieces overlap at each distance. Bars: the prime powers at <span class="mono">log n</span>, each as tall as its share. Shaded: the infinite place.</p>
  <div class="card"><div class="kv" id="meetf"></div></div></div>
  <div class="story">
  <p>Now the match. On the tree’s surface OpenAI’s cohomology gives a piece <span class="mono">p</span> an Euler characteristic <span class="mono">χ(p) = P(0)P(1) − ½ Σ m |P(ρ)|²</span>; for an even window it is <span class="mono">M₀² − ½W</span>, with <span class="mono">W</span> the tree’s Weil form. Then the length where the two pieces meet is exactly</p>
  <p style="text-align:center"><b><span class="mono">χ(ψ + ψ') − χ(ψ) − χ(ψ')</span></b></p>
  <p>what the Euler characteristic gains when they are put together ({{meetLen_eq_polar_unconditional}}). Two geometries of the integers, built by different people from different material, keep the same account.</p>
  <p>The step that needed work was the infinite place. The tree wrote it with the digamma function, they wrote it as a density, and the two are one ({{archTerm_eq}}). It was already here under another name: the weight of a jump in the Weil form’s energy.</p>
  <p>And the shtuka: a leg at the prime <span class="mono">p</span> has degree <span class="mono">log p</span>, so a set of legs has the total length of their loops ({{degree_eq_length}}).</p>
  </div>
</section>

<section id="su3-s">
  <h2>The colour group from one number</h2>
  <div class="story">
  <p>A form over a number field gives each prime a matrix, up to conjugation. For Loeffler’s form, which lives where Klein’s quartic does, over <span class="mono">ℚ(√−7)</span>, it is a 3 × 3 unitary matrix of determinant one. Which group do they fill? There are three possibilities: they all permute three lines; or they all keep a quadratic form up to a factor; or they fill <b>SU(3)</b>.</p>
  <p>Look at the trace. A matrix of SU(3) has its trace inside the curved triangle below. If it moves all three lines, its trace is the centre, <span class="mono">0</span>. If it keeps a quadratic form, its trace is on one of three straight lines ({{not_quadratic}}). At a prime over 2, Loeffler’s trace is <span class="mono">(−7 + √−259)/16</span>, the orange point: on none of the lines, and not at the centre.</p>
  </div>
  <div class="fig"><div class="controls"><button class="btn sm" id="sg">another 3000 random matrices of SU(3)</button></div><div class="chart"><div id="del"></div></div>
  <p class="cap2">Dots: traces of random elements of SU(3). By the theorem the primes of ℚ(√−7), through this form, are spread over the triangle in the same way. The dots are random matrices, not the form’s own values, which this page does not have beyond 2.</p></div>
  <div class="story">
  <p>Why must it move all three lines, if it permutes them? The permutation would be a character of <span class="mono">ℚ(√−7)</span> of order 2 or 3, disturbed only at <span class="mono">√−7</span>. There is none of order 2 ({{eq_one_of_sq}}). One of order 3 always shows at 2 ({{eq_one_of_two}}): the prime over 2 has a generator that is 4 modulo √−7, and 4 has order 3 there, since 4 · 4 · 4 = 64 = 1 modulo 7.</p>
  <p>So the group is all of SU(3) ({{loeffler_image}}), and the primes, weighted by Wilson’s weight, sample the plaquette of the strong force on the lattice at every coupling ({{loeffler_wilson}}).</p>
  </div>
</section>

<section id="sheet-s">
  <h2>Several waves are a sheet</h2>
  <div class="story">
  <p>One wave of the billiard gives each prime an element of SU(2): one plaquette. Several different waves give independent plaquettes, and a prime is a configuration of the whole sheet ({{waves_independent}}). The Wilson loop round <span class="mono">n</span> of them is then the average over the primes of a product over <span class="mono">n</span> waves, and it falls by the same factor each time: the area law, with the area counted in waves ({{distinct_waves_area_law}}). One sequence of waves of the billiard does it for every area ({{area_law_from_the_billiard}}).</p>
  <p>Why are different waves independent? Suppose two of them had the same <span class="mono">|a_p|</span> at almost every prime. Then they would differ by a sign at each prime, and the signs would fit together into a character ({{exists_sign}}), disturbed at no prime, because the waves are not. The rationals have no such character but the trivial one ({{rat_trivial}}). So the two waves would be the same ({{apart_of_not_proportional}}).</p>
  </div>
  <div class="fig"><div class="controls"><label>coupling β <input type="range" id="sb" min="0.1" max="4" step="0.1" value="1"></label></div><div class="chart"><div id="area"></div></div><div class="card"><div class="kv" id="areaf"></div></div></div>
  <div class="story"><p>This is the lattice theory in two dimensions. In four, plaquettes are tied together round every cube, and a prime gives each wave a conjugacy class and not a matrix. That is where this stops.</p></div>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>A map</b> from the whole of their integers to this surface or to the shtuka’s lattices. On the loops there is one: <a href="themap.html">the map between two geometries</a>.</li>
    <li><b>A form with group SU(N)</b> for N ≥ 4.</li>
    <li><b>Four dimensions.</b> Nothing on this page bears on the gap at weak coupling.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. Also proved from the same source: {{reciprocity}}, {{waves_lift}}, {{curve_symPow_automorphic}}.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = N.STORY_JS + r'''
const PR = []; for (let n = 2; PR.length < 60; n++) if (PR.every(p => n % p)) PR.push(n);
const zeta = s => { let t = 0; const K = 40; for (let n = 1; n < K; n++) t += n ** -s; return t + K ** (1 - s) / (s - 1) + .5 * K ** -s + s * K ** (-s - 1) / 12; };
function drawLoops(){ const k = +$('lk').value, s = +$('ls').value, W = 640, H = 300, m = Math.log(PR[59]) / (2 * Math.PI), u = (H - 40) / (2 * m); let g = '', prod = 1;
  PR.slice(0, k).forEach((p, i) => { const r = Math.log(p) / (2 * Math.PI) * u; prod /= 1 - p ** -s; g += `<circle cx="${W / 2 - 60}" cy="${H - 20 - r}" r="${r.toFixed(1)}" fill="none" stroke="${i === k - 1 ? 'var(--s2)' : 'var(--s1)'}" stroke-width="${i === k - 1 ? 2.4 : 1.2}" data-tip="p = ${p}, length ${num(Math.log(p), 3)}"/>`; });
  g += `<circle cx="${W / 2 - 60}" cy="${H - 20}" r="4" fill="var(--ink)"/>` + txt(W / 2 + 110, 40, `last loop: p = ${PR[k - 1]}`) + txt(W / 2 + 110, 60, `length log ${PR[k - 1]} = ${num(Math.log(PR[k - 1]), 3)}`);
  svg('loops', W, H, 'loops of length log p through one point', g); kv('loopf', [['product over ' + k + ' loops', num(prod, 6)], [`ζ(${num(s, 1)})`, num(zeta(s), 6)], ['still missing', num(100 * (zeta(s) / prod - 1), 3) + ' %']]); }

const Z = [14.134725142,21.022039639,25.010857580,30.424876126,32.935061588,37.586178159,40.918719012,43.327073281,48.005150881,49.773832478,52.970321478,56.446247697,59.347044003,60.831778525,65.112544048,67.079810529,69.546401711,72.067157674,75.704690699,77.144840069,79.337375020,82.910380854,84.735492981,87.425274613,88.809111208,92.491899271,94.651344041,95.870634228,98.831194218,101.317851006];
const bump = (t, c, w) => { const u = (t - c) / w; return Math.abs(u) < 1 ? Math.exp(-1 / (1 - u * u)) : 0; };
const mang = n => { for (let p = 2; p * p <= n; p++) if (n % p === 0){ while (n % p === 0) n /= p; return n === 1 ? Math.log(p) : 0; } return n > 1 ? Math.log(n) : 0; };
function drawMeet(){ const d = +$('md').value, w = Math.min(+$('mw').value, d / 2 - .02), nS = 160, h = 2 * w / nS, A = x => { let t = 0; for (let i = 0; i < nS; i++){ const s = -w + (i + .5) * h; t += Math.exp(s) * bump(s, 0, w) * bump(s + x, d, w); } return t * h; };
  const a = d - 2 * w, b = d + 2 * w, nX = 400, dx = (b - a) / nX; let arch = 0; const cur = []; for (let i = 0; i < nX; i++){ const x = a + (i + .5) * dx, v = A(x); cur.push([x, v]); arch += v / (1 - Math.exp(-2 * x)) * dx; }
  let pr = 0; const bars = []; for (let n = 2; n <= Math.exp(b); n++){ const x = Math.log(n); if (x <= a) continue; const l = mang(n); if (!l) continue; const v = l * A(x); pr += v; bars.push([x, v, n]); }
  const tr = (re, im, c) => { let x = 0, y = 0; const m = 600, q = 2 * w / m; for (let i = 0; i < m; i++){ const t = c - w + (i + .5) * q, e = Math.exp(re * t) * bump(t, c, w); x += e * Math.cos(im * t); y += e * Math.sin(im * t); } return [x * q, y * q]; };
  const poles = tr(1, 0, 0)[0] * tr(0, 0, d)[0] + tr(0, 0, 0)[0] * tr(1, 0, d)[0]; let zs = 0; Z.forEach(t => { const p = tr(.5, -t, 0), q = tr(.5, t, d); zs += 2 * (p[0] * q[0] - p[1] * q[1]); });
  const W = 640, H = 280, X = x => 40 + (W - 60) * x / Math.max(5, b + .2), top = Math.max(...cur.map(c => c[1])), mb = Math.max(...bars.map(c => c[1]), 1e-9), Y = v => H - 40 - (H - 80) * v / top; let g = `<line x1="40" y1="${H - 40}" x2="${W - 20}" y2="${H - 40}" stroke="var(--line)"/>`;
  g += `<path d="${line(cur.map(c => [c[0], c[1]]), X, Y)}L${X(b).toFixed(1)},${H - 40}L${X(a).toFixed(1)},${H - 40}Z" fill="var(--s1)" fill-opacity=".12"/><path d="${line(cur, X, Y)}" fill="none" stroke="var(--s1)" stroke-width="2"/>`;
  bars.forEach(c => { g += `<line x1="${X(c[0]).toFixed(1)}" x2="${X(c[0]).toFixed(1)}" y1="${H - 40}" y2="${(H - 40 - (H - 80) * .8 * c[1] / mb).toFixed(1)}" stroke="var(--s2)" stroke-width="${bars.length > 60 ? 1 : 2}" data-tip="n = ${c[2]}, share ${num(c[1], 5)}"/>`; });
  [1, 2, 3, 4, 5].forEach(x => { if (X(x) < W - 20) g += txt(X(x), H - 22, x, 'text-anchor="middle"'); }); g += txt(W - 20, H - 6, 'distance ξ', 'text-anchor="end"'); svg('meet', W, H, 'overlap of two pieces against distance, with the prime powers', g);
  kv('meetf', [['the infinite place', num(arch, 8)], [`the prime powers (${bars.length} of them)`, num(pr, 8)], ['length, from the places', num(arch + pr, 8)], ['poles − zeros, 30 zeros', num(poles - zs, 8)]]); $('meetf').dataset.gap = Math.abs(arch + pr - poles + zs) / poles; }

let DOTS = []; const gs = () => Math.sqrt(-2 * Math.log(1 - Math.random())) * Math.cos(2 * Math.PI * Math.random());
// a random element of SU(3): Gram–Schmidt on Gaussian columns gives U(3); divide by a cube root of the determinant, chosen at random
function su3trace(){ const v = [0, 1, 2].map(() => [0, 1, 2].map(() => [gs(), gs()])), mul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], cj = a => [a[0], -a[1]];
  for (let i = 0; i < 3; i++){ for (let j = 0; j < i; j++){ let c = [0, 0]; for (let k = 0; k < 3; k++){ const t = mul(cj(v[j][k]), v[i][k]); c[0] += t[0]; c[1] += t[1]; } for (let k = 0; k < 3; k++){ const t = mul(c, v[j][k]); v[i][k] = [v[i][k][0] - t[0], v[i][k][1] - t[1]]; } } const n = Math.sqrt(v[i].reduce((s, z) => s + z[0] ** 2 + z[1] ** 2, 0)); v[i] = v[i].map(z => [z[0] / n, z[1] / n]); }
  const m = (a, b, c, d) => { const x = mul(a, d), y = mul(b, c); return [x[0] - y[0], x[1] - y[1]]; }, [p, q, r] = v, t0 = mul(p[0], m(q[1], q[2], r[1], r[2])), t1 = mul(p[1], m(q[0], q[2], r[0], r[2])), t2 = mul(p[2], m(q[0], q[1], r[0], r[1])), det = [t0[0] - t1[0] + t2[0], t0[1] - t1[1] + t2[1]];
  const th = -(Math.atan2(det[1], det[0]) + 2 * Math.PI * Math.floor(3 * Math.random())) / 3, T = [p[0][0] + q[1][0] + r[2][0], p[0][1] + q[1][1] + r[2][1]]; return mul(T, [Math.cos(th), Math.sin(th)]); }
function drawDel(){ const W = 520, H = 440, k = 74, X = x => 200 + k * x, Y = y => H / 2 - k * y, P = []; for (let i = 0; i <= 240; i++){ const t = 2 * Math.PI * i / 240; P.push([2 * Math.cos(t) + Math.cos(2 * t), 2 * Math.sin(t) - Math.sin(2 * t)]); }
  let g = DOTS.map(d => `<circle cx="${X(d[0]).toFixed(1)}" cy="${Y(d[1]).toFixed(1)}" r="1.1" fill="var(--s1)" fill-opacity=".45"/>`).join('') + `<path d="${line(P, X, Y)}Z" fill="none" stroke="var(--ink)" stroke-width="1.5"/>`;
  for (let j = 0; j < 3; j++){ const t = 2 * Math.PI * j / 3; g += `<line x1="${X(-Math.cos(t))}" y1="${Y(-Math.sin(t))}" x2="${X(3 * Math.cos(t))}" y2="${Y(3 * Math.sin(t))}" stroke="var(--muted)" stroke-width="1.4" stroke-dasharray="5 4"/>`; }
  const a = [-7 / 16, Math.sqrt(259) / 16]; g += `<circle cx="${X(0)}" cy="${Y(0)}" r="4.5" fill="var(--panel)" stroke="var(--ink)" stroke-width="2"/><circle cx="${X(a[0])}" cy="${Y(a[1])}" r="6.5" fill="var(--s2)" stroke="var(--panel)" stroke-width="1.5"/>` + `<path d="M${X(a[0]) + 7},${Y(a[1]) - 5}L${X(1.0)},${Y(2.1)}M${X(0) + 4},${Y(0) + 5}L${X(1.0)},${Y(-2.1)}" fill="none" stroke="var(--muted)"/>` + txt(X(1.05), Y(2.1) + 4, 'the form at 2') + txt(X(1.05), Y(-2.1) + 4, '0: moves all three lines') + txt(X(1.05), Y(-2.1) + 24, 'dashed: keeps a quadratic form');
  svg('del', W, H, 'traces of SU(3), with the three lines, the centre and the trace at 2', g); }

// I₁ and I₂: W₁(β) = I₂(2β)/I₁(2β), the spin-½ ratio of the one-plaquette law e^{2β cos θ} sin²θ
const bes = (n, x) => { let t = (x / 2) ** n; for (let i = 2; i <= n; i++) t /= i; let s = t; for (let j = 1; j < 60; j++){ t *= x * x / 4 / (j * (j + n)); s += t; } return s; };
function drawArea(){ const b = +$('sb').value, w = bes(2, 2 * b) / bes(1, 2 * b), W = 640, H = 240, n = 12, bw = (W - 80) / n; let g = `<line x1="40" y1="${H - 34}" x2="${W - 20}" y2="${H - 34}" stroke="var(--line)"/>`;
  for (let i = 1; i <= n; i++){ const v = w ** i, h = (H - 64) * v; g += `<rect x="${(46 + (i - 1) * bw).toFixed(1)}" y="${(H - 34 - h).toFixed(1)}" width="${(bw - 8).toFixed(1)}" height="${h.toFixed(1)}" rx="3" fill="var(--s1)" data-tip="${i} waves: ${v.toPrecision(4)}"/>` + txt(46 + (i - .5) * bw - 4, H - 16, i, 'text-anchor="middle"'); }
  g += txt(W - 20, H - 2, 'waves (plaquettes inside the loop)', 'text-anchor="end"'); svg('area', W, H, 'Wilson loop against the number of plaquettes', g); kv('areaf', [['factor for each wave, W₁(β)', num(w, 6)], ['string tension −log W₁(β)', num(-Math.log(w), 6)]]); }
['lk', 'ls'].forEach(i => $(i).addEventListener('input', drawLoops)); ['md', 'mw'].forEach(i => $(i).addEventListener('input', drawMeet)); $('sb').addEventListener('input', drawArea);
const more = () => { for (let i = 0; i < 3000; i++) DOTS.push(su3trace()); if (DOTS.length > 12000) DOTS = DOTS.slice(-12000); drawDel(); }; $('sg').addEventListener('click', more);
drawLoops(); drawMeet(); more(); drawArea();
'''


def main():
    B = lambda f, h: N.block(N.path_of(M + f), h)
    code = {'__PM__': B('PrimeMeasure', 'def primeMeasure'), '__MA__': B('Crossing', 'def meetAt'), '__ML__': B('Crossing', 'def meetLen')}
    N.build('integers', 'Meet the integers', CITED, BODY, SCRIPT, [('q-s', 'The question'), ('loops-s', 'The loops'), ('meet-s', 'Where two pieces meet'), ('su3-s', 'The colour group'), ('sheet-s', 'A sheet of waves'),
            ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
