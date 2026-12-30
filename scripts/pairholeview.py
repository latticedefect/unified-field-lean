#!/usr/bin/env python3
"""scripts/pairholeview.py — write dag/viewer/pairhole.html: a pair of primes as a black hole, its five other readings, and the codes.

Tom 2026-12-30: "Pair-of-primes hole: a page for the prime pair as a black hole, with its five readings and the codes". The Lean is
Vendor/Whole/Dec30/TwinLink/PairHole.lean (joins record 492) and PairJoins.lean (495), on the tree's Hecke holes (Dec18 HeckeHoles), the
code zeta functions (Dec18 CodeZeta), the inversion path (Dec24 InversionPath) and the rungs (Dec30 TwinLink/Rungs).

Four pictures, each computed in the page and checked there (data-ok): one pair's horizon function beside the extremal hole of the same spin;
every hole's horizons divided by its spin, where tempered holes and the codes sit on the unit circle and prime pairs on the real axis, swapped by
the inversion; the shortfall of Kuznetsov's first term from whole turns for every pair of neighbouring primes below 600, against the rung's
bounds; and the pair's five other readings, with de Bruijn's launched pair landing on the line. The Golay code's five traces are computed here
from its zeta polynomial (Durand–Kerner) and checked in the page by multiplying back. The frame, the reading of the Lean and the check of the
axioms are scripts/notepage.py. Run from the repo root with /usr/bin/python3."""
import math
import notepage as N
from dec25view import need

W, T = N.W, 'Dec30/TwinLink/'
CITED = [
    ('Dec18/TurokCmHartnollMp/HeckeHoles', ['kerrDelta_hole_eq_zero_iff', 'hole_no_horizon_iff']),
    (T + 'PairHole', ['pair_hole_factor', 'pair_hole_horizons', 'pair_hole_strip', 'three_pair_holes', 'pair_past_edge', 'spin_le_mass', 'pair_extremal_iff',
                      'pair_inversion', 'phase_is_extremality', 'phase_rung_extremality', 'golay_twist_hole', 'pair_hole_chain']),
    (T + 'Rungs', ['pair_as_exponent', 'rung_phase', 'wave_rung_link']),
    ('Dec18/TurokCmHartnollMp/CodeZeta', ['hamming_hole', 'golay_holes', 'golay_functional']),
    ('Dec24/InversionPath/HoleJoin', ['hole_is_inversion_character']), ('Dec24/InversionPath/TwistJoin', ['walshZ_inv8_eq_kloosterman', 'golay_twist_hasse']),
    (T + 'PairJoins', ['pair_is_pairSum', 'pair_off_line', 'pair_heat_at_level', 'rung_heat_at_level', 'pair_launch', 'beam_at_rung', 'rung_first_term_tilt',
                       'vacuum_is_pair_hole', 'three_holes_one_spin', 'pair_joins_chain']),
]
GOLAY_PZ = [13, 78, 260, 624, 1182, 1836, 2364, 2496, 2080, 1248, 416]   # RH.CodeZeta.pz, the coefficients of T⁰ … T¹⁰


def roots(c, steps=2000):
    """All complex roots of the polynomial with coefficients c (constant first), by Durand–Kerner."""
    n, a = len(c) - 1, [x / c[-1] for x in c]
    z = [(0.4 + 0.9j) ** k for k in range(n)]
    for _ in range(steps):
        z = [zi - sum(a[k] * zi ** k for k in range(n + 1)) / math.prod(zi - zj for j, zj in enumerate(z) if j != i) for i, zi in enumerate(z)]
    return z


def golay_traces():
    """The five a with P(T) = 13 ∏ (1 − aT + 2T²) (golay_holes): a = 4 Re T over the roots of P with Im T > 0."""
    up = sorted((t for t in roots(GOLAY_PZ) if t.imag > 0), key=lambda t: t.real)
    A = [4 * t.real for t in up]
    poly = [13.0]
    for a in A:
        poly = [sum(poly[i] * (1, -a, 2)[k - i] for i in range(len(poly)) if 0 <= k - i < 3) for k in range(len(poly) + 2)]
    assert len(A) == 5 and max(abs(x - y) for x, y in zip(poly, GOLAY_PZ)) < 1e-8 and all(a * a < 8 for a in A), A
    return A


def kloosterman_lambdas():
    """λ = 1 − W over the Walsh coefficients of the inversion on 𝔽₈ (golay_twist_hole), 𝔽₈ = 𝔽₂[x]/(x³ + x + 1)."""
    def fm(a, b):
        r = 0
        for i in range(3):
            if b >> i & 1:
                r ^= a << i
        for i in (4, 3):
            if r >> i & 1:
                r ^= 0b1011 << (i - 3)
        return r
    tr = lambda y: (y ^ fm(y, y) ^ fm(fm(y, y), fm(y, y))) & 1
    inv = lambda x: next((y for y in range(1, 8) if fm(x, y) == 1), 0)
    W = [sum(-1 if tr(inv(x) ^ fm(a, x)) else 1 for x in range(8)) for a in range(1, 8)]
    lam = sorted(set(1 - w for w in W))
    assert lam == [-3, 1, 5] and all((w - 1) ** 2 <= 32 for w in W), W
    return lam


BODY = N.STORY + r'''
<style>#c-hole svg,#c-circle svg,#c-phase svg,#c-land svg,#c-mass svg{width:100%;height:auto;display:block} .pick{display:flex;flex-wrap:wrap;gap:6px;align-items:center}
.pick input{width:84px} .two3{display:grid;grid-template-columns:minmax(0,3fr) minmax(0,2fr);gap:14px;align-items:start} @media (max-width:820px){.two3{grid-template-columns:minmax(0,1fr)}}</style>
<section class="story" id="top-s">
  <h2>A pair of primes as a black hole</h2>
  <p>A rotating black hole has two numbers, its mass M and its spin a, and two horizons, at the radii where r² − 2Mr + a² is zero. The tree has a way to read a number as such a hole. A wave of the modular surface has a number λ at each prime q. Give the hole the mass λ/4 and the spin √q/2. Then its horizons are half the two roots of the prime’s factor z² − λz + q ({{kerrDelta_hole_eq_zero_iff}}). And it has no real horizon exactly when λ² &lt; 4q, which is Ramanujan’s bound ({{hole_no_horizon_iff}}).</p>
  <p>On 30 December the same reading was given to a pair of primes. This page shows what it says, and where it meets the codes.</p>
</section>

<section class="story" id="pair-s">
  <h2>The hole whose horizons are the primes</h2>
  <p>Take two primes p &lt; q and read λ = p + q at the number pq. The hole has mass (p + q)/4 and spin √(pq)/2. Its horizon function is (r − p/2)(r − q/2), so its two horizons are the primes, halved ({{pair_hole_factor}}, {{pair_hole_horizons}}). Write the primes as m − r and m + r. Then the horizons are r apart, and the mass squared exceeds the spin squared by r²/4 ({{pair_hole_strip}}). At 11 and 13, 163 and 167, 23 and 29 they are 1, 2 and 3 apart ({{three_pair_holes}}).</p>
</section>
<div class="fig"><div class="controls pick"><span class="muted">pair:</span> <span id="pbtn"></span> <label>or p = <input id="pin" type="number" min="3" max="99991" value="11"></label> <span class="muted">and the next prime</span></div>
  <div class="two3"><div class="chart"><h4>The pair’s horizon function, and the extremal hole of the same spin</h4><div class="cap">Blue: r² − 2Mr + a² for the pair, zero at p/2 and q/2. Grey: the extremal hole, M = a, which touches zero once, at a. The dashed line is the mass</div><div id="c-hole"></div></div>
  <div class="card"><div class="kv" id="hkv"></div></div></div></div>

<section class="story" id="circle-s">
  <h2>Past the edge, and the circle</h2>
  <p>For two different primes the hole has two real horizons, because λ² − 4pq = (q − p)² is positive ({{pair_past_edge}}). Its spin is always below its mass, and the two are equal only when p = q ({{spin_le_mass}}, {{pair_extremal_iff}}). So a prime pair is a hole past Ramanujan’s edge. It is close to the edge exactly when the primes are close: twins are the nearest real holes there are.</p>
  <p>Divide every horizon by the spin. A hole inside the edge has its two horizons on the unit circle, at the angle whose cosine is λ/(2√q). A pair’s two horizons sit on the real axis instead, at √(p/q) and √(q/p), one inside the circle and one outside. The map r ↦ a²/r, the reflection in the circle, swaps them and fixes the circle ({{pair_inversion}}). That reflection is the one whose sign is the bit of the codes ({{hole_is_inversion_character}}).</p>
</section>
<div class="fig"><div class="chart"><h4>Every hole’s horizons, divided by its spin</h4><div class="cap">The unit circle is the edge. Orange: the twin pairs below 600, on the real axis, closing in on 1 from both sides. Grey: the other neighbouring primes. Purple: the codes, on the circle: the Hamming code, the Golay code’s five factors, and the Golay twist over 𝔽₈. Blue: the pair you chose, with its reflection. The vacuum’s hole at the same number pq has one horizon near 0 and the other far outside</div><div id="c-circle"></div><p class="note" id="csay" style="margin:10px 0 0"></p></div></div>

<section class="story" id="codes-s">
  <h2>The codes are on the other side</h2>
  <p>A code has a zeta function too, and its factors read as holes at q = 2. The Hamming code’s is the hole with λ = −2, inside the edge, with horizons (−1 ± i)/2 ({{hamming_hole}}). The extended Golay code’s zeta polynomial has degree 10 and a functional equation ({{golay_functional}}). It is 13 times five factors 1 − aT + 2T², and every one of the five is a hole inside the edge ({{golay_holes}}). Their traces a are computed in this page: __GOLAY_A__.</p>
  <p>The Golay code is made from three Hamming codes by a twist, the inversion x ↦ 1/x of 𝔽₈. Its Walsh coefficients are Kloosterman sums ({{walshZ_inv8_eq_kloosterman}}), within Hasse’s bound ({{golay_twist_hasse}}). Read as holes at q = 8, with λ = 1 − W, every one has λ in {−3, 1, 5} and no real horizon ({{golay_twist_hole}}).</p>
  <p>So the codes sit on the circle and the prime pairs off it. Twins are as close to the circle as a real hole can come. All five parts are in one statement ({{pair_hole_chain}}).</p>
</section>

<section class="story" id="phase-s">
  <h2>The phase is the distance from extremal</h2>
  <p>Every odd Hecke wave ties a pair of primes to the number between them squared: b(p) b(q) = b(m² − r²) ({{wave_rung_link}}). Kuznetsov’s formula meets the pair through its first term, at the phase 4π√(pq). That falls short of a whole number of turns, 4πm, by 8π(M − a), eight π times the hole’s mass less its spin, which is 2π(√q − √p)² ({{phase_is_extremality}}). For a rung r with 2r ≤ m the shortfall lies between 2πr²/m and 2πr²/m + πr⁴/m³ ({{phase_rung_extremality}}, {{rung_phase}}).</p>
</section>
<div class="fig"><div class="chart"><h4>How far each pair’s phase falls short of whole turns</h4><div class="cap">Every pair of neighbouring primes below 600, by the number m between them. The shortfall is drawn on a log scale; the curves are 2πr²/m for the rungs r = 1, 2, 3, 4, and grey points have r ≥ 5. Each point is checked against both bounds</div><div id="c-phase"></div></div></div>

<section class="story" id="five-s">
  <h2>Five more readings of the same pair</h2>
  <p>The tree had this pair five more times, each written for another purpose ({{pair_joins_chain}}).</p>
  <p><b>An exponent.</b> Write p and q as (pq)<sup>σ</sup> and (pq)<sup>1−σ</sup>, with σ = log p / log(pq) ({{pair_as_exponent}}). Then p + q is the pair sum of the heat route, (pq)<sup>σ</sup> + (pq)<sup>1−σ</sup> ({{pair_is_pairSum}}), and it lies outside Ramanujan’s bound, since σ ≠ ½ ({{pair_off_line}}).</p>
  <p><b>A heat.</b> At the step log(pq) the pair’s heat is sinh²((σ − ½) log pq) = (q − p)²/(4pq) ({{pair_heat_at_level}}), and r²/(pq) at the rung r ({{rung_heat_at_level}}).</p>
  <p><b>A launched pair.</b> Its two exponents are ½ ∓ y, with y = ½ − σ. In de Bruijn’s heat flow these are a pair of zeros off the line, and the flow lands them on the line at the time y²/2 ({{pair_launch}}).</p>
  <p><b>A beam.</b> A beam’s latitudes at p and q differ in cosine by at most |γ| times the clock’s turn between them, 2 arsinh((q − p)/(2√(pq))) ({{beam_at_rung}}). And the window moves Kuznetsov’s first term at the pair by at most v/(π√(pq)) ({{rung_first_term_tilt}}).</p>
  <p><b>Three holes, one spin.</b> At the number pq the vacuum’s own hole has its horizons at ½ and pq/2 ({{vacuum_is_pair_hole}}). The extremal hole, the pair’s hole and the vacuum’s hole all have the spin √(pq)/2, and the pair’s mass lies strictly between the other two ({{three_holes_one_spin}}).</p>
</section>
<div class="fig"><div class="two3"><div class="chart"><h4>The launched pair lands</h4><div class="cap">The two zeros ±i√(y² − 2t) of de Bruijn’s pair for the chosen primes, drawn in units of y. They meet on the line at t = y²/2 and then move along it. Drag the time</div><div id="c-land"></div><div class="controls"><label for="lt">t / (y²/2) = <b id="ltv"></b></label> <input id="lt" type="range" min="0" max="200" value="40" style="flex:1"></div></div>
  <div class="chart"><h4>Three holes, one spin</h4><div class="cap">Their masses, on a log scale, for the chosen pair</div><div id="c-mass"></div><div class="card" style="margin-top:10px"><div class="kv" id="fkv"></div></div></div></div></div>

<section id="open-s">
  <h2>What this does not say</h2>
  <ul class="open">
    <li><b>Which pairs are prime.</b> Every statement here holds for any two numbers p &lt; q; being prime enters only through the waves and Kuznetsov’s formula. Nothing here bears on whether there are infinitely many twins.</li>
    <li><b>A hole in space.</b> The Lean proves identities about these numbers. Calling the Kerr hole of this mass and spin the pair’s hole is a reading.</li>
    <li><b>The 30 December page</b> has this in one paragraph, among <a href="dec30.html#wave-s">the waves between twin primes</a>; the codes have <a href="codes.html">a page of their own</a>.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files. The record is <a href="../../docs/record/gravity.md">the gravity record</a>.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = N.STORY_JS + r'''
// the page of the pair-of-primes hole (scripts/pairholeview.py)
const PI = Math.PI, GA = __GOLAY_JS__, PZ = __PZ__, KL = __KL__;
const isP = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
const nextP = n => { let k = n + 1; while (!isP(k)) k++; return k; };
const PAIRS = [[11, 13], [163, 167], [23, 29], [89, 97], [139, 149], [1327, 1361]];
let PQ = [11, 13];
const hole = (lam, q) => ({ M: lam / 4, a: Math.sqrt(q) / 2 });          // the Hecke hole of λ at q
const horizonsC = (lam, q) => { const d = lam * lam - 4 * q; return d >= 0 ? [[(lam - Math.sqrt(d)) / 4, 0], [(lam + Math.sqrt(d)) / 4, 0]] : [[lam / 4, -Math.sqrt(-d) / 4], [lam / 4, Math.sqrt(-d) / 4]]; };

// ---------- one pair's horizon function beside the extremal hole (pair_hole_factor, pair_hole_strip) ----------
function drawHole(){ const [p, q] = PQ, M = (p + q) / 4, a = Math.sqrt(p * q) / 2, r = (q - p) / 2, D = x => (x - p / 2) * (x - q / 2), E = x => (x - a) * (x - a);
  const w = Math.max(1, r) * 1.6, x0 = p / 2 - w, x1 = q / 2 + w, ys = [0, -(r * r) / 4, D(x0), E(x0)], ylo = -(r * r) / 4 * 1.25 - .05, yhi = Math.max(D(x0), D(x1)) * .7 + .05;
  const W0 = 560, H0 = 300, L = 46, sx = x => L + (x - x0) / (x1 - x0) * (W0 - L - 14), sy = y => 16 + (yhi - Math.min(yhi, Math.max(ylo, y))) / (yhi - ylo) * (H0 - 46);
  const xs = Array.from({length: 301}, (_, i) => x0 + i * (x1 - x0) / 300);
  let s = `<line x1="${L}" x2="${W0 - 14}" y1="${sy(0).toFixed(1)}" y2="${sy(0).toFixed(1)}" stroke="var(--muted)"/>`;
  s += `<line x1="${sx(M).toFixed(1)}" x2="${sx(M).toFixed(1)}" y1="16" y2="${H0 - 30}" stroke="var(--muted)" stroke-dasharray="4 4"/>` + txt(sx(M) + 4, 28, 'M = ' + num(M, 2));
  const inR = f => xs.filter(x => f(x) <= yhi).map(x => [x, f(x)]);
  s += `<path d="${line(inR(E), sx, sy)}" fill="none" stroke="var(--muted)" stroke-width="1.6"/><path d="${line(inR(D), sx, sy)}" fill="none" stroke="var(--s1)" stroke-width="2.2"/>`;
  [[p / 2, 'p/2'], [q / 2, 'q/2']].forEach(([x, t]) => s += `<circle cx="${sx(x).toFixed(1)}" cy="${sy(0).toFixed(1)}" r="5" fill="var(--s1)"/>` + txt(sx(x) - 10, sy(0) + 20, t));
  s += `<circle cx="${sx(a).toFixed(1)}" cy="${sy(0).toFixed(1)}" r="4" fill="var(--muted)"/>`;
  svg('c-hole', W0, H0, 'the horizon function of the pair', s);
  kv('hkv', [['primes', `${p} and ${q}`], ['number between, m', num((p + q) / 2, 1)], ['rung r', num(r, 1)], ['mass M = (p + q)/4', num(M, 6)], ['spin a = √(pq)/2', num(a, 6)], ['M² − a²', num(M * M - a * a, 6)], ['r²/4', num(r * r / 4, 6)], ['horizons', `${num(p / 2, 1)} and ${num(q / 2, 1)}`]]);
  $('c-hole').dataset.ok = Math.abs(D(p / 2)) < 1e-9 && Math.abs(D(q / 2)) < 1e-9 && Math.abs(M * M - a * a - r * r / 4) < 1e-9 * Math.max(1, M * M) && a < M && Math.abs((p / 2 - M) * (q / 2 - M) + M * M - a * a) < 1e-9 * Math.max(1, M * M); }

// ---------- every hole's horizons over its spin: the codes on the circle, the pairs on the axis (pair_inversion, golay_holes, golay_twist_hole) ----------
const TW = [], NB = []; { let p = 3; while (p < 600){ const q = nextP(p); (q - p === 2 ? TW : NB).push([p, q]); p = q; } }
function drawCircle(){ const W0 = 860, H0 = 420, cx = 430, cy = 210, R0 = 150, X = x => cx + x * R0, Y = y => cy - y * R0;
  let s = `<circle cx="${cx}" cy="${cy}" r="${R0}" fill="none" stroke="var(--ink)" stroke-width="1.2"/><line x1="20" x2="${W0 - 20}" y1="${cy}" y2="${cy}" stroke="var(--line)"/><line x1="${cx}" x2="${cx}" y1="14" y2="${H0 - 14}" stroke="var(--line)"/>`;
  s += txt(X(1) + 4, cy - 6, '1') + txt(X(-1) - 18, cy - 6, '−1') + txt(cx + 6, Y(1) - 6, 'i');
  const codes = [], add = (lam, q, tag) => { const h = hole(lam, q); horizonsC(lam, q).forEach(z => codes.push({x: z[0] / h.a, y: z[1] / h.a, tag})); };
  add(-2, 2, 'Hamming, λ = −2 at q = 2'); GA.forEach(a => add(a, 2, `Golay factor, a = ${num(a, 4)} at q = 2`)); KL.forEach(l => add(l, 8, `Golay twist, λ = ${l} at q = 8`));
  let pairsOk = true;
  const dot = (x, y, r, fill, extra = '') => x > -2.8 && x < 2.8 ? `<circle cx="${X(x).toFixed(1)}" cy="${Y(y).toFixed(1)}" r="${r}" fill="${fill}" ${extra}/>` : '';
  NB.forEach(([p, q]) => { const u = Math.sqrt(p / q); pairsOk = pairsOk && Math.abs(u * (1 / u) - 1) < 1e-12; s += dot(u, 0, 2.2, 'var(--muted)', 'opacity=".5"') + dot(1 / u, 0, 2.2, 'var(--muted)', 'opacity=".5"'); });
  TW.forEach(([p, q]) => { const u = Math.sqrt(p / q); s += dot(u, 0, 3, 'var(--s2)') + dot(1 / u, 0, 3, 'var(--s2)'); });
  codes.forEach(c => s += `<circle class="cz" data-t="${c.tag}" cx="${X(c.x).toFixed(1)}" cy="${Y(c.y).toFixed(1)}" r="5" fill="#8e5bd1"/>`);
  const [p, q] = PQ, u = Math.sqrt(p / q), a = Math.sqrt(p * q) / 2, h1 = (p / 2) / a, h2 = (q / 2) / a;
  s += dot(h1, 0, 6, 'var(--s1)') + dot(h2, 0, 6, 'var(--s1)');
  s += `<path d="M${X(h1).toFixed(1)},${(cy - 10).toFixed(1)} Q${cx + R0 * .5 * (h1 + h2)},${cy - 60} ${X(h2).toFixed(1)},${(cy - 10).toFixed(1)}" fill="none" stroke="var(--s1)" stroke-dasharray="3 3"/>`;
  const N = p * q, v1 = 1 / Math.sqrt(N); s += dot(v1, 0, 4, 'none', 'stroke="var(--ink)" stroke-width="1.5"') + txt(W0 - 250, cy + 24, `the vacuum’s outer horizon: ${num(Math.sqrt(N), 2)} →`) + txt(X(v1) + 8, cy + 18, 'vacuum');
  svg('c-circle', W0, H0, 'horizons divided by spin', s);
  document.querySelectorAll('#c-circle .cz').forEach(el => el.onmouseenter = () => { $('csay').textContent = el.dataset.t + ': on the circle.'; });
  const onC = codes.every(c => Math.abs(Math.hypot(c.x, c.y) - 1) < 1e-12) && codes.length === 2 * (1 + 5 + 3);
  let poly = [13]; GA.forEach(a => { const qq = [1, -a, 2], np = Array(poly.length + 2).fill(0); poly.forEach((x, i) => qq.forEach((y, j) => np[i + j] += x * y)); poly = np; });
  const back = poly.every((x, i) => Math.abs(x - PZ[i]) < 1e-6) && GA.every(a => a * a < 8) && KL.every(l => l * l < 32);
  const twinsIn = TW.every(([p, q], i) => i === 0 || Math.sqrt(p / q) > Math.sqrt(TW[i - 1][0] / TW[i - 1][1]));
  $('csay').textContent = `${TW.length} twin pairs and ${NB.length} other neighbouring pairs below 600; ${codes.length} code horizons, every one on the circle to 10⁻¹². Hover a purple point.`;
  $('c-circle').dataset.ok = onC && back && pairsOk && twinsIn && Math.abs(h1 * h2 - 1) < 1e-12; }

// ---------- the shortfall of Kuznetsov's first term from whole turns (phase_is_extremality, phase_rung_extremality) ----------
{ const ALL = []; let p = 3; while (p < 600){ const q = nextP(p); ALL.push([p, q]); p = q; }
  const W0 = 860, H0 = 340, L = 56, m1 = 600, lo = -3.5, hi = 1, sx = m => L + (m - 3) / (m1 - 3) * (W0 - L - 14), sy = v => 14 + (hi - Math.log10(v)) / (hi - lo) * (H0 - 44);
  const col = ['var(--s2)', 'var(--s1)', '#2a9d6b', '#8e5bd1', 'var(--muted)'];
  let s = '', ok = true, n = 0;
  for (let e = -3; e <= 1; e++) s += `<line x1="${L}" x2="${W0 - 14}" y1="${sy(10 ** e).toFixed(1)}" y2="${sy(10 ** e).toFixed(1)}" stroke="var(--line)"/>` + txt(6, sy(10 ** e) + 4, ['0.001', '0.01', '0.1', '1', '10'][e + 3]);
  for (let m = 100; m <= 600; m += 100) s += txt(sx(m) - 10, H0 - 8, num(m, 0));
  [1, 2, 3, 4].forEach(r => { const pts = []; for (let m = Math.max(4, 2 * r); m <= m1; m += 2) pts.push([m, 2 * PI * r * r / m]); s += `<path d="${line(pts, sx, sy)}" fill="none" stroke="${col[r - 1]}" stroke-width="1" opacity=".7"/>` + txt(sx(m1) - 34, sy(2 * PI * r * r / m1) - 4, 'r = ' + r, `fill="${col[r - 1]}"`); });
  ALL.forEach(([p, q]) => { const m = (p + q) / 2, r = (q - p) / 2, M = (p + q) / 4, a = Math.sqrt(p * q) / 2, sh = 4 * PI * m - 4 * PI * Math.sqrt(p * q);
    ok = ok && Math.abs(sh - 8 * PI * (M - a)) < 1e-9 && Math.abs(sh - 2 * PI * (Math.sqrt(q) - Math.sqrt(p)) ** 2) < 1e-9;
    if (2 * r <= m){ n++; ok = ok && 2 * PI * r * r / m <= sh + 1e-12 && sh <= 2 * PI * r * r / m + PI * r ** 4 / m ** 3 + 1e-12; }
    s += `<circle cx="${sx(m).toFixed(1)}" cy="${sy(sh).toFixed(1)}" r="2.6" fill="${col[Math.min(r, 5) - 1]}"/>`; });
  svg('c-phase', W0, H0, 'the shortfall of the first term against the rung bounds', s);
  $('c-phase').dataset.ok = ok && n === ALL.length && ALL.length === 108; }

// ---------- five readings: the exponent, the heat, the launch, the beam's turn, three holes (pair_joins_chain) ----------
function drawFive(){ const [p, q] = PQ, Nn = p * q, sg = Math.log(p) / Math.log(Nn), y = .5 - sg, heat = Math.sinh((sg - .5) * Math.log(Nn)) ** 2, r = (q - p) / 2, turn = 2 * Math.asinh((q - p) / (2 * Math.sqrt(Nn)));
  const sum = Nn ** sg + Nn ** (1 - sg), mE = Math.sqrt(Nn) / 2, mP = (p + q) / 4, mV = (1 + Nn) / 4;
  kv('fkv', [['σ = log p / log pq', num(sg, 8)], ['(pq)^σ + (pq)^(1−σ)', num(sum, 6) + ` = ${p + q}`], ['heat sinh²((σ − ½) log pq)', heat.toExponential(6)], ['(q − p)²/(4pq)', ((q - p) ** 2 / (4 * Nn)).toExponential(6)], ['launch y = ½ − σ', num(y, 8)], ['lands at t = y²/2', (y * y / 2).toExponential(4)], ['clock turn 2 arsinh((q − p)/2√pq)', num(turn, 8)]]);
  const W0 = 340, H0 = 150, L = 20, ml = Math.log10(mE) - .3, mh = Math.log10(mV) + .3, sx = v => L + (Math.log10(v) - ml) / (mh - ml) * (W0 - 2 * L);
  let s = `<line x1="${L}" x2="${W0 - L}" y1="80" y2="80" stroke="var(--muted)"/>`;
  [[mE, 'extremal = spin', 'var(--muted)'], [mP, 'the pair', 'var(--s1)'], [mV, 'the vacuum', 'var(--s2)']].forEach(([v, t, c], i) => s += (i === 0 ? `<circle cx="${sx(v).toFixed(1)}" cy="80" r="9" fill="none" stroke="${c}" stroke-width="2"/>` : `<circle cx="${sx(v).toFixed(1)}" cy="80" r="5" fill="${c}"/>`) + txt(sx(v) - 20, i % 2 ? 110 : 60, t, `fill="${c}"`) + txt(sx(v) - 14, i % 2 ? 126 : 44, num(v, 3)));
  svg('c-mass', W0, H0, 'three masses at one spin', s);
  $('c-mass').dataset.ok = mE < mP && mP < mV && Math.abs(sum - (p + q)) < 1e-9 * (p + q) && Math.abs(heat - (q - p) ** 2 / (4 * Nn)) < 1e-12 * Math.max(1, heat) && y > 0 && Math.abs(heat - r * r / Nn) < 1e-12 * Math.max(1, heat);
  drawLand(); }
function drawLand(){ const [p, q] = PQ, Nn = p * q, y = .5 - Math.log(p) / Math.log(Nn), f = +$('lt').value / 100, t = f * y * y / 2; $('ltv').textContent = num(f, 2);
  const d = y * y - 2 * t, zs = d >= 0 ? [[0, Math.sqrt(d)], [0, -Math.sqrt(d)]] : [[Math.sqrt(-d), 0], [-Math.sqrt(-d), 0]];
  const W0 = 480, H0 = 300, cx = 240, cy = 150, R0 = 110, X = u => cx + u / y * R0, Y = v => cy - v / y * R0;
  let s = `<line x1="20" x2="${W0 - 20}" y1="${cy}" y2="${cy}" stroke="var(--s1)" stroke-width="2" opacity=".5"/><line x1="${cx}" x2="${cx}" y1="14" y2="${H0 - 14}" stroke="var(--line)"/>` + txt(W0 - 120, cy - 8, 'the line', 'fill="var(--s1)"');
  s += `<line x1="${cx}" x2="${cx}" y1="${Y(y)}" y2="${Y(-y)}" stroke="var(--muted)" stroke-dasharray="3 3"/>` + txt(cx + 8, Y(y) + 4, '½ − σ') + txt(cx + 8, Y(-y) + 4, '−(½ − σ)');
  zs.forEach(z => s += `<circle cx="${X(z[0]).toFixed(1)}" cy="${Y(z[1]).toFixed(1)}" r="7" fill="var(--s2)"/>`);
  svg('c-land', W0, H0, 'the launched pair landing on the line', s);
  const land = Math.abs(y * y - 2 * (y * y / 2)) < 1e-15;
  const solve = zs.every(z => Math.abs(z[0] * z[1]) < 1e-18 && Math.abs(z[0] * z[0] - z[1] * z[1] + (y * y - 2 * t)) < 1e-12 * y * y);   // z² + (y² − 2t) = 0, z on an axis
  $('c-land').dataset.ok = land && solve && y > 0; }
$('lt').oninput = drawLand;

function choose(p){ if (!isP(p) || p < 3) return; PQ = [p, nextP(p)]; $('pin').value = p; document.querySelectorAll('#pbtn .btn').forEach(b => b.classList.toggle('on', +b.dataset.p === p)); drawHole(); drawCircle(); drawFive(); }
$('pbtn').innerHTML = PAIRS.map(([p, q]) => `<button class="btn sm" data-p="${p}">${p}, ${q}</button>`).join(' ');
document.querySelectorAll('#pbtn .btn').forEach(b => b.onclick = () => choose(+b.dataset.p));
$('pin').onchange = () => { let p = Math.max(3, Math.floor(+$('pin').value)); while (!isP(p)) p++; choose(p); };
choose(11);
'''


def main():
    need(W + T + 'PairHole.lean', 'kerrDelta ((p + q) / 4) (√(p * q) / 2) r = (r - p / 2) * (r - q / 2)',
         '8 * π * ((p + q) / 4 - √(p * q) / 2) = 2 * π * (√q - √p) ^ 2', '(√(p * q) / 2) ^ 2 / (p / 2) = q / 2')
    need(W + 'Dec18/TurokCmHartnollMp/HeckeHoles.lean', '(∀ r : ℝ, kerrDelta (lam / 4) (√q / 2) r ≠ 0) ↔ lam ^ 2 < 4 * q')
    need(W + T + 'PairJoins.lean', 'Real.sinh ((pairExp p q - 1 / 2) * Real.log (p * q)) ^ 2 = (q - p) ^ 2 / (4 * (p * q))')
    A, lam = golay_traces(), kloosterman_lambdas()
    prime = lambda n: n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))
    for p, q in ((11, 13), (163, 167), (23, 29), (89, 97), (139, 149), (1327, 1361)):   # the page's buttons, checked here apart from its script
        assert prime(p) and prime(q) and not any(prime(n) for n in range(p + 1, q)), (p, q)
        M, a, r, s = (p + q) / 4, math.sqrt(p * q) / 2, (q - p) / 2, math.log(p) / math.log(p * q)
        assert abs(M * M - a * a - r * r / 4) < 1e-9 * M * M and a < M < (1 + p * q) / 4
        assert abs(math.sinh((s - .5) * math.log(p * q)) ** 2 - (q - p) ** 2 / (4 * p * q)) < 1e-12
        sh = 4 * math.pi * (p + q) / 2 - 4 * math.pi * math.sqrt(p * q)
        assert abs(sh - 2 * math.pi * (math.sqrt(q) - math.sqrt(p)) ** 2) < 1e-9 and 2 * math.pi * r * r / ((p + q) / 2) <= sh + 1e-12
    ALL, p = [], 3
    while p < 600:   # the phase picture's 108 pairs of neighbouring primes, each within the rung's bounds
        q = next(k for k in range(p + 1, 2 * p + 3) if prime(k)); ALL.append((p, q)); p = q
    for p, q in ALL:
        m, r = (p + q) / 2, (q - p) / 2
        sh = 4 * math.pi * m - 4 * math.pi * math.sqrt(p * q)
        assert 2 * r <= m and 2 * math.pi * r * r / m <= sh + 1e-12 and sh <= 2 * math.pi * r * r / m + math.pi * r ** 4 / m ** 3 + 1e-12, (p, q)
    assert len(ALL) == 108
    golay_txt = ', '.join(f'{a:.4f}'.replace('-', '−') for a in A)
    N.build('pairhole', 'A pair of primes as a black hole', CITED, BODY.replace('__GOLAY_A__', golay_txt),
            SCRIPT.replace('__GOLAY_JS__', repr(A)).replace('__PZ__', repr(GOLAY_PZ)).replace('__KL__', repr(lam)),
            [('top-s', 'The reading'), ('pair-s', 'The pair'), ('circle-s', 'The circle'), ('codes-s', 'The codes'), ('phase-s', 'The phase'),
             ('five-s', 'Five readings'), ('open-s', 'Not said'), ('thm-s', 'The theorems')], {})


if __name__ == '__main__':
    main()
