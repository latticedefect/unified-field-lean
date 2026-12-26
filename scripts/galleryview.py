#!/usr/bin/env python3
"""scripts/galleryview.py — write dag/viewer/gallery.html: the pictures the proofs make, large and moving.

Five pictures, each computed in the browser from the definitions its caption names, each tied to Lean theorems whose
`#print axioms` line in dag/viewer/dec25.axioms.out (written by `scripts/dec25view.py --axioms`) must show only the
three standard axioms, or the generator stops:
  1. the half-plane of holes: the modular tiling, its two walls, the holes of the primes on the axis, the prime steps of
     Δ on the circle at their Satake angles (τ(p) for p < 2000, exact, from Jacobi's η³), a spinning hole crossing over;
  2. E₈: its 240 roots and 6720 edges, turning between two Coxeter planes;
  3. the Mixmaster billiard: one universe bouncing in the modular triangle, its epochs read as continued-fraction digits;
  4. a Conway–Coxeter frieze and its triangulation;
  5. Penrose's sky: the stars of an observer who speeds up, and the outline of a ball that stays a circle.
No library, no network. Run from the repo root with /usr/bin/python3."""
import html, json, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
OUT = P('dag', 'viewer', 'gallery.html')
AXF = P('dag', 'viewer', 'dec25.axioms.out')
STD = {'propext', 'Classical.choice', 'Quot.sound'}
sys.path.insert(0, P('scripts'))
import viewer_nav

# the theorems each picture rests on (full names, as `#print axioms` prints them)
LEAN = {
    'holes': ['RH.HoleComplexTime.flip_swaps_horizons', 'RH.HoleComplexTime.horizons_meet_iff', 'RH.HoleComplexTime.rung_fricke',
              'RH.HoleComplexTime.mass_is_distance', 'RH.HoleComplexTime.wave_distance', 'RH.HoleComplexTime.horizon_wall',
              'RH.HoleComplexTime.rp_iff_circle', 'RH.PictureJoins.LehmerTurn.deligne_lehmer_iff_rapidity', 'RH.PictureJoins.LehmerTurn.no_quarter_turn_lt'],
    'e8': ['RH.ColourStack.glue_bijOn', 'RH.ColourStack.crystals_are_E8', 'RH.ColourStack.hole_is_four_crystals', 'RH.ColourStack.word_steps',
           'RH.ColourStack.tetracode_gap'],
    'billiard': ['RH.ColeyProblems.ringstrom', 'RH.ColeyProblems.bs3_mixmaster', 'RH.ColeyProblems.bs2B_gauss', 'RH.HalphenFlow.every_universe_modular'],
    'frieze': ['RH.PositiveGeometry.exists_unique_tri', 'RH.LensIndex.tri_plucker_le_fib', 'RH.LensIndex.fib_attained', 'RH.LensIndex.tri_index_one',
               'RH.LensDet.row_det', 'RH.LensSturm.chain_index'],
    'sky': ['RH.PenroseSky.sky_moebius', 'RH.PenroseSky.ball_stays_round', 'RH.PenroseSky.boost_sky', 'RH.PenroseSky.vacuum_sky',
            'RH.PenroseSky.rp_iff_sky_turns'],
}


def axioms():
    ax = {}
    for m in re.finditer(r"'(\S+)' depends on axioms: \[([^\]]*)\]", open(AXF, encoding='utf-8').read(), re.S):
        ax[m.group(1)] = sorted(a.strip() for a in m.group(2).replace('\n', ' ').split(',') if a.strip())
    return ax


def tau_upto(N):
    """τ(1..N) exactly: Δ = q ∏(1 − qⁿ)²⁴ = q (Σ_k (−1)^k (2k + 1) q^{k(k+1)/2})⁸, Jacobi's identity for η³."""
    eta3 = [0] * N
    k = 0
    while k * (k + 1) // 2 < N:
        eta3[k * (k + 1) // 2] = (-1) ** k * (2 * k + 1)
        k += 1
    sparse = [(i, c) for i, c in enumerate(eta3) if c]
    s = [1] + [0] * (N - 1)
    for _ in range(8):
        t = [0] * N
        for i, c in sparse:
            for j in range(N - i):
                if s[j]:
                    t[i + j] += c * s[j]
        s = t
    return [None] + s[:N]      # τ(m) = s[m − 1]; index from 1


def main():
    ax = axioms()
    badges = {}
    for key, names in LEAN.items():
        for n in names:
            a = ax.get(n)
            if a is None or not set(a) <= STD:
                sys.exit(f'gallery: {n} has no standard axiom line in {os.path.relpath(AXF, ROOT)}')
            badges[n] = a
    N = 2000
    t = tau_upto(N)
    tau = lambda m: t[m] if m >= 1 else 0
    if [tau(m) for m in (2, 3, 5, 7, 11, 13)] != [-24, 252, 4830, -16744, 534612, -577738]:
        sys.exit('gallery: τ is wrong')
    primes = [p for p in range(2, N) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
    steps = []
    for p in primes:
        x = tau(p) / p ** 5.5
        if abs(x) > 2:
            sys.exit(f'gallery: τ({p}) is outside the band')       # Deligne's bound, as a check of the numbers
        if (p ** 11 + 1 - tau(p)) % 691:
            sys.exit(f'gallery: 691 does not divide p¹¹ + 1 − τ(p) at {p}')
        steps.append([p, x])
    data = {'steps': steps, 'badges': badges, 'lean': LEAN}
    css = open(P('scripts', 'towerview.py'), encoding='utf-8').read()
    css = css[css.index('<style>'):css.index('</style>') + len('</style>')]
    page = PAGE.replace('__CSS__', css).replace('__NAV__', viewer_nav.nav_for('gallery.html')).replace(
        '__DATA__', json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/'))
    with open(OUT, 'w', encoding='utf-8') as h:
        h.write(page)
    print(f'gallery: 5 pictures, {sum(len(v) for v in LEAN.values())} theorems all on the standard axioms; τ(p) at {len(steps)} primes below {N}, '
          f'all in the band, 691 dividing p¹¹ + 1 − τ(p) at every one; wrote dag/viewer/gallery.html ({os.path.getsize(OUT) // 1024} KB)')


PAGE = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Gallery: the pictures the proofs make</title>
__CSS__
<style>
main{max-width:1180px}
.pic{margin:26px 0 40px} .pic h2{font-size:22px;margin:0 0 4px;color:var(--ink)} .pic .sub{color:var(--muted);margin:0 0 12px;font-size:14.5px}
.stage{position:relative;background:var(--panel);border:1px solid var(--line);border-radius:10px;overflow:hidden}
.stage canvas{display:block;width:100%}
.bar{display:flex;gap:14px;flex-wrap:wrap;align-items:center;font-size:13px;margin:10px 2px}
.bar button{font:13px var(--sans);padding:4px 12px;border:1px solid var(--line);border-radius:6px;background:var(--soft);color:var(--ink);cursor:pointer}
.bar input[type=range]{width:200px;vertical-align:middle} .bar .mono{min-width:60px;display:inline-block}
.cap{display:grid;grid-template-columns:minmax(0,1.5fr) minmax(0,1fr);gap:22px;margin-top:8px}
.cap p{margin:6px 0;font-size:14.5px;line-height:1.55} .cap .note{font-size:13px}
.thm{font:12px var(--mono);line-height:1.7} .thm span{color:#2f7d4f;margin-left:6px}
.chk{font-size:13px;margin:6px 0;color:var(--ink)} .chk b{color:#2f7d4f}
@media (max-width:900px){.cap{grid-template-columns:1fr}}
</style>
</head>
<body>
<header>
  <h1>Gallery</h1>
  <nav class="sec"><a href="#holes">The half-plane of holes</a><a href="#e8">E₈</a><a href="#billiard">The Mixmaster billiard</a><a href="#frieze">A frieze</a><a href="#sky">Penrose's sky</a></nav>
  <details><summary>Pages ▾</summary><nav>__NAV__</nav></details>
</header>
<main>
<p class="lede" style="margin-top:18px">The pictures the proofs make. Each is computed in your browser from the definitions its caption names, and each rests on
theorems that print only Lean's three standard axioms. They move; press play, or drag.</p>

<section class="pic" id="holes"><h2>The half-plane of holes</h2>
<p class="sub">Every spinning hole is a point of the modular half-plane. The vacuum's holes stand on one wall, the waves of Δ on the other, and the distance from the corner is a rapidity.</p>
<div class="stage"><canvas id="cH"></canvas></div>
<div class="bar"><button id="hPlay">❚❚ pause</button><label>spin a/M <input id="hSpin" type="range" min="0.42" max="1.7" step="0.002" value="0.6"></label><span class="mono" id="hOut"></span>
<label><input type="checkbox" id="hWaves" checked> Δ at the primes below 2000</label><label><input type="checkbox" id="hPrimes" checked> the holes of the primes</label>
<label><input type="checkbox" id="hRings" checked> circles of rapidity</label></div>
<div class="cap"><div>
<p>The tiles are the images of one fundamental domain under the modular group. A Kerr hole of mass <i>M</i> and spin <i>a</i> puts its two horizons on the imaginary
axis, at <i>i r₊/a</i> and <i>i r₋/a</i>; their product is one, so the flip <i>τ ↦ −1/τ</i> exchanges them, and they meet at the corner <i>i</i> exactly at full spin.
The mass over the spin is the cosh of the hyperbolic distance to <i>i</i>; the dashed circles are the points at rapidity ½, 1, 3/2, 2 from it. The hole of a prime
<i>q</i> (mass <i>(q + 1)/4</i>, spin <i>√q/2</i>, the vacuum's Hecke value) sits at <i>i√q</i> and at <i>i/√q</i>, the fixed point of Fricke's involution of level <i>q</i>:
rapidity ½ log <i>q</i>.</p>
<p>Past full spin the two points leave the axis for the unit circle, the other wall of the modular table. The hole of a wave of value <i>λ_p</i> has
<i>a/M = 2√p/λ_p</i>, so Ramanujan's bound is the statement that every wave's points lie on that circle. Drawn on it: the prime steps of Δ, at the angle θ with
<i>τ(p) = 2p^{11/2} cos θ</i>, computed exactly for every prime below 2000, red where τ(p) &gt; 0 and blue where it is negative. Lehmer's statement keeps every one away
from the two ends of the circle, where τ(p) would be 0; Deligne's bound and Lehmer's statement together say each sits at a finite rapidity <i>u</i> with
|τ(p)| = 2p^{11/2}/cosh <i>u</i>, and that <i>u</i> is its distance from <i>i</i>. The inset is the histogram of those angles against Sato and Tate's law.</p>
<div class="chk" id="hChk"></div></div><div class="thm" id="hThm"></div></div>
</section>

<section class="pic" id="e8"><h2>E₈: four coloured crystals, 240 roots, 6720 edges</h2>
<p class="sub">Four close-packed crystals whose colours are glued by the tetracode are E₈, state for state; and for every hole, M⁴ − M²a² + a⁴ is E₈'s theta function at its time.</p>
<div class="stage"><canvas id="cE"></canvas></div>
<div class="bar"><button id="ePlay">❚❚ pause</button><label>turn <input id="eTurn" type="range" min="0" max="6.283" step="0.001" value="0"></label><span class="mono" id="eOut"></span></div>
<div class="cap"><div>
<p>The 240 roots of E₈, projected on a plane where its Coxeter element turns by 2π/30: eight rings of thirty. Every root has 56 neighbours at angle 60°, and the
6720 edges between them are drawn faint. As the picture turns, the plane moves through the four-dimensional space spanned by two of the Coxeter element's
planes, pausing at each, and the rings of the second plane come into view. In the tree E₈ is the lattice of states of four close-packed crystals whose three colours are glued by the
tetracode, and the picture is coloured that way: the page finds four orthogonal copies of the hexagonal layer's lattice among the roots and gives each root its word,
the colour of its shadow in each layer. The words that occur are exactly the nine of the tetracode. The 24 white roots, word 0000, are the steps inside the
layers; each other word is carried by 27 roots, drawn filled for <i>w</i> and hollow for −<i>w</i>, one colour for each of the four lines of the code. Every nonzero
word has weight 3, so a root that changes colour changes it in three layers at once, each by a third of a step squared: 3 · ⅔ = 2. Its theta function is the sum over
those states, and at the complex time of a spinning hole it is the hole's mass–spin quartic over the fourth power of its size.</p>
<div class="chk" id="eChk"></div></div><div class="thm" id="eThm"></div></div>
</section>

<section class="pic" id="billiard"><h2>The Mixmaster billiard: one universe bouncing toward its singularity</h2>
<p class="sub">A closed universe near its big bang runs through Kasner epochs; their sequence is a geodesic in the modular triangle, read as a continued fraction.</p>
<div class="stage"><canvas id="cB"></canvas></div>
<div class="bar"><button id="bPlay">❚❚ pause</button><button id="bNew">another universe</button><label>speed <input id="bSpeed" type="range" min="1" max="60" step="1" value="12"></label><span class="mono" id="bOut"></span></div>
<div class="cap"><div>
<p>The billiard of the vacuum Bianchi IX singularity is the geodesic flow on the modular table, the triangle drawn here with its cusp up. One generic universe is one
geodesic; each time it leaves the triangle it is brought back by the modular group, a bounce off a wall. Run long enough, the trace fills the triangle with the
hyperbolic measure, denser near the bottom: the billiard is ergodic, and the tree proves it, with the past attractor of every generic Bianchi IX universe inside the
Mixmaster attractor and with no hypothesis of expansion. The numbers along the bottom are the eras: the counts of translations between two inversions, which are the
continued-fraction digits of the geodesic's end, the Gauss map's iterates. Their frequencies, in the inset, approach the Gauss–Kuzmin law log₂(1 + 1/(k(k + 2))); the
Gauss map approaches equilibrium within (5/6)ⁿ log 2 on every set.</p>
<div class="chk" id="bChk"></div></div><div class="thm" id="bThm"></div></div>
</section>

<section class="pic" id="frieze"><h2>A frieze of Conway and Coxeter</h2>
<p class="sub">A triangulation of a polygon is a whole point of the positive Grassmannian, a bench of Penrose's lenses, and a frieze of whole numbers.</p>
<div class="stage"><canvas id="cF"></canvas></div>
<div class="bar"><button id="fPlay">❚❚ pause</button><button id="fFlip">flip a diagonal</button><label>polygon <input id="fN" type="range" min="5" max="14" step="1" value="9"></label><span class="mono" id="fOut"></span>
<label><input type="checkbox" id="fZig"> the zigzag</label></div>
<div class="cap"><div>
<p>Write the triangles at each vertex along a row and continue by the rule that every diamond <i>b; a d; c</i> has <i>ad − bc = 1</i>: the rows close up into a frieze
of whole numbers, framed by 0s and 1s and repeating with a glide. Each frieze is a triangulation, each triangulation a whole point of the positive Grassmannian
<i>Gr(2, n)</i> with unit boundary minors, and each such point a bench of Penrose's lenses that turns every ray upside down. Its entries are the Plücker
coordinates of that point, at most the Fibonacci number <i>F(n − 1)</i>, reached by the zigzags; the row of its lenses has exactly one negative square, its one focus,
and determinant −1. The animation flips one diagonal at a time and the frieze rearranges itself.</p>
<div class="chk" id="fChk"></div></div><div class="thm" id="fThm"></div></div>
</section>

<section class="pic" id="sky"><h2>Penrose's sky: a moving ball still looks round</h2>
<p class="sub">A change of observer moves the stars by a Möbius map, which takes circles to circles. One complex speed zooms the sky and turns it.</p>
<div class="stage"><canvas id="cS"></canvas></div>
<div class="bar"><button id="sPlay">❚❚ pause</button><label>rapidity η <input id="sEta" type="range" min="0" max="2.6" step="0.005" value="0"></label><span class="mono" id="sOut"></span>
<label>turn φ <input id="sPhi" type="range" min="0" max="6.283" step="0.005" value="0"></label></div>
<div class="cap"><div>
<p>The whole sky seen by an observer, drawn by stereographic projection from the direction behind, so that the direction of travel is the centre and circles on the
sky stay circles on the page. As the observer speeds up along the line of sight with rapidity η, every star moves by <i>w ↦ e^{−η} w</i>: the sky crowds forward,
and the stars ahead brighten and turn blue while those behind fade and redden (the Doppler factor, drawn here for the colour only). The orange ring is the outline of a
ball off to one side: under every change of observer it goes to a circle, so the Lorentz contraction of a moving ball cannot be seen (Penrose, and Terrell, 1959).
A turn φ about the line of sight turns the whole sky. In the tree the same matrix of trace <i>2cosh(z/2)</i>, <i>z = η + iφ</i>, is a Hecke step: the vacuum's value
<i>q + 1</i> is √q times the trace of the boost of rapidity log <i>q</i>, and Ramanujan's bound says the waves only turn the sky, never zoom it.</p>
<div class="chk" id="sChk"></div></div><div class="thm" id="sThm"></div></div>
</section>

<footer class="note" style="margin:20px 0 40px">Generated by <code>scripts/galleryview.py</code>. The theorems under each picture print only <code>propext</code>,
<code>Classical.choice</code>, <code>Quot.sound</code> in <code>dag/viewer/dec25.axioms.out</code>; τ(p) is computed exactly by the generator from Jacobi's identity for η³ and
checked against Ramanujan's congruence mod 691 and Deligne's band at every prime below 2000. The pictures are computations, not proofs.</footer>
</main>
<script>
const D = __DATA__;
const $ = id => document.getElementById(id);
const css = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim() || '#888';
const PAL = () => ({ink: css('--ink'), muted: css('--muted'), panel: css('--panel'), grid: css('--grid'), line: css('--line'), matter: css('--matter'), hi: css('--hi'),
  photon: css('--photon'), accent: css('--accent'), soft: css('--soft')});
function rgba(c, a) { const d = document.createElement('div'); d.style.color = c; document.body.appendChild(d); const m = getComputedStyle(d).color.match(/[\d.]+/g); d.remove();
  return `rgba(${m[0]},${m[1]},${m[2]},${a})`; }
function setup(id, ratio) { const cv = $(id), w = cv.parentElement.clientWidth, dpr = window.devicePixelRatio || 1; cv.width = w * dpr; cv.height = w * ratio * dpr;
  cv.style.height = (w * ratio) + 'px'; const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); return {cv, g, W: w, H: w * ratio}; }
function thms(id, key) { $(id).innerHTML = '<div style="color:var(--muted);margin-bottom:4px">rests on, each on the standard axioms:</div>' +
  D.lean[key].map(n => `<div>${n}<span>✓</span></div>`).join(''); }
function looper(btn, step) { let on = true, raf = 0, vis = true; const b = $(btn);
  const tick = t => { if (on && vis) step(t); raf = requestAnimationFrame(tick); };
  b.onclick = () => { on = !on; b.textContent = on ? '❚❚ pause' : '▶ play'; };
  new IntersectionObserver(es => es.forEach(e => vis = e.isIntersecting)).observe(b.closest('.pic'));
  raf = requestAnimationFrame(tick); return {pause() { on = false; b.textContent = '▶ play'; }}; }
const mob = (m, z) => { const [a, b, c, d] = m, nr = a * z[0] + b, ni = a * z[1], dr = c * z[0] + d, di = c * z[1], q = dr * dr + di * di; return [(nr * dr + ni * di) / q, (ni * dr - nr * di) / q]; };

/* ---------------- 1. the half-plane of holes ---------------- */
(function () {
  let S, pal, tiles = [];
  const VX = 2.45, VY = 3.05;
  function build() {
    S = setup('cH', 0.62); pal = PAL(); tiles = [];
    const sc = S.W / (2 * VX), X = x => S.W / 2 + sc * x, Y = y => S.H - sc * y * (S.H / (sc * VY));
    // fundamental domain halves, sampled
    const top = 7, left = [], right = [];
    for (let k = 0; k <= 24; k++) { const t = Math.PI / 2 + (Math.PI / 6) * k / 24; left.push([Math.cos(t), Math.sin(t)]); }
    for (let k = 0; k <= 30; k++) left.push([-0.5, Math.sqrt(3) / 2 * Math.pow(top / (Math.sqrt(3) / 2), k / 30)]);
    for (let k = 30; k >= 0; k--) left.push([0, 1 * Math.pow(top, k / 30)]);
    left.forEach(([x, y]) => right.push([-x, y]));
    const seen = new Set(), queue = [[1, 0, 0, 1]], gens = [[1, 1, 0, 1], [1, -1, 0, 1], [0, -1, 1, 0]];
    const key = m => { let [a, b, c, d] = m; if (a < 0 || (a === 0 && b < 0)) { a = -a; b = -b; c = -c; d = -d; } return a + ',' + b + ',' + c + ',' + d; };
    seen.add(key(queue[0]));
    while (queue.length && tiles.length < 4000) {
      const m = queue.shift(), cen = mob(m, [0, 2]);
      if (cen[1] < 0.004 || Math.abs(cen[0]) > VX + 1) continue;
      tiles.push({L: left.map(z => mob(m, z)), R: right.map(z => mob(m, z)), par: tiles.length});
      for (const g of gens) { const n = [m[0] * g[0] + m[1] * g[2], m[0] * g[1] + m[1] * g[3], m[2] * g[0] + m[3] * g[2], m[2] * g[1] + m[3] * g[3]], k = key(n);
        if (!seen.has(k)) { seen.add(k); queue.push(n); } }
    }
    S.X = X; S.Y = y => S.H - y * (S.H / VY); S.sc = S.W / (2 * VX); S.sy = S.H / VY;
  }
  const steps = D.steps, sel = steps.map(([p, x]) => ({p, x, th: Math.acos(Math.min(1, Math.abs(x) / 2))}));
  let spin = +$('hSpin').value, dir = 1, trail = [];
  let bg = null;
  function background() {
    bg = document.createElement('canvas'); bg.width = S.cv.width; bg.height = S.cv.height; const g = bg.getContext('2d'); g.setTransform(S.cv.width / S.W, 0, 0, S.cv.height / S.H, 0, 0);
    const W = S.W, H = S.H, X = x => W / 2 + S.sc * x, Y = y => H - S.sy * y;
    g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    const fillPoly = (pts, col) => { g.beginPath(); pts.forEach((z, i) => { const px = X(z[0]), py = Y(Math.min(z[1], VY + 1)); i ? g.lineTo(px, py) : g.moveTo(px, py); }); g.closePath(); g.fillStyle = col; g.fill(); };
    const tA = rgba(pal.ink, 0.045), tB = rgba(pal.ink, 0.0), edge = rgba(pal.ink, 0.13);
    tiles.forEach(t => { fillPoly(t.L, tA); fillPoly(t.R, tB); });
    g.strokeStyle = edge; g.lineWidth = 0.6; tiles.forEach(t => [t.L, t.R].forEach(pts => { g.beginPath(); pts.forEach((z, i) => { const px = X(z[0]), py = Y(Math.min(z[1], VY + 1)); i ? g.lineTo(px, py) : g.moveTo(px, py); }); g.stroke(); }));
    // circles of rapidity about i: centre i·cosh d, radius sinh d
    if ($('hRings').checked) { g.setLineDash([4, 5]); g.strokeStyle = rgba(pal.muted, 0.7); g.lineWidth = 1;
      [0.5, 1, 1.5, 2].forEach(d => { g.beginPath(); g.ellipse(X(0), Y(Math.cosh(d)), S.sc * Math.sinh(d), S.sy * Math.sinh(d), 0, 0, 2 * Math.PI); g.stroke();
        g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('u = ' + d, X(Math.sinh(d)) + 4, Y(Math.cosh(d)) - 4); }); g.setLineDash([]); }
    // the two walls
    g.lineWidth = 3; g.strokeStyle = rgba(pal.hi, 0.9); g.beginPath(); g.moveTo(X(0), Y(0.0)); g.lineTo(X(0), Y(VY)); g.stroke();
    g.strokeStyle = rgba(pal.photon, 0.95); g.beginPath(); g.ellipse(X(0), Y(0), S.sc, S.sy, 0, Math.PI, 2 * Math.PI); g.stroke();
    g.font = '12px ' + css('--sans'); g.fillStyle = pal.ink; g.fillText('Re z = 0: the vacuum\'s holes', X(0) + 8, Y(VY) + 16);
    g.fillText('|z| = 1: the waves, under Ramanujan\'s bound', X(0.91) + 8, Y(0.40));
    // the prime holes
    if ($('hPrimes').checked) [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].forEach(q => { [Math.sqrt(q), 1 / Math.sqrt(q)].forEach((y, k) => { if (y > VY) return;
      g.beginPath(); g.arc(X(0), Y(y), k ? 3 : 4.2, 0, 2 * Math.PI); g.fillStyle = pal.matter; g.fill(); g.strokeStyle = pal.panel; g.lineWidth = 1.2; g.stroke();
      if (!k) { g.fillStyle = pal.ink; g.font = '11px ' + css('--mono'); g.fillText('q=' + q, X(0) - 40, Y(y) + 4); } }); });
    // the prime steps of Δ on the circle
    if ($('hWaves').checked) sel.forEach(s => { [1, -1].forEach(sg => { const x = sg * Math.sin(s.th), y = Math.cos(s.th);
      g.beginPath(); g.arc(X(x), Y(y), 2.3, 0, 2 * Math.PI); g.fillStyle = s.x > 0 ? rgba(pal.hi, 0.75) : rgba(pal.matter, 0.75); g.fill(); }); });
    // the corner
    g.beginPath(); g.arc(X(0), Y(1), 6, 0, 2 * Math.PI); g.fillStyle = pal.ink; g.fill(); g.fillStyle = pal.panel; g.beginPath(); g.arc(X(0), Y(1), 2.5, 0, 2 * Math.PI); g.fill();
    g.fillStyle = pal.ink; g.font = '13px ' + css('--sans'); g.fillText('i', X(0) + 9, Y(1) + 16);
  }
  function draw() {
    const g = S.g, W = S.W, H = S.H, X = x => W / 2 + S.sc * x, Y = y => H - S.sy * y;
    if (!bg) background(); g.drawImage(bg, 0, 0, W, H);
    // the spinning hole
    const r = spin, pts = r < 1 ? [[0, (1 + Math.sqrt(1 - r * r)) / r], [0, (1 - Math.sqrt(1 - r * r)) / r]] : [[Math.sqrt(1 - 1 / (r * r)), 1 / r], [-Math.sqrt(1 - 1 / (r * r)), 1 / r]];
    trail.push(pts); if (trail.length > 70) trail.shift();
    trail.forEach((p, i) => p.forEach(z => { g.beginPath(); g.arc(X(z[0]), Y(Math.min(z[1], VY)), 2 + 3 * i / trail.length, 0, 2 * Math.PI); g.fillStyle = rgba(pal.accent, 0.08 + 0.4 * i / trail.length); g.fill(); }));
    pts.forEach(z => { g.beginPath(); g.arc(X(z[0]), Y(Math.min(z[1], VY)), 7, 0, 2 * Math.PI); g.fillStyle = pal.accent; g.fill(); g.lineWidth = 2; g.strokeStyle = pal.panel; g.stroke(); });
    const d = r < 1 ? Math.log((1 + Math.sqrt(1 - r * r)) / r) : Math.acosh(r);
    g.fillStyle = pal.ink; g.font = '13px ' + css('--sans'); g.fillText(`a spinning hole, a/M = ${r.toFixed(3)}: rapidity ${d.toFixed(3)} from i` + (r < 1 ? ', two horizons' : ', past full spin'), 14, 22);
    // inset: Sato–Tate
    const iw = 250, ih = 110, ix = W - iw - 16, iy = 16; g.fillStyle = rgba(pal.panel, 0.92); g.fillRect(ix - 8, iy - 6, iw + 16, ih + 30); g.strokeStyle = pal.line; g.strokeRect(ix - 8, iy - 6, iw + 16, ih + 30);
    const B = 18, h = Array(B).fill(0); sel.forEach(s => { const th = Math.acos(s.x / 2); h[Math.min(B - 1, Math.floor(th / Math.PI * B))]++; });
    const mx = Math.max(...h, sel.length / B * 2 / Math.PI * 1.1 * Math.PI / 2); h.forEach((c, i) => { const bh = ih * c / mx; g.fillStyle = rgba(pal.matter, 0.7); g.fillRect(ix + i * iw / B + 1, iy + ih - bh, iw / B - 2, bh); });
    g.beginPath(); for (let k = 0; k <= 60; k++) { const th = Math.PI * k / 60, v = sel.length * (2 / Math.PI) * Math.sin(th) ** 2 * (Math.PI / B); const px = ix + iw * th / Math.PI, py = iy + ih - ih * v / mx; k ? g.lineTo(px, py) : g.moveTo(px, py); }
    g.strokeStyle = pal.hi; g.lineWidth = 2; g.stroke(); g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('angles θ_p of Δ, p < 2000; curve (2/π) sin²θ', ix - 4, iy + ih + 18);
    $('hOut').textContent = r.toFixed(3);
  }
  build(); thms('hThm', 'holes');
  const prod = (() => { const r = 0.6, a = (1 + Math.sqrt(1 - r * r)) / r, b = (1 - Math.sqrt(1 - r * r)) / r; return a * b; })();
  const lehmer = sel.every(s => s.x !== 0), inband = sel.every(s => Math.abs(s.x) <= 2);
  $('hChk').innerHTML = `<b>✓</b> ${sel.length} primes below 2000: every step of Δ in the band (${inband}), none at the quarter turn (${lehmer}), 691 ∣ p¹¹ + 1 − τ(p) at every one (checked by the generator); the two horizons' product is ${prod.toFixed(12)}.`;
  $('hSpin').oninput = () => { spin = +$('hSpin').value; anim.pause(); draw(); };
  ['hWaves', 'hPrimes', 'hRings'].forEach(id => $(id).onchange = () => { bg = null; draw(); });
  const anim = looper('hPlay', () => { spin += dir * 0.0035; if (spin > 1.7 || spin < 0.42) dir = -dir; $('hSpin').value = spin; draw(); });
  addEventListener('resize', () => { build(); bg = null; draw(); }); draw();
})();

/* ---------------- 2. E₈ ---------------- */
(function () {
  const roots = []; for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) for (const si of [1, -1]) for (const sj of [1, -1]) { const r = Array(8).fill(0); r[i] = si; r[j] = sj; roots.push(r); }
  for (let m = 0; m < 256; m++) { let neg = 0; const r = []; for (let i = 0; i < 8; i++) { const s = (m >> i) & 1 ? -0.5 : 0.5; if (s < 0) neg++; r.push(s); } if (neg % 2 === 0) roots.push(r); }
  const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0), refl = (r, w) => { const c = 2 * dot(w, r) / dot(r, r); return w.map((x, i) => x - c * r[i]); };
  const simple = [[0.5, -0.5, -0.5, -0.5, -0.5, -0.5, -0.5, 0.5], [1, 1, 0, 0, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0, 0, 0], [0, 0, 0, -1, 1, 0, 0, 0], [0, 0, 0, 0, -1, 1, 0, 0], [0, 0, 0, 0, 0, -1, 1, 0]];
  const cox = w => { let u = w.slice(); for (let k = 7; k >= 0; k--) u = refl(simple[k], u); return u; };
  const plane = (m, seed) => { let P = Array(8).fill(0), Q = Array(8).fill(0), w = seed.slice(); for (let k = 0; k < 30; k++) { for (let i = 0; i < 8; i++) { P[i] += Math.cos(2 * Math.PI * m * k / 30) * w[i]; Q[i] += Math.sin(2 * Math.PI * m * k / 30) * w[i]; } w = cox(w); }
    const n = Math.sqrt(dot(P, P)); P = P.map(x => x / n); const q = Q.map((x, i) => x - dot(Q, P) * P[i]); const nq = Math.sqrt(dot(q, q)); return [P, q.map(x => x / nq)]; };
  const [P1, Q1] = plane(1, [1, 0.3, 0.7, 0.1, 0.9, 0.2, 0.5, 0.4]);
  let [P2, Q2] = plane(7, [0.2, 1, 0.4, 0.8, 0.3, 0.6, 0.1, 0.9]);
  // make the second plane orthogonal to the first (it is, up to rounding)
  const orth = (v, bs) => { let u = v.slice(); bs.forEach(b => { const c = dot(u, b); u = u.map((x, i) => x - c * b[i]); }); const n = Math.sqrt(dot(u, u)); return u.map(x => x / n); };
  P2 = orth(P2, [P1, Q1]); Q2 = orth(Q2, [P1, Q1, P2]);
  const edges = []; for (let i = 0; i < 240; i++) for (let j = i + 1; j < 240; j++) if (Math.abs(dot(roots[i], roots[j]) - 1) < 1e-9) edges.push([i, j]);
  const nb = roots.map((r, i) => edges.filter(e => e[0] === i || e[1] === i).length);
  const ring = roots.map(r => Math.hypot(dot(r, P1), dot(r, Q1))), rings = [...new Set(ring.map(x => x.toFixed(3)))].map(Number).sort((a, b) => a - b);
  // the four crystals: four orthogonal A₂ inside E₈, found greedily (each is the lattice of one close-packed layer, its three colours A₂*/A₂ = ℤ/3)
  const A2 = [], perp = r => A2.every(([x, y]) => Math.abs(dot(r, x)) < 1e-9 && Math.abs(dot(r, y)) < 1e-9);
  for (let i = 0; i < 240 && A2.length < 4; i++) { const r = roots[i]; if (!perp(r)) continue; const j = roots.findIndex(t => perp(t) && Math.abs(dot(r, t) + 1) < 1e-9); if (j >= 0) A2.push([r, roots[j]]); }
  // a root's word: in each crystal, the colour of its shadow, (v·α + 2v·β) mod 3
  const word = roots.map(v => A2.map(([al, be]) => (((Math.round(dot(v, al)) + 2 * Math.round(dot(v, be))) % 3) + 3) % 3));
  const wk = w => w.join(''), neg = w => w.map(x => (3 - x) % 3), cnt = {}; word.forEach(w => cnt[wk(w)] = (cnt[wk(w)] || 0) + 1);
  const words = Object.keys(cnt).map(k => k.split('').map(Number)), zero = '0000', nz = words.filter(w => wk(w) !== zero);
  const closed = words.every(u => words.every(v => cnt[wk(u.map((x, i) => (x + v[i]) % 3))] !== undefined)), wt = nz.map(w => w.filter(x => x).length);
  const lines = []; nz.forEach(w => { if (!lines.some(l => wk(l) === wk(neg(w)))) lines.push(w); });
  const lineOf = word.map(w => wk(w) === zero ? -1 : lines.findIndex(l => wk(l) === wk(w) || wk(l) === wk(neg(w)))), hollow = word.map(w => wk(w) !== zero && !lines.some(l => wk(l) === wk(w)));
  let S, pal, turn = 0, t = 0;
  const ease = t => { const q = Math.PI / 2, k = Math.floor(t / q), u = t / q - k, v = u < 0.3 ? 0 : u > 0.7 ? 1 : (1 - Math.cos(Math.PI * (u - 0.3) / 0.4)) / 2; return q * (k + v); };
  function build() { S = setup('cE', 0.62); pal = PAL(); }
  function draw() {
    const g = S.g, W = S.W, H = S.H, c = Math.cos(turn), s = Math.sin(turn), Xv = P1.map((x, i) => c * x + s * P2[i]), Yv = Q1.map((x, i) => c * x + s * Q2[i]);
    const R = Math.min(W, H) * 0.45 / 1.14, cx = W / 2, cy = H / 2 + 8, pt = roots.map(r => [cx + R * dot(r, Xv), cy + R * dot(r, Yv)]);
    g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    g.lineWidth = 0.55; g.strokeStyle = rgba(pal.ink, 0.085); g.beginPath(); edges.forEach(([i, j]) => { g.moveTo(pt[i][0], pt[i][1]); g.lineTo(pt[j][0], pt[j][1]); }); g.stroke();
    const cols = [pal.hi, pal.matter, pal.photon, '#3aa874'];
    pt.forEach((p, i) => { const col = lineOf[i] < 0 ? pal.ink : cols[lineOf[i]]; g.beginPath(); g.arc(p[0], p[1], lineOf[i] < 0 ? 4.2 : 3.6, 0, 2 * Math.PI);
      if (hollow[i]) { g.fillStyle = pal.panel; g.fill(); g.lineWidth = 1.6; g.strokeStyle = col; g.stroke(); } else { g.fillStyle = col; g.fill(); } });
    const at = Math.abs(Math.sin(turn)) < 0.004 ? 'the Coxeter plane of exponent 1: eight rings of thirty' : Math.abs(Math.cos(turn)) < 0.004 ? 'the Coxeter plane of exponent 7: eight rings of thirty' : 'turning between the Coxeter planes of exponents 1 and 7';
    g.fillStyle = pal.muted; g.font = '12px ' + css('--sans'); g.fillText(at, 14, 22);
    // legend: the zero word and the four lines ±w of the tetracode
    const lx = W - 236, ly = 18; g.fillStyle = rgba(pal.panel, 0.9); g.fillRect(lx - 10, ly - 8, 236, 26 + 18 * 5); g.strokeStyle = pal.line; g.strokeRect(lx - 10, ly - 8, 236, 26 + 18 * 5);
    g.font = '11px ' + css('--sans'); g.fillStyle = pal.muted; g.fillText('a root\'s word: its colour in each crystal', lx, ly + 6);
    const row = (k, col, txt, ring) => { const y = ly + 24 + 18 * k; g.beginPath(); g.arc(lx + 6, y - 4, 4, 0, 2 * Math.PI); g.fillStyle = col; g.fill();
      if (ring) { g.beginPath(); g.arc(lx + 18, y - 4, 4, 0, 2 * Math.PI); g.fillStyle = pal.panel; g.fill(); g.lineWidth = 1.5; g.strokeStyle = col; g.stroke(); }
      g.fillStyle = pal.ink; g.font = '11px ' + css('--mono'); g.fillText(txt, lx + 30, y); };
    row(0, pal.ink, '0000  ' + cnt[zero] + ' steps in the layers', false);
    lines.forEach((w, k) => row(k + 1, cols[k], wk(w) + ' ' + wk(neg(w)) + '  ' + (cnt[wk(w)] + cnt[wk(neg(w))]), true));
    $('eOut').textContent = (turn % (2 * Math.PI)).toFixed(2);
  }
  build(); thms('eThm', 'e8');
  $('eChk').innerHTML = `<b>✓</b> ${roots.length} roots, each with ${Math.min(...nb)} neighbours at inner product 1, ${edges.length} edges; in the first Coxeter plane ${rings.length} rings of ${240 / rings.length}. ` +
    `Four orthogonal A₂ found inside; the words of the roots are ${words.length} words of ℤ/3⁴, closed under addition (${closed}), every nonzero one of weight ${[...new Set(wt)].join(', ')}: the tetracode. ` +
    `${cnt[zero]} roots have word 0000 and ${[...new Set(nz.map(w => cnt[wk(w)]))].join(', ')} carry each of the ${nz.length} others.`;
  $('eTurn').oninput = () => { turn = +$('eTurn').value; t = turn; anim.pause(); draw(); };
  const anim = looper('ePlay', () => { t = (t + 0.0032) % (2 * Math.PI); turn = ease(t); $('eTurn').value = turn; draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 3. the Mixmaster billiard ---------------- */
(function () {
  // the billiard table is PGL₂(ℤ)\ℍ, the triangle 0 ≤ Re z ≤ ½, |z| ≥ 1. A geodesic with ends a (behind) and b (ahead) is reduced when −1 < a < 0 and b > 1;
  // its era is ⌊b⌋, and the next reduced geodesic is t ↦ 1/(t − ⌊b⌋) applied to both ends: the Gauss map on b, so the eras are b's continued-fraction digits.
  let S, pal, off, og, a, b, eras = [], counts = {}, nEra = 0, seed = 7, last = null;
  const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  const VX0 = -0.08, VX1 = 0.58, VY0 = 0.82, VY1 = 2.7;
  function build() { S = setup('cB', 0.62); pal = PAL(); off = document.createElement('canvas'); off.width = S.cv.width; off.height = S.cv.height; og = off.getContext('2d'); og.setTransform(S.cv.width / S.W, 0, 0, S.cv.height / S.H, 0, 0); }
  const sx = () => Math.min(S.W / (VX1 - VX0), S.H / (VY1 - VY0)), X = x => (S.W - sx() * (VX1 - VX0)) / 2 + (x - VX0) * sx(), Y = y => S.H - (y - VY0) * sx();
  function fold(x, y) { for (let k = 0; k < 400; k++) { x -= Math.round(x); const q = x * x + y * y; if (q < 1 - 1e-13) { x = -x / q; y = y / q; continue; } break; } return [Math.abs(x), y]; }
  function fresh() { a = -rnd() * 0.98 - 0.01; b = 1.01 + rnd() * 6; eras = []; counts = {}; nEra = 0; last = null; og.clearRect(0, 0, S.W, S.H); }
  function era() {
    const n = Math.floor(b), c = (a + b) / 2, r = (b - a) / 2, M = Math.max(24, 30 * n);
    // the arc of this geodesic from x = 0 to x = n, folded into the table
    const xs0 = 0, xs1 = Math.min(n, b - 1e-9);
    og.strokeStyle = rgba(nEra % 600 < 300 ? pal.matter : pal.hi, 0.13); og.lineWidth = 1; og.beginPath(); let pen = false;
    for (let k = 0; k <= M; k++) { const x = xs0 + (xs1 - xs0) * k / M, y = Math.sqrt(Math.max(0, r * r - (x - c) ** 2)); if (y < 1e-6) continue;
      const [fx, fy] = fold(x, y); if (fy > VY1 + 1) { pen = false; continue; }
      if (pen && last && Math.hypot(fx - last[0], fy - last[1]) < 0.25) og.lineTo(X(fx), Y(fy)); else og.moveTo(X(fx), Y(fy)); pen = true; last = [fx, fy]; }
    og.stroke();
    eras.push(n); if (eras.length > 40) eras.shift(); counts[n] = (counts[n] || 0) + 1; nEra++;
    const f = b - n; if (f < 1e-12) { fresh(); return; }
    const na = 1 / (a - n), nb = 1 / f; a = na; b = nb;            // the Gauss map, carried by the geodesic
    if (!(a > -1 && a < 0 && b > 1)) { a = Math.max(-0.999, Math.min(-1e-6, a)); }
  }
  function draw() {
    const g = S.g, W = S.W, H = S.H; g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    g.beginPath(); g.moveTo(X(0), Y(VY1)); g.lineTo(X(0), Y(1));
    for (let k = 0; k <= 60; k++) { const t = Math.PI / 2 - (Math.PI / 6) * k / 60; g.lineTo(X(Math.cos(t)), Y(Math.sin(t))); }
    g.lineTo(X(0.5), Y(VY1)); g.strokeStyle = rgba(pal.ink, 0.65); g.lineWidth = 1.6; g.stroke();
    g.drawImage(off, 0, 0, W, H);
    g.fillStyle = pal.muted; g.font = '12px ' + css('--sans'); g.fillText('the billiard table 0 ≤ Re z ≤ ½, |z| ≥ 1, the cusp above', 14, 22);
    g.fillStyle = pal.ink; g.font = '12px ' + css('--mono'); g.fillText('eras: ' + eras.join(' '), 14, H - 14);
    const iw = 210, ih = 110, ix = W - iw - 18, iy = 18, tot = Object.values(counts).reduce((s, v) => s + v, 0);
    g.fillStyle = rgba(pal.panel, 0.92); g.fillRect(ix - 8, iy - 6, iw + 16, ih + 30); g.strokeStyle = pal.line; g.strokeRect(ix - 8, iy - 6, iw + 16, ih + 30);
    for (let k = 1; k <= 8; k++) { const f = tot ? (counts[k] || 0) / tot : 0, gk = Math.log2(1 + 1 / (k * (k + 2))), bw = iw / 8;
      g.fillStyle = rgba(pal.matter, 0.75); g.fillRect(ix + (k - 1) * bw + 2, iy + ih - ih * f / 0.45, bw - 4, ih * f / 0.45);
      g.fillStyle = pal.hi; g.fillRect(ix + (k - 1) * bw + 2, iy + ih - ih * gk / 0.45 - 1.5, bw - 4, 3); g.fillStyle = pal.muted; g.font = '10px ' + css('--sans'); g.fillText(k, ix + (k - 0.5) * bw - 3, iy + ih + 11); }
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText(`era lengths 1…8 (${tot} eras) against Gauss–Kuzmin, red`, ix - 4, iy + ih + 24);
    $('bOut').textContent = tot + ' eras';
    const p1 = tot ? (counts[1] || 0) / tot : 0;
    $('bChk').innerHTML = `<b>✓</b> ${tot} eras; the share of length 1 is ${p1.toFixed(3)} against log₂(4/3) = ${Math.log2(4 / 3).toFixed(3)}, of length 2 ${(tot ? (counts[2] || 0) / tot : 0).toFixed(3)} against log₂(9/8) = ${Math.log2(9 / 8).toFixed(3)}.`;
  }
  build(); thms('bThm', 'billiard'); fresh();
  $('bNew').onclick = () => { seed = (seed * 48271) % 2147483647; fresh(); draw(); };
  const anim = looper('bPlay', () => { for (let k = 0; k < +$('bSpeed').value; k++) era(); draw(); });
  addEventListener('resize', () => { build(); fresh(); draw(); }); draw();
})();

/* ---------------- 4. a frieze ---------------- */
(function () {
  let S, pal, n = +$('fN').value, diags = [], seed = 11, frame = 0;
  const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  function triangulate(m, zig) { const ds = []; if (zig) { const tris = []; let lo = 0, hi = m - 1, t = 0; while (hi - lo >= 2) { if (t % 2 === 0) { tris.push([lo, lo + 1, hi]); lo++; } else { tris.push([lo, hi - 1, hi]); hi--; } t++; }
      const seen = new Set(); tris.forEach(tr => [[tr[0], tr[1]], [tr[1], tr[2]], [tr[0], tr[2]]].forEach(([x, y]) => { const d = Math.abs(x - y); if (d === 1 || d === m - 1) return; const k = Math.min(x, y) + ',' + Math.max(x, y); if (!seen.has(k)) { seen.add(k); ds.push([x, y]); } })); return ds; }
    (function split(v) { if (v.length <= 3) return; const k = 1 + Math.floor(rnd() * (v.length - 2)); if (k > 1) ds.push([v[0], v[k]]); if (k < v.length - 2) ds.push([v[k], v[v.length - 1]]); split(v.slice(0, k + 1)); split(v.slice(k)); })([...Array(m).keys()]); return ds; }
  const crosses = (a, b) => { const [p, q] = a[0] < a[1] ? a : [a[1], a[0]], [r, s] = b[0] < b[1] ? b : [b[1], b[0]]; return (p < r && r < q && q < s) || (r < p && p < s && s < q); };
  function counts(m, ds) { const c = Array(m).fill(1); ds.forEach(([a, b]) => { c[a]++; c[b]++; }); return c; }
  function flip(m, ds) { if (!ds.length) return ds; const i = Math.floor(rnd() * ds.length), [a, b] = ds[i], rest = ds.filter((_, k) => k !== i);
    // the two triangles on the diagonal: the vertices joined to both a and b
    const adj = (x, y) => (Math.abs(x - y) === 1 || Math.abs(x - y) === m - 1) || rest.some(d => (d[0] === x && d[1] === y) || (d[0] === y && d[1] === x));
    const cand = [...Array(m).keys()].filter(v => v !== a && v !== b && adj(v, a) && adj(v, b));
    const ok = cand.filter(v => !rest.some(d => crosses(d, [a, v]) || crosses(d, [b, v])));
    if (ok.length < 2) return ds; return [...rest, [ok[0], ok[1]]]; }
  function build() { S = setup('cF', 0.48); pal = PAL(); }
  function draw() {
    const g = S.g, W = S.W, H = S.H, c = counts(n, diags); g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    // the polygon
    const R = H * 0.36, cx = H * 0.48, cy = H * 0.52, V = k => [cx + R * Math.cos(2 * Math.PI * k / n - Math.PI / 2), cy + R * Math.sin(2 * Math.PI * k / n - Math.PI / 2)];
    g.lineWidth = 1.6; g.strokeStyle = rgba(pal.matter, 0.9); g.beginPath(); for (let k = 0; k <= n; k++) { const [x, y] = V(k % n); k ? g.lineTo(x, y) : g.moveTo(x, y); } g.stroke();
    g.strokeStyle = rgba(pal.hi, 0.85); diags.forEach(([a, b]) => { const p = V(a), q = V(b); g.beginPath(); g.moveTo(p[0], p[1]); g.lineTo(q[0], q[1]); g.stroke(); });
    for (let k = 0; k < n; k++) { const [x, y] = V(k), lx = cx + (R + 16) * Math.cos(2 * Math.PI * k / n - Math.PI / 2), ly = cy + (R + 16) * Math.sin(2 * Math.PI * k / n - Math.PI / 2);
      g.beginPath(); g.arc(x, y, 3.5, 0, 2 * Math.PI); g.fillStyle = pal.ink; g.fill(); g.font = '12px ' + css('--mono'); g.fillText(c[k], lx - 4, ly + 4); }
    // the frieze: rows 0 … n, row 1 ones, row 2 the counts; diamond rule m_{i,j+1} = c_j m_{i,j} − m_{i,j−1}
    const cols = 2 * n + 2, X0 = H * 1.02, cw = (W - X0 - 14) / (cols + 1), rh = (H - 40) / (n + 1); let mx = 0, okDiamond = true; const ent = {};
    for (let i = 0; i < cols; i++) { let a = 0, b = 1; ent[i + ',0'] = 0; ent[i + ',1'] = 1;
      for (let r = 2; r <= n; r++) { const j = (i + r - 1) % n, nb = c[j] * b - a; a = b; b = nb; ent[i + ',' + r] = b; mx = Math.max(mx, b); } }
    for (let i = 0; i + 1 < cols; i++) for (let r = 1; r < n; r++) { const L = ent[i + ',' + r], Rr = ent[(i + 1) + ',' + r], Up = ent[(i + 1) + ',' + (r - 1)], Dn = ent[i + ',' + (r + 1)];
      if (L * Rr - Up * Dn !== 1) okDiamond = false; }
    for (let i = 0; i < cols; i++) for (let r = 0; r <= n; r++) { const v = ent[i + ',' + r], x = X0 + cw * (i + r / 2), y = 24 + rh * r;
      if (x > W - 8) continue; const t = Math.log(1 + v) / Math.log(1 + mx), col = r === 0 || r === n ? pal.muted : (v === mx ? pal.hi : pal.ink);
      if (r > 0 && r < n) { g.beginPath(); g.arc(x, y - 4, Math.min(cw, rh) * 0.42, 0, 2 * Math.PI); g.fillStyle = rgba(pal.matter, 0.06 + 0.5 * t); g.fill(); }
      g.fillStyle = col; g.font = (v === mx ? 'bold ' : '') + Math.max(10, Math.min(15, cw * 0.55)) + 'px ' + css('--mono'); g.textAlign = 'center'; g.fillText(v, x, y); g.textAlign = 'start'; }
    const F = (() => { let a = 1, b = 1; for (let k = 3; k <= n - 1; k++) [a, b] = [b, a + b]; return n - 1 <= 2 ? 1 : b; })();
    $('fOut').textContent = n + '-gon';
    $('fChk').innerHTML = `<b>${okDiamond && mx <= F ? '✓' : '✗'}</b> every diamond has ad − bc = 1; the largest entry is ${mx}, at most F(${n - 1}) = ${F}${mx === F ? ' and equal to it' : ''}; the rows close after ${n} steps with the frame of 0s and 1s.`;
  }
  function reset() { n = +$('fN').value; diags = triangulate(n, $('fZig').checked); }
  build(); thms('fThm', 'frieze'); reset();
  $('fN').oninput = () => { reset(); draw(); }; $('fZig').onchange = () => { reset(); draw(); };
  $('fFlip').onclick = () => { diags = flip(n, diags); draw(); };
  const anim = looper('fPlay', () => { if (++frame % 70 === 0 && !$('fZig').checked) { diags = flip(n, diags); draw(); } });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 5. Penrose's sky ---------------- */
(function () {
  let S, pal, eta = 0, phi = 0, dir = 1, seed = 5; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  // stars uniform on the sphere, with magnitudes; the forward direction is the +z pole, projected from the back pole −z
  const stars = Array.from({length: 2600}, () => { const z = 2 * rnd() - 1, t = 2 * Math.PI * rnd(), s = Math.sqrt(1 - z * z); return {p: [s * Math.cos(t), s * Math.sin(t), z], m: Math.pow(rnd(), 3)}; });
  const toW = p => [p[0] / (1 + p[2]), p[1] / (1 + p[2])];                          // stereographic from the back pole, forward at w = 0
  const fromW = w => { const q = w[0] * w[0] + w[1] * w[1]; return [2 * w[0] / (1 + q), 2 * w[1] / (1 + q), (1 - q) / (1 + q)]; };
  // the ball: the circle of directions at angle 0.32 about the axis m
  const m = [Math.sin(1.15), 0, Math.cos(1.15)], e1 = [Math.cos(1.15), 0, -Math.sin(1.15)], e2 = [0, 1, 0];
  const ball = Array.from({length: 120}, (_, k) => { const t = 2 * Math.PI * k / 120; return [0, 1, 2].map(i => Math.cos(0.32) * m[i] + Math.sin(0.32) * (Math.cos(t) * e1[i] + Math.sin(t) * e2[i])); });
  function build() { S = setup('cS', 0.56); pal = PAL(); }
  function draw() {
    const g = S.g, W = S.W, H = S.H, cx = W / 2, cy = H / 2, R = H * 0.42 / 1.6; g.fillStyle = '#05070c'; g.fillRect(0, 0, W, H);
    const k = Math.exp(-eta), c = Math.cos(phi), s = Math.sin(phi), move = w => [k * (c * w[0] - s * w[1]), k * (s * w[0] + c * w[1])];
    const beta = Math.tanh(eta), gam = Math.cosh(eta);
    stars.forEach(st => { const w = move(toW(st.p)), p = fromW(w); if (w[0] * w[0] + w[1] * w[1] > 6.5) return;
      const Dp = 1 / (gam * (1 - beta * p[2]) || 1), cosp = p[2];   // Doppler factor in the new frame: γ(1 + β cos θ')
      const Df = Dp, b = Math.min(1, (0.25 + 0.75 * st.m) * Math.min(3, Df) / 1.6), hue = Df > 1 ? [170 + 60 * Math.min(1, (Df - 1) / 3), 200, 255] : [255, 170 * Df + 60, 120 * Df + 40];
      g.fillStyle = `rgba(${hue[0] | 0},${hue[1] | 0},${hue[2] | 0},${b.toFixed(3)})`; const r = 0.6 + 1.8 * st.m * Math.min(2, Df) / 2;
      g.beginPath(); g.arc(cx + R * w[0], cy + R * w[1], r, 0, 2 * Math.PI); g.fill(); });
    // the ball's outline after the move, and the circle through three of its points
    const pts = ball.map(p => move(toW(p))), [A, B, C] = [pts[0], pts[40], pts[80]];
    const d = 2 * (A[0] * (B[1] - C[1]) + B[0] * (C[1] - A[1]) + C[0] * (A[1] - B[1])), ux = ((A[0] ** 2 + A[1] ** 2) * (B[1] - C[1]) + (B[0] ** 2 + B[1] ** 2) * (C[1] - A[1]) + (C[0] ** 2 + C[1] ** 2) * (A[1] - B[1])) / d,
      uy = ((A[0] ** 2 + A[1] ** 2) * (C[0] - B[0]) + (B[0] ** 2 + B[1] ** 2) * (A[0] - C[0]) + (C[0] ** 2 + C[1] ** 2) * (B[0] - A[0])) / d, rr = Math.hypot(A[0] - ux, A[1] - uy);
    const dev = Math.max(...pts.map(q => Math.abs(Math.hypot(q[0] - ux, q[1] - uy) - rr))) / rr;
    g.beginPath(); pts.forEach((q, i) => { const x = cx + R * q[0], y = cy + R * q[1]; i ? g.lineTo(x, y) : g.moveTo(x, y); }); g.closePath(); g.strokeStyle = 'rgba(244,114,48,0.95)'; g.lineWidth = 2.4; g.stroke();
    g.beginPath(); g.arc(cx, cy, R, 0, 2 * Math.PI); g.strokeStyle = 'rgba(255,255,255,0.18)'; g.setLineDash([3, 5]); g.lineWidth = 1; g.stroke(); g.setLineDash([]);
    g.fillStyle = 'rgba(255,255,255,0.75)'; g.font = '12px ' + css('--sans'); g.fillText('the direction of travel is the centre; the dashed circle is 90° from it', 14, 22);
    g.fillText(`rapidity ${eta.toFixed(2)}: speed ${beta.toFixed(4)} c, the sky zoomed by e^−η = ${k.toFixed(3)}`, 14, H - 16);
    $('sOut').textContent = eta.toFixed(2);
    $('sChk').innerHTML = `<b>✓</b> the moved outline of the ball lies on one circle to ${dev.toExponential(1)} (relative): a Möbius map of the sky takes circles to circles.`;
  }
  build(); thms('sThm', 'sky');
  $('sEta').oninput = () => { eta = +$('sEta').value; anim.pause(); draw(); };
  $('sPhi').oninput = () => { phi = +$('sPhi').value; draw(); };
  const anim = looper('sPlay', () => { eta += dir * 0.006; if (eta > 2.6 || eta < 0) { dir = -dir; eta = Math.max(0, Math.min(2.6, eta)); } $('sEta').value = eta; draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();
</script>
</body>
</html>
"""

if __name__ == '__main__':
    main()
