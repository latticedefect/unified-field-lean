"""scripts/hartnollfigs.py — the pictures of dag/viewer/hartnoll.html that show what the ball, the waves and the gas stand for (built by scripts/hartnollview.py).

Tom 2026-12-28, on the page as it stood: "there is no visuals explaining". Every curve is computed in the page from a definition or a theorem named beside it:
the three lengths from `betaVec` and `reflect_curvWall`, the covers from `coverOp`, the gas from n^(−s)/ζ(s). Checks made in the page are in data-v."""

STORY = r'''
<section id="story-s">
  <h2>The argument in four pictures</h2>
  <div class="four" id="story">
    <a class="chart" href="#shape-f"><div class="pic" id="st1"></div><h4>1. Space loses its shape</h4><div class="cap">Go back toward the singularity. Space keeps stretching along one direction while it closes along the others, and which one stretches keeps changing.</div></a>
    <a class="chart" href="#bil-s"><div class="pic" id="st2"></div><h4>2. The shape is a ball on a table</h4><div class="cap">The proportions of the three sides are one point of a plane. It moves in a straight line, in the plane's own geometry, and bounces off three walls. The table never changes.</div></a>
    <a class="chart" href="#wave-s"><canvas id="st3" style="display:block;margin:0 auto;height:120px" role="img" aria-label="a wave on the table"></canvas><h4>3. The ball is really a wave</h4><div class="cap">In quantum mechanics the ball is a standing wave that is still along the walls. Only certain waves fit, like the notes of a drum of this shape.</div></a>
    <a class="chart" href="#primon-f"><div class="pic" id="st4"></div><h4>4. The wave is a gas of primes</h4><div class="cap">Each note carries one number for each prime, and the rest of it follows from those. Together they are the charges of a gas whose particles are the primes.</div></a>
  </div>
</section>
'''

SHAPE = r'''
  <div class="fig" id="shape-f">
    <h3>What the ball is: the shape of space</h3>
    <p class="lede say">Take a cube of space and follow its three sides as it falls toward the singularity. For a while each side grows or shrinks at a steady rate: one stretches, two shrink. Then the curvature of space pushes back, the stretching
    side turns round and another takes over. That push is the ball hitting the wall x = 0. The other two walls are not pushes: the ball crosses them when two sides become equal, and the picture folds it back because the names of the sides
    do not matter.</p>
    <div class="controls"><div class="ctl"><label for="bx">start x = <b id="bxv"></b></label><input id="bx" type="range" min="0.02" max="0.48" step="0.005" value="0.31"></div>
      <div class="ctl"><label for="bt">direction = <b id="btv"></b></label><input id="bt" type="range" min="0" max="360" step="0.5" value="62"></div>
      <div class="ctl"><label for="sl">how far the ball has gone = <b id="slv"></b></label><input id="sl" type="range" min="0" max="12" step="any" value="4.6"></div><button type="button" class="btn" id="slb">let it run</button></div>
    <div class="shape"><div class="chart"><h4>The ball</h4><div class="cap">Its path so far on the table</div><div id="sb" class="pic"></div></div>
      <div class="chart"><h4>The space it stands for</h4><div class="cap" id="sxc"></div><div id="sx" class="pic"></div></div>
      <div class="chart"><h4>The three sides, taking turns</h4><div class="cap">Each side's share of the total shrinking so far. A line that comes down to 0 is a side that has stretched as far as curvature lets it: there it bounces (dots)</div><div id="ss"></div>
        <div class="key"><span><i class="sw" style="background:var(--s1)"></i>side 1</span><span><i class="sw" style="background:var(--s2)"></i>side 2</span><span><i class="sw" style="background:var(--s3)"></i>side 3</span></div></div></div>
    <div class="card" id="sf"></div>
    <p class="src">In Lean: the walls of the full table are where one side has not shrunk at all ({{walls_betaOf}}); at a wall the rates change by βᵢ ↦ −βᵢ, βⱼ ↦ βⱼ + 2βᵢ ({{reflect_curvWall}}), and that is the bounce of a solution of Einstein's
    equations ({{bounce_law}}); from one stretch to the next the number u follows the BKL map ({{bkl_is_taub_transition}}). The motion here is that rule with sharp walls, the limit at the singularity. The box is drawn at fixed volume
    with its proportions softened: the true ones run away exponentially in an exponential.</p>
  </div>
'''

COVER = r'''
  <div class="fig" id="cover-f">
    <h3>What a Hecke operator does</h3>
    <p class="lede say">A point z of the table is the shape of a tile that covers the plane by repetition. Rub out dots so that only one in p is left, evenly spaced: the dots that remain are again a tiling, by a tile p times bigger with a new
    shape. There are exactly p + 1 ways to do it, so one point of the table becomes p + 1 points. The Hecke operator at p adds up the wave's values at those points. For the right waves the sum is always the same multiple of the value you
    started with, wherever you start, and that multiple is the wave's number at p.</p>
    <div class="controls"><div class="ctl"><label for="cp">prime p</label><select id="cp"><option>2</option><option selected>3</option><option>5</option><option>7</option></select></div>
      <div class="ctl"><label for="ci">the way: <b id="civ"></b></label><input id="ci" type="range" min="0" max="3" step="1" value="1"></div>
      <div class="ctl"><label for="cx">z: across = <b id="cxv"></b></label><input id="cx" type="range" min="0.03" max="0.47" step="0.005" value="0.2"></div>
      <div class="ctl"><label for="cy">z: up = <b id="cyv"></b></label><input id="cy" type="range" min="1" max="1.8" step="0.005" value="1.12"></div></div>
    <div class="shape two2"><div class="chart"><h4>Rubbing out dots</h4><div class="cap" id="clc"></div><div id="cl" class="pic"></div></div>
      <div class="chart"><h4>One point becomes p + 1</h4><div class="cap">Folded back onto the table: blue ring, z; dots, its images; orange, the way chosen</div><div id="ct" class="pic"></div></div>
      <div class="chart"><h4>Where the twist is</h4><div class="cap" id="ctwc"></div><canvas id="ctw" style="display:block;width:100%" role="img" aria-label="the tile rolled up and glued with a twist"></canvas></div></div>
    <div class="card" id="cf"></div>
    <p class="lede say" style="margin-top:10px">Roll the tile into a tube and glue the ends: that torus is the closed part of space in a Gowdy universe, the next step up from one point. How far across z sits is how far the tile leans, and the lean is the twist put in before
    gluing. A whole twist, z + 1, gives the same torus back, and a twist the other way, −x, gives its mirror image; the table is what is left when both are folded away, and an odd wave changes sign between the two hands. The p ways of
    thinning by rows, (z + j)/p, differ from one another only by their twist.</p>
    <p class="src">In Lean: the sum over the covers, F(pz) + ∑ F((z + j)/p), is the Hecke operator ({{coverOp_eq_heckeOp}}); there are p + 1 of them ({{cover_count}}, at k = 1); waves that are eigenfunctions for every p at once exist
    ({{exists_hecke_wave}}). The wave used here is the one chosen above, from the LMFDB's numbers.</p>
  </div>
'''

PRIMON = r'''
  <div class="fig" id="primon-f">
    <h3>Numbers as a gas of primes</h3>
    <p class="lede say">Every whole number is a handful of primes multiplied together, in one way only. So think of the primes as kinds of particle and of a number as a box holding some: 12 holds two 2s and one 3, and 1 is the empty box. Give a
    box the energy log n. At inverse temperature s the box n turns up with probability n<sup>−s</sup>/ζ(s), and Riemann's zeta function is what makes the chances add to one. Warm the gas toward s = 1 and the number of particles runs away.</p>
    <div class="controls"><div class="ctl"><label for="ps">inverse temperature s = <b id="psv"></b> (left is hot)</label><input id="ps" type="range" min="1.03" max="4" step="0.01" value="1.6"></div><button type="button" class="btn" id="psb">cool it</button></div>
    <div class="chart"><h4>How likely each box is, and what is in it</h4><div class="cap">Bars: the chance of n. Discs: its particles, one for each prime factor</div><div id="pb" class="pic"></div>
      <div class="key"><span><i class="sw" style="background:var(--s1);border-radius:50%"></i>2</span><span><i class="sw" style="background:var(--s2);border-radius:50%"></i>3</span><span><i class="sw" style="background:var(--s3);border-radius:50%"></i>5</span><span><i class="sw" style="background:var(--muted);border-radius:50%"></i>7 and above</span></div></div>
    <div class="wide" style="margin-top:14px"><div class="chart"><h4>The number of particles runs away at s = 1</h4><div class="cap">The average number of particles from the primes below 100, 10,000 and 1,000,000: above s = 1 the lines settle on one curve, at 1 they keep rising</div><div id="pn"></div></div><div class="card" id="pf"></div></div>
    <p class="src">In Lean: at each prime, the gas of the trivial eigenvalue adds up exactly for s &gt; 1 ({{photon_condenses}}). A wave's L-function is the same gas with charged particles, the charge at p being the wave's number there. The curves are
    computed in this page.</p>
  </div>
'''

CSS = r'''
<style>
.four{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:14px;margin:12px 0} .four a.chart{text-decoration:none;color:inherit;display:block} .four a.chart:hover{border-color:var(--muted)} .four h4{margin-top:8px} .four .pic svg{height:120px;width:100%} #sb svg,#ct svg{height:345px;width:auto;max-width:100%;margin:0 auto} #sx svg{max-height:300px}
.kv.dbl{grid-template-columns:auto 1fr auto 1fr} @media (max-width:760px){.kv.dbl{grid-template-columns:auto 1fr}}
.shape{display:grid;grid-template-columns:minmax(0,24fr) minmax(0,28fr) minmax(0,48fr);gap:14px;align-items:start;margin:12px 0} .shape.two2{grid-template-columns:minmax(0,38fr) minmax(0,22fr) minmax(0,40fr)} .shape .card{margin:0}
@media (max-width:980px){.four{grid-template-columns:repeat(2,minmax(0,1fr))}.shape,.shape.two2{grid-template-columns:minmax(0,1fr) minmax(0,1fr)}.shape>:last-child{grid-column:1/-1}}
@media (max-width:560px){.shape,.shape.two2{grid-template-columns:minmax(0,1fr)}}
</style>
'''

JS = r'''
// ==== what the ball, the waves and the gas stand for (scripts/hartnollfigs.py)
// the three sides e^{−βᵢ}, β = s·betaVec(1, x, y): between bounces β = β₀ + vT with v null; at βᵢ = 0 the rates reflect, vᵢ ↦ −vᵢ, vⱼ ↦ vⱼ + 2vᵢ; and s² = 1 + 2T, so the ball has gone λ = log s
function sides(x, y, th, L){ const c = Math.cos(th), d = Math.sin(th), n = [x / y, (1 - x) / y, (x * x - x + y * y) / y], q = [c - n[0] * d, -c - n[1] * d, (2 * x - 1) * c + 2 * y * d - n[2] * d];
  let b = n.slice(), v = n.map((a, i) => Math.abs(a + q[i]) < 1e-12 ? 0 : a + q[i]), T = 0; // a rate of exactly 0: the ball goes straight up the cusp and never comes back
  const seg = [], end = (Math.exp(2 * L) - 1) / 2;
  for (let k = 0; k < 400 && T < end; k++){ let i = -1, dt = Infinity; v.forEach((w, j) => { if (w < 0 && b[j] / -w < dt && !(seg.length && seg[seg.length - 1].hit === j)){ dt = b[j] / -w; i = j; } }); seg.push({T, b: b.slice(), v: v.slice(), hit: i}); if (i < 0) break;
    b = b.map((a, j) => j === i ? 0 : a + v[j] * dt); T += dt; const w = v[i]; v = v.map((a, j) => j === i ? -a : a + 2 * w); }
  return seg; }
const lamOf = T => 0.5 * Math.log(1 + 2 * T);
function sideAt(seg, l){ const T = (Math.exp(2 * l) - 1) / 2; let i = 0; while (i + 1 < seg.length && seg[i + 1].T <= T) i++; const g = seg[i]; return {i, b: g.b.map((a, j) => Math.max(0, a + g.v[j] * (T - g.T))), g}; }
const fold = b => { const c = b.slice().sort((p, q) => p - q), s = Math.sqrt(c[0] * c[1] + c[1] * c[2] + c[2] * c[0]); return [c[0] / (c[0] + c[1]), s / (c[0] + c[1])]; };
function tableSvg(X0, X1, Y0, Y1, S, body, extra = ''){ const px = x => ((x - X0) * S).toFixed(1), py = y => ((Y1 - y) * S).toFixed(1), W = (X1 - X0) * S, H = (Y1 - Y0) * S; let arc = ''; for (let i = 0; i <= 40; i++){ const x = 0.5 * i / 40; arc += 'L' + px(x) + ',' + py(Math.sqrt(1 - x * x)); }
  const t = `M${px(0)},0${arc}L${px(0.5)},0`; return `<svg viewBox="0 0 ${W.toFixed(0)} ${H.toFixed(0)}" role="img" aria-label="the billiard table" style="overflow:hidden"${extra}><path d="${t}Z" fill="var(--ink)" fill-opacity=".05"/>${body(px, py)}<path d="${t}" fill="none" stroke="var(--ink)" stroke-width="1.6"/></svg>`; }
let SEG = null, SEGK = '';
function drawShape(){ const x0 = +$('bx').value, th = +$('bt').value * Math.PI / 180, l = +$('sl').value, L = 12, key = x0 + ',' + th; if (key !== SEGK){ SEG = sides(x0, 1.25, th, L); SEGK = key; } const now = sideAt(SEG, l), sum = now.b.reduce((a, b) => a + b, 0), q = now.b.map(b => b / sum); $('slv').textContent = l.toFixed(2);
  const pts = []; for (let i = 0; i <= l / 0.008; i++) pts.push(fold(sideAt(SEG, i * 0.008).b)); pts.push(fold(now.b)); const z = pts[pts.length - 1];
  $('sb').innerHTML = tableSvg(-0.06, 0.56, 0.8, 2.3, 330, (px, py) => pts.length < 2 ? '' : [[pts, 0.35, 1.2], [pts.slice(-150), 0.95, 2]].map(([P, o, w]) => `<path d="${P.map((p, i) => (i ? 'L' : 'M') + px(p[0]) + ',' + py(p[1])).join('')}" fill="none" stroke="var(--ink)" opacity="${o}" stroke-width="${w}" stroke-linejoin="round"/>`).join('') + `<circle cx="${px(z[0])}" cy="${py(Math.min(z[1], 2.27))}" r="7" fill="${z[1] > 2.27 ? 'var(--panel)' : 'var(--ink)'}" stroke="var(--ink)" stroke-width="2"/>`);
  const e = q.map(a => Math.exp(-2.4 * (a - 1 / 3))); $('sx').innerHTML = `<svg viewBox="0 0 300 300" role="img" aria-label="a box with the three sides">${box(e[0], e[1], e[2], 300, 300, 92)}</svg>`;
  const up = now.g.v.findIndex(w => w < 0), nm = ['Side 1 (blue)', 'Side 2 (orange)', 'Side 3 (green)']; $('sxc').textContent = up < 0 ? 'All three sides are shrinking' : `${nm[up]} is stretching, the other two are shrinking`;
  const N = 480, G = Array.from({length: N + 1}, (_, i) => { const t = L * i / N, b = sideAt(SEG, t).b, s = b[0] + b[1] + b[2]; return [t, b.map(a => a / s)]; }), hits = SEG.filter((g, i) => i && lamOf(g.T) <= L).map((g, i) => [lamOf(g.T), 0, `bounce ${i + 1}: side ${SEG[i].hit + 1}`, SEG[i].hit]);
  plot($('ss'), {w: 620, h: 330, x: {min: 0, max: L, label: 'distance the ball has gone (toward the singularity →)'}, y: {min: -0.03, max: 1, label: 'share of the shrinking'}, aria: 'the share of each side in the shrinking of space',
    series: [{pts: [[l, -0.03], [l, 1]], line: true, r: 0, dash: true, color: 'var(--ink)'}, ...[0, 1, 2].map(j => ({pts: G.map(g => [g[0], g[1][j]]), line: true, r: 0, color: AX[j]})), ...[0, 1, 2].map(j => ({pts: hits.filter(h => h[3] === j), r: 4, color: AX[j]})), ...[0, 1, 2].map(j => ({pts: [[l, q[j]]], r: 5, color: AX[j]}))]});
  const ps = SEG.map(g => { const s = g.v[0] + g.v[1] + g.v[2]; return g.v.map(w => w / s); }), us = ps.map(p => { const c = p.slice().sort((a, b) => a - b); return c[2] / c[1]; }), bkl = u => u >= 2 ? u - 1 : 1 / (u - 1), k = us.length - 1;
  const eB = Math.max(...us.slice(0, k).map((u, i) => Math.abs(1 / bkl(u) - 1 / us[i + 1]))), eK = Math.max(...ps.map(p => Math.max(Math.abs(p[0] + p[1] + p[2] - 1), Math.abs(p[0] ** 2 + p[1] ** 2 + p[2] ** 2 - 1))));
  const R = billiard(x0, 1.25, th, 4).P, eR = Math.max(...R.map(p => { const f = fold(sideAt(SEG, p[2]).b); return Math.hypot(f[0] - p[0], f[1] - p[1]) / p[1]; })), p = ps[now.i];
  $('sf').dataset.v = [eB, eK, eR].map(v => v.toExponential(1)).join(); $('sf').innerHTML = `<div class="kv"><span>this stretch</span><b>number ${now.i + 1}; the sides go as t to the powers ${p.map(a => a.toFixed(3).replace('-', '−')).join(', ')}</b><span>its u</span><b>${isFinite(us[now.i]) ? us[now.i].toFixed(3) : 'infinite: straight up the cusp, no more bounces'}${k > now.i ? ', then ' + us.slice(now.i + 1, now.i + 6).map(u => isFinite(u) ? u.toFixed(3) : '∞').join(' → ') : ''}</b><span>the rule for u</span><b style="font-weight:400">take away 1; when that would go below 1, turn it over: u − 1, or 1/(u − 1)</b>
    <span>check</span><b style="font-weight:400">${k ? `${k} bounces follow that rule within ${ten(eB)}` : 'no bounce on this path'}; each stretch has ∑p = ∑p² = 1 within ${ten(eK)}</b></div>`; }
on(['bx', 'bt', 'sl'], drawShape); player('slb', 'sl', 16);

// ---- the p + 1 covers of degree p, the images of z on the table, and the wave's values there
const foldZ = (x, y) => { for (let i = 0; i < 200; i++){ x -= Math.round(x); const d = x * x + y * y; if (d >= 1 - 1e-12) break; x = -x / d; y = y / d; } return [Math.abs(x), y]; };
on(['cp', 'ci', 'cx', 'cy', 'wf'], () => { const p = +$('cp').value, x = +$('cx').value, y = +$('cy').value; $('ci').max = p; const c = Math.min(p, +$('ci').value), last = c === p; $('civ').textContent = last ? `${p + 1} of ${p + 1}, pz` : `${c + 1} of ${p + 1}, ${c ? `(z + ${c})/${p}` : `z/${p}`}`; $('cxv').textContent = x.toFixed(3); $('cyv').textContent = y.toFixed(3);
  const W = 460, H = 330, k = p === 2 ? 46 : p === 3 ? 38 : p === 5 ? 27 : 21, ox = 60, oy = H - 42, X = (a, b) => ox + (a + b * x) * k, Y = b => oy - b * y * k; let dots = '';
  for (let b = -2; b < 24; b++) for (let a = -20; a < 40; a++){ const u = X(a, b), v = Y(b); if (u < 6 || u > W - 6 || v < 6 || v > H - 6) continue; const keep = last ? ((b % p) + p) % p === 0 : (((a - c * b) % p) + p) % p === 0; dots += keep ? `<circle cx="${u.toFixed(1)}" cy="${v.toFixed(1)}" r="4.2" fill="var(--s2)"/>` : `<circle cx="${u.toFixed(1)}" cy="${v.toFixed(1)}" r="2.6" fill="none" stroke="var(--muted)" stroke-width="1" opacity=".7"/>`; }
  const A = last ? [1, 0] : [p, 0], B = last ? [0, p] : [c, 1], P = (...q) => q.map(([a, b]) => X(a, b).toFixed(1) + ',' + Y(b).toFixed(1)).join(' ');
  $('cl').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="a lattice and the sublattice that is kept"><polygon points="${P([0, 0], A, [A[0] + B[0], A[1] + B[1]], B)}" fill="var(--s2)" fill-opacity=".16" stroke="var(--s2)" stroke-width="1.8"/><polygon points="${P([0, 0], [1, 0], [1, 1], [0, 1])}" fill="var(--s1)" fill-opacity=".28" stroke="var(--s1)" stroke-width="1.8"/>${dots}</svg>`;
  $('clc').textContent = `Blue: one tile of the shape z. Orange: a tile of the dots that are kept, ${p} times the area`;
  const im = [...Array.from({length: p}, (_, j) => [(x + j) / p, y / p]), [p * x, p * y]], F = im.map(([a, b]) => foldZ(a, b)), z = foldZ(x, y), top = 2.6;
  $('ct').innerHTML = tableSvg(-0.06, 0.56, 0.8, top, 300, (px, py) => F.map(([a, b], j) => ({a, b, j})).sort((s, t) => (s.j === c) - (t.j === c)).map(({a, b, j}) => b > top - 0.06 ? `<path d="M${px(a)},4l-6,11h12z" fill="${j === c ? 'var(--s2)' : 'var(--muted)'}" data-tip="higher up, at ${a.toFixed(3)} + ${b.toFixed(3)}i"/>` : `<circle cx="${px(a)}" cy="${py(b)}" r="${j === c ? 7 : 5}" fill="${j === c ? 'var(--s2)' : 'var(--muted)'}" stroke="var(--panel)" stroke-width="1.5" data-tip="${j === p ? 'pz' : j ? `(z + ${j})/${p}` : `z/${p}`} → ${a.toFixed(3)} + ${b.toFixed(3)}i"/>`).join('') + `<circle cx="${px(z[0])}" cy="${py(z[1])}" r="7" fill="none" stroke="var(--s1)" stroke-width="3"/>`);
  const pl = pal(), NU = 60, NV = 32, G = Array.from({length: NU}, (_, i) => Array.from({length: NV}, (_, j) => mixc(pl.mid, pl.muted, (Math.floor(i / 5) + Math.floor(j / 4)) % 2 ? .5 : .34))), cs = pl.css; // the tile 1, z: v along 1 (round the tube), u along z; straight up is u ↦ (u, v₀ − x·u)
  torus3($('ctw'), {G, p: pl, u0: 0, curves: [{f: t => [0, t], c: cs(pl.them), w: 6}, {f: t => [t, .25 - x * t], c: cs(pl.ink), w: 5}, {f: t => [0, .25 - x * t], c: cs(pl.us), w: 12}], dots: [{u: 0, v: .25, r: 11, fill: cs(pl.ink), line: cs(pl.mid)}, {u: 1, v: .25 - x, r: 11, fill: cs(pl.mid), line: cs(pl.ink)}], labels: [{s: 'start', u: 0, v: .25, dx: 52, dy: 12}, {s: 'once round', u: 0, v: .25 - x, dx: 84, dy: -4}]});
  $('ctwc').textContent = `Go straight up the tile, once round, and you come back ${(100 * x).toFixed(0)}% of the way round the tube from where you began: the orange gap is x`;
  const M = MAASS[+$('wf').value], psi = wave(M), v0 = psi(x, y), vs = im.map(([a, b]) => psi(a, b)), sum = vs.reduce((a, b) => a + b, 0), lam = Math.sqrt(p) * M.a[p - 1], sc = Math.max(...vs.map(Math.abs), Math.abs(v0)), f = v => ((v / sc) < 0 ? '−' : '') + Math.abs(v / sc).toFixed(4);
  $('cf').dataset.v = ((sum - lam * v0) / sc).toExponential(1); $('cf').innerHTML = `<div class="kv dbl">${vs.map((v, j) => `<span>ψ at ${j === p ? `${p}z` : j ? `(z + ${j})/${p}` : `z/${p}`}</span><b style="${j === c ? '' : 'font-weight:400'}">${f(v)}</b>`).join('')}<span>added up</span><b>${f(sum)}</b><span>ψ at z itself</span><b>${f(v0)}</b><span>the ratio</span><b>${Math.abs(v0 / sc) > 1e-3 ? (sum / v0).toFixed(5).replace('-', '−') : 'z is on a still line of the wave'}</b><span>the wave's number λ<sub>${p}</sub></span><b>${lam.toFixed(5).replace('-', '−')}</b></div>
    <p class="note" style="margin:10px 0 0">Move z: the values change, the ratio does not. Agreement within ${ten(Math.abs((sum - lam * v0) / sc))} of the largest value; values are scaled so that the largest is 1.</p>`; });

onTheme(() => $('cx').dispatchEvent(new Event('input')));

// ---- numbers as a gas of primes: P(n) = n^{−s}/ζ(s); the average number of particles is Σ_p 1/(p^s − 1)
const zetaR = s => { let t = 0; const N = 30; for (let n = 1; n < N; n++) t += n ** -s; const a = N ** -s; return t + a / 2 + N * a / (s - 1) + s * a / (12 * N) - s * (s + 1) * (s + 2) * a / (720 * N ** 3) + s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * a / (30240 * N ** 5); };
const factor = n => { const f = []; for (let p = 2; n > 1; p++) while (n % p === 0){ f.push(p); n /= p; } return f; }, pcol = p => p === 2 ? 'var(--s1)' : p === 3 ? 'var(--s2)' : p === 5 ? 'var(--s3)' : 'var(--muted)';
const discs = (f, x, y, r) => f.map((p, i) => `<circle cx="${x}" cy="${y + i * (2 * r + 2)}" r="${r}" fill="${pcol(p)}"/><text x="${x}" y="${y + i * (2 * r + 2) + 3.6}" text-anchor="middle" style="font-size:${p > 9 ? 9 : 10}px;fill:var(--panel);font-weight:700">${p}</text>`).join('');
const PRIMES = (() => { const N = 1e6, c = new Uint8Array(N + 1), P = []; for (let i = 2; i <= N; i++) if (!c[i]){ P.push(i); for (let j = i * i; j <= N; j += i) c[j] = 1; } return P; })(), SG = Array.from({length: 52}, (_, i) => 1 + 3 * (i / 51) ** 1.6), CUT = [100, 1e4, 1e6], RUN = CUT.map(() => []);
SG.forEach(s => { let t = 0, k = 0; for (const p of PRIMES){ while (p > CUT[k]) RUN[k++].push([s, t]); t += 1 / (p ** s - 1); } while (k < 3) RUN[k++].push([s, t]); });
on(['ps'], () => { const s = +$('ps').value, Z = zetaR(s), N = 30, W = 960, H = 330, base = 200, cw = (W - 50) / N, mx = 1 / Z, top = 22; $('psv').textContent = s.toFixed(2); let g = `<line x1="40" y1="${base}" x2="${W - 6}" y2="${base}" stroke="var(--line)"/>`;
  for (let n = 1; n <= N; n++){ const P = n ** -s / Z, h = P / mx * (base - top - 14), x = 44 + cw * (n - .5); g += `<rect x="${(x - cw * .32).toFixed(1)}" y="${(base - h).toFixed(1)}" width="${(cw * .64).toFixed(1)}" height="${Math.max(1, h).toFixed(1)}" rx="3" fill="var(--ink)" fill-opacity=".55" data-tip="n = ${n}: ${(100 * P).toFixed(2)}%"/><text class="ink" x="${x.toFixed(1)}" y="${base + 16}" text-anchor="middle">${n}</text>${discs(factor(n), x, base + 34, 8.5)}`; if (n < 5) g += `<text x="${x.toFixed(1)}" y="${(base - h - 5).toFixed(1)}" text-anchor="middle">${(100 * P).toFixed(P < .1 ? 1 : 0)}%</text>`; }
  $('pb').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the chance of each number and its prime factors"><text x="4" y="${base + 38}">holds</text>${g}</svg>`;
  plot($('pn'), {w: 640, h: 270, x: {min: 1, max: 4, label: 'inverse temperature s'}, y: {min: 0, max: 4.2, label: 'average number of particles'}, aria: 'the average number of particles against s', series: [{pts: [[s, 0], [s, 4.2]], line: true, r: 0, dash: true, color: 'var(--muted)'}, ...RUN.map((pts, i) => ({pts, line: true, r: 0, color: AX[i]}))]});
  let m = 0; for (const p of PRIMES) m += 1 / (p ** s - 1); const tail = 1e6 ** (1 - s) / ((s - 1) * Math.log(1e6)), e2 = Math.abs(zetaR(2) - Math.PI ** 2 / 6); let eu = 1; for (const p of PRIMES) eu /= 1 - p ** -s;
  $('pf').dataset.v = [e2, 1 - eu / Z].map(v => v.toExponential(1)).join(); $('pf').innerHTML = `<div class="kv"><span><i class="sw" style="background:var(--s1)"></i>primes below 100</span><b>${RUN[0][0][1].toFixed(2)} at s = 1</b><span><i class="sw" style="background:var(--s2)"></i>below 10,000</span><b>${RUN[1][0][1].toFixed(2)} at s = 1</b><span><i class="sw" style="background:var(--s3)"></i>below 1,000,000</span><b>${RUN[2][0][1].toFixed(2)} at s = 1</b>
    <span>ζ(s) at this s</span><b>${Z.toFixed(4)}</b><span>chance of an empty box</span><b>1/ζ(s) = ${(100 / Z).toFixed(1)}%</b><span>average number of particles</span><b>${tail < .02 ? m.toFixed(2) : 'about ' + (m + tail).toFixed(1)}</b><span>chance of holding a 2</span><b>2⁻ˢ = ${(100 * 2 ** -s).toFixed(0)}%, whatever else is in the box</b></div><p class="note" style="margin:10px 0 0">Euler's product: 1/ζ(s) is the chance that no prime is there, the product of 1 − p⁻ˢ over all primes, because each prime comes and goes on its own.</p>`; });
player('psb', 'ps', 5);

// ---- the four pictures at the top
{ const b = [[1.5, .8, .83], [.75, 1.62, .83], [.62, .8, 2]]; $('st1').innerHTML = `<svg viewBox="0 0 300 120" role="img" aria-label="a box of space changing its shape">${b.map((s, i) => `<g transform="translate(${i * 100},0)">${box(s[0], s[1], s[2], 100, 120, 40)}</g>`).join('')}</svg>`;
  const g = sides(0.31, 1.25, 62 * Math.PI / 180, 4), P = Array.from({length: 180}, (_, i) => fold(sideAt(g, i * 0.02).b)); $('st2').innerHTML = tableSvg(-0.4, 0.9, 0.82, 2.02, 100, (px, py) => `<path d="${P.map((p, i) => (i ? 'L' : 'M') + px(p[0]) + ',' + py(p[1])).join('')}" fill="none" stroke="var(--s2)" stroke-width="1.6"/><circle cx="${px(P[179][0])}" cy="${py(P[179][1])}" r="4.5" fill="var(--s2)"/>`);
  $('st4').innerHTML = `<svg viewBox="0 0 300 120" role="img" aria-label="numbers as boxes of primes">${[6, 12, 30, 49].map((n, i) => { const f = factor(n); return `<rect x="${22 + 68 * i}" y="14" width="52" height="78" rx="6" fill="none" stroke="var(--ink)" stroke-width="1.4"/>${f.map((p, j) => `<circle cx="${48 + 68 * i + (f.length === 3 ? [-11, 11, 0][j] : 0)}" cy="${f.length === 3 ? [40, 40, 64][j] : 40 + 24 * j}" r="10" fill="${pcol(p)}"/><text x="${48 + 68 * i + (f.length === 3 ? [-11, 11, 0][j] : 0)}" y="${(f.length === 3 ? [40, 40, 64][j] : 40 + 24 * j) + 4}" text-anchor="middle" style="font-size:12px;fill:var(--panel);font-weight:700">${p}</text>`).join('')}<text class="ink" x="${48 + 68 * i}" y="110" text-anchor="middle">${n}</text>`; }).join('')}</svg>`;
  const cp = () => { const a = $('wav'), c = $('st3'); c.width = a.width; c.height = a.height; const g = c.getContext('2d'), X = x => x / 0.5 * a.width, Y = y => (2.3 - y) / (2.3 - Math.sqrt(3) / 2) * a.height; g.drawImage(a, 0, 0); g.strokeStyle = getComputedStyle(document.documentElement).getPropertyValue('--ink'); g.lineWidth = 6; g.beginPath(); g.moveTo(X(0), 0); for (let i = 0; i <= 40; i++){ const x = 0.5 * i / 40; g.lineTo(X(x), Y(Math.sqrt(1 - x * x))); } g.lineTo(X(.5), 0); g.stroke(); }; cp(); $('wf').addEventListener('input', cp); onTheme(() => { drawWave(); cp(); }); }
'''
