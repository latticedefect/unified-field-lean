#!/usr/bin/env python3
"""scripts/torusview.py — write dag/viewer/torus.html: Holes, tori and ζ, told as one story.

Tom 2026-12-29: "we need to explain this stuff", "and tell a story", "keep going". The page before it (flowview.py) trades the two horizons of a hole; here
they are glued. The band between them becomes a loop, with the turn a torus, and the miss of a curve is the torus's twist; every torus is a point of the table
with three mirrors; between its horizons the hole has a flat sheet of its own, a torus once time is closed up, whose two ends differ by the factor p; two primes never share one. Then a field is
put on a torus: the area transform of SU(2)'s is Riemann's ζ, that of SU(3)'s the zeta function of the hexagonal lattice, and in four dimensions a twist keeps a gap.

The Lean is Dec22/YangMillsTheta, Dec22/HolePlacement, Dec24/GravityLaw/{KerrTorus, HoleTable}, Dec25/HoleComplexTime, Dec29/TwistedTorus. The frame, the reading
of the Lean and the check of the axioms are scripts/notepage.py; `--axioms` rewrites dag/viewer/torus.axioms.out. Run from the repo root with /usr/bin/python3."""
import notepage as N
from dec25view import need

W, YM, HP = N.W, 'Dec22/YangMillsTheta/', 'Dec22/HolePlacement/'
CITED = [
    (HP + 'HolePlacement', ['holeBand_horizons', 'holeBand_fundamental', 'stackBand_fundamental', 'short_band_two_primes']),
    (HP + 'HoleRotation', ['root_quadratic', 'one_hole_torus', 'matter_shape', 'photon_shape', 'shape_turn', 'shape_swap', 'cosh_dist_holes', 'no_common_torus']),
    ('Dec24/GravityLaw/KerrTorus', ['kerr_interior_torus', 'inner_horizon_cover']), ('Dec24/GravityLaw/HoleTable', ['rung_closed_path', 'badSet_schwarzschild']),
    ('Dec25/HoleComplexTime/TwoHorizons', ['flip_swaps_horizons', 'same_curve']),
    (YM + 'ContinuumLimit', ['tendsto_torus']), (YM + 'AreaTransform', ['area_duality', 'mellin_ymTorus', 'mellin_ymTorusTwisted', 'riemannHypothesis_iff_ymTorus']), (YM + 'LatticeZeta', ['ymTorus_zeros_on_line']),
    (YM + 'HeckeLimit', ['matched_weight', 'tendsto_matchedCoupling_mul_sq', 'tendsto_prime_torus']), (YM + 'SU3Torus', ['casimir_shift', 'omega_pair']),
    (YM + 'EisensteinCount', ['card_ideals_eq', 'dedekindZeta_eq_leta0', 'mellin_su3Torus_eq', 'mellin_su3TorusTwisted_eq']), ('Dec24/TorusContinuum/SO3Lattice', ['tendsto_latticeSO3']),
    ('Dec29/TwistedTorus/Gap', ['twisted_torus_gap'])]

BODY = N.STORY + r'''
<style>#donut{display:block;width:100%;max-width:520px;margin:0 auto}</style>
<div id="bar">the prime <select id="pp" class="btn sm"></select> &nbsp; our curve’s miss <b id="bmiss"></b> &nbsp; the twist <b id="btw"></b></div>

<section class="story" id="glue">
  <h2>Glue the ends</h2>
  <p>The <a href="physics.html">hole of a prime</a> p has two horizons, one at ½ and one at p/2. Multiply every distance by p, and the inner one lands exactly on the outer one ({{holeBand_horizons}}, {{holeBand_fundamental}}). So glue them. Start at the inner horizon and walk outwards. When you come to the outer one, step through, and you are back at the inner one. The band has become a loop. It is log p long,
  which is the fair way to measure a stretch.</p>
  <p>There is a second loop, once round the axis. A loop of loops is a torus, the skin of a doughnut.</p>
  <h2>With a twist</h2>
  <p>That was light’s torus. Light’s two halves are p and 1, ordinary numbers, and a stretch by p turns nothing. The halves of a curve’s miss are different. They both have size √p, and they are turned by an angle θ that the miss decides: λ = 2√p cos θ. Glue with one of those. Stretch by √p and turn by θ, in one go ({{root_quadratic}}). It is a torus still ({{one_hole_torus}}), but whoever walks straight
  out comes back a little further round. What was the miss of a curve is now the twist of a doughnut.</p>
</section>
<div class="fig"><div class="controls"><span id="kind"><button class="btn sm" data-k="light">light</button> <button class="btn sm on" data-k="matter">our curve</button></span> <button class="btn sm" id="walk">walk</button> <button class="btn sm" id="wagain">again</button></div>
  <div class="two"><div class="chart"><h4 id="ann-h"></h4><div class="cap">Seen from above, distances drawn on a scale of stretches. Equal numbers are the same place</div><div id="c-ann"></div></div><div class="chart"><h4>The same walk on the doughnut</h4><div class="cap" id="don-cap"></div><canvas id="donut"></canvas></div></div>
  <p class="cap2">Our curve is the one from the first page, y² + y = x³ − x² − 10x − 20.</p></div>

<section class="story" id="shape">
  <h2>The shape of a torus</h2>
  <p>Cut the doughnut open and lay it flat. It is a parallelogram. One side is the full turn, and we call that length 1. The other side leans, and the point where it ends is the shape of the torus. For a curve’s miss it lies θ/2π to the side and (log p)/4π up ({{matter_shape}}). So the twist is the lean. Light’s stands straight, and twice as high ({{photon_shape}}).</p>
  <p>Different parallelograms can give the same torus. Turn once more before you glue, and nothing has changed, though the point has moved by 1 ({{shape_turn}}). Glue with the other half of the miss, and the point is mirrored ({{shape_swap}}). Call the second loop the first, and it is flipped. Fold every shape by these moves as far as it will go. Everything lands on one table with three walls, and we have met it: it is
  <a href="flow.html#three">the table with three mirrors</a>, on which an empty universe runs close to its beginning. So a curve has a place on that table at every prime where it stays smooth, for ours at every prime but 11.</p>
</section>
<div class="fig two"><div class="chart"><h4 id="par-h"></h4><div class="cap">Orange: the parallelogram as we glued it. Blue: the same torus, folded</div><div id="c-par"></div></div><div class="chart"><h4>Where the primes sit on the table</h4><div class="cap">Blue: our curve at the primes up to 97. Orange: Ramanujan’s Δ. Open: light, on the wall</div><div id="c-tab"></div><div class="kv" id="tabkv" style="margin-top:8px"></div></div></div>

<section class="story" id="own">
  <h2>What the hole has of its own</h2>
  <p>The gluing was our doing. But a spinning hole brings something of the kind with it. Outside the horizons, time is time. Between them it has become a direction in space. Nothing changes along it, and nothing changes along the angle round the axis, and at every point the two span a flat sheet. The angle closes up after a turn, 2π. Let time close up after 2π too, and the sheet is a torus, whose shape can be read off Kerr’s metric
  ({{kerr_interior_torus}}). As you fall, the shape moves.</p>
  <p>Follow it through the hole of a prime. At the outer horizon the shape is on the ground line, at the rate at which that horizon turns. At the inner horizon it is on the ground line again, at the rate of that one, and the second is exactly p times the first ({{inner_horizon_cover}}). Close time up after some other span, and both ends move in step. The prime is what lies between them.</p>
</section>
<div class="fig"><div class="controls"><label for="fall">fall</label> <span class="muted">outer</span> <input id="fall" type="range" min="0" max="1000" value="430" style="width:260px"> <span class="muted">inner</span></div>
  <div class="two"><div class="chart"><h4 id="own-h"></h4><div class="cap">The shape on the way in, 90°, 60° and 30° from the axis. Unit: the turning rate of the outer horizon</div><div id="c-own"></div></div><div class="chart"><h4>The sheet you are passing</h4><div class="cap" id="ownt-cap"></div><div id="c-ownt"></div></div></div></div>
<section class="story">
  <p>Fold this path onto the table and it becomes a ball running and bouncing. A hole that does not spin never leaves the wall ({{badSet_schwarzschild}}). The hole of a prime, followed back out towards its outer horizon, closes in on a run that repeats itself for ever ({{rung_closed_path}}).</p>
</section>

<section class="story" id="fifths">
  <h2>Two primes</h2>
  <p>One loop holds one prime. Can it hold two? Musicians know the answer. Go up twelve perfect fifths and you have multiplied by 3/2 twelve times. You are almost seven octaves up, and not quite: 3 to the 12th is 531441, and 2 to the 19th is 524288. Every piano is tuned to hide that. Go on, and you will come closer than this, and never home.</p>
  <p>So on a loop where 2 is once round, 3 fills the whole loop. If you ask for a loop where both are once round, there is no length left for it ({{short_band_two_primes}}). Two primes never share a torus either, whatever their twists ({{no_common_torus}}). Each has its own.</p>
</section>
<div class="fig two"><div class="chart"><h4 id="fif-h"></h4><div class="cap">Once round is a factor 2. Every step multiplies by 3</div><div id="c-fif"></div></div><div class="card"><div class="controls"><label for="fn">steps <b id="fnv"></b></label> <input id="fn" type="range" min="1" max="53" value="12" style="width:200px"></div><div class="kv" id="fifkv"></div></div></div>

<section class="story" id="field">
  <h2>A field on a torus</h2>
  <p>So far the torus was empty. Put something on it: the field of gluons, the particles that hold a proton together, with two colours to keep it simple. On a flat torus, with two dimensions and no more, it can be solved. Lay a grid on the torus, add up everything the field can do, and make the grid finer. A limit comes out that knows only the area t ({{tendsto_torus}}):</p>
  <p style="text-align:center">Z(t) = 1 + e<sup>−3t</sup> + e<sup>−8t</sup> + e<sup>−15t</sup> + …</p>
  <p>The numbers 3, 8, 15 are the squares 4, 9, 16 less one. Take that one out, and let 0 and the negative numbers join in, and this is the sum over all the squares. That sum has a flip of its own. Up to a factor √(π/t) it is the same for the area t and for the area π²/t, so the small torus and the large one change places ({{area_duality}}).</p>
</section>
<div class="fig two"><div class="chart"><h4>The grid becomes the torus</h4><div class="cap">Orange: the grid at this coupling. Line: the limit Z(t)</div><div id="c-conv"></div><div class="controls" style="margin-top:8px"><label for="beta">coupling β = <b id="betav"></b></label> <input id="beta" type="range" min="0.5" max="3" step="0.01" value="0.9" style="width:200px"></div></div>
  <div class="chart"><h4>The flip of the area</h4><div class="cap">The sum over the squares, times the fourth root of t. Left and right of t = π it is the same</div><div id="c-dual"></div></div></div>
<section class="story">
  <p>Now weigh all the areas together. If you count them all alike, the sum over the squares gives 1 + 1/4 + 1/9 + 1/16 + …, which is π²/6. If you give the area t the weight t<sup>s−1</sup>, it gives Γ(s) ζ(2s) ({{mellin_ymTorus}}). That is Riemann’s zeta function. This very sum over the squares, with this very flip, is how he proved in 1859 that zeta has a mirror. We put in gluons and no primes, and out came the function of the primes.</p>
  <p>So the Riemann hypothesis can be said about this field, without a word about numbers. You only have to take off the part of the sum that grows without end as the area shrinks ({{riemannHypothesis_iff_ymTorus}}). And it is true of the field ({{ymTorus_zeros_on_line}}). The zeros are on the line ¼ and not ½ only because zeta is read at 2s.</p>
</section>

<section class="story" id="three">
  <h2>Three colours</h2>
  <p>Real gluons have three colours. A state of theirs has two labels where the last one had a single label, and its energy plus one is a third of m² + mn + n² ({{casimir_shift}}). These are the squared distances between oranges on a tray: 1, 3, 4, 7, 9, 12, 13. The line of whole numbers has become the hexagonal lattice.</p>
  <p>Weigh all the areas again, and out comes, up to a simple factor, the zeta function of that lattice, less what sits on the edge of the picture ({{mellin_su3Torus_eq}}). It is Riemann’s zeta times one companion, which looks at each prime and asks what it leaves when you divide by three ({{dedekindZeta_eq_leta0}}).</p>
</section>
<div class="fig two"><div class="chart"><h4>The states of three colours</h4><div class="cap">Click a point. The bright sector holds one point of every six. Its inside is the states, its edge is plain zeta</div><div id="c-hex"></div></div><div class="card"><div class="kv" id="hexkv"></div><p class="note" style="margin:12px 0 0" id="hexnote"></p></div></div>

<section class="story" id="four">
  <h2>Four dimensions</h2>
  <p>In two dimensions a gluon field has nowhere to go, and that is why it can be solved. We live in four, and there is no such formula there. Do gluons there have a mass, however weakly they pull on each other? <a href="yangmills.html">That is the open question, and it has its own page.</a></p>
  <p>But the twist still helps. Take two colours in four dimensions, roll two of the directions up into a small torus, and glue it with a twist. Then the field has a gap however weak the coupling is, and it does not close as the third direction grows ({{twisted_torus_gap}}). The small torus has a fixed number of grid points, so it shrinks to nothing as the coupling goes to zero. This is not yet a theorem
  about our space. It does show what a twist can do.</p>
</section>

<section id="open-s">
  <h2>What is proved, and what is our way of speaking</h2>
  <p class="not"><b>Proved:</b> each step above that carries a name, with the words and hypotheses of its Lean file below. <b>Put in by hand:</b> the torus of three colours is defined by its sum over states. That a grid leads to it is proved for two colours, and for two colours up to sign ({{tendsto_latticeSO3}}), and not for three. <b>Computed on this page:</b> the folding onto the table and the paths of the falling torus, from
  the formulas in the Lean. <b>Our way of speaking:</b> that the glued band <i>is</i> the torus of the prime. The gluing is a choice, and so is closing up time inside the hole. The sheet in the hole is not a choice, and neither is the factor p between its two ends: they are in Kerr’s metric.</p>
  <details class="card"><summary>More about the holes</summary>
    <p class="note" style="margin-top:12px">Holes stack: the hole of 2, and then the hole of 3 stretched by 2, is the hole of 6 ({{stackBand_fundamental}}). Two shapes a and b, with twists θ and θ′, lie at the hyperbolic distance d with cosh d = 1 + (4(θ − θ′)² + (log a − log b)²)/(2 log a log b) ({{cosh_dist_holes}}); the distance on the table, shown when you click a point, is the least one over the folds, taken here over whole-number matrices with
    entries up to 6.</p>
    <p class="note">The two horizons themselves are two points on the wall, at i r₊/a and i r₋/a, and the flip τ ↦ −1/τ trades them ({{flip_swaps_horizons}}). So on the table they are one point, and they give elliptic curves with the same j ({{same_curve}}).</p>
    <p class="note">A reading, and not a theorem: seen in imaginary time a rotating hole closes up in this way, with the length of the loop as its inverse temperature and the twist as its rotation.</p></details>
  <details class="card"><summary>More about the field</summary>
    <p class="note" style="margin-top:12px">The grid can be tuned to a step with q + 1 neighbours, so that its first weight is 2√q/(q + 1), the edge over light ({{matched_weight}}). As q → 1 its coupling grows like 3/(½ log q)² ({{tendsto_matchedCoupling_mul_sq}}). An N by N grid tuned to the N-th root of p leads to the torus of area (log p)²/24, so every prime sets an area ({{tendsto_prime_torus}}).</p>
    <p class="note">A twist can be put into these tori too, one unit of flux from the centre of the group. For two colours it multiplies the transform by 1 − 2<sup>1−2s</sup>, the factor at the prime 2 ({{mellin_ymTorusTwisted}}). For three colours the flux gives a state and its mirror image together the weight 2 or −1, as 3 divides the norm or not ({{omega_pair}}), and it acts at the prime 3 ({{mellin_su3TorusTwisted_eq}}). The points of the bright sector with norm N
    are the ideals of norm N in the numbers m + nε, ε a sixth root of 1 ({{card_ideals_eq}}).</p></details>
  <details class="card"><summary>The theorems on this page</summary><p class="note">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files.</p><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + r'''
// holes, tori and ζ, as a story (scripts/torusview.py)
const PR = [2, 3, 5, 7, 13, 17, 19, 23], TAU = 2 * Math.PI, isP = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; }; let p = 5, kind = 'matter', S = 3.6;
$('pp').innerHTML = PR.map(q => `<option${q === p ? ' selected' : ''}>${q}</option>`).join('');
const AP = {}; const ap = q => { if (q in AP) return AP[q]; let c = 0; for (let x = 0; x < q; x++){ const f = (((x * x * x - x * x - 10 * x - 20) % q) + q) % q; for (let y = 0; y < q; y++) if ((y * y + y) % q === f) c++; } return AP[q] = q - c; };   // y² + y = x³ − x² − 10x − 20
const TA = [0n, 1n]; { const s1 = [0n]; for (let m = 1; m <= 100; m++){ let v = 0n; for (let d = 1; d <= m; d++) if (m % d === 0) v += BigInt(d); s1.push(v); } for (let n = 2; n <= 100; n++){ let a = 0n; for (let m = 1; m < n; m++) a += s1[m] * TA[n - m]; TA.push(-24n * a / BigInt(n - 1)); } }
const th = q => Math.acos(ap(q) / (2 * Math.sqrt(q))), thD = q => Math.acos(Number(TA[q]) / (2 * Math.pow(q, 5.5))), deg = a => num(a * 180 / Math.PI, 1) + '°';

// ---------- the walk, from above and on the doughnut ----------
const twist = () => kind === 'light' ? 0 : th(p), phi0 = .5;
function drawAnn(){ const W = 460, H = 400, cx = W / 2, cy = H / 2, R0 = 62, R1 = 182, tw = twist(), at = (r, a) => [cx + r * Math.cos(a), cy - r * Math.sin(a)]; let s = `<circle cx="${cx}" cy="${cy}" r="${R1}" fill="var(--s1)" fill-opacity=".1" stroke="var(--s1)" stroke-width="2.4"/><circle cx="${cx}" cy="${cy}" r="${R0}" fill="var(--panel)" stroke="var(--s1)" stroke-width="2.4"/>`;
  const k = Math.floor(S), f = S - k; for (let i = 0; i <= k; i++){ const a = phi0 + i * tw, A = at(R0, a), B = at(R0 + (R1 - R0) * (i < k ? 1 : f), a), o = Math.max(.25, 1 - .12 * (k - i)); s += `<line x1="${A[0]}" y1="${A[1]}" x2="${B[0]}" y2="${B[1]}" stroke="var(--s2)" stroke-width="2.6" stroke-opacity="${o}"/>`; const T = at(R0 - 13, a), U = at(R1 + 13, a);
    if (tw > 0 ? i < 12 : i === 0){ if (i > 0) s += txt(T[0], T[1] + 4, i, 'text-anchor="middle" style="fill:var(--ink)"'); if (i < k || tw === 0) s += txt(U[0], U[1] + 4, tw > 0 ? i + 1 : '1', 'text-anchor="middle" style="fill:var(--ink)"'); if (tw === 0) s += txt(T[0], T[1] + 4, '1', 'text-anchor="middle" style="fill:var(--ink)"'); } }
  const D = at(R0 + (R1 - R0) * f, phi0 + k * tw); s += `<circle cx="${D[0]}" cy="${D[1]}" r="8" fill="var(--s2)" stroke="var(--panel)" stroke-width="2"/>`; svg('c-ann', W, H, 'the band between the two horizons and the walk across it', s);
  $('ann-h').textContent = kind === 'light' ? `Light’s torus at ${p}: stretch by ${p}, no turn` : `Our curve’s torus at ${p}: stretch by √${p}, turn by ${deg(tw)}`; $('don-cap').textContent = kind === 'light' ? 'Every trip ends where it began' : `Every trip ends ${deg(tw)} further round`; }
function drawDonut(){ const cv = $('donut'), W = 460, H = 400, dpr = window.devicePixelRatio || 1; cv.width = W * dpr; cv.height = H * dpr; cv.style.aspectRatio = W + '/' + H; const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, H);
  const R = 1, r = .43, k = 145, ca = Math.cos(.95), sa = Math.sin(.95), P = (U, V, e = 0) => { const q = R + (r + e) * Math.cos(V), x = q * Math.cos(U), y = q * Math.sin(U), z = (r + e) * Math.sin(V); return [W / 2 + k * x, H / 2 - k * (y * ca + z * sa), z * ca - y * sa]; }, nz = (U, V) => Math.sin(V) * ca - Math.cos(V) * Math.sin(U) * sa, hex = v => [1, 3, 5].map(i => parseInt(css(v).slice(i, i + 2), 16)), a = hex('--panel'), b = hex('--s1'), mix = u => `rgb(${a.map((x, i) => Math.round(x + (b[i] - x) * u)).join()})`, it = [];
  const nu = 60, nv = 26; for (let i = 0; i < nu; i++) for (let j = 0; j < nv; j++){ const U = TAU * i / nu, V = TAU * j / nv, dU = TAU / nu, dV = TAU / nv, n = nz(U + dU / 2, V + dV / 2); if (n < -.05) continue; const q = [P(U, V), P(U + dU, V), P(U + dU, V + dV), P(U, V + dV)]; it.push([(q[0][2] + q[2][2]) / 2, () => { g.beginPath(); q.forEach((c, m) => m ? g.lineTo(c[0], c[1]) : g.moveTo(c[0], c[1])); g.closePath(); g.fillStyle = g.strokeStyle = mix(.16 + .42 * Math.max(0, n)); g.lineWidth = 1; g.fill(); g.stroke(); }]); }
  const tw = twist(), V = s => phi0 + tw * s, n = 48, K = Math.ceil(S * n); for (let i = 0; i < K; i++){ const s0 = i / n, s1 = Math.min(S, (i + 1) / n), m = (s0 + s1) / 2; if (nz(TAU * m, V(m)) < 0) continue; const A = P(TAU * s0, V(s0), .012), B = P(TAU * s1, V(s1), .012), o = Math.max(.3, 1 - .1 * (S - m)); it.push([(A[2] + B[2]) / 2 + .06, () => { g.globalAlpha = o; g.strokeStyle = css('--s2'); g.lineWidth = 3; g.lineCap = 'round'; g.beginPath(); g.moveTo(A[0], A[1]); g.lineTo(B[0], B[1]); g.stroke(); g.globalAlpha = 1; }]); }
  { const A = P(0, V(0)), D = P(TAU * S, V(S), .02); const seam = []; for (let j = 0; j <= 40; j++) seam.push(TAU * j / 40); for (let j = 0; j < 40; j++){ if (nz(0, (seam[j] + seam[j + 1]) / 2) < 0) continue; const x = P(0, seam[j], .01), y = P(0, seam[j + 1], .01); it.push([(x[2] + y[2]) / 2 + .05, () => { g.strokeStyle = css('--ink'); g.lineWidth = 2; g.beginPath(); g.moveTo(x[0], x[1]); g.lineTo(y[0], y[1]); g.stroke(); }]); }
    if (nz(TAU * S, V(S)) > -.1) it.push([D[2] + .1, () => { g.fillStyle = css('--s2'); g.strokeStyle = css('--panel'); g.lineWidth = 2; g.beginPath(); g.arc(D[0], D[1], 8, 0, TAU); g.fill(); g.stroke(); }]); }
  it.sort((x, y) => x[0] - y[0]).forEach(x => x[1]()); }
const drawWalk = () => { $('kind').querySelectorAll('button').forEach(b => b.classList.toggle('on', b.dataset.k === kind)); drawAnn(); drawDonut(); }; let wr = 0; const wstop = () => { cancelAnimationFrame(wr); wr = 0; $('walk').textContent = 'walk'; };
$('kind').querySelectorAll('button').forEach(b => b.onclick = () => { kind = b.dataset.k; drawWalk(); }); $('wagain').onclick = () => { wstop(); S = 0; drawWalk(); };
$('walk').onclick = () => { if (wr) return wstop(); if (S >= 11.99) S = 0; $('walk').textContent = 'stop'; let t0 = 0; const go = t => { if (t0) S = Math.min(12, S + (t - t0) / 1500); t0 = t; drawWalk(); if (S < 12) wr = requestAnimationFrame(go); else wstop(); }; wr = requestAnimationFrame(go); };

// ---------- the shape, and the table 0 ≤ x ≤ ½, x² + y² ≥ 1 ----------
const shp = (t, lq) => [t / TAU, lq / (2 * TAU)], fold = ([x, y]) => { for (let i = 0; i < 300; i++){ x -= Math.round(x); const r = x * x + y * y; if (r < 1 - 1e-12){ x = -x / r; y /= r; } else break; } return [Math.abs(x), y]; }, inTab = ([x, y]) => x > -1e-9 && x < .5 + 1e-9 && x * x + y * y > 1 - 1e-9;
function drawPar(){ const t = shp(th(p), Math.log(p)), W = 460, H = 330, k = 300, X = x => 60 + k * x, Y = y => H - 46 - k * y; let a = [1, 0], b = t.slice(), n = v => v[0] ** 2 + v[1] ** 2; for (let i = 0; i < 60; i++){ if (n(b) < n(a)) [a, b] = [b, a]; const m = Math.round((a[0] * b[0] + a[1] * b[1]) / n(a)); if (!m) break; b = [b[0] - m * a[0], b[1] - m * a[1]]; }
  let s = ''; const M = Math.ceil(1.1 / t[1]); for (let j = -1; j <= M; j++) for (let i = -12; i < 12; i++){ const x = i + j * t[0], y = j * t[1]; if (x > -.17 && x < 1.31 && y > -.14 && y < .93) s += `<circle cx="${X(x)}" cy="${Y(y)}" r="3.4" fill="var(--muted)"/>`; }
  const c = [.62, .46], j = Math.round((c[1] - (a[1] + b[1]) / 2) / t[1]), i = Math.round(c[0] - (a[0] + b[0]) / 2 - j * t[0]), o = [i + j * t[0], j * t[1]], poly = (o, a, b, col) => `<path d="M${X(o[0])},${Y(o[1])}L${X(o[0] + a[0])},${Y(o[1] + a[1])}L${X(o[0] + a[0] + b[0])},${Y(o[1] + a[1] + b[1])}L${X(o[0] + b[0])},${Y(o[1] + b[1])}Z" fill="var(${col})" fill-opacity=".28" stroke="var(${col})" stroke-width="2.4"/>`;
  s = poly([0, 0], [1, 0], t, '--s2') + poly(o, a, b, '--s1') + s + txt(X(0), Y(0) + 24, '0', 'text-anchor="middle"') + txt(X(1), Y(0) + 24, 'one full turn', 'text-anchor="middle"'); svg('c-par', W, H, 'the flat torus and its parallelograms', s); const f = fold(t), g = Math.abs(a[0] * b[1] - a[1] * b[0]); $('par-h').textContent = `Our curve’s torus at ${p}, laid flat`;
  const rb = n(a) <= n(b) ? [a, b] : [b, a], sh = [(rb[1][0] * rb[0][0] + rb[1][1] * rb[0][1]) / n(rb[0]), g / n(rb[0])]; $('c-par').dataset.ok = Math.abs(g - t[1]) < 1e-9 && inTab(f) && Math.abs(Math.abs(sh[0]) - f[0]) < 1e-9 && Math.abs(sh[1] - f[1]) < 1e-9; }
const MT = []; for (let a = -6; a <= 6; a++) for (let b = -6; b <= 6; b++) for (let c = -6; c <= 6; c++) for (let d = -6; d <= 6; d++) if (a * d - b * c === 1) MT.push([a, b, c, d]);
const hd = (z, w) => Math.acosh(1 + ((z[0] - w[0]) ** 2 + (z[1] - w[1]) ** 2) / (2 * z[1] * w[1])), tdist = (z, w) => { let m = hd(z, w); for (const [a, b, c, d] of MT) for (const u of [w, [-w[0], w[1]]]){ const D = (c * u[0] + d) ** 2 + (c * u[1]) ** 2; m = Math.min(m, hd(z, [((a * u[0] + b) * (c * u[0] + d) + a * c * u[1] * u[1]) / D, u[1] / D])); } return m; }; let pick = null;
function drawTab(){ const W = 460, H = 400, Q = []; for (let q = 2; q < 100; q++) if (isP(q)){ if (q !== 11) Q.push({q, f: 'our curve', c: '--s1', z: fold(shp(th(q), Math.log(q)))}); Q.push({q, f: 'Δ', c: '--s2', z: fold(shp(thD(q), 11 * Math.log(q)))}); } const L = fold([0, Math.log(p) / TAU]), top = Math.max(4, L[1], ...Q.map(o => o.z[1])) * 1.12, X = x => 60 + x * 700, Y = y => H - 30 - (H - 46) * Math.log(y / .82) / Math.log(top / .82), here = Q.find(o => o.q === p && o.c === '--s1');
  let d = `M${X(0)},${Y(top)}L${X(0)},${Y(1)}`; for (let i = 1; i <= 40; i++){ const x = i / 80; d += `L${X(x)},${Y(Math.sqrt(1 - x * x))}`; } d += `L${X(.5)},${Y(top)}`; let s = `<path d="${d}" fill="var(--s1)" fill-opacity=".08" stroke="var(--ink)" stroke-width="2"/>` + txt(X(0), H - 8, '0', 'text-anchor="middle"') + txt(X(.5), H - 8, '½', 'text-anchor="middle"'); [1, 2, 4, 8, 16, 32].filter(y => y < top).forEach(y => s += txt(X(0) - 10, Y(y) + 4, y, 'text-anchor="end"'));
  Q.forEach((o, i) => { const on = o === here || (pick && pick.q === o.q && pick.f === o.f); s += `<g style="cursor:pointer" data-i="${i}" data-tip="${o.f} at ${o.q}: ${num(o.z[0], 4)} + ${num(o.z[1], 4)}i"><circle cx="${X(o.z[0])}" cy="${Y(o.z[1])}" r="${on ? 8 : 5}" fill="var(${o.c})" stroke="var(${on ? '--ink' : '--panel'})" stroke-width="${on ? 2 : 1}"/>${o.q < 30 || on ? txt(X(o.z[0]) + 9, Y(o.z[1]) + 4, o.q) : ''}</g>`; }); s += `<circle cx="${X(L[0])}" cy="${Y(L[1])}" r="6" fill="var(--panel)" stroke="var(--ink)" stroke-width="2.4" data-tip="light at ${p}"/>`;
  svg('c-tab', W, H, 'the table with the shapes of the primes', s); $('c-tab').querySelectorAll('[data-i]').forEach(e => e.addEventListener('click', () => { pick = Q[+e.dataset.i]; drawTab(); })); $('c-tab').dataset.ok = Q.every(o => inTab(o.z)) && Math.abs(Number(TA[2]) + 24) < 1e-9; kv('tabkv', [['our curve at ' + p, `${num(here.z[0], 3)} + ${num(here.z[1], 3)}i`], ['light at ' + p, `${num(L[1], 3)}i, on the wall`], [pick ? `from there to ${pick.f} at ${pick.q}` : 'click a point', pick ? num(tdist(here.z, pick.z), 3) : 'for its distance on the table']]); }

// ---------- the hole's own torus: x = −ω, y = Σ√(−Δ)/(A sin θ), area √(−Δ) sin θ, M = (p + 1)/4, a = √p/2 ----------
function own(r, t){ const M = (p + 1) / 4, a = Math.sqrt(p) / 2, D = Math.min(0, r * r - 2 * M * r + a * a), sg = r * r + (a * Math.cos(t)) ** 2, A = sg * (r * r + a * a) + 2 * M * r * (a * Math.sin(t)) ** 2, Om = a / ((p / 2) ** 2 + a * a); return {x: -2 * M * r * a / A / Om, y: sg * Math.sqrt(-D) / (A * Math.sin(t)) / Om, ar: Math.sqrt(-D) * Math.sin(t), Om}; }
function drawOwn(){ const f = +$('fall').value / 1000, rad = u => (p + 1) / 4 + (p - 1) / 4 * Math.cos(Math.PI * u), W = 560, H = 360, k = (W - 60) / (p + .6), LT = [[90, '--s2'], [60, '--s1'], [30, '--muted']], paths = LT.map(([t]) => { const o = []; for (let i = 0; i <= 160; i++){ const z = own(rad(i / 160), t * Math.PI / 180); o.push([z.x, z.y]); } return o; }), my = Math.max(...paths.flat().map(z => z[1])), ky = Math.min(k, (H - 70) / my), X = x => W - 26 + k * x, Y = y => H - 36 - ky * y;
  let s = `<line x1="0" x2="${W}" y1="${H - 36}" y2="${H - 36}" stroke="var(--muted)"/>`; paths.forEach((o, i) => s += `<path d="${line(o, X, Y)}" fill="none" stroke="var(${LT[i][1]})" stroke-width="2.4"/>`); LT.forEach(([t, c]) => { const z = own(rad(f), t * Math.PI / 180); s += `<circle cx="${X(z.x)}" cy="${Y(z.y)}" r="7" fill="var(${c})" stroke="var(--panel)" stroke-width="1.6" data-tip="${t}° from the axis"/>`; }); [[-1, '−1, outer'], [-p, `−${p}, inner`]].forEach(([x, t], i) => s += `<circle cx="${X(x)}" cy="${Y(0)}" r="4" fill="var(--ink)"/>` + txt(X(x) + (i ? -4 : 4), H - 14, t, `text-anchor="${i ? 'start' : 'end'}"`)); svg('c-own', W, H, 'the shape of the hole’s torus from the outer to the inner horizon', s);
  $('own-h').textContent = `Falling through the hole of ${p}`; const e0 = own(rad(0), 1), e1 = own(rad(1), 1); $('c-own').dataset.ok = Math.abs(e0.x + 1) < 1e-9 && Math.abs(e1.x + p) < 1e-9 && e0.y < 1e-6 && e1.y < 1e-6;
  const z = own(rad(f), Math.PI / 3), sc = Math.sqrt(z.ar / Math.max(z.y, 1e-9)), P = [[0, 0], [sc, 0], [sc + sc * z.x, sc * z.y], [sc * z.x, sc * z.y]]; let mx = 0; for (let i = 1; i < 40; i++){ const q = own(rad(i / 40), Math.PI / 3), g = Math.sqrt(q.ar / q.y); mx = Math.max(mx, g * (1 + Math.abs(q.x))); } const k2 = 440 / Math.min(mx, 6 * Math.sqrt(p)), ox = 440, W2 = 460, H2 = 320, X2 = x => ox - 60 + k2 * (x - sc), Y2 = y => H2 - 60 - k2 * y;
  svg('c-ownt', W2, H2, 'the torus at this radius', `<path d="${line(P, X2, Y2)}Z" fill="var(--s1)" fill-opacity=".25" stroke="var(--s1)" stroke-width="2.4" stroke-linejoin="round"/>`); $('ownt-cap').textContent = `At radius ${num(rad(f))}, 60° from the axis, drawn to scale and flat. Its area is ${num(z.ar, 3)}` + (f < .004 || f > .996 ? ': it has closed up into a line' : ''); }
$('fall').addEventListener('input', drawOwn);

// ---------- fifths ----------
function drawFif(){ const n = +$('fn').value, l3 = Math.log2(3), W = 460, H = 380, cx = W / 2, cy = H / 2, R = 140, at = (k, r = R) => { const a = TAU * ((k * l3) % 1) - Math.PI / 2; return [cx + r * Math.cos(a), cy + r * Math.sin(a)]; }; $('fnv').textContent = n; let s = `<circle cx="${cx}" cy="${cy}" r="${R}" fill="none" stroke="var(--line)" stroke-width="2"/>`; for (let k = 0; k < n; k++){ const A = at(k), B = at(k + 1); s += `<line x1="${A[0]}" y1="${A[1]}" x2="${B[0]}" y2="${B[1]}" stroke="var(--s1)" stroke-opacity="${n > 20 ? .16 : .3}"/>`; }
  for (let k = n; k >= 0; k--){ const A = at(k), T = at(k, R + 18); s += `<circle cx="${A[0]}" cy="${A[1]}" r="${k === n || k === 0 ? 7 : 4.4}" fill="var(${k === 0 ? '--ink' : k === n ? '--s2' : '--s1'})"/>`; if (n <= 24 && (k < 12 || k === n) && k !== 12) s += txt(T[0], T[1] + 4, k, 'text-anchor="middle"'); } if (n === 12){ const T = at(12, R - 20); s += txt(T[0], T[1] + 4, '12', 'text-anchor="middle" style="fill:var(--s2)" font-weight="600"'); }
  svg('c-fif', W, H, 'powers of 3 on a loop of length log 2', s); const m = Math.round(n * l3), off = 1200 * (n * l3 - m); let best = [1, 1e9]; for (let k = 1; k <= n; k++){ const o = Math.abs(k * l3 - Math.round(k * l3)); if (o < best[1] - 1e-12) best = [k, o]; } const big = (3n ** BigInt(n)).toString(), bg = (2n ** BigInt(m)).toString(), sh = x => x.length > 12 ? x.slice(0, 6) + '…, ' + x.length + ' digits' : x; $('fif-h').textContent = n === 1 ? 'One step' : `${n} steps`;
  kv('fifkv', [[`3 to the ${n}`, sh(big)], [`the nearest power of 2, to the ${m}`, sh(bg)], ['the first over the second', (Number(3n ** BigInt(n) * 10n ** 12n / 2n ** BigInt(m)) / 1e12).toFixed(5)], ['how far from home', `${num(Math.abs(100 * (n * l3 - m)), 2)} % of the loop`], ['the closest so far', `step ${best[0]}, ${num(100 * best[1], 2)} %`]]); $('c-fif').dataset.ok = 3n ** 12n === 531441n && 2n ** 19n === 524288n && Math.abs(off) <= 600; }
$('fn').addEventListener('input', drawFif);

// ---------- the field on the torus ----------
function besselW(b, K){ const n0 = K + 60 + Math.floor(6 * Math.sqrt(b)); let v = Array(n0 + 2).fill(0); v[n0] = 1e-280; for (let n = n0; n > 1; n--){ v[n - 1] = v[n + 1] + 2 * n / b * v[n]; if (v[n - 1] > 1e200) v = v.map(x => x * 1e-200); } return Array.from({length: K}, (_, k) => v[k + 1] / v[1]); }   // I_{k+1}(β)/I_1(β)
const Zc = t => { let s = 0; for (let k = 0; k < 400; k++){ const e = Math.exp(-k * (k + 2) * t); s += e; if (e < 1e-16) break; } return s; }, sq = t => { let s = 0; for (let n = 1; n < 400; n++){ const e = Math.exp(-n * n * t); s += e; if (e < 1e-17) break; } return s; };
const axes = (X, Y, xs, ys, W, H, xf = num) => ys.map(y => `<line x1="40" x2="${W - 12}" y1="${Y(y)}" y2="${Y(y)}" stroke="var(--grid)"/>` + txt(34, Y(y) + 4, num(y, 1), 'text-anchor="end"')).join('') + xs.map(x => txt(X(x), H - 10, xf(x), 'text-anchor="middle"')).join('');
function drawConv(){ const b = Math.pow(10, +$('beta').value), w = besselW(b, 200), W = 460, H = 280, X = t => 40 + (W - 52) * t / 1.2, Y = z => H - 30 - (H - 46) * (z - 1) / 4, cl = z => Math.min(5, z); $('betav').textContent = num(b, b < 20 ? 1 : 0); const L = [], G = []; for (let i = 1; i <= 240; i++){ const t = 1.2 * i / 240, A = Math.max(1, Math.round(2 * b * t)); L.push([t, cl(Zc(t))]); let z = 0; for (const x of w){ const e = Math.pow(x, A); z += e; if (e < 1e-16) break; } G.push([t, cl(z)]); }
  svg('c-conv', W, H, 'the lattice torus and its limit', axes(X, Y, [0, .4, .8, 1.2], [1, 2, 3, 4, 5], W, H, x => num(x, 1)) + `<path d="${line(L, X, Y)}" fill="none" stroke="var(--ink)" stroke-width="2"/><path d="${line(G, X, Y)}" fill="none" stroke="var(--s2)" stroke-width="2.4"/>` + txt(W - 12, 14, 'area t →', 'text-anchor="end"')); $('c-conv').dataset.ok = Math.abs(besselW(5000, 3)[1] * 5000 - 5000 + 1.5) < .01; }
$('beta').addEventListener('input', drawConv);
{ const f = t => Math.pow(t, .25) * (1 + 2 * sq(t)), W = 460, H = 330, u = 1.35, X = v => 40 + (W - 52) * (v + u) / (2 * u), mn = f(Math.PI), mx = f(Math.PI * 10 ** u), Y = y => H - 30 - (H - 54) * (y - mn * .9) / (mx * 1.02 - mn * .9), L = []; for (let i = 0; i <= 200; i++){ const v = -u + 2 * u * i / 200; L.push([v, f(Math.PI * 10 ** v)]); } let ok = true; [.1, .5, 2, 7].forEach(t => ok = ok && Math.abs(f(t) - f(Math.PI ** 2 / t)) < 1e-9);
  svg('c-dual', W, H, 'the sum over the squares against the area', `<line x1="${X(0)}" x2="${X(0)}" y1="18" y2="${H - 30}" stroke="var(--s2)" stroke-width="2" stroke-dasharray="6 4"/><path d="${line(L, X, Y)}" fill="none" stroke="var(--s1)" stroke-width="2.6"/>` + txt(X(0), 13, 'the mirror', 'text-anchor="middle"') + [[-1, 'π/10'], [0, 'π'], [1, '10π']].map(([v, t]) => txt(X(v), H - 10, t, 'text-anchor="middle"')).join('')); let I = 0; const h = .001; for (let v = -40; v < 6; v += h){ const t = Math.exp(v); I += (t < 1e-3 ? (Math.sqrt(Math.PI / t) - 1) / 2 : sq(t)) * t * h; } $('c-dual').dataset.ok = ok && Math.abs(I - Math.PI ** 2 / 6) < 2e-3; }   // ∫ Σ e^(−n²t) dt = π²/6

// ---------- the hexagonal lattice ----------
const eN = (m, n) => m * m + m * n + n * n, rot = ([x, y]) => [-y, x + y], inS = (m, n) => m >= 1 && n >= 0; let hs = [2, 1];
function drawHex(){ const W = 460, H = 420, k = 25, X = (m, n) => W / 2 + k * (m + n / 2), Y = n => H / 2 - k * n * Math.sqrt(3) / 2, N0 = eN(...hs), R = 8.1 * k; let s = `<path d="M${W / 2},${H / 2}L${W / 2 + R},${H / 2}A${R},${R} 0 0 0 ${W / 2 + R / 2},${H / 2 - R * Math.sqrt(3) / 2}Z" fill="var(--s1)" fill-opacity=".1"/><circle cx="${W / 2}" cy="${H / 2}" r="${k * Math.sqrt(N0)}" fill="none" stroke="var(--s2)" stroke-dasharray="5 4"/>`;
  for (let m = -10; m <= 10; m++) for (let n = -10; n <= 10; n++){ const N = eN(m, n); if (N > 64) continue; const sec = inS(m, n), st = sec && n > 0; s += `<circle style="cursor:pointer" data-m="${m}" data-n="${n}" data-tip="m = ${m}, n = ${n}: ${N}" cx="${X(m, n)}" cy="${Y(n)}" r="${N === 0 ? 2.5 : m === hs[0] && n === hs[1] ? 8 : 5.4}" fill="var(${N === N0 ? '--s2' : st ? '--s1' : N === 0 ? '--ink' : sec ? '--panel' : '--muted'})" ${sec && !st && N !== N0 ? 'stroke="var(--s1)" stroke-width="2"' : ''} fill-opacity="${sec || N === N0 || N === 0 ? 1 : .35}"/>`; }
  svg('c-hex', W, H, 'the hexagonal lattice and the sector of the states', s); $('c-hex').querySelectorAll('[data-m]').forEach(c => c.addEventListener('click', () => { const v = [+c.dataset.m, +c.dataset.n]; if (eN(...v)){ hs = v; drawHex(); } }));
  let v = hs, t = 0; while (!inS(...v) && t < 6){ v = rot(v); t++; } const [m, n] = v, pts = []; for (let a = 1; a * a <= N0; a++) for (let b = 0; eN(a, b) <= N0; b++) if (eN(a, b) === N0) pts.push([a, b]); let chi = 0; for (let d = 1; d <= N0; d++) if (N0 % d === 0) chi += d % 3 === 0 ? 0 : d % 3 === 1 ? 1 : -1;
  kv('hexkv', [['m² + mn + n²', N0], ['turned into the sector', `m = ${m}, n = ${n}`], ...(n > 0 ? [['the state', `labels ${m - 1} and ${n - 1}`], ['its dimension', m * n * (m + n) / 2], ['its energy', `${N0}/3 − 1 = ${num(N0 / 3 - 1, 3)}`]] : [['on the edge', `the square of ${m}`]]), ['points of this distance in the sector', pts.length], ['counted from the divisors', chi]]);
  $('hexnote').textContent = n > 0 ? (m === 2 && n === 2 ? 'This is the gluon itself: eight colours.' : m + n === 3 ? 'This is a quark: three colours.' : m === 1 && n === 1 ? 'This is the vacuum: energy 0.' : 'The last two numbers are always equal. One counts points, the other asks every divisor of the distance what it leaves when divided by three.') : 'The edge holds the squares, and its share is zeta alone.'; $('c-hex').dataset.ok = chi === pts.length; }

function all(){ $('bmiss').textContent = num(ap(p)); $('btw').textContent = deg(th(p)); drawWalk(); drawPar(); drawTab(); drawOwn(); }
$('pp').addEventListener('input', () => { p = +$('pp').value; all(); }); all(); drawFif(); drawConv(); drawHex(); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', drawDonut);
'''


def main():
    need(W + 'Dec24/GravityLaw/KerrTorus.lean', 'def torusArea (M a r θ : ℝ) : ℝ := √(-kerrDelta M a r) * sin θ', 'def sig (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * cos θ ^ 2')
    need(W + 'Dec21/BilliardBound/Table.lean', '0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ 1 < p.1 ^ 2 + p.2 ^ 2')
    N.build('torus', 'Holes, tori and ζ', CITED, BODY, SCRIPT,
            [('glue', 'Glue the ends'), ('shape', 'The shape'), ('own', 'In the hole'), ('fifths', 'Two primes'), ('field', 'A field'), ('three', 'Three colours'), ('four', 'Four dimensions'), ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
