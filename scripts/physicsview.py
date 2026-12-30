#!/usr/bin/env python3
"""scripts/physicsview.py — write dag/viewer/physics.html: the hole of a prime, told as one story.

Tom 2026-12-29: "we need to explain this stuff", "and tell a story". One number is followed from start to end: the miss in counting the points of a curve modulo p.
It splits into two halves whose product is p; the same equation gives the horizons of a spinning black hole; matter has no horizon and light has two; the
empty middle is the critical strip; and the same question, asked of a lattice of gluons, is the mass gap. One prime, chosen at the top, drives every picture.
Until that day the page was a list of readings (its ladder of rungs is kept in the fold at the end; the window at the prime 2 is in git, 7ed1c0f and before).

The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py; `--axioms` runs two passes, since Hasse's bound for every curve
rests on the port of the Weil conjectures. Run from the repo root with /usr/bin/python3."""
import sys
import notepage as N
from dec25view import need

W = N.W
CITED_GRH = [
    ('Dec18/TurokCmHartnollMp/HeckeHoles', ['kerrDelta_hole', 'hole_no_horizon_iff', 'hole_two_horizons_iff', 'hole_extremal_iff', 'photon_hole']),
    ('Dec27/PastExtremal/Root', ['every_level_root', 'uniformGap_iff_root']), ('Dec29/RHPhysics/BrandtFrobenius', ['frobenius_trace_every_level']),
    ('Vendor/Nov22/ErgoBand', ['strip_iff_inside_touch']), ('Nov16/LightCone', ['re_half_iff_confined']), ('Dec29/FormalConjectures/Millennium', ['riemannHypothesis']),
    ('Dec23/QueensKerr/ErgoMetric', ['kerr_dt_ergo']), ('Dec29/TrappedLight/TrappedWave', ['frequency_is_light', 'ray_for_each']),
    ('Dec13/BoostRotation/BoostRotation', ['vacuum_eq']), ('Dec14/FabricEntropy/FabricEntropy', ['cardy_eq_area', 'entropy_product'])]
CITED_WEIL = [('Dec29/WeilModel/WeilModel', ['hasse'])]

BODY = r'''
<style>.story{max-width:760px;font-size:17px;line-height:1.65} .story p{margin:0 0 14px} .fig{margin:18px 0 26px} .fig .chart{margin:0} .cap2{font-size:14px;color:var(--muted);max-width:760px;margin:8px 0 0}
#bar{position:sticky;top:46px;z-index:20;background:var(--bg);border-bottom:1px solid var(--line);padding:9px 0;margin:0 0 20px;font-size:15px} #bar b{font-variant-numeric:tabular-nums} .btn.sm{padding:3px 10px;font-size:13.5px}
.minis{display:grid;grid-template-columns:repeat(6,minmax(0,1fr));gap:8px} @media (max-width:820px){.minis{grid-template-columns:repeat(3,minmax(0,1fr))}.story{font-size:16px}}</style>
<div id="bar">the prime <select id="pp" class="btn sm"></select> &nbsp; the miss <b id="bmiss"></b> &nbsp; the edge 2√p = <b id="bedge"></b> &nbsp; light p + 1 = <b id="blight"></b></div>

<section class="story">
  <h2>A small miss</h2>
  <p>Take a prime, say 13, and one equation, y² + y = x³ − x² − 10x − 20. Look for x and y that solve it up to multiples of 13. There are 13 values of x to try, and each has two, one or no matching y, so a fair guess is about one solution for each x. Add one point at infinity, as geometers do, and
  the guess is 14. The true count is 10. It misses by 4.</p>
  <p>This page follows that miss. At every prime there is one, it jumps about, and it is never large. The reason it is never large turns out to be a statement about spinning black holes, in the sense that the two are one inequality. Push the same statement a little further and it is the Riemann hypothesis.</p>
</section>
<div class="fig two"><div class="chart"><h4 id="gh"></h4><div class="cap">Every dot is a solution</div><div id="grid"></div></div><div class="card" id="gridf"></div></div>
<section class="story">
  <p>Change the prime at the top and the miss changes. What it never does is pass twice the square root of the prime. Helmut Hasse proved that in the 1930s, for every curve of this kind and every prime ({{hasse}}).</p>
</section>

<section class="story" id="halves">
  <h2>The miss has two halves</h2>
  <p>Call the miss λ. It is the sum of two numbers whose product is exactly p: the two roots of X² − λX + p = 0. The sum may be anything. The product is pinned, and that leaves only two ways for the halves to sit.</p>
  <p>Either they are mirror images, both of size √p, on one circle, turned by opposite angles. Or they are ordinary numbers on a line, and then one is larger than √p and the other smaller. The only way from one to the other is through the moment they touch, at λ = 2√p. So Hasse's theorem says something you can see: the two halves of a miss are always on the circle.</p>
  <h2>The same equation, in another book</h2>
  <p>In 1963 Roy Kerr solved Einstein's equations for a spinning mass. Its horizons, the surfaces of no return, lie at the radii where r² − 2Mr + a² = 0, with M the mass and a the spin. Put M = λ/4, a = √p/2 and r = X/2, and it is the equation above ({{kerrDelta_hole}}).</p>
  <p>Now the two pictures read each other. Two halves on a line are an outer and an inner horizon ({{hole_two_horizons_iff}}). The moment they touch is a hole that spins as fast as a hole can ({{hole_extremal_iff}}). Two halves on the circle are a mass that spins too fast to have a horizon at all ({{hole_no_horizon_iff}}). Move λ and watch both.</p>
</section>
<div class="fig"><div class="controls"><label for="lam">λ = <b id="lamv"></b></label> <input id="lam" type="range" min="0" max="1000" value="300" style="width:260px"> <button class="btn sm" id="b0">the miss</button> <button class="btn sm" id="b1">the edge</button> <button class="btn sm" id="b2">light</button> <button class="btn sm" id="play">play</button></div>
  <div class="two"><div class="chart"><h4>The two halves</h4><div class="cap">The circle has radius √p. Their product is always p</div><div id="roots"></div></div><div class="chart"><h4>The hole of mass λ/4 and spin √p/2</h4><div class="cap" id="hcap"></div><div id="hole"></div></div></div>
  <p class="cap2">A negative miss is drawn with its size; its halves are the same two numbers with the sign changed.</p></div>

<section class="story" id="light">
  <h2>Who has horizons?</h2>
  <p>No curve does. So who does? Step back from one curve. At each prime p there is a step that carries a place to its p + 1 neighbours: from a lattice to the lattices beside it, or from one curve to those it maps to. Write a number at every place and let the step add up the neighbours. If all the numbers are equal, the step only multiplies them by p + 1, and nothing
  is lost however often you repeat it. We call that state light.</p>
  <p>Put λ = p + 1. The halves are p and 1, and the horizons are at p/2 and ½ ({{photon_hole}}). Light's hole has an outside and an inside. That is the hole of the prime.</p>
  <p>Every other pattern the step can carry we call matter. On the networks of supersingular curves each of its numbers is a miss, in the same sense as the one above: the trace of a Frobenius ({{frobenius_trace_every_level}}). And at every prime level none of them has two horizons ({{every_level_root}}). Below is every equation y² = x³ + Ax + B modulo your prime that gives a smooth curve, each by its miss, with light beside them.</p>
</section>
<div class="fig chart"><h4 id="ah"></h4><div class="cap">Height: how many equations have that miss. Shaded: from −2√p to 2√p</div><div id="all"></div></div>

<section class="story" id="strip">
  <h2>The empty middle</h2>
  <p>There is a stretch between matter and light where nothing ever lands. What would live there is a hole with two horizons, closer together than light's. Write its halves as p<sup>σ</sup> and p<sup>1−σ</sup>. At σ = 1 it is light. At σ = ½ the halves touch. The empty middle is everything between, and by the mirror it is 0 &lt; σ &lt; 1 ({{strip_iff_inside_touch}}).</p>
  <p>That interval has a name. It is the critical strip, the only place where the zeta function can have the zeros that Riemann asked about. A zero at s = σ + it hands every prime a pair of halves, p<sup>s</sup> and p<sup>1−s</sup>, and their product is p. If σ is exactly ½ the pair is on the circle, at every prime at once. If it is anything else, then at every prime one half is larger than the other
  ({{re_half_iff_confined}}).</p>
  <p>Riemann's guess of 1859 was that σ is always ½. Take a zero, push it off the line, and see what it would have to do to all the primes together.</p>
</section>
<div class="fig"><div class="controls"><label>zero <select id="zz" class="btn sm"><option value="14.134725142">the 1st, t = 14.13</option><option value="21.022039639">the 2nd, t = 21.02</option><option value="25.010857580">the 3rd, t = 25.01</option><option value="30.424876126">the 4th, t = 30.42</option></select></label> <label for="sg">σ = <b id="sgv"></b></label> <input id="sg" type="range" min="0" max="100" value="50" style="width:220px"> <button class="btn sm" id="sg0">back on the line</button></div>
  <div class="minis" id="minis"></div><p class="cap2" id="mcap"></p></div>
<section class="story">
  <p>The hypothesis is a theorem now. OpenAI proved it, and the proof is compiled in this library ({{riemannHypothesis}}). No zero ever pulls the halves apart, at any prime.</p>
</section>

<section class="story" id="where">
  <h2>Where matter sits</h2>
  <p>A spinning hole has one more surface. Outside the horizon it drags space round with it, and close in the drag is so strong that nothing can stay in place. At the outer edge of that region one thing still can, and it is light ({{kerr_dt_ergo}}).</p>
  <p>Go to that edge on light's own hole, stand at the angle θ from the axis, and read off 2√p cos θ. Every number that matter is allowed to have turns up at one angle, and no other number does ({{ray_for_each}}). So each curve has an address: a latitude on the hole of the prime, at the place where light stands still. At the poles, where that surface meets the horizon, the number is the edge, 2√p. On the equator it is 0.</p>
</section>
<div class="fig two"><div class="chart"><h4 id="eh"></h4><div class="cap">Outer line: where light can stand still. Dots: the curves above, each at its latitude</div><div id="ergo"></div></div><div class="card" id="ergof"></div></div>

<section class="story" id="gap">
  <h2>Why there is a gap</h2>
  <p>Matter's number is 2√p cos θ. Light's is 2√p cosh(½ log p) ({{vacuum_eq}}). It is one function read two ways. Matter is a turn, and a turn never gets past 2√p. Light is a stretch, and a stretch starts there and only grows. The distance between them is p + 1 − 2√p, which is (√p − 1)². For <span id="g1"></span> it is <span id="g2"></span>.</p>
  <h2>The same question, somewhere else</h2>
  <p>Leave the primes and take a lattice of gluons, the particles that hold a proton together. It has a step too: one tick of time, carrying a slice of the lattice to the next. Its light is the vacuum. Ask of it what we asked of the primes: does any other state have two horizons, however large the lattice grows? That none does, at one fixed size of step, is exactly the statement that the gluons have
  a mass ({{uniformGap_iff_root}}).</p>
  <p>When the coupling is strong this is proved here. When it is weak, where the real world is, nobody has proved it. It is the Millennium problem about the mass gap, and <a href="yangmills.html">its own page</a> says how far it has come.</p>
</section>

<section id="open-s">
  <h2>What is proved, and what is our way of speaking</h2>
  <p class="not"><b>Proved:</b> each step above that carries a name, with the words and hypotheses of its Lean file below. <b>Our way of speaking:</b> light, matter, and calling this the hole of a prime. No theorem says that a prime is made of space and time. The theorems say that number theory and black holes put the same question to the same equation, and that the answers agree.</p>
  <details class="card"><summary>More about this hole</summary><div class="kv" id="nums" style="margin-top:12px"></div>
    <p class="note">The entropy of light's hole is a quarter of its horizon's area, and the entropies of its two horizons multiply to (2πJ)², because the two halves multiply to p ({{cardy_eq_area}}, {{entropy_product}}).</p>
    <table class="n" id="ladder"></table><p class="note">On the ladder of lattices the light of rank D sits D/2 − 1 stretches of ½ log p out. At rank 2 the two horizons meet.</p></details>
  <details class="card" style="margin-top:12px"><summary>The theorems on this page</summary><p class="note">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files.</p><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = r'''
// the hole of a prime, as a story (scripts/physicsview.py)
const PR = [5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61], G = (el, w, h, aria, s) => { $(el).innerHTML = `<svg viewBox="0 0 ${w} ${h}" role="img" aria-label="${aria}">${s}</svg>`; };
let p = 13, miss = 4, sols = [], hist = new Map();
$('pp').innerHTML = PR.map(q => `<option${q === 13 ? ' selected' : ''}>${q}</option>`).join('');
const mod = (a, m) => ((a % m) + m) % m, num = (v, d = 2) => (Math.abs(v - Math.round(v)) < 1e-9 ? String(Math.round(v)) : v.toFixed(d)).replace('-', '−');

function count(){ sols = []; for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) if (mod(y * y + y - (x * x * x - x * x - 10 * x - 20), p) === 0) sols.push([x, y]); miss = p - sols.length;
  const sq = new Int8Array(p).fill(-1); sq[0] = 0; for (let i = 1; i < p; i++) sq[i * i % p] = 1; hist = new Map();
  for (let A = 0; A < p; A++) for (let B = 0; B < p; B++){ if ((4 * A * A * A + 27 * B * B) % p === 0) continue; let s = 0; for (let x = 0; x < p; x++) s += sq[(x * x * x + A * x + B) % p]; hist.set(-s, (hist.get(-s) || 0) + 1); } }

function drawGrid(){ const W = 460, c = (W - 40) / p; let s = `<rect x="30" y="10" width="${W - 40}" height="${W - 40}" fill="none" stroke="var(--line)"/>`; for (let i = 0; i < p; i++) if (p < 24 || i % 5 === 0) s += `<text x="${30 + c * (i + .5)}" y="${W - 14}" text-anchor="middle" font-size="11" fill="var(--muted)">${i}</text><text x="24" y="${W - 30 - c * (i + .5) + 4}" text-anchor="end" font-size="11" fill="var(--muted)">${i}</text>`;
  for (let i = 1; i < p; i++) s += `<path d="M${30 + c * i},10V${W - 30}M30,${10 + c * i}H${W - 10}" stroke="var(--line)" stroke-opacity=".5"/>`; sols.forEach(([x, y]) => s += `<circle cx="${30 + c * (x + .5)}" cy="${W - 30 - c * (y + .5)}" r="${Math.min(9, c * .36)}" fill="var(--s1)" data-tip="x = ${x}, y = ${y}"/>`);
  G('grid', W, W, 'the solutions modulo ' + p, s); $('gh').textContent = `y² + y = x³ − x² − 10x − 20, modulo ${p}`;
  $('gridf').innerHTML = `<div class="kv"><span>solutions</span><b>${sols.length}</b><span>and the point at infinity</span><b>${sols.length + 1}</b><span>the fair guess, p + 1</span><b>${p + 1}</b><span>the miss</span><b>${num(miss)}</b><span>the edge, 2√p</span><b>${num(2 * Math.sqrt(p))}</b></div><p class="note" style="margin:12px 0 0">A positive miss means fewer solutions than the guess, a negative one means more.</p>`; }

// the halves of λ and the horizons r = X/2
function drawHalves(){ const top = p + 1, L = top * +$('lam').value / 1000, D = L * L - 4 * p, R = Math.sqrt(p), W = 460, H = 340; $('lamv').textContent = num(L);
  const S = (W / 2 - 34) / p, cx = W / 2 - S * p / 2 + S * R / 2 - 8, X = v => 46 + (v + R) * (W - 70) / (p + R), k = (W - 70) / (p + R), cy = H / 2;
  let s = `<line x1="18" x2="${W - 8}" y1="${cy}" y2="${cy}" stroke="var(--line)"/><circle cx="${X(0)}" cy="${cy}" r="${k * R}" fill="none" stroke="var(--line)" stroke-width="2"/><circle cx="${X(0)}" cy="${cy}" r="2.5" fill="var(--muted)"/><text x="${X(0)}" y="${cy + 18}" text-anchor="middle" font-size="12" fill="var(--muted)">0</text>`; let z;
  if (D < 0){ const im = Math.sqrt(-D) / 2; z = [[L / 2, im], [L / 2, -im]]; } else z = [[(L + Math.sqrt(D)) / 2, 0], [(L - Math.sqrt(D)) / 2, 0]];
  z.forEach(([a, b], i) => s += `<line x1="${X(0)}" y1="${cy}" x2="${X(a)}" y2="${cy - k * b}" stroke="var(--s2)" stroke-opacity=".5"/><circle cx="${X(a)}" cy="${cy - k * b}" r="7" fill="var(--s2)"/>`);
  if (D >= 0) z.forEach(([a], i) => s += `<text x="${X(a)}" y="${cy - 14 - 16 * i}" text-anchor="middle" font-size="13" fill="var(--ink)">${num(a)}</text>`);
  G('roots', W, H, 'the two halves of λ', s); $('roots').dataset.ok = Math.abs((z[0][0] + z[1][0]) - L) < 1e-9 && Math.abs(z[0][0] * z[1][0] - z[0][1] * z[1][1] - p) < 1e-9;
  const Rm = Math.min(W, H) / 2 - 22, q = Rm / (p / 2), hx = W / 2, hy = H / 2; let g = ''; const ed = Math.abs(D) < 1e-9 * p * p + 1e-7;
  if (D >= -1e-7){ const rp = z[0][0] / 2, rm = z[1][0] / 2; g = `<circle cx="${hx}" cy="${hy}" r="${q * rp}" fill="var(--ink)" fill-opacity=".16" stroke="var(--s1)" stroke-width="2.5"/><circle cx="${hx}" cy="${hy}" r="${Math.max(2, q * rm)}" fill="var(--ink)" fill-opacity=".3" stroke="var(--s1)" stroke-width="1.6" stroke-dasharray="5 4"/>`;
    $('hcap').textContent = ed ? 'The two horizons touch: it spins as fast as a hole can' : `Outer horizon at ${num(rp)}, inner at ${num(rm)}`; }
  else { const r0 = q * R / 2; g = `<circle cx="${hx}" cy="${hy}" r="${r0}" fill="none" stroke="var(--muted)" stroke-opacity=".45" stroke-dasharray="2 6"/><text x="${hx}" y="${hy + r0 + 22}" text-anchor="middle" font-size="13" fill="var(--muted)">no horizon</text>`; $('hcap').textContent = 'It spins too fast to have a horizon'; }
  g += `<path d="M${hx - 13},${hy - 9}A16,16 0 1 1 ${hx - 15},${hy + 6}" fill="none" stroke="var(--s2)" stroke-width="2"/><path d="M${hx - 21},${hy + 3}l6,8l5,-9z" fill="var(--s2)"/>`; G('hole', W, H, 'the hole of mass λ/4', g); }
const setL = v => { $('lam').value = 1000 * v / (p + 1); drawHalves(); };
$('lam').addEventListener('input', () => { stop(); drawHalves(); }); $('b0').onclick = () => { stop(); setL(Math.abs(miss)); }; $('b2').onclick = () => { stop(); setL(p + 1); };
$('b1').onclick = () => { stop(); $('lam').step = 'any'; setL(2 * Math.sqrt(p)); }; $('lam').step = 'any';
let raf = 0; const stop = () => { cancelAnimationFrame(raf); raf = 0; $('play').textContent = 'play'; };
$('play').onclick = () => { if (raf) return stop(); $('play').textContent = 'stop'; const t0 = performance.now(); const go = t => { const u = (t - t0) / 9000; if (u >= 1){ setL(p + 1); return stop(); } setL((p + 1) * (.5 - .5 * Math.cos(Math.PI * u))); raf = requestAnimationFrame(go); }; raf = requestAnimationFrame(go); };

function drawAll(){ const W = 900, H = 260, m = 2 * Math.sqrt(p), hi = p + 1 + Math.max(2, p * .06), X = v => 24 + (W - 48) * (v + m * 1.12) / (hi + m * 1.12), mx = Math.max(...hist.values()), Y = v => H - 44 - (H - 84) * v / mx;
  let s = `<rect x="${X(-m)}" y="22" width="${X(m) - X(-m)}" height="${H - 66}" fill="var(--s1)" fill-opacity=".1"/><line x1="16" x2="${W - 16}" y1="${H - 44}" y2="${H - 44}" stroke="var(--line)"/>`, out = 0, n = 0; const w = Math.max(2, Math.min(22, (X(1) - X(0)) * .66));
  hist.forEach((c, t) => { n += c; if (t * t > 4 * p) out++; s += `<rect x="${X(t) - w / 2}" y="${Y(c)}" width="${w}" height="${H - 44 - Y(c)}" fill="var(--s1)" data-tip="miss ${num(t)}: ${c} equations"/>`; });
  s += `<circle cx="${X(p + 1)}" cy="${H - 44}" r="9" fill="var(--s2)"/><text x="${X(p + 1)}" y="${H - 64}" text-anchor="middle" font-size="14" fill="var(--ink)">light</text><text x="${X((m + p + 1) / 2)}" y="${H - 60}" text-anchor="middle" font-size="13" fill="var(--muted)">${X(p + 1) - X(m) > 130 ? 'nothing here' : ''}</text>`;
  [[-m, '−2√p'], [0, '0'], [m, '2√p'], [p + 1, 'p + 1']].forEach(([v, t]) => s += `<text x="${X(v)}" y="${H - 20}" text-anchor="middle" font-size="13" fill="var(--muted)">${t}</text>`); G('all', W, H, 'the miss of every curve modulo p', s); $('all').dataset.bad = out; $('ah').textContent = `All ${n.toLocaleString('en-US')} equations modulo ${p}, by their miss, and light`; }

// p^s and p^(1−s) at six primes: |p^s| = p^σ, angle t log p
const SIX = [2, 3, 5, 7, 11, 13];
function drawStrip(){ const sg = +$('sg').value / 100, t = +$('zz').value; $('sgv').textContent = sg.toFixed(2); $('minis').innerHTML = SIX.map(q => { const W = 150, R = 34, k = R / Math.sqrt(q), sat = v => v <= R ? v : R + (66 - R) * (1 - Math.exp(-(v - R) / 40)), a = t * Math.log(q), P = [[Math.pow(q, sg), a], [Math.pow(q, 1 - sg), -a]];
    return `<div class="chart" style="padding:6px"><svg viewBox="0 0 ${W} ${W + 16}" role="img" aria-label="the halves at the prime ${q}"><circle cx="75" cy="75" r="${R}" fill="none" stroke="var(--line)" stroke-width="2"/>` + P.map(([r, th]) => { const u = sat(k * r), x = 75 + u * Math.cos(th), y = 75 - u * Math.sin(th); return `<line x1="75" y1="75" x2="${x}" y2="${y}" stroke="var(--s2)" stroke-opacity=".5"/><circle cx="${x}" cy="${y}" r="5.5" fill="var(--s2)" data-tip="size ${r.toFixed(3)}, √${q} = ${Math.sqrt(q).toFixed(3)}"/>`; }).join('') + `<text x="75" y="${W + 10}" text-anchor="middle" font-size="13" fill="var(--muted)">p = ${q}</text></svg></div>`; }).join('');
  $('mcap').textContent = Math.abs(sg - .5) < 1e-9 ? 'σ = ½: at every prime the two halves have the same size, √p, and sit on the circle.' : `σ = ${sg.toFixed(2)}: at every prime the halves have sizes p^${sg.toFixed(2)} and p^${(1 - sg).toFixed(2)}, one outside the circle and one inside. Far out, distances are drawn compressed.`; }
$('sg').addEventListener('input', drawStrip); $('zz').addEventListener('input', drawStrip); $('sg0').onclick = () => { $('sg').value = 50; drawStrip(); };

// light's hole, M = (p + 1)/4, a = √p/2: horizons ½ and p/2, static surface M + √(M² − a² cos²θ)
function drawErgo(){ const M = (p + 1) / 4, a = Math.sqrt(p) / 2, rE = th => M + Math.sqrt(Math.max(0, M * M - a * a * Math.cos(th) ** 2)), W = 460, H = 420, k = (W / 2 - 20) / (2 * M), cx = W / 2, cy = H / 2; let d = ''; for (let i = 0; i <= 360; i++){ const th = i * Math.PI / 180, r = k * rE(th); d += (i ? 'L' : 'M') + (cx + r * Math.sin(th)).toFixed(1) + ',' + (cy - r * Math.cos(th)).toFixed(1); }
  let s = `<path d="${d}Z" fill="var(--s2)" fill-opacity=".14" stroke="var(--s2)" stroke-width="2"/><circle cx="${cx}" cy="${cy}" r="${k * p / 2}" fill="var(--panel)" stroke="var(--s1)" stroke-width="2.4"/><circle cx="${cx}" cy="${cy}" r="${Math.max(2, k / 2)}" fill="none" stroke="var(--s1)" stroke-dasharray="4 3"/><line x1="${cx}" x2="${cx}" y1="14" y2="${H - 14}" stroke="var(--muted)" stroke-dasharray="3 5"/><text x="${cx + 7}" y="${cy - k * p / 4}" font-size="12" fill="var(--muted)">axis of spin</text>`, ok = true;
  hist.forEach((c, t) => { const th = Math.acos(t / (2 * Math.sqrt(p))), r = k * rE(th); ok = ok && isFinite(th) && Math.abs(M * M - a * a * Math.cos(th) ** 2 - ((p + 1) ** 2 - t * t) / 16) < 1e-9; [1, -1].forEach(e => s += `<circle cx="${cx + e * r * Math.sin(th)}" cy="${cy - r * Math.cos(th)}" r="${t === miss ? 7 : 4}" fill="var(${t === miss ? '--s2' : '--s1'})" data-tip="miss ${num(t)}: ${(th * 180 / Math.PI).toFixed(1)}° from the axis, ${c} curves"/>`); });
  G('ergo', W, H, 'the hole of the prime with the curves at their latitudes', s); $('ergo').dataset.ok = ok; const th = Math.acos(miss / (2 * Math.sqrt(p))); $('eh').textContent = `The hole of ${p}, cut through its axis`;
  $('ergof').innerHTML = `<div class="kv"><span>our curve's miss</span><b>${num(miss)}</b><span>its angle from the axis</span><b>${(th * 180 / Math.PI).toFixed(1)}°</b><span>outer horizon</span><b>${num(p / 2)}</b><span>where light stands still there</span><b>${num(rE(th))}</b></div><p class="note" style="margin:12px 0 0">The orange dots are the curve we started with. A cut through the axis shows each latitude twice.</p>`;
  $('g1').textContent = 'p = ' + p; $('g2').textContent = num((Math.sqrt(p) - 1) ** 2);
  const tau = Math.log(p) / 2, kap = (p - 1) / (p * (p + 1)); $('nums').innerHTML = [['mass, (p + 1)/4', num(M, 3)], ['spin, √p/2', num(a, 3)], ['horizons', `${num(p / 2)} and 0.5`], ['the stretch, ½ log p', tau.toFixed(4)], ['surface gravity, tanh(½ log p)/p', kap.toFixed(5)], ['temperature, that over 2π', (kap / 2 / Math.PI).toExponential(3)]].map(([a, b]) => `<span>${a}</span><b>${b}</b>`).join(''); $('nums').dataset.ok = Math.abs(kap - Math.tanh(tau) / p) < 1e-12 && Math.abs(2 * Math.sqrt(p) * Math.cosh(tau) - p - 1) < 1e-9; }
$('ladder').innerHTML = [['rank D', 'lattice', 'weight D/2', 'stretches out, D/2 − 1', 'matter first appears'], [2, 'ℤ²', 1, 0, 'none'], [4, 'ℤ⁴, D₄', 2, 1, 'none'], [8, 'E₈', 4, 3, 'none'], [16, 'E₈², D₁₆⁺', 8, 7, 'none'], [24, 'Leech and 23 more', 12, 11, 'Δ, with Ramanujan’s τ'], [32, 'rank 32', 16, 15, 'Δ E₄']].map((r, i) => '<tr>' + r.map(x => i ? `<td>${x}</td>` : `<th>${x}</th>`).join('') + '</tr>').join('');

function all(){ stop(); count(); $('bmiss').textContent = num(miss); $('bedge').textContent = num(2 * Math.sqrt(p)); $('blight').textContent = p + 1; drawGrid(); setL(Math.abs(miss)); drawAll(); drawErgo(); }
$('pp').addEventListener('input', () => { p = +$('pp').value; all(); }); all(); drawStrip();
'''


def main():
    need(W + 'Nov17/YmGapNewer/ErgoHecke.lean', 'def mass (q : ℝ) : ℝ := (q + 1) / 4', 'def spin (q : ℝ) : ℝ := √q / 2')
    need(W + 'Dec23/QueensKerr/ErgoMetric.lean', 'def ergoR (M a θ : ℝ) : ℝ := M + √(M ^ 2 - a ^ 2 * cos θ ^ 2)')
    if '--axioms' in sys.argv:
        N.axioms_sides('physics', [('grh', CITED_GRH), ('weil', CITED_WEIL)])
        sys.argv.remove('--axioms')
    N.build('physics', 'The hole of a prime', CITED_GRH + CITED_WEIL, BODY, SCRIPT,
            [('halves', 'Two halves'), ('light', 'Light and matter'), ('strip', 'The empty middle'), ('where', 'Where matter sits'), ('gap', 'The gap'), ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
