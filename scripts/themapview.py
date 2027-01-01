#!/usr/bin/env python3
"""scripts/themapview.py — write dag/viewer/themap.html: the map between constantterm/gln's flow on the integers and the tree's lattices, and what it connects.

Tom 2026-12-31: "start on the map between the geometries", "you should write up a page specifically for this and the connections". The words follow docs/record/the-map.md.
The definitions and theorems are read from the Lean files on every run, the axioms from dag/viewer/themap.axioms.out, which `--axioms` rewrites (one Lean process under
scripts/memguard.sh). Every picture is computed in the page. No library, no network. Run from the repo root with /usr/bin/python3."""
import os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import notepage as N

M = 'Dec31/MeetIntegers/'
CITED = [(M + 'Scaling', ['mem_per', 'closed_away', 'closed_iff']),
         (M + 'Map', ['map_flow', 'map_injective', 'mem_range_map', 'map_unique', 'finite_missed', 'scaling_product', 'map_seat', 'common_seat', 'seat_closed', 'leg_is_one_turn', 'legs_turn', 'balanced_seat']),
         (M + 'Orbits', ['orbits_and_tones']), (M + 'Legs', ['degree_eq_length', 'primeMeasure_at_prime']), (M + 'Crossing', ['turn_weight', 'meetLen_eq_polar_unconditional']),
         ('Dec31/DistinctWaves/Waves', ['distinct_waves_independent'])]

BODY = N.STORY + r'''
<section id="q-s">
  <h2>The question</h2>
  <div class="story">
  <p>There are two ways here of making the integers into a place. One is a space that <b>flows</b>, built by constantterm/gln: each prime is a loop in it. The other is a <b>shtuka</b>: lattices, changed at one prime at a time. They kept giving the same numbers. Is there a map from one to the other?</p>
  <p>On the loops there is. Their loops go into a flow of number groups, a lattice has a place on every loop, and <b>a leg of the shtuka is one turn</b>.</p>
  </div>
  <p class="note"><b>Proved, no hypothesis:</b> the scaling flow’s closed loops are exactly the primes, with lengths log p; their product is ζ(s); a leg at p is one full turn of the lattice’s place on the loop of p, at every rank 8(k + 1).
  <b>Proved, with constantterm/gln’s loops as the hypothesis:</b> the map from their loops, one to one, keeping time, and forced. That hypothesis is a theorem of their repository, not one of the 29 checked statements.
  <b>Not here:</b> the rest of their curve beyond its loops; anything about the mass gap.</p>
</section>

<section id="flow-s">
  <h2>A flow whose loops are the primes</h2>
  <div class="story">
  <p>Take all the numbers whose denominator is a power of <span class="mono">p</span>. Call them <span class="mono">ℤ[1/p]</span>. Now stretch them steadily. For a while the group is a different one. But at the moment every number has been multiplied by <span class="mono">p</span>, it is the same group again, because dividing by <span class="mono">p</span> is allowed. It has gone round a loop, and the loop is <span class="mono">log p</span> long.</p>
  <p>Drag the time. Each row holds the fractions with one more <span class="mono">p</span> in the denominator. As the group stretches the rows sink, and after one turn each row lies where the one below it was.</p>
  </div>
  <div class="fig"><div class="controls"><label>prime <select id="fp"><option>2</option><option>3</option><option>5</option><option>7</option></select></label><label>time <input type="range" id="ft" min="0" max="1" step="0.005" value="0.35"></label><button class="btn sm" id="fgo">one turn</button></div>
  <div class="chart"><div id="comb"></div></div><p class="cap2">Left: the group e^t ℤ[1/p] between −2 and 2; the rows go on for ever, up and down. Faint: where it started. Right: its place on the loop.</p><div class="card"><div class="kv" id="combf"></div></div></div>
  <div class="story">
  <p>Now forget the primes. Take <i>any</i> ring of fractions, stretch it, and ask when it closes into a loop. The answer is: exactly when it is <span class="mono">ℤ[1/p]</span> for one prime ({{closed_iff}}). The whole numbers alone never return. With two primes, 2 and 3, the group returns at <span class="mono">log 2</span> and at <span class="mono">log 3</span>; those have no common measure, so it comes back at times as small as you like, and there is no loop. <b>One prime is what it takes to close.</b></p>
  <p>Multiply one factor for each loop and the product is the zeta function, with nothing assumed and nothing left out ({{scaling_product}}).</p>
  </div>
  <div class="two"><div class="card"><pre class="lean">__FLOW__</pre><pre class="lean">__GEN__</pre></div><div class="card"><pre class="lean">__CL__</pre><pre class="lean">__CI__</pre></div></div>
</section>

<section id="map-s">
  <h2>The map</h2>
  <div class="story">
  <p>In constantterm/gln’s space each prime, from some point on, is a loop of length <span class="mono">log p</span>. Send the point at time <span class="mono">t</span> on that loop to <span class="mono">e^t ℤ[1/p]</span>. This keeps time ({{map_flow}}), never sends two points to one ({{map_injective}}), and misses only finitely many loops ({{finite_missed}}).</p>
  <p>Could it have been done differently? No. Any map that keeps time and is one to one is this one, except for where on each loop you start the clock ({{map_unique}}).</p>
  </div>
  <div class="card"><pre class="lean">__MAP__</pre></div>
</section>

<section id="leg-s">
  <h2>A leg is one turn</h2>
  <div class="story">
  <p>A lattice is a regular pattern of points, and it has a volume: the size of one cell. Look at the volume but ignore factors of <span class="mono">p</span>. What is left is a place on the loop of <span class="mono">p</span>: the lattice’s <i>seat</i> ({{map_seat}}).</p>
  <p>A leg of the shtuka at <span class="mono">p</span> takes a lattice <span class="mono">L</span> to a neighbour <span class="mono">L'</span>. What the two share is a pattern with one point in <span class="mono">p</span> of either, so its cell is <span class="mono">p</span> times as large. On the loop, the seat has gone all the way round and is back ({{leg_is_one_turn}}). Going up from there to <span class="mono">L'</span> it goes one turn the other way. So <span class="mono">L</span> and <span class="mono">L'</span> sit in the same place ({{balanced_seat}}): the leg is balanced.</p>
  </div>
  <div class="fig"><div class="controls"><label>prime <select id="gp"><option>2</option><option>3</option><option>5</option><option>7</option></select></label><label>from L, through L ∩ L', to L' <input type="range" id="gt" min="0" max="2" step="0.01" value="0.6"></label><button class="btn sm" id="ggo">make the leg</button></div>
  <div class="chart"><div id="leg"></div></div><p class="cap2">Drawn in the plane, so that it can be seen; the theorem is for the tree’s lattices, in dimension 8, 16, 24 and on. Blue rings: L. Orange rings: L'. Filled: what they share. Right: the seat on the loop of p.</p><div class="card"><div class="kv" id="legf"></div></div></div>
  <div class="story"><p>The shtuka can make several legs at once. Then each loop sees its own leg as a full turn, and is pushed along by the lengths of the others ({{legs_turn}}). Choose the legs.</p></div>
  <div class="fig"><div class="controls" id="hs"></div><div class="chart"><div id="dials"></div></div><p class="cap2">Each dial is the loop of one prime. Grey: where the seat of L was. Orange: where the seat of L ∩ L' is. A ring round the dial is a full turn of its own.</p></div>
</section>

<section id="con-s">
  <h2>What it connects</h2>
  <div class="story"><p>The number <span class="mono">log p</span> had turned up in one place after another. Pick a prime and read it off in each.</p></div>
  <div class="fig"><div class="controls"><label>prime <select id="cp"><option>2</option><option>3</option><option>5</option><option>7</option><option>11</option><option>13</option></select></label></div><div class="chart"><div id="hub"></div></div></div>
  <div class="story">
  <p><b>The zeta function.</b> One loop, one factor. The primes multiply because the loops are separate ({{scaling_product}}).</p>
  <p><b>Where two pieces of the integers meet.</b> Slide one piece towards another. At the distance <span class="mono">log p</span>, once round the loop, they touch through <span class="mono">p</span>, and the touch weighs <span class="mono">log p</span> ({{turn_weight}}, {{primeMeasure_at_prime}}). Added up, that is an Euler characteristic of the tree’s surface ({{meetLen_eq_polar_unconditional}}). See <a href="integers.html#meet-s">Meet the integers</a>.</p>
  <p><b>The shtuka.</b> Its degree at a leg was known to be the length of the loop ({{degree_eq_length}}). Two numbers were equal. Now there is a motion behind them: the leg goes round. See <a href="shtuka.html">The shtuka over ℚ</a>.</p>
  <p><b>The notes.</b> The same flow of constantterm/gln has notes, and they are the zeros of <span class="mono">ζ</span>, which are the tones of the modular surface ({{orbits_and_tones}}). The map does not reach them yet: it sees the loops one at a time, and the zeros belong to all the loops together.</p>
  <p><b>The waves.</b> A wave of the billiard gives each loop an element of SU(2), and different waves give independent ones ({{distinct_waves_independent}}). So a loop carries a turn of the lattice and a plaquette of the gauge field. That the two are parts of one thing is a <i>reading</i>, not a theorem: no proof here uses the map for the waves. See <a href="integers.html#sheet-s">Several waves are a sheet</a>.</p>
  </div>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>The rest of their curve.</b> It lives in a continuous geometry and has more in it than its loops. The map starts from the loops.</li>
    <li><b>The points on no loop.</b> <span class="mono">ℤ</span> and <span class="mono">ℤ[1/6]</span> are points of the scaling flow too. What joins the loops of different primes is there, and the zeros would have to be seen there.</li>
    <li><b>A wave carried by the map.</b></li>
    <li><b>Their loops, compiled here.</b> The hypothesis is their theorem; its proof needs their whole geometry.</li>
  </ul>
  <p class="note">Given the lengths, a map between loops is easy: two loops of one length can always be laid on each other. The work was to prove that the scaling flow has these loops and no others, that the map is forced, and that a leg is a turn. The picture of the points as groups of numbers is Connes and Consani’s scaling site.</p>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = N.STORY_JS + r'''
const TAU = 2 * Math.PI, f1 = x => x.toFixed(1);
// a loop of length log p with a hand at the fraction u of a turn; trail: how far it has gone, in turns
function dial(cx, cy, r, u, trail, lab){ const at = (w, R) => [cx + R * Math.sin(TAU * w), cy - R * Math.cos(TAU * w)]; let g = `<circle cx="${cx}" cy="${cy}" r="${r}" fill="none" stroke="var(--line)" stroke-width="6"/>`;
  if (Math.abs(trail) >= .999) g += `<circle cx="${cx}" cy="${cy}" r="${r}" fill="none" stroke="var(--s2)" stroke-width="3"/>`;
  else if (Math.abs(trail) > .002){ const a = at(u - trail, r), b = at(u, r); g += `<path d="M${f1(a[0])},${f1(a[1])}A${r},${r} 0 ${Math.abs(trail) > .5 ? 1 : 0} ${trail > 0 ? 1 : 0} ${f1(b[0])},${f1(b[1])}" fill="none" stroke="var(--s2)" stroke-width="3"/>`; }
  const s = at(u - trail, r), e = at(u, r); return g + `<circle cx="${f1(s[0])}" cy="${f1(s[1])}" r="7" fill="var(--panel)" stroke="var(--muted)" stroke-width="2"/><circle cx="${f1(e[0])}" cy="${f1(e[1])}" r="5" fill="var(--s2)"/>` + txt(cx, cy + 5, lab, 'text-anchor="middle"'); }

function drawComb(){ const p = +$('fp').value, u = +$('ft').value, L = Math.log(p), c = Math.exp(u * L), W = 700, H = 300, X = x => 230 + x * 100, R = 5; let g = '';
  const comb = (c, u, op) => { let s = ''; for (let k = -2; k <= R + 1; k++){ const step = c * p ** -k, y = H - 60 - 38 * (k - u + 1); if (y < 14 || y > H - 20 || step > 4.2) continue; const n = Math.floor(2 / step); if (n > 700) continue; const edge = Math.min(1, (y - 14) / 30, (H - 20 - y) / 30);
      for (let i = -n; i <= n; i++) s += `<line x1="${f1(X(i * step))}" x2="${f1(X(i * step))}" y1="${f1(y - 9)}" y2="${f1(y + 9)}" stroke="${op ? 'var(--muted)' : (i % p ? 'var(--s1)' : 'var(--ink)')}" stroke-opacity="${(op || 1) * edge}" stroke-width="${op ? 3 : 1.3}"/>`; } return s; };
  g += comb(1, 0, .28) + comb(c, u, 0) + [-2, -1, 0, 1, 2].map(x => txt(X(x), H - 4, x, 'text-anchor="middle"')).join('') + dial(570, 140, 78, u, u, 'loop of ' + p); svg('comb', W, H, 'the group e^t Z[1/p] and its place on the loop', g);
  kv('combf', [['stretched by', num(c, 4)], ['time', num(u * L, 4)], ['length of the loop, log ' + p, num(L, 4)], ['is it the group it was?', u === 0 || u === 1 ? 'yes' : 'no']]); }

// the plane lattice Z² and its neighbour at p: L' is spanned by (1/p)·e₁ and p·e₂; they share Z e₁ + p Z e₂
function drawLeg(){ const p = +$('gp').value, t = +$('gt').value, W = 700, H = 330, s = 38, X = x => 205 + s * x, Y = y => 165 - s * y, down = Math.min(t, 1), up = Math.max(0, t - 1); let g = `<clipPath id="lc"><rect x="20" y="10" width="370" height="310"/></clipPath><g clip-path="url(#lc)">`;
  for (let i = -5; i <= 5; i++) for (let j = -4; j <= 4; j++) g += `<circle cx="${f1(X(i))}" cy="${f1(Y(j))}" r="6" fill="none" stroke="var(--s1)" stroke-width="1.6" stroke-opacity="${1 - .8 * down}"/>`;
  for (let j = -4; j <= 4; j++) if (j % p === 0){ for (let i = -5; i <= 5; i++) g += `<circle cx="${f1(X(i))}" cy="${f1(Y(j))}" r="3.4" fill="var(--ink)" fill-opacity="${.25 + .75 * down}"/>`; for (let i = -5 * p; i <= 5 * p; i++) g += `<circle cx="${f1(X(i / p))}" cy="${f1(Y(j))}" r="${p > 4 ? 3 : 4.5}" fill="none" stroke="var(--s2)" stroke-width="1.5" stroke-opacity="${up}"/>`; }
  const w = 1 - (1 - 1 / p) * up, h = 1 + (p - 1) * down; g += `<rect x="${f1(X(0))}" y="${f1(Y(h))}" width="${f1(s * w)}" height="${f1(s * h)}" fill="var(--s2)" fill-opacity=".16" stroke="var(--s2)"/></g>`;
  const v = w * h, L = Math.log(p), turns = t <= 1 ? Math.log(h) / L : Math.log(v) / L; g += dial(565, 150, 82, turns, turns, 'loop of ' + p); svg('leg', W, H, 'a leg at p on a plane lattice, and the seat on the loop', g);
  kv('legf', [['volume of the cell', num(v, 4)], ['its logarithm', num(Math.log(v), 4)], ['turns round the loop', num(turns, 4)], ['now at', t < .005 ? 'L' : Math.abs(t - 1) < .005 ? 'L ∩ L\'' : t > 1.995 ? 'L\'' : 'on the way']]); }

const HP = [2, 3, 5, 7]; $('hs').innerHTML = HP.map(p => `<label><input type="checkbox" value="${p}" ${p < 4 ? 'checked' : ''}> leg at ${p}</label>`).join('');
function drawDials(){ const on = [...$('hs').querySelectorAll('input')].filter(i => i.checked).map(i => +i.value), W = 700, H = 210; let g = '';
  HP.forEach((p, i) => { const L = Math.log(p), oth = on.filter(q => q !== p).reduce((a, q) => a + Math.log(q), 0) / L, own = on.includes(p), cx = 95 + 170 * i, fr = oth - Math.floor(oth + 1e-12); if (own) g += `<circle cx="${cx}" cy="88" r="68" fill="none" stroke="var(--s2)" stroke-width="2"/>`; g += dial(cx, 88, 54, fr, fr, 'loop of ' + p) + txt(cx, 182, own ? '1 turn of its own' : 'no leg here', 'text-anchor="middle"') + txt(cx, 201, 'others: ' + num(oth, 3) + ' turns', 'text-anchor="middle"'); });
  svg('dials', W, H, 'the seat on four loops after the chosen legs', g); }

function drawHub(){ const p = +$('cp').value, l = num(Math.log(p), 5), W = 760, H = 380, cx = W / 2, cy = H / 2, B = [['the flow', 'loop of length ' + l, 130, 60], ['the zeta function', `factor 1/(1 − ${p}^−s)`, 630, 60], ['two pieces meet', `at distance ${l}, weight ${l}`, 120, 190], ['the shtuka', `a leg of degree ${l}: one turn`, 640, 190], ['a lattice', `volume, up to factors of ${p}`, 130, 320], ['a wave', 'one plaquette of SU(2)', 630, 320]]; let g = '';
  B.forEach((b, i) => { g += `<line x1="${cx}" y1="${cy}" x2="${b[2]}" y2="${b[3]}" stroke="${i === 5 ? 'var(--muted)' : 'var(--s1)'}" stroke-width="1.6" ${i === 5 ? 'stroke-dasharray="5 4"' : ''}/>`; });
  g += `<circle cx="${cx}" cy="${cy}" r="62" fill="var(--panel)" stroke="var(--s2)" stroke-width="3"/>` + txt(cx, cy - 4, 'p = ' + p, 'text-anchor="middle" style="font-weight:600"') + txt(cx, cy + 16, 'log p = ' + l, 'text-anchor="middle"');
  B.forEach(b => { g += `<rect x="${b[2] - 112}" y="${b[3] - 27}" width="224" height="54" rx="8" fill="var(--panel)" stroke="var(--line)"/>` + txt(b[2], b[3] - 5, b[0], 'text-anchor="middle" style="font-weight:600"') + txt(b[2], b[3] + 15, b[1], 'text-anchor="middle"'); });
  svg('hub', W, H, 'one prime read in six places', g + txt(cx, H - 6, 'solid: theorems here · dashed: a reading', 'text-anchor="middle"')); }

const run = (id, to, f) => { const e = $(id); let t0; const go = t => { t0 = t0 || t; const u = Math.min(1, (t - t0) / 2600); e.value = u * to; f(); if (u < 1) requestAnimationFrame(go); }; requestAnimationFrame(go); };
['fp', 'ft'].forEach(i => $(i).addEventListener('input', drawComb)); ['gp', 'gt'].forEach(i => $(i).addEventListener('input', drawLeg)); $('hs').addEventListener('change', drawDials); $('cp').addEventListener('input', drawHub);
$('fgo').addEventListener('click', () => run('ft', 1, drawComb)); $('ggo').addEventListener('click', () => run('gt', 2, drawLeg));
drawComb(); drawLeg(); drawDials(); drawHub();
'''


def main():
    B = lambda f, h: N.block(N.path_of(M + f), h)
    code = {'__FLOW__': B('Scaling', 'def flow'), '__GEN__': B('Scaling', 'def gen'), '__CL__': B('Scaling', 'def Closed'), '__CI__': N.statement(N.path_of(M + 'Scaling'), 'theorem closed_iff'), '__MAP__': B('Map', 'def map')}
    N.build('themap', 'The map between two geometries', CITED, BODY, SCRIPT, [('q-s', 'The question'), ('flow-s', 'The flow'), ('map-s', 'The map'), ('leg-s', 'A leg is one turn'), ('con-s', 'What it connects'),
            ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
