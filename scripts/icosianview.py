#!/usr/bin/env python3
"""scripts/icosianview.py — write dag/viewer/icosian.html: the icosians and ABC stacking (join 547), as the tree has them.

Tom 2026-12-30: "what about icosin and the abc", "prove it", "you should make a page about this". The question first; the definitions in Lean; E₈'s screw C¹⁰
drawn in the Coxeter planes from E8Fold's own matrices; the jitterbug's twelve points seen along (1, 1, 1); the twin pairs on the screw; what is missing.
The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py. Run from the repo root with /usr/bin/python3; `--axioms` asks Lean again."""
import json, re
import notepage as N
from dec25view import need

W = N.W
TL = W + 'Dec30/TwinLink/'
DEFS = 'Definitions/Def_RH_Lattice_E8Fold.lean'
SPIN, STACK, HALPHEN = W + 'Dec27/SeedShell/SpinTwelve.lean', W + 'Dec25/AbcStacking/Stacking.lean', W + 'Dec25/HalphenFlow/Halphen.lean'
CITED = [('Dec30/TwinLink/ScrewStack', ['screw_norm', 'screw_det', 'screw_icosian', 'omega_axis', 'omega_sq_value']),
         ('Dec30/TwinLink/FrameStack', ['cubocta_stack', 'golden_stack', 'mirror_stack', 'twist_factor', 'frames_stack']),
         ('Dec30/TwinLink/IcosianStack', ['screw_zeta3', 'icosian_stack_chain']),
         ('Dec30/TwinLink/CoxeterStack', ['coxeter_three_factors', 'stack_readings']), ('Dec30/TwinLink/ChiralStack', ['twin_stack']),
         ('Dec30/TwinLink/CoxeterIcosian', ['coxeter_is_turn']), ('Vendor/Nov01/E8Fold', ['c10_no_fixed_vendored', 'c10_roots_orbits_vendored']),
         ('Dec27/SeedShell/Seed', ['vertex_contact']), ('Dec27/SeedShell/SpinTwelve', ['stretch_stage', 'golden_neighbours']),
         ('Dec25/AbcStacking/ColourStack', ['twelve_neighbours', 'colour_eq_height']), ('Dec25/AbcStacking/Stacking', ['factor_cube'])]

BODY = r'''
<style>:root{--c0:#257de0;--c1:#d9480f;--c2:#2b8a3e;--c3:#8e44ad}
@media (prefers-color-scheme: dark){:root:where(:not([data-theme="light"])){--c0:#4c9be8;--c1:#f0763a;--c2:#51cf66;--c3:#c08ce0}}
:root[data-theme="dark"]{--c0:#4c9be8;--c1:#f0763a;--c2:#51cf66;--c3:#c08ce0}
.chips{display:flex;flex-wrap:wrap;gap:6px 10px;font-size:13.5px} .chips span{border:1px solid var(--line);border-radius:7px;padding:3px 8px;font-variant-numeric:tabular-nums}</style>
<section>
  <h2>One axis for the twin chain and the icosians</h2>
  <p class="lede">Close-packed balls stack in layers, and seen from above each layer sits in one of three positions, A, B or C, a third of a turn apart. The order of the layers, ABC or ACB, is a hand. E₈ is built from the 120 icosians, the unit quaternions of the icosahedron, and its Coxeter
  element C, of order 30, is the map x ↦ ζ x ω of the icosians ({{coxeter_is_turn}}). Its tenth power C¹⁰ has order 3, and the tree already used it as the three positions of a stack: every twin pair p, p + 1, p + 2 sits in the positions C, A, B ({{twin_stack}}).</p>
  <p class="lede">This page proves what that screw is and where it points. C¹⁰ is multiplication by a cube root of unity: (1 − C¹⁰)(1 − C²⁰) = 3 ({{screw_norm}}), so E₈ is a lattice over the Eisenstein integers, and C²⁰ is right multiplication by the colour lattice's own ζ₃ ({{screw_zeta3}}). The unit that carries it,
  ω = ½(1 + i + j + k), turns space a third of a turn about (1, 1, 1) ({{omega_axis}}). Along that same axis the twelve frames of the icosians, the vertices of the icosahedron, stack in four layers, B C B C, all turned by one twist ({{golden_stack}}, {{frames_stack}}).</p>
  <p class="not"><b>Not proved here:</b> that E₈/(1 − C¹⁰)E₈, a space of 81 = 3⁴ points, carries the tetracode that glues four colour crystals into E₈. Only its size is proved. Nothing on this page is a claim about physics.</p>
</section>

<section id="def-s">
  <h2>The definitions</h2>
  <p class="lede">E₈ is written in the basis of its eight simple roots. C is the Coxeter element in that basis, and the Cartan matrix gives the lengths and angles. The jitterbug's stage t is the twelve contacts of the close packing with some coordinates multiplied by t; t = 1 is the cuboctahedron, t = φ is
  the icosahedron ({{stretch_stage}}, {{vertex_contact}}). Seen along (1, 1, 1), a point (x, y, z) has a height x + y + z and a place in the plane, its stacking factor F = x + ωy + ω²z, from the AbcStacking folder. The cube of F is (−E₆/512, −(3√3/2)·h) ({{factor_cube}}): the sign of E₆ says
  which position, B or C, the point is over, and the hand h says how far it is turned off it.</p>
  <div class="two"><div class="card"><pre class="lean">__COX__</pre><pre class="lean">__CART__</pre><pre class="lean">__STRETCH__</pre></div>
    <div class="card"><pre class="lean">__FACTOR__</pre><pre class="lean">__HAND__</pre><pre class="lean">__E6__</pre>
      <dl class="f" style="margin-top:12px"><dt>coxE8, cartanE8</dt><dd>E8Fold's matrices; C³⁰ = 1 and C¹⁰ + C²⁰ = −1 are proved there by the kernel</dd><dt>stretch t c</dt><dd>the contact c, a vector of 0 and ±1 with two non-zero entries, with the entry after each non-zero one multiplied by t</dd>
      <dt>factor, hand, e6</dt><dd>the stacking factor F, the hand h and E₆'s cubic of three numbers, here the three coordinates of a point</dd></dl></div></div>
  <div class="card"><pre class="lean">__NORM__</pre><pre class="lean">__DET__</pre><pre class="lean">__AXIS__</pre></div>
  <p class="note">All of these are copied from the Lean files each time this page is made.</p>
</section>

<section id="screw-s">
  <h2>The screw in the Coxeter planes</h2>
  <p class="lede">The 240 roots of E₈ are found here from the Cartan matrix, by reflecting the simple roots until nothing new appears. E₈ splits into four planes on which C turns by 2π·e/30, for e = 1, 7, 11, 13. In each plane C¹⁰ turns by e thirds of a turn, which is never a whole number of turns since 3 divides none of the e:
  so C¹⁰ fixes no vector ({{c10_no_fixed_vendored}}), and it cuts the roots into 80 triangles, r, C¹⁰r, C²⁰r, each adding to zero ({{c10_roots_orbits_vendored}}). The first plane is the familiar picture of E₈, eight rings of thirty.</p>
  <div class="controls"><span>plane</span> <button class="btn sm on" data-e="1" type="button">e = 1</button><button class="btn sm" data-e="7" type="button">e = 7</button><button class="btn sm" data-e="11" type="button">e = 11</button><button class="btn sm" data-e="13" type="button">e = 13</button>
    <label for="tri">triangle</label> <input id="tri" type="range" min="0" max="79" step="1" value="0"> <span id="triv" class="mono"></span></div>
  <div class="two"><div class="chart"><h4>The 240 roots, and one triangle r, C¹⁰r, C²⁰r</h4><div class="cap">Each root is placed by the one linear function that C turns by e steps of 12°</div><div id="plane"></div></div>
    <div class="card"><div class="kv" id="screwkv"></div></div></div>
  <p class="lede">The checks on the right are computed in this page from the two matrices. The third and fourth are the theorems of this join: (1 − C¹⁰)(1 − C²⁰) = 3 ({{screw_norm}}) and |det(1 − C¹⁰)| = 81 ({{screw_det}}). On the icosians 1 − C¹⁰ is x ↦ x(1 + ω), and |1 + ω|² = 3 ({{screw_icosian}}); ω² is the
  Eisenstein unit ½(−1 + i + j + k) ({{omega_sq_value}}). The screw is the stack's three positions 1, C¹⁰, C²⁰ ({{coxeter_three_factors}}, {{stack_readings}}).</p>
</section>

<section id="frames-s">
  <h2>The twelve frames along (1, 1, 1)</h2>
  <p class="lede">Move the slider through the jitterbug. At t = 1, the close packing, the twelve contacts are three, six and three along the axis ({{twelve_neighbours}}): three over B, a hexagon over A, three over C ({{cubocta_stack}}). Past t = 1 the hexagon splits into its two triangles, one going up and one going
  down. At t = φ the twelve are the icosahedron, the axes of the twelve frames: four layers of three at heights φ², 1/φ, −1/φ, −φ², alternately over B and C, and every one of the twelve has E₆ = 256√5·h ({{golden_stack}}). At t = 1/φ the other triangle goes up and every one has E₆ = −256√5·h
  ({{mirror_stack}}).</p>
  <div class="controls"><button class="btn sm" id="tinv" type="button">t = 1/φ</button><button class="btn sm" id="tone" type="button">t = 1</button><button class="btn sm on" id="tphi" type="button">t = φ</button>
    <label for="tt">t</label> <input id="tt" type="range" min="0.3" max="2" step="0.001" value="1.618034"> <span id="ttv" class="mono"></span></div>
  <div class="two"><div class="chart"><h4>Heights along (1, 1, 1)</h4><div class="cap">Each line is three of the twelve points; the hexagon splits at t = 1</div><div id="side"></div></div>
    <div class="chart"><h4>Seen from above: the stacking factor F</h4><div class="cap">Dashed: the B directions (E₆ &gt; 0) and the C directions (E₆ &lt; 0); dotted: the hexagon's A directions</div><div id="top"></div></div></div>
  <div class="card" style="overflow-x:auto"><table class="n" id="layers"></table></div>
  <p class="lede" style="margin-top:12px">The last column is the content. At the close packing it is not defined: the triangles have no hand, the hexagon has no E₆. At each golden stage it is the same number for all twelve points, √5 at φ and −√5 at 1/φ. So the cube of F lands on one line for all twelve ({{twist_factor}}): the icosahedron
  is the close packing with its middle layer split and every point turned by one angle, and the two golden stages turn it opposite ways. That is the twist of {{golden_neighbours}}, which picks the fifth neighbour of each vertex one way at φ and the other way at 1/φ, seen as a stacking.</p>
</section>

<section id="twin-s">
  <h2>Twin pairs on the screw</h2>
  <p class="lede">C¹⁰ᵐ is 1, C¹⁰ or C²⁰ as m is 0, 1 or 2 modulo 3, the positions A, B, C. A twin pair past (3, 5) has its middle divisible by 3, so the lower twin is at C, the middle at A and the upper twin at B, every time ({{twin_stack}}). In the icosians these positions are right multiplication by
  1, ω⁴ and ω², the Eisenstein units of the screw, and {{icosian_stack_chain}} puts the whole chain together for every table wave: the twin link, this stack, the screw's Eisenstein facts, its ζ₃, its axis, and the frames along it.</p>
  <div class="card"><div class="chips" id="twins"></div></div>
  <p class="lede" style="margin-top:12px">The three positions are also the three colours: in the close packing the colour of a point is minus its layer modulo 3 ({{colour_eq_height}}). The hand of the twin chain is elsewhere, in the pentagon factor C⁶ of the Coxeter element, where twin pairs come in both hands.
  See <a href="pairhole.html">A pair of primes as a black hole</a> for the rest of the twin chain.</p>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>The tetracode.</b> E₈/(1 − C¹⁰)E₈ has 81 points, as many as 𝔽₃⁴, the space where the tetracode lives, and the tetracode glues four colour crystals into E₈ (<span class="mono">RH.ColourStack.word_steps</span>). That the quotient carries it is not proved.</li>
    <li><b>Frames per layer.</b> The counts three, three, three, three are proved on the contacts. For the frames they follow through the bijection of {{vertex_contact}}, which is not written out as a count.</li>
    <li><b>The rank over ℤ[ω].</b> That E₈ is free of rank 4 over the Eisenstein integers is the structure theorem over a principal ideal domain applied to what is proved here (no torsion, C¹⁰ + C²⁰ = −1). It is not a Lean statement here.</li>
    <li><b>No second reader.</b> Lean has checked the proofs. Nobody outside the project has checked that the definitions say what they should.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files. The record is join 547 in <span class="mono">dag/plans/2026-12-23_missing_joins.md</span>.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the icosians and ABC stacking (scripts/icosianview.py)
const IC = {cox: __COXJS__, cart: __CARTJS__};
const icMul = (A, B) => A.map(r => B[0].map((_, j) => r.reduce((s, a, k) => s + a * B[k][j], 0)));
const icId = n => Array.from({length: n}, (_, i) => Array.from({length: n}, (_, j) => +(i === j)));
const icMv = (A, v) => A.map(r => r.reduce((s, a, k) => s + a * v[k], 0));
const icEq = (A, B) => A.every((r, i) => r.every((a, j) => a === B[i][j]));
const icAdd = (A, B, b = 1) => A.map((r, i) => r.map((a, j) => a + b * B[i][j]));
const icNum = (v, d = 3) => String(+v.toFixed(d)).replace('-', '−');
function icDet(M0){ const M = M0.map(r => r.slice()), n = M.length; let sign = 1, prev = 1;
  for (let k = 0; k < n - 1; k++){ if (M[k][k] === 0){ let s = k + 1; while (s < n && M[s][k] === 0) s++; if (s === n) return 0; [M[k], M[s]] = [M[s], M[k]]; sign = -sign; }
    for (let i = k + 1; i < n; i++){ for (let j = k + 1; j < n; j++) M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) / prev; M[i][k] = 0; } prev = M[k][k]; }
  return sign * M[n - 1][n - 1]; }
// C^k for k < 30, the roots, the triangles of C¹⁰
const IC_POW = [icId(8)]; for (let k = 1; k <= 30; k++) IC_POW.push(icMul(IC_POW[k - 1], IC.cox));
const IC_ROOTS = (() => { const key = v => v.join(','), seen = new Map(), Q = [];
  for (let i = 0; i < 8; i++){ const e = Array(8).fill(0); e[i] = 1; seen.set(key(e), e); Q.push(e); }
  while (Q.length){ const v = Q.pop(), Cv = icMv(IC.cart, v); for (let j = 0; j < 8; j++){ const w = v.slice(); w[j] -= Cv[j]; const k = key(w); if (!seen.has(k)){ seen.set(k, w); Q.push(w); } } }
  return [...seen.values()]; })();
const IC_TRI = (() => { const key = v => v.join(','), done = new Set(), T = [];
  for (const r of IC_ROOTS){ if (done.has(key(r))) continue; const a = icMv(IC_POW[10], r), b = icMv(IC_POW[20], r); [r, a, b].forEach(v => done.add(key(v))); T.push([r, a, b]); }
  return T; })();
function icChecks(){ const I = icId(8), c10 = IC_POW[10], c20 = IC_POW[20], one = icAdd(I, c10, -1), two = icAdd(I, c20, -1), three = I.map(r => r.map(a => 3 * a));
  const closed = IC_TRI.every(([r, a, b]) => r.every((x, i) => x + a[i] + b[i] === 0)), d = icDet(one);
  const rows = [['roots found from the Cartan matrix', IC_ROOTS.length], ['C³⁰ = 1', icEq(IC_POW[30], I) ? 'yes' : 'NO'], ['C¹⁰ + C²⁰ = −1', icEq(icAdd(c10, c20), I.map(r => r.map(a => -a))) ? 'yes' : 'NO'],
    ['(1 − C¹⁰)(1 − C²⁰) = 3', icEq(icMul(one, two), three) ? 'yes' : 'NO'], ['det(1 − C¹⁰)', d], ['triangles r, C¹⁰r, C²⁰r', IC_TRI.length], ['each adds to zero', closed ? 'yes, all ' + IC_TRI.length : 'NO']];
  $('screwkv').innerHTML = rows.map(([a, b]) => `<span>${a}</span><b>${b}</b>`).join('');
  $('screwkv').dataset.bad = (IC_ROOTS.length !== 240) + (IC_TRI.length !== 80) + !closed + (Math.abs(d) !== 81); }
let IC_E = 1;
function icPlane(){ const w = [1, 2, 3, 5, 7, 11, 13, 17], wk = IC_POW.slice(0, 30).map(M => M[0].map((_, j) => w.reduce((s, a, i) => s + a * M[i][j], 0)));
  const z = r => { let x = 0, y = 0; for (let k = 0; k < 30; k++){ const ang = -2 * Math.PI * IC_E * k / 30, d = wk[k].reduce((s, b, j) => s + b * r[j], 0); x += d * Math.cos(ang); y += d * Math.sin(ang); } return [x, y]; };
  const P = IC_ROOTS.map(z), R = Math.max(...P.map(p => Math.hypot(p[0], p[1]))) * 1.06, S = 440, X = x => S / 2 + x / R * S / 2, Y = y => S / 2 - y / R * S / 2, n = +$('tri').value, T = IC_TRI[n].map(z);
  let g = `<circle cx="${S / 2}" cy="${S / 2}" r="2" fill="var(--muted)"/>`;
  P.forEach(p => { g += `<circle cx="${X(p[0]).toFixed(1)}" cy="${Y(p[1]).toFixed(1)}" r="2.6" fill="var(--muted)" fill-opacity=".55"/>`; });
  g += `<path d="M${T.map(p => X(p[0]).toFixed(1) + ',' + Y(p[1]).toFixed(1)).join('L')}Z" fill="var(--c0)" fill-opacity=".12" stroke="var(--c0)" stroke-width="1.6"/>`;
  T.forEach((p, i) => { g += `<line x1="${S / 2}" y1="${S / 2}" x2="${X(p[0]).toFixed(1)}" y2="${Y(p[1]).toFixed(1)}" stroke="var(--c${i})" stroke-width="1.2" stroke-dasharray="3 3"/><circle cx="${X(p[0]).toFixed(1)}" cy="${Y(p[1]).toFixed(1)}" r="6" fill="var(--c${i})" data-tip="${['r', 'C¹⁰r', 'C²⁰r'][i]} = (${IC_TRI[n][i].join(', ')})"/>`; });
  $('plane').innerHTML = `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="E8 roots in a Coxeter plane">${g}</svg>`; $('triv').textContent = (n + 1) + ' of ' + IC_TRI.length; }
document.querySelectorAll('[data-e]').forEach(b => b.addEventListener('click', () => { IC_E = +b.dataset.e; document.querySelectorAll('[data-e]').forEach(x => x.classList.toggle('on', x === b)); icPlane(); }));
$('tri').addEventListener('input', icPlane);

// the jitterbug along (1, 1, 1): stretch, the height, the hand, E₆ and the stacking factor, as in the Lean
const PHI = (1 + Math.sqrt(5)) / 2;
const IC_C = (() => { const r = []; for (const a of [-1, 0, 1]) for (const b of [-1, 0, 1]) for (const c of [-1, 0, 1]) if (a * a + b * b + c * c === 2) r.push([a, b, c]); return r; })();
const icStretch = (t, c) => [0, 1, 2].map(i => c[(i + 2) % 3] === 0 ? c[i] : c[i] * t);
const icHt = v => v[0] + v[1] + v[2], icHand = v => (v[0] - v[1]) * (v[1] - v[2]) * (v[2] - v[0]), icE6 = v => 256 * (v[0] + v[1] - 2 * v[2]) * (v[1] + v[2] - 2 * v[0]) * (v[2] + v[0] - 2 * v[1]);
const icF = v => [v[0] - (v[1] + v[2]) / 2, Math.sqrt(3) / 2 * (v[1] - v[2])];
// the four classes of contacts: top (height 1 in the crystal), the hexagon's hand −2 and hand +2 triangles, bottom
const icClass = c => { const s = c[0] + c[1] + c[2]; return s === 2 ? 0 : s === -2 ? 3 : icHand(c) === -2 ? 1 : 2; };
const IC_NAMES = ['top three (B)', 'hexagon, hand −2', 'hexagon, hand +2', 'bottom three (C)'];
function icFrames(){ const t = +$('tt').value; $('ttv').textContent = icNum(t, 4); ['tinv', 'tone', 'tphi'].forEach((id, i) => $(id).classList.toggle('on', Math.abs(t - [1 / PHI, 1, PHI][i]) < 2e-3));
  const S = 440, H = 300, tx = u => 40 + (u - .3) / 1.7 * (S - 60), hy = h => H / 2 - h / 3.4 * (H / 2 - 16);
  let g = `<line x1="40" y1="${hy(0)}" x2="${S - 20}" y2="${hy(0)}" stroke="var(--line)"/>` + [-3, -2, -1, 1, 2, 3].map(h => `<text x="34" y="${hy(h) + 4}" text-anchor="end" font-size="11" fill="var(--muted)">${String(h).replace('-', '−')}</text>`).join('');
  [[1 / PHI, '1/φ'], [1, '1'], [PHI, 'φ']].forEach(([u, l]) => { g += `<line x1="${tx(u)}" y1="10" x2="${tx(u)}" y2="${H - 18}" stroke="var(--line)" stroke-dasharray="2 3"/><text x="${tx(u)}" y="${H - 4}" text-anchor="middle" font-size="12" fill="var(--muted)">t = ${l}</text>`; });
  for (let k = 0; k < 4; k++){ const c = IC_C.find(c => icClass(c) === k), pts = []; for (let u = .3; u <= 2.0001; u += .01) pts.push([u, icHt(icStretch(u, c))]);
    g += `<path d="${pts.map((p, i) => (i ? 'L' : 'M') + tx(p[0]).toFixed(1) + ',' + hy(p[1]).toFixed(1)).join('')}" fill="none" stroke="var(--c${k})" stroke-width="2"/>`; }
  g += `<line x1="${tx(t)}" y1="10" x2="${tx(t)}" y2="${H - 18}" stroke="var(--ink)" stroke-width="1.2"/>`;
  IC_C.forEach(c => { const k = icClass(c); g += `<circle cx="${tx(t).toFixed(1)}" cy="${hy(icHt(icStretch(t, c))).toFixed(1)}" r="5" fill="var(--c${k})" data-tip="${IC_NAMES[k]}: height ${icNum(icHt(icStretch(t, c)))}"/>`; });
  $('side').innerHTML = `<svg viewBox="0 0 ${S} ${H}" role="img" aria-label="heights along 1 1 1">${g}</svg>`;
  // the view from above
  const Rr = 3.1, X = x => S / 2 + x / Rr * S / 2, Y = y => S / 2 - y / Rr * S / 2; let h2 = '';
  for (let a = 0; a < 12; a++){ const ang = Math.PI * a / 6, kind = a % 2 ? 'A' : (a / 2) % 2 ? 'B' : 'C';
    h2 += `<line x1="${S / 2}" y1="${S / 2}" x2="${X(Rr * Math.cos(ang)).toFixed(1)}" y2="${Y(Rr * Math.sin(ang)).toFixed(1)}" stroke="${kind === 'A' ? 'var(--line)' : kind === 'B' ? 'var(--c0)' : 'var(--c3)'}" stroke-width="1" stroke-dasharray="${kind === 'A' ? '1 4' : '5 4'}" stroke-opacity="${kind === 'A' ? 1 : .55}"/>`;
    if (kind !== 'A') h2 += `<text x="${X(.93 * Rr * Math.cos(ang)).toFixed(1)}" y="${(Y(.93 * Rr * Math.sin(ang)) + 4).toFixed(1)}" text-anchor="middle" font-size="12" fill="var(--muted)">${kind}</text>`; }
  IC_C.forEach(c => { const v = icStretch(t, c), f = icF(v), k = icClass(c); h2 += `<circle cx="${X(f[0]).toFixed(1)}" cy="${Y(f[1]).toFixed(1)}" r="6" fill="var(--c${k})" stroke="var(--panel)" data-tip="${IC_NAMES[k]}: (${v.map(x => icNum(x)).join(', ')})"/>`; });
  $('top').innerHTML = `<svg viewBox="0 0 ${S} ${S}" role="img" aria-label="the twelve points seen along 1 1 1">${h2}</svg>`;
  let rows = '<tr><th>layer</th><th>points</th><th>height</th><th>hand h</th><th>E₆</th><th>E₆ / (256 h)</th></tr>', bad = 0;
  for (let k = 0; k < 4; k++){ const cs = IC_C.filter(c => icClass(c) === k), v = icStretch(t, cs[0]), h = icHand(v), e = icE6(v), same = cs.every(c => Math.abs(icHt(icStretch(t, c)) - icHt(v)) < 1e-9 && Math.abs(icHand(icStretch(t, c)) - h) < 1e-9);
    if (!same) bad++; rows += `<tr><td><span style="color:var(--c${k})">●</span> ${IC_NAMES[k]}</td><td>${cs.length}</td><td>${icNum(icHt(v))}</td><td>${icNum(h)}</td><td>${icNum(e, 1)}</td><td>${Math.abs(h) < 1e-9 ? '<span class="no">no hand</span>' : icNum(e / (256 * h), 4)}</td></tr>`; }
  $('layers').innerHTML = rows; $('layers').dataset.bad = bad + (IC_C.length !== 12); }
$('tt').addEventListener('input', icFrames);
[['tinv', 1 / PHI], ['tone', 1], ['tphi', PHI]].forEach(([id, u]) => $(id).addEventListener('click', () => { $('tt').value = u; icFrames(); }));

// twin pairs on the screw
(() => { const pr = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; }, pos = m => 'ABC'[m % 3]; let s = '';
  for (let p = 5; p < 400; p++) if (pr(p) && pr(p + 2)) s += `<span>${p}, ${p + 1}, ${p + 2}: ${pos(p)} ${pos(p + 1)} ${pos(p + 2)}</span>`;
  $('twins').innerHTML = s; })();
icChecks(); icPlane(); icFrames();
'''


def matrix(f, head):
    body = N.block(f, head)
    rows = body[body.index('!![') + 3:body.rindex(']')].split(';')
    M = [[int(x) for x in r.replace('\n', ' ').split(',')] for r in rows]
    if len(M) != 8 or any(len(r) != 8 for r in M):
        raise SystemExit(f'icosian: {head} is not an 8 × 8 matrix')
    return body, M


def main():
    need(TL + 'ScrewStack.lean', 'theorem screw_norm : (1 - Cox ^ 10) * (1 - Cox ^ 20) = 3 ∧ (1 - Cox ^ 20) * (1 - Cox ^ 10) = 3',
         'theorem screw_det : ((1 - Cox ^ 10).det).natAbs = 81')
    need(TL + 'FrameStack.lean', 'e6R (stretch φ c) = 256 * √5 * handR (stretch φ c)', 'e6R (stretch φ⁻¹ c) = -(256 * √5 * handR (stretch φ⁻¹ c))',
         'htR (stretch φ c) = φ ^ 2', 'htR (stretch φ⁻¹ c) = φ⁻¹ ^ 2')
    need(SPIN, 'def stretch (t : ℝ) (c : Fin 3 → ℤ) : Jitterbug.V3 := fun i => if c (i + 2) = 0 then (c i : ℝ) else c i * t')
    need(STACK, 'def factor (p q r : ℝ) : ℂ := p + om * q + om ^ 2 * r', 'def hand (p q r : ℝ) : ℝ := (p - q) * (q - r) * (r - p)')
    need(HALPHEN, 'def e6 (p q r : ℝ) : ℝ := 256 * ((p + q - 2 * r) * (q + r - 2 * p) * (r + p - 2 * q))')
    cox, C = matrix(DEFS, 'def coxE8')
    cart, A = matrix(DEFS, 'def cartanE8')
    script = SCRIPT.replace('__COXJS__', json.dumps(C)).replace('__CARTJS__', json.dumps(A))
    code = {'__COX__': cox, '__CART__': cart, '__STRETCH__': N.block(SPIN, 'def stretch (t'), '__FACTOR__': N.block(STACK, 'def factor (p'),
            '__HAND__': N.block(STACK, 'def hand (p'), '__E6__': N.block(HALPHEN, 'def e6 (p'),
            '__NORM__': N.statement(TL + 'ScrewStack.lean', 'theorem screw_norm'), '__DET__': N.statement(TL + 'ScrewStack.lean', 'theorem screw_det'),
            '__AXIS__': N.statement(TL + 'ScrewStack.lean', 'theorem omega_axis')}
    N.build('icosian', 'The icosians and ABC stacking', CITED, BODY, script, [('def-s', 'The definitions'), ('screw-s', 'The screw'),
            ('frames-s', 'Along (1, 1, 1)'), ('twin-s', 'Twin pairs'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
