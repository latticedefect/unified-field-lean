#!/usr/bin/env python3
"""scripts/hodgeview.py — write dag/viewer/hodge.html: the Hodge classes of the powers of an elliptic curve, as the tree has them.

Tom 2026-12-28: "we have hodge now as well". The definition first, in Lean; the classes counted here twice, by their type and as products of divisors;
the shapes where an extra class appears; the same over a finite field; and what is missing. The frame, the reading of the Lean and the check of the
axioms are scripts/notepage.py. Run from the repo root with /usr/bin/python3; `--axioms` asks Lean again."""
import notepage as N
from dec25view import need

W = N.W
CM = W + 'Dec27/CMTorus/'
RING, INV = CM + 'HodgeRing.lean', CM + 'HodgeInv.lean'
CITED = [('Dec27/CMTorus/HodgeInv', ['hodge_classes_generated_by_divisors_all', 'hodge_noncm', 'Hdg_one_noncm', 'fft']),
         ('Dec27/CMTorus/HodgeRing', ['hodge_classes_generated_by_divisors', 'D_mem_Hdg', 'S_mem_Hdg', 'pointClass_ne_zero']),
         ('Dec27/CMTorus/HodgeSl2', ['sl2_kills']), ('Dec27/CMTorus/HodgeAllShapes', ['hodge_classes_generated_by_line_bundles_all']),
         ('Dec27/CMTorus/HodgeRingTheta', ['riemannClass_mem_Hdg_of_isAppellHumbert']),
         ('Dec27/CMTorus/HodgeLocus', ['hodge_locus', 'exists_nonint_end_iff', 'nsRank_sqrt']), ('Dec27/CMTorus/AlgebraicEnd', ['mem_endSet_iff_algebraic']),
         ('Dec27/CMTorus/LocusDense', ['hodge_locus_countable', 'hodge_locus_dense']), ('Dec27/CMTorus/HodgeNS', ['Phi_mul', 'ring_hodge_index']),
         ('Dec27/CMTorus/CornerJoins', ['weil_tau']), ('Dec27/CMTorus/HodgeTateCurves', ['card_tower_shape', 'tate_ordinary'])]

BODY = r'''
<section>
  <h2>Which classes come from geometry</h2>
  <p class="lede">The cohomology of a space records its holes, as classes that can be added and multiplied. For a space cut out by polynomial equations, some classes come from smaller pieces cut out by further equations. Such a class is rational, and it is balanced: its type is (p, p), as many
  holomorphic directions as anti-holomorphic ones. A rational class of balanced type is called a Hodge class. The Hodge conjecture says that every one of them comes from such pieces, up to rational multiples.</p>
  <p class="lede">The tree proves this for one family, in the standard model of its cohomology: the powers Eⁿ of an elliptic curve, for every n and every shape of the curve ({{hodge_classes_generated_by_divisors_all}}). Each Hodge class is a combination of products of divisor classes, the
  ones that come from pieces of codimension 1. On paper this has been known since Tate and Murasaki (<a href="https://arxiv.org/pdf/2105.04695">a survey of the known cases</a>).</p>
  <p class="not"><b>The Hodge conjecture is not proved here.</b> It is about all smooth projective varieties, and it is open.</p>
</section>

<section id="def-s">
  <h2>The definition</h2>
  <p class="lede">An elliptic curve is the plane folded up by a lattice, E = ℂ/(ℤτ + ℤ), and τ is its shape. It has two loops, so the first cohomology of Eⁿ has 2n basis vectors, αᵢ and βᵢ, and the rest are their products, with a sign when two change places.</p>
  <div class="two"><div class="card"><pre class="lean">__E__</pre><pre class="lean">__EB__</pre><pre class="lean">__RAT__</pre><pre class="lean">__HPQ__</pre><pre class="lean">__HDG__</pre></div>
    <div class="card"><dl class="f"><dt>e, eb</dt><dd>the forms dz and dz̄ on the i-th curve. This is the only place where the shape τ enters</dd><dt>RatH k</dt><dd>the rational classes of degree k: rational combinations of products of k basis vectors</dd><dt>Hpq p q</dt><dd>the classes of type (p, q): combinations of products of p
      forms dz and q forms dz̄</dd><dt>Hdg p</dt><dd>the Hodge classes: rational, and of type (p, p)</dd></dl></div></div>
  <div class="card"><pre class="lean">__THM__</pre></div>
  <p class="note">In words: at every τ off the real line, the Hodge classes of degree 2p lie in the rational span of products of p Hodge classes of degree 2. All six are copied from the Lean files each time this page is made.</p>
</section>

<section id="count-s">
  <h2>Counted twice</h2>
  <p class="lede">Two families of divisor classes do all the work. The Dᵢⱼ exist at every shape ({{D_mem_Hdg}}). The Sᵢⱼ are rational only when the curve has an extra symmetry, called complex multiplication ({{S_mem_Hdg}}). This table finds the Hodge classes from the definition, by solving for the
  rational classes of balanced type, and beside that it multiplies divisors together and counts what they span. The theorem says that the two columns agree.</p>
  <div class="controls"><label for="cn">n</label> <input id="cn" type="range" min="1" max="5" step="1" value="4"> <span id="cnv" class="mono"></span></div>
  <div class="card" style="overflow-x:auto"><table class="n" id="counts"></table></div>
  <p class="note">The generic shape is one where 1, Re τ and |τ|² have no rational relation. The curve with extra symmetry is the square one, τ = i. The ranks are computed modulo a prime. Since products of divisors are always Hodge classes, equality there forces equality over ℚ.</p>
</section>

<section id="locus-s">
  <h2>Where the extra classes are</h2>
  <p class="lede">On E × E there are always three independent divisor classes: the two factors and the diagonal. A fourth appears exactly when τ solves a quadratic equation with integer coefficients ({{hodge_locus}}; the Lean counts the endomorphisms, and that the number of classes is two more is the cited formula). Then some number α that is not an integer multiplies the lattice into itself
  ({{exists_nonint_end_iff}}), that multiplication is an algebraic map of the curve ({{mem_endSet_iff_algebraic}}), and the new class is its graph.</p>
  <div class="controls"><button class="btn" id="pi" type="button">τ = i</button><button class="btn" id="pr" type="button">τ = ρ</button><button class="btn" id="po" type="button">a generic shape</button></div>
  <div class="two"><div class="chart"><h4>The shapes τ = x + iy</h4><div class="cap">Each dot solves aτ² + bτ + c = 0 with a at most 6. Click one</div><div id="plane"></div></div>
    <div class="chart"><h4>The lattice, and α times it</h4><div class="cap" id="latc"></div><div id="lat"></div></div></div>
  <div class="card" id="locf"></div>
  <p class="lede" style="margin-top:12px">The picture stops at a = 6. With every a allowed there are countably many such shapes, and they are dense: there is one as near as you like to any τ ({{hodge_locus_countable}}, {{hodge_locus_dense}}).</p>
</section>

<section id="how-s">
  <h2>How the proof goes</h2>
  <p class="lede"><b>With the extra symmetry.</b> Then τ + τ̄ and |τ|² are rational, so the Sᵢⱼ are rational. With the Dᵢⱼ they fill all of type (1, 1), and every (p, p) form is a product of (1, 1) forms. What remains is to make the coefficients rational, by projecting ℂ onto ℚ
  ({{hodge_classes_generated_by_divisors}}).</p>
  <p class="lede"><b>Without it.</b> A class is of type (p, p) when a certain rotation of each curve's plane leaves it alone. If the class is also rational, and the entries of that rotation have no rational relation, then much more has to leave it alone: the whole of sl₂, every way of deforming
  the plane that keeps its area ({{sl2_kills}}). The classes with that much symmetry are exactly the polynomials in the Dᵢⱼ. That is the first fundamental theorem of invariant theory for SL₂ ({{fft}}), proved here by induction on n. So the Hodge classes are products of the Dᵢⱼ ({{hodge_noncm}}), and
  in degree 2 the Dᵢⱼ are all there is ({{Hdg_one_noncm}}).</p>
</section>

<section id="fin-s">
  <h2>The same over a finite field</h2>
  <p class="lede">Over a field with q elements there is no complex shape. There is Frobenius, which raises coordinates to the q-th power. On an elliptic curve it satisfies X² − aX + q = 0, where a = q + 1 minus the number of points, and the root π gives the number of points over every larger field
  ({{card_tower_shape}}). Tate's conjecture takes the place of Hodge's: the rational classes that Frobenius multiplies by qᵏ should come from geometry. In the same model, with π for the shape, the tree proves for every power of every ordinary curve (p does not divide a) that they are combinations of products of divisor classes
  ({{tate_ordinary}}).</p>
  <div class="controls"><span class="mono">y² = x³ + Ax + B</span> <label>over 𝔽<sub>p</sub>, p = <select id="fp" class="btn"><option>5</option><option>7</option><option>11</option><option selected>13</option><option>17</option><option>19</option><option>23</option><option>29</option></select></label> <label>A <input id="fa" type="number" value="2"></label> <label>B <input id="fb" type="number" value="3"></label></div>
  <div class="card" id="finf" style="overflow-x:auto"></div>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>The cohomology is a model.</b> The Lean is about the exterior algebra on 2n basis vectors, with its rational classes and its types. That this is the cohomology of the complex manifold Eⁿ is a standard theorem. It is cited, and not proved in the tree.</li>
    <li><b>Line bundles are in Lean, the pieces they cut out are not.</b> Every line bundle on Eⁿ, given by its Appell–Humbert data, has a Hodge class ({{riemannClass_mem_Hdg_of_isAppellHumbert}}), and classes of the same kind of form generate all the Hodge classes ({{hodge_classes_generated_by_line_bundles_all}}).
      That a line bundle on Eⁿ comes from an algebraic divisor is again cited.</li>
    <li><b>One curve at a time.</b> Products of different elliptic curves are not treated, and neither is any other abelian variety. For the ones with complex multiplication OpenAI released a proof in October 2026. Its Lean is not in this tree, and nothing on this page uses it.</li>
    <li><b>Over a finite field, only ordinary curves.</b> At the others (a divisible by p) some power of Frobenius can become a plain number, more classes appear, and the theorem says nothing.</li>
    <li><b>No second reader.</b> Lean has checked the proofs. Nobody outside the project has checked that the definitions say what they should.</li>
  </ul>
  <p class="lede"><b>The other Hodge.</b> Many files in the tree say “Hodge index”. That is a different statement, about signs: on E × E, a divisor class orthogonal to an ample one has square at most 0 ({{ring_hodge_index}}), where the square is the product of classes in the ring above ({{Phi_mul}}).
  Read on E × E it is the bound |2 Re α| ≤ 2|α| for an endomorphism α ({{weil_tau}}), the shape of Weil's bound for a curve. It does not produce any geometric piece.</p>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files; a <i>corner</i> there is a shape with complex multiplication. The full account is
  <a href="../../docs/notes/07_every_state_a_curve.md">note 7</a>.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the Hodge page (scripts/hodgeview.py)
const MOD = 67108859, num = x => x.toLocaleString('en-US'), md = (a, p) => ((a % p) + p) % p;
const pw = (b, e) => { let r = 1; b = md(b, MOD); while (e){ if (e & 1) r = r * b % MOD; b = b * b % MOD; e = Math.floor(e / 2); } return r; };
// a class: Map from a set of basis vectors (a bitmask: αᵢ is bit i, βᵢ is bit n + i) to its coefficient modulo MOD
const pop = x => { let c = 0; while (x){ x &= x - 1; c++; } return c; };
function mul(x, y){ const r = new Map(); for (const [s, a] of x) for (const [t, b] of y){ if (s & t) continue; let k = 0; for (let u = t; u; u &= u - 1) k += pop(s & ~(((u & -u) << 1) - 1)); const v = (r.get(s | t) || 0) + (k & 1 ? MOD - a * b % MOD : a * b % MOD); r.set(s | t, v % MOD); } return r; }
// reduce a class against an echelon basis; keep what is new
function keep(B, x){ const v = new Map(x); for (const [s, row] of B){ const c = v.get(s); if (!c) continue; for (const [t, b] of row) v.set(t, md((v.get(t) || 0) - c * b % MOD, MOD)); } for (const [s, c] of v) if (c){ const i = pw(c, MOD - 2), row = new Map(); for (const [t, b] of v) if (b) row.set(t, b * i % MOD); B.push([s, row]); return true; } return false; }
const span = X => { const B = []; X.forEach(x => keep(B, x)); return B.map(b => b[1]); };
const masks = (m, k) => { const r = []; for (let s = 0; s < 1 << m; s++) if (pop(s) === k) r.push(s); return r; };
// the derivation of the exterior algebra that sends αᵢ to a βᵢ and βᵢ to b αᵢ, on one product of basis vectors
function der(n, a, b, s){ const r = new Map(); let k = 0; for (let j = 0; j < 2 * n; j++){ if (!(s >> j & 1)) continue; const t = j < n ? j + n : j - n, c = j < n ? a : b, rest = s & ~(1 << j); if (c && !(rest >> t & 1)){ const sg = k + pop(rest & ((1 << t) - 1)); r.set(rest | 1 << t, md((r.get(rest | 1 << t) || 0) + (sg & 1 ? -c : c), MOD)); } k++; } return r; }
// rational classes of degree k killed by all the derivations given: dimension of the space minus the rank of the map
function killed(n, k, L){ const D = 1 << 2 * n, imgs = masks(2 * n, k).map(s => { const v = new Map(); L.forEach(([a, b], i) => { for (const [t, c] of der(n, a, b, s)) if (c) v.set(t + i * D, c); }); return v; }); return imgs.length - span(imgs).length; }
const cache = {};
function table(n){ if (cache[n]) return cache[n]; const one = [new Map([[0, 1]])], A = i => 1 << i, Bt = i => 1 << (n + i), add = (...X) => { const r = new Map(); X.forEach(([s, t, c]) => { for (const [k, v] of mul(new Map([[s, 1]]), new Map([[t, 1]]))) r.set(k, md((r.get(k) || 0) + c * v, MOD)); }); return r; };
  const Ds = [], S = []; for (let i = 0; i < n; i++) for (let j = i; j < n; j++){ Ds.push(add([A(i), Bt(j), 1], [Bt(i), A(j), -1])); if (i < j) S.push(add([A(i), A(j), 2], [Bt(i), Bt(j), 2])); }
  let po = one, pc = one; const rows = []; for (let p = 0; p <= n; p++){ if (p){ po = span(po.flatMap(x => Ds.map(d => mul(x, d)))); pc = span(pc.flatMap(x => Ds.concat(S).map(d => mul(x, d)))); }
    // type (p, p): killed by (Re τ·H + E − |τ|²F). At the generic shape that is E and F both (then H = [F, E] too); at τ = i it is E − F
    rows.push([p, masks(2 * n, 2 * p).length, killed(n, 2 * p, [[1, 0], [0, 1]]), po.length, killed(n, 2 * p, [[1, -1]]), pc.length]); } return cache[n] = rows; }
function drawCount(){ const n = +$('cn').value; $('cnv').textContent = n; let bad = 0; const c = (a, b) => { if (a !== b) bad++; return `<td>${num(a)}</td><td class="${a === b ? 'no' : ''}">${num(b)}${a === b ? '' : ' ✗'}</td>`; };
  $('counts').innerHTML = `<tr><th>degree 2p</th><th>all rational classes</th><th>generic shape:<br>Hodge classes</th><th>spanned by products of divisors</th><th>τ = i:<br>Hodge classes</th><th>spanned by products of divisors</th></tr>` + table(n).map(r => `<tr><td>${2 * r[0]}</td><td class="no">${num(r[1])}</td>${c(r[2], r[3])}${c(r[4], r[5])}</tr>`).join(''); $('counts').dataset.bad = bad; }
$('cn').addEventListener('input', drawCount);

// the shapes: roots of ax² + bx + c in the upper half plane, a ≤ 6, |x| ≤ 1, y ≤ 1.9
const gcd = (a, b) => b ? gcd(b, a % b) : Math.abs(a), SHAPES = []; for (let a = 1; a <= 6; a++) for (let b = -2 * a; b <= 2 * a; b++) for (let c = 1; c <= 40; c++){ const d = 4 * a * c - b * b; if (d <= 0 || gcd(gcd(a, b), c) !== 1) continue; const y = Math.sqrt(d) / (2 * a); if (y > 1.9 || y < .12) continue; SHAPES.push({a, b, c, x: -b / (2 * a), y, d}); }
let CUR = SHAPES.find(s => s.a === 1 && s.b === 0 && s.c === 1); const ORD = {x: 0, y: Math.pow(2, .25), ord: 1};
const tm = (k, v) => k === 0 ? '' : `${k < 0 ? ' − ' : ' + '}${Math.abs(k) === 1 && v ? '' : Math.abs(k)}${v}`, quad = s => (s.a === 1 ? '' : s.a) + 'τ²' + tm(s.b, 'τ') + tm(s.c, '') + ' = 0';
function drawLocus(){ const W = 460, H = 430, k = 210, X = x => W / 2 + k * x, Y = y => H - 18 - k * y, same = s => s === CUR; let g = `<line x1="0" y1="${Y(0)}" x2="${W}" y2="${Y(0)}" stroke="var(--line)" stroke-width="1.4"/>` + [-1, -.5, 0, .5, 1].map(x => `<text x="${X(x)}" y="${H - 2}" text-anchor="middle" font-size="12" fill="var(--muted)">${x}</text>`).join('') + `<path d="M${X(-1)},${Y(0)}A${k},${k} 0 0 1 ${X(1)},${Y(0)}" fill="none" stroke="var(--line)"/><path d="M${X(-.5)},0V${Y(0)}M${X(.5)},0V${Y(0)}" stroke="var(--line)" fill="none"/>`;
  SHAPES.forEach((s, i) => { g += `<circle cx="${X(s.x).toFixed(1)}" cy="${Y(s.y).toFixed(1)}" r="${(6 / Math.sqrt(s.a) + .6).toFixed(1)}" fill="${same(s) ? 'var(--s2)' : 'var(--s1)'}" ${same(s) ? '' : 'fill-opacity=".75"'} stroke="var(--panel)" stroke-width="1" style="cursor:pointer" data-i="${i}" data-tip="${quad(s)}"/>`; });
  if (CUR.ord) g += `<circle cx="${X(CUR.x)}" cy="${Y(CUR.y)}" r="7" fill="var(--panel)" stroke="var(--s2)" stroke-width="2.6" data-tip="τ = i·2^¼"/>`;
  $('plane').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="shapes with complex multiplication">${g}</svg>`; $('plane').querySelectorAll('[data-i]').forEach(e => e.addEventListener('click', () => { CUR = SHAPES[+e.dataset.i]; drawLocus(); }));
  // the lattice ℤτ + ℤ, and α = aτ (or τ itself at the generic shape) times it
  const {x, y} = CUR, a = CUR.ord ? 1 : CUR.a, R = 2.75, q = W / (2 * R), LX = u => W / 2 + q * u, LY = v => W / 2 - q * v, rot = (u, v) => [a * (u * x - v * y), a * (u * y + v * x)]; let s = '', hit = 0, all = 0; const M = Math.ceil(R / y) + 1, NN = Math.ceil(R + M * Math.abs(x)) + 1;
  s += `<path d="M${LX(0)},${LY(0)}L${LX(1)},${LY(0)}L${LX(1 + x)},${LY(y)}L${LX(x)},${LY(y)}Z" fill="var(--s1)" fill-opacity=".12"/>`;
  for (let m = -M; m <= M; m++) for (let n = -NN; n <= NN; n++){ const u = m * x + n, v = m * y; if (Math.abs(u) < R && Math.abs(v) < R) s += `<circle cx="${LX(u).toFixed(1)}" cy="${LY(v).toFixed(1)}" r="3.6" fill="var(--ink)"/>`; }
  for (let m = -9; m <= 9; m++) for (let n = -14; n <= 14; n++){ const [u, v] = rot(m * x + n, m * y); if (Math.abs(u) > R || Math.abs(v) > R) continue; all++; const mm = v / y, on = Math.abs(mm - Math.round(mm)) < 1e-7 && Math.abs(u - Math.round(mm) * x - Math.round(u - Math.round(mm) * x)) < 1e-7; if (on) hit++; s += `<circle cx="${LX(u).toFixed(1)}" cy="${LY(v).toFixed(1)}" r="7.4" fill="none" stroke="var(--s2)" stroke-width="2"/>`; }
  $('lat').innerHTML = `<svg viewBox="0 0 ${W} ${W}" role="img" aria-label="the lattice and its multiple">${s}</svg>`; $('lat').dataset.miss = all - hit;
  $('latc').textContent = CUR.ord ? 'Dots: the lattice. Rings: τ times it. Some rings miss' : `Dots: the lattice. Rings: α = ${a === 1 ? '' : a}τ times it. Every ring lands on a dot`;
  $('locf').innerHTML = CUR.ord ? `<div class="kv"><span>shape</span><b>τ = i · 2^¼</b><span>equation</span><b>none with integer coefficients of degree 2</b><span>maps of E to itself</span><b>the integers only</b><span>divisor classes of E × E</span><b>3: the two factors and the diagonal ({{nsRank_sqrt}})</b></div>`
    : `<div class="kv"><span>shape</span><b>τ = ${CUR.b === 0 ? '' : (CUR.b > 0 ? '−' : '') + fmt(Math.abs(CUR.x)) + ' + '}${fmt(CUR.y)} i</b><span>equation</span><b>${quad(CUR)}</b><span>the extra map</span><b>α = ${a === 1 ? '' : a}τ, with α · 1 = ${a === 1 ? '' : a}τ and α · τ = ${(CUR.b === 0 ? '' : (CUR.b > 0 ? '−' : '') + (Math.abs(CUR.b) === 1 ? '' : Math.abs(CUR.b)) + 'τ ') + '− ' + CUR.c}</b><span>divisor classes of E × E</span><b>4: the two factors, the diagonal, and the graph of α</b></div>`; }
$('pi').addEventListener('click', () => { CUR = SHAPES.find(s => s.a === 1 && s.b === 0 && s.c === 1); drawLocus(); }); $('pr').addEventListener('click', () => { CUR = SHAPES.find(s => s.a === 1 && s.b === 1 && s.c === 1); drawLocus(); }); $('po').addEventListener('click', () => { CUR = ORD; drawLocus(); });

// points of y² = x³ + Ax + B over 𝔽_p and over 𝔽_{p²} = 𝔽_p[t]/(t² − d), counted one x at a time; the third row is the root's own count
function drawFin(){ const p = +$('fp').value, A = md(Math.round(+$('fa').value) || 0, p), B = md(Math.round(+$('fb').value) || 0, p); if (md(4 * A * A * A + 27 * B * B, p) === 0){ $('finf').innerHTML = '<p class="note" style="margin:0">This curve has a singular point modulo ' + p + '. Change A or B.</p>'; return; }
  const sq = new Set(); for (let x = 1; x < p; x++) sq.add(x * x % p); let d = 2; while (sq.has(d)) d++; const m2 = (u, v) => [(u[0] * v[0] + d * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p];
  let n1 = 1; for (let x = 0; x < p; x++){ const r = (x * x * x + A * x + B) % p; n1 += r === 0 ? 1 : sq.has(r) ? 2 : 0; }
  const S2 = new Set(); for (let u = 0; u < p; u++) for (let v = 0; v < p; v++){ if (u || v){ const w = m2([u, v], [u, v]); S2.add(w[0] * p + w[1]); } }
  let n2 = 1; for (let u = 0; u < p; u++) for (let v = 0; v < p; v++){ const x = [u, v], c = m2(m2(x, x), x), r = [(c[0] + A * u + B) % p, (c[1] + A * v) % p]; n2 += r[0] === 0 && r[1] === 0 ? 1 : S2.has(r[0] * p + r[1]) ? 2 : 0; }
  const a = p + 1 - n1, V = [2, a]; for (let k = 2; k <= 4; k++) V.push(a * V[k - 1] - p * V[k - 2]); const pred = k => p ** k + 1 - V[k], ord = a % p !== 0; $('finf').dataset.bad = (pred(1) !== n1) + (pred(2) !== n2);
  $('finf').innerHTML = `<div class="kv"><span>trace</span><b>a = ${p} + 1 − ${n1} = ${a}</b><span>Frobenius</span><b>X² ${a < 0 ? '+' : '−'} ${Math.abs(a)}X + ${p} = 0, π = ${fmt(a / 2)} + ${fmt(Math.sqrt(4 * p - a * a) / 2)} i</b><span>kind</span><b>${ord ? `ordinary: ${p} does not divide ${a}, so the theorem applies to every power` : 'supersingular: the theorem does not apply'}</b></div>
    <table class="n" style="margin-top:12px"><tr><th>field with</th><th>points, counted here</th><th>from π: pᵏ + 1 − πᵏ − π̄ᵏ</th></tr>${[1, 2, 3, 4].map(k => `<tr><td>${num(p ** k)} elements</td><td>${k === 1 ? num(n1) : k === 2 ? num(n2) : '<span class="no">not counted</span>'}</td><td>${num(pred(k))}</td></tr>`).join('')}</table>`; }
['fp', 'fa', 'fb'].forEach(i => $(i).addEventListener('input', drawFin));
drawCount(); drawLocus(); drawFin();
'''


def main():
    need(RING, 'abbrev Λ := ExteriorAlgebra ℂ (M n)', 'ι ℂ (α n i) * ι ℂ (β n j) - ι ℂ (β n i) * ι ℂ (α n j)',
         '(2 * d) • (ι ℂ (α n i) * ι ℂ (α n j)) + t • (ι ℂ (α n i) * ι ℂ (β n j) + ι ℂ (β n i) * ι ℂ (α n j)) + (2 : ℂ) • (ι ℂ (β n i) * ι ℂ (β n j))')
    need(CM + 'HodgeLocus.lean', 'def IsCM (z : ℂ) : Prop := ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * z ^ 2 + b * z + c = 0', 'def nsRank (z : ℂ) : ℕ := 2 + endRank z', 'nsRank (I * ((Real.sqrt (Real.sqrt 2) : ℝ) : ℂ)) = 3')
    code = {'__E__': N.block(RING, 'def e (τ'), '__EB__': N.block(RING, 'def eb (τ'), '__RAT__': N.block(RING, 'def RatH'), '__HPQ__': N.block(RING, 'def Hpq'), '__HDG__': N.block(RING, 'def Hdg'),
            '__THM__': N.statement(INV, 'theorem hodge_classes_generated_by_divisors_all')}
    N.build('hodge', 'Hodge classes', CITED, BODY, SCRIPT, [('def-s', 'The definition'), ('count-s', 'Counted twice'), ('locus-s', 'The extra classes'), ('how-s', 'The proof'),
            ('fin-s', 'Finite fields'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
