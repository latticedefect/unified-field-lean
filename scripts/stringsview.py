#!/usr/bin/env python3
"""scripts/stringsview.py — write dag/viewer/strings.html: what the tree proves about the mathematics of strings and M-theory.

Tom 2026-12-28: "what abouat our string theory m theory stuff". Three subjects: the two heterotic lattices and the circle on which they are one; the walls
of eleven-dimensional supergravity; the potential of De Luca, Silverstein and Torroba (arXiv:2612.30255), whose minimum the Lean certifies and this page
evaluates. The theorems are kept apart from the reading in string language. The frame, the reading of the Lean and the check of the axioms are
scripts/notepage.py. Run from the repo root with /usr/bin/python3; `--axioms` asks Lean again."""
import notepage as N
from dec25view import need

W = N.W
R18, FD = W + 'Dec24/D16Rung/Rank18.lean', W + 'Dec21/FrontierDeSitter/'
CITED = [('Dec24/WittSixteen/Witt', ['wittRank16']), ('Dec24/NiemeierClasses/NiemeierTheorem', ['niemeier']), ('Dec24/D16Rung/D16Neighbour', ['d16_not_e8e8']), ('Dec24/PlaneJoins/ThetaPair', ['theta_pair']),
         ('Dec27/EichlerProof/D4E8E8', ['rFrames_e8e8_D4']), ('Dec27/EichlerProof/D4D16', ['rFrames_d16_D4']), ('Dec27/EichlerProof/D4Theta', ['thetaFourDiffers']),
         ('Dec24/D16Rung/Rank18', ['map_nbrIso', 'boostU_lorentz', 'e8e8_d16_rank18', 'e8e8_d16_one_lattice']), ('Dec24/PlaneJoins/LeechPlane', ['leech_one_lattice']),
         ('Dec24/PlaneJoins/CascadeCounts', ['three_rungs_plus_plane']),
         ('Dec21/FrontierDeSitter/WallLattice', ['energies_are_walls', 'null_root', 'split_gram', 'split_span', 'fluxes_in_E8']), ('Dec24/PlaneJoins/TriangleStar', ['star_walls']),
         ('Dec24/PlaneJoins/WallPlane', ['balance_shear', 'e8_walls']), ('Dec21/FrontierDeSitter/ReferenceMinimum', ['exists_deSitter_minimum']),
         ('Dec21/FrontierDeSitter/HeckeWell', ['radial_eq_pot', 'energy_sign', 'exists_deSitter_iff', 'paper_window']), ('Dec21/FrontierDeSitter/ReferencePotential', ['casimir_zeta']),
         ('Dec21/FrontierDeSitter/WallFlux', ['wall_period_eq_glue', 'flux_iff']),
         ('Dec30/HermiteJoin/Twin', ['twin_gap_four', 'twin_gap_twelve', 'twin_extremal_twelve', 'e8_twin', 'leech_twin', 'twinZ_leech_crossing']), ('Dec30/HermiteJoin/E8Unique', ['twin_extremal_four', 'e8_coldest']),
         ('Dec30/HermiteJoin/Cold', ['leech_coldest']), ('Dec30/HermiteJoin/MellinBridge', ['twinZ_e8_crossing', 'twinZ_e8_eq_E4', 'e8_spectrum', 'twinZ_e8_mellin_zeta'])]

BODY = r'''
<style>#wtab td{white-space:nowrap}</style>
<section>
  <h2>What is here, and what is not</h2>
  <p class="lede">String theory and M-theory lean on a good deal of exact mathematics. Some of it is in this tree, proved: the two lattices of the heterotic string, the lattice of walls in eleven dimensions, and the potential of one recent model of a universe with positive energy.</p>
  <p class="not"><b>String theory itself is not here.</b> No string is quantised in this tree, and nothing on this page is evidence that nature is made of strings. The theorems are about lattices and functions. The words from physics say how to read them, and the page marks where the reading starts.</p>
</section>

<section id="het-s">
  <h2>Two heterotic strings</h2>
  <p class="lede">The heterotic string has sixteen extra directions, and its consistency requires them to close up on an even unimodular lattice of rank 16. There are exactly two, E₈ ⊕ E₈ and D₁₆⁺ ({{wittRank16}}), and they are different ({{d16_not_e8e8}}). They give the two heterotic strings, with gauge groups E₈ × E₈ and SO(32).</p>
  <p class="lede">They are hard to tell apart. Both have the same number of vectors of every length, 480 times the sum of the seventh powers of the divisors, so they have one theta function ({{theta_pair}}). The table counts both lattices here from their codes, and beside that is the formula.</p>
  <div class="two"><div class="card" style="overflow-x:auto"><table class="n" id="shells"></table></div>
    <div class="card" id="frames"></div></div>
  <p class="lede">Each has 480 shortest vectors, and with the 16 directions themselves that makes 496, the dimension of both gauge groups. The first difference shows when vectors are taken four at a time. Count the ways to place one shortest vector in the middle and three around it, at right angles to each other, and the two lattices disagree
  ({{rFrames_e8e8_D4}}, {{rFrames_d16_D4}}, {{thetaFourDiffers}}). In string language that is a surface with four holes, where one loop sees nothing.</p>
</section>

<section id="circle-s">
  <h2>One lattice, two dimensions up</h2>
  <p class="lede">Now add a plane U: pairs of integers (a, b), with squared length 2ab. With the plane added, the two lattices of rank 16 become one lattice of rank 18 ({{e8e8_d16_one_lattice}}). The map is explicit. It is a shear, a boost by 2 and a shear ({{e8e8_d16_rank18}}).</p>
  <div class="two"><div class="card"><pre class="lean">__FORMU__</pre><pre class="lean">__SHE__</pre><pre class="lean">__BOOST__</pre><pre class="lean">__SHF__</pre><pre class="lean">__NBR__</pre></div>
    <div class="card"><dl class="f"><dt>formU</dt><dd>the form on V ⊕ U: the old one, plus a b' + b a'</dd><dt>shearF, shearE</dt><dd>mix the sixteen directions with the plane</dd><dt>boostU c</dt><dd>divides a by c and multiplies b by c, which leaves ab alone. It is a Lorentz boost with rapidity log c ({{boostU_lorentz}})</dd></dl>
      <div class="controls" style="margin:14px 0 8px"><label for="vec">follow</label> <select id="vec" class="btn"></select></div><div id="vecf"></div></div></div>
  <p class="lede"><b>The reading.</b> For a string on a circle of radius R, a is the momentum number and b counts the windings. A boost by c changes the radius from R to cR, and the shears turn on Wilson lines. Read this way, the theorem says that the two heterotic strings are one theory once a circle is added, which physicists found in the 1980s
  (Narain; Ginsparg). The reading is not in Lean. The energies below are, in units where the self-dual radius is 1, (a/R)² + (bR)².</p>
  <div class="controls"><label for="rad">radius R</label> <input id="rad" type="range" min="-1.1" max="1.1" step="0.01" value="0"> <span id="radv" class="mono"></span></div>
  <div class="two"><div class="chart"><h4>The plane U at radius R</h4><div class="cap">Across: a/R. Up: bR. Each point slides along its curve ab = constant</div><div id="plane"></div></div><div class="card" id="levels" style="overflow-x:auto"></div></div>
  <p class="lede">At rank 26 the same thing happens, and at rank 10 there is only E₈ to start from ({{three_rungs_plus_plane}}): E₈ with the plane is the lattice of the walls below. At 26 the Leech lattice, which has no vectors of squared length 2, becomes one with a lattice that has 48 of them ({{leech_one_lattice}}). A string vibrates in 8 or in 24 directions, and with two more that makes 10 and 26, the dimensions of the superstring and the bosonic string.</p>
  <p class="lede"><b>Our claim.</b> Every step from a lattice to its neighbour at a number p is a boost by p in an added plane ({{map_nbrIso}}). That much is proved. The project reads it as saying that a step of arithmetic is a string compactification. That is a claim, number 10 in the
  <a href="notebook.html#claims">list of claims</a>.</p>
</section>

<section id="first-s">
  <h2>The largest first step</h2>
  <p class="lede">Some theories of free waves are nothing but a lattice. Their charged states are its points, and a state at the distance r has the dimension Δ = r²/2. The first state above the vacuum is then the shortest step of the lattice. How high can it be? With one point to each unit of volume, and c free waves, the lattice has 2c directions. For c = 4 the first state is at Δ = 1 or below ({{twin_gap_four}}), and for c = 12 at Δ = 2 or below ({{twin_gap_twelve}}).
  Only E₈ reaches the first bound ({{twin_extremal_four}}), with 240 states there ({{e8_twin}}), and only Leech the second ({{twin_extremal_twelve}}), with 196,560 ({{leech_twin}}). These are the densest packings of balls in 8 and 24 dimensions, read as physics.</p>
  <p class="lede"><b>Cold and hot.</b> Sum e<sup>−2πβΔ</sup> over all states, with β one over the temperature. When it is cold only the vacuum and the first states count, so the theory with the highest first state has the smallest sum. In 8 directions that is E₈ and in 24 Leech, each below any other lattice of its size once it is cold enough ({{e8_coldest}}, {{leech_coldest}}). Hot and cold are mirror images: the sum at 1/β is β<sup>c</sup> times the sum at β
  ({{twinZ_e8_crossing}}, {{twinZ_leech_crossing}}). For E₈ the sum is the Eisenstein series E₄ ({{twinZ_e8_eq_E4}}), with 240 σ₃(n) states at Δ = n ({{e8_spectrum}}). Weigh it by β<sup>w−1</sup>, add it up over all temperatures, and two zetas come out: π<sup>−w</sup> Γ(w) · 240 · 2<sup>−w</sup> ζ(w) ζ(w − 3) ({{twinZ_e8_mellin_zeta}}).</p>
  <div class="controls"><label for="twc">free waves</label> <select id="twc" class="btn"><option value="4" selected>c = 4, 8 directions</option><option value="12">c = 12, 24 directions</option></select> <label for="twb">β = <b id="twbv"></b></label> <input id="twb" type="range" min="50" max="250" value="100"></div>
  <div class="two"><div class="chart"><h4>All states but the vacuum, summed</h4><div class="cap">Up: the sum less 1, in powers of ten. When it is cold the slope is the first state</div><div id="twin"></div></div><div class="card" id="twinf" style="overflow-x:auto"></div></div>
  <p class="not"><b>What this is not.</b> The theorems are about lattices of one point to each unit of volume, with the ordinary distance. The lattices of Narain’s theories, with left and right movers, are not defined in the Lean, and one lattice up to rotation does not fix one such theory. And a bound from above on the first state is the opposite of a mass gap, which asks for a bound from below.</p>
</section>

<section id="walls-s">
  <h2>The walls of eleven dimensions</h2>
  <p class="lede">Close to a singularity, by the work of Damour and Henneaux, eleven-dimensional supergravity behaves like a billiard. The ball is the list of ten scale factors of space, and it bounces off walls, one for each kind of energy: curvature, and the fluxes of the theory's field. A wall is a vector of ten numbers, and two walls pair by a fixed rule.</p>
  <div class="two"><div class="card"><pre class="lean">__PAIR__</pre><p class="note" style="margin:12px 0 0">The integer vectors whose entries add up to a multiple of 3 form the lattice of walls. In a suitable basis its table of pairings is E₈ next to the plane U ({{split_gram}}, {{split_span}}): the same rank-10 lattice as in the last section ({{e8_walls}}).</p></div>
    <div class="chart"><h4>Ten walls and their pairings, computed here</h4><div class="cap">A dot has squared length 2. A line joins two that pair to −1; the rest pair to 0</div><div id="e10"></div></div></div>
  <p class="lede">That diagram is called E₁₀, a star with arms of length 2, 3 and 7, and its form is the pairing of the walls ({{star_walls}}). The table has the energies of the model in the next section, each with its wall ({{energies_are_walls}}). Its four fluxes are roots of E₈ ({{fluxes_in_E8}}). The tension of its five-branes is half of a
  vector of length zero ({{null_root}}), and that vector is one of the two directions of U. The curvature balances the first flux: reflecting in one wall and then in the other is a shear along it ({{balance_shear}}).</p>
  <div class="card" style="overflow-x:auto"><table class="n" id="wtab"></table></div>
</section>

<section id="vac-s">
  <h2>A minimum with positive energy</h2>
  <p class="lede">It is hard to get a universe with positive vacuum energy out of M-theory. In December 2026 De Luca, Silverstein and Torroba proposed one (<a href="https://arxiv.org/abs/2612.30255">A Frontier de Sitter model in M theory</a>): seven dimensions curled up, held open by curvature, fluxes, five-branes and the Casimir energy of the vacuum. They wrote its
  energy as a function of eleven fields and found a minimum numerically.</p>
  <p class="lede">The tree proves that the minimum is there. The function has a local minimum in all eleven fields, within one per cent of the paper's lengths, and its value lies between 6.96 and 7.04 times 10⁻³⁵ in Planck units ({{exists_deSitter_minimum}}). The full infinite sum over windings is included.</p>
  <div class="card"><pre class="lean">__MIN__</pre></div>
  <div class="two"><div class="chart"><h4>The energy as the space grows</h4><div class="cap">All seven dimensions growing together, the other fields held fixed</div><div id="vol"></div></div>
    <div class="card" id="volf"></div></div>
  <p class="lede">Along the volume only three terms are left, A/ρ¹⁸ − B/ρ²¹ + C/ρ²⁴, which is x⁶(A − Bx + Cx²) at x = ρ⁻³ ({{radial_eq_pot}}). The sign of the energy at the minimum is then the sign of 4AC − B² ({{energy_sign}}). A minimum of positive energy exists only when AC/B² lies between 1/4 and 49/192 ({{paper_window}}, for any power {{exists_deSitter_iff}}).
  That window is 0.005 wide. Move the ratio to see the three cases.</p>
  <div class="controls"><label for="rat">AC/B²</label> <input id="rat" type="range" min="0.24" max="0.262" step="0.0002" value="0.2526"> <span id="ratv" class="mono"></span></div>
  <div class="chart" style="max-width:640px"><div id="reg"></div></div>
  <p class="lede" style="margin-top:12px">Two numbers of the model come out exactly. With lengths measured in units of 2π, the constant in front of its Casimir energy is 1/ζ(6) ({{casimir_zeta}}). And the flux through one of its walls has the fractional part −1/3, which is 2/3 − 1, with 2/3 the squared length of the A₂ part of a root of E₈ ({{wall_period_eq_glue}}); that fixes the allowed fluxes ({{flux_iff}}).</p>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>The strings.</b> There is no worldsheet in the tree, no conformal field theory, no spectrum and no scattering amplitude. The statements about strings above are readings of statements about lattices.</li>
    <li><b>The model is the paper's.</b> The Lean is about their function of eleven fields. That M-theory really gives this function rests on their approximations, and other fields are not in it. The minimum is a local one: past the barrier the energy falls to zero and the seven dimensions open up.</li>
    <li><b>It is not our universe.</b> The vacuum energy we observe is about 10⁻¹²⁰ in the same units, not 10⁻³⁵.</li>
    <li><b>Of E₁₀, only the lattice.</b> That the infinite-dimensional algebra E₁₀ is a symmetry of M-theory is a conjecture of Damour, Henneaux and Nicolai. The tree has nothing on the algebra.</li>
    <li><b>Not every lattice at 26.</b> There are exactly 24 even unimodular lattices of rank 24 ({{niemeier}}), and with the plane added they should all be one. Fifteen such joins are proved, and they do not yet connect all 24. Uniqueness at ranks 10, 18 and 26 is a classical theorem, and it is not in the tree.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the strings and M-theory page (scripts/stringsview.py)
const num = x => x.toLocaleString('en-US'), md = (a, p) => ((a % p) + p) % p, dot = (x, y) => { let s = 0; for (let i = 0; i < x.length; i++) s += x[i] * y[i]; return s; }, Z16 = () => new Array(16).fill(0);
// ---- the two lattices of rank 16: the integer vectors that reduce modulo 2 to a word of the code, with the form ½ x·y (constrA, halfDot)
const HAM = [[1,0,0,1,0,1,1,0],[0,1,0,1,0,1,0,1],[0,0,1,1,0,0,1,1],[0,0,1,1,1,1,0,0]], GH = HAM.map(r => r.concat(Array(8).fill(0))).concat(HAM.map(r => Array(8).fill(0).concat(r)));
const GD = [0, 2, 4, 6, 8, 10, 12].map(i => { const r = Z16(); r[i] = r[i + 1] = r[i + 2] = r[i + 3] = 1; return r; }).concat([[0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1]]);
const words = G => { const W = new Set(); for (let s = 0; s < 1 << G.length; s++){ let w = 0; G.forEach((r, i) => { if (s >> i & 1) w ^= r.reduce((a, b, j) => a | b << j, 0); }); W.add(w); } return W; }, CH = words(GH), CD = words(GD);
const word = x => x.reduce((a, b, j) => a | md(b, 2) << j, 0), inL = (C, x) => x.every(Number.isInteger) && C.has(word(x)), bits = w => { let c = 0; while (w){ w &= w - 1; c++; } return c; };
function shells(C, M){ const L = 4 * M, ev = new Array(L + 1).fill(0), od = ev.slice(), mulp = (a, b) => { const r = new Array(L + 1).fill(0); a.forEach((x, i) => { if (x) for (let j = 0; i + j <= L; j++) r[i + j] += x * b[j]; }); return r; };
  for (let k = -L; k <= L; k++) if (k * k <= L) (k % 2 ? od : ev)[k * k]++; const E = [], O = []; let e = new Array(L + 1).fill(0); e[0] = 1; let o = e.slice(); for (let i = 0; i <= 16; i++){ E.push(e); O.push(o); e = mulp(e, ev); o = mulp(o, od); }
  const n = {}; C.forEach(w => { const b = bits(w); n[b] = (n[b] || 0) + 1; }); const t = new Array(L + 1).fill(0); Object.entries(n).forEach(([b, c]) => mulp(E[16 - b], O[b]).forEach((v, i) => { t[i] += c * v; })); return Array.from({length: M + 1}, (_, m) => t[4 * m]); }
{ const M = 6, a = shells(CH, M), b = shells(CD, M), sig = m => { let s = 0; for (let d = 1; d <= m; d++) if (m % d === 0) s += d ** 7; return 480 * s; }; let bad = 0;
  $('shells').innerHTML = '<tr><th>squared length</th><th>E₈ ⊕ E₈</th><th>D₁₆⁺</th><th>480 σ₇</th></tr>' + Array.from({length: M}, (_, i) => { const m = i + 1; if (a[m] !== sig(m) || b[m] !== sig(m)) bad++; return `<tr><td>${2 * m}</td><td>${num(a[m])}</td><td>${num(b[m])}</td><td class="no">${num(sig(m))}</td></tr>`; }).join(''); $('shells').dataset.bad = bad; }
function roots(C){ const R = []; for (let i = 0; i < 16; i++) [2, -2].forEach(v => { const r = Z16(); r[i] = v; R.push(r); }); C.forEach(w => { if (bits(w) !== 4) return; const p = []; for (let i = 0; i < 16; i++) if (w >> i & 1) p.push(i); for (let s = 0; s < 16; s++){ const r = Z16(); p.forEach((i, j) => { r[i] = s >> j & 1 ? -1 : 1; }); R.push(r); } }); return R; }
// one root in the middle, three around it: middle·outer = −1, outer·outer = 0 in the form ½ x·y. Ordered, every one counted
function frames(C){ const R = roots(C), n = R.length, D = R.map(x => Int8Array.from(R, y => dot(x, y))); let t = 0, nb0 = 0; for (let a = 0; a < n; a++){ const nb = []; for (let b = 0; b < n; b++) if (D[a][b] === -2) nb.push(b); nb0 = nb.length; for (const b of nb){ const Q = nb.filter(c => D[b][c] === 0); for (const c of Q){ const d = D[c]; for (const e of Q) if (d[e] === 0) t++; } } } return [n, nb0, t]; }
{ const a = frames(CH), b = frames(CD); $('frames').innerHTML = `<table class="n"><tr><th></th><th>E₈ ⊕ E₈</th><th>D₁₆⁺</th></tr><tr><td>shortest vectors</td><td>${a[0]}</td><td>${b[0]}</td></tr><tr><td>neighbours of each</td><td>${a[1]}</td><td>${b[1]}</td></tr><tr><td>one in the middle, three around it</td><td><b>${num(a[2])}</b></td><td><b>${num(b[2])}</b></td></tr></table><p class="note" style="margin:10px 0 0">All of them counted in this page, in order. The Lean has the same two numbers.</p>`; $('frames').dataset.t = a[2] + ',' + b[2]; }

// ---- the map of rank 18: shearE(v/2) ∘ boostU 2 ∘ shearF(y) from D₁₆⁺ ⊕ U to E₈ ⊕ E₈ ⊕ U (e8e8_d16_rank18)
const G2 = [0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0], Y0 = GH[0], B = (x, y) => dot(x, y) / 2, addv = (x, c, y) => x.map((a, i) => a + c * y[i]), nrm = X => B(X[0], X[0]) + 2 * X[1] * X[2];
const shF = (u, [x, a, b]) => [addv(x, a, u), a, b - B(x, u) - a * B(u, u) / 2], shE = (w, [x, a, b]) => [addv(x, b, w), a - B(x, w) - b * B(w, w) / 2, b], bo = (c, [x, a, b]) => [x, a / c, c * b], nbr = X => shE(G2, bo(2, shF(Y0, X)));
{ const spin = GD[7], V = [['a root of SO(32)', [2, ...Z16().slice(1)], 0, 0], ['a spinor of SO(32)', spin, 0, 0], ['one unit of a', Z16(), 1, 0], ['one unit of b', Z16(), 0, 1], ['one of each', Z16(), 1, 1]]; const sel = $('vec'); V.forEach((v, i) => sel.add(new Option(v[0], i)));
  let s = 1, bad = 0; const rnd = k => { s = (s * 48271) % 2147483647; return s % (2 * k + 1) - k; }; for (let t = 0; t < 3000; t++){ let x = Z16().map(() => 2 * rnd(2)); GD.forEach(g => { x = addv(x, rnd(1), g); }); const X = [x, rnd(4), rnd(4)], Q = nbr(X); if (!inL(CD, x) || !inL(CH, Q[0]) || !Number.isInteger(Q[1]) || !Number.isInteger(Q[2]) || nrm(X) !== nrm(Q)) bad++; }
  const show = () => { const X = V[+sel.value].slice(1), Q = nbr(X), row = (t, [x, a, b]) => `<tr><td>${t}</td><td style="font-family:var(--mono);font-size:12px;text-align:left">${x.slice(0, 8).join(' ')}<br>${x.slice(8).join(' ')}</td><td>${a}</td><td>${b}</td><td>${nrm([x, a, b])}</td></tr>`;
    $('vecf').innerHTML = `<table class="n"><tr><th></th><th style="text-align:left">sixteen directions</th><th>a</th><th>b</th><th>length²</th></tr>${row('D₁₆⁺ ⊕ U', X)}${row('E₈ ⊕ E₈ ⊕ U', Q)}</table><p class="note" style="margin:10px 0 0">Tried here on 3,000 random vectors of D₁₆⁺ ⊕ U: ${bad ? bad + ' failed' : 'every one landed in E₈ ⊕ E₈ ⊕ U with its length unchanged'}.</p>`; $('vecf').dataset.bad = bad; }; sel.addEventListener('change', show); show(); }

// ---- the circle: energies (a/R)² + (bR)²
function lev(R){ const m = new Map(); for (let a = -40; a <= 40; a++) for (let b = -40; b <= 40; b++){ const e = ((a / R) ** 2 + (b * R) ** 2).toFixed(6); m.set(e, (m.get(e) || 0) + 1); } return [...m].map(([e, n]) => [+e, n]).sort((x, y) => x[0] - y[0]).slice(0, 7); }
function drawCircle(){ const R = Math.exp(+$('rad').value), W = 460, k = 38, X = x => W / 2 + k * x, Y = y => W / 2 - k * y, c = W / 2 / k; $('radv').textContent = R.toFixed(2); let s = `<path d="M0,${W / 2}H${W}M${W / 2},0V${W}" stroke="var(--line)"/>`;
  [1, 2, 4].forEach(q => [[1, 1], [-1, -1], [1, -1], [-1, 1]].forEach(([u, v]) => { let d = ''; for (let i = 0; i <= 60; i++){ const x = q / c * Math.pow(c * c / q, i / 60); d += (i ? 'L' : 'M') + X(u * x).toFixed(1) + ',' + Y(v * q / x).toFixed(1); } s += `<path d="${d}" fill="none" stroke="var(--line)"/>`; }));
  for (let a = -20; a <= 20; a++) for (let b = -20; b <= 20; b++){ const x = a / R, y = b * R; if (Math.abs(x) > c || Math.abs(y) > c) continue; const col = a * b === 0 ? 'var(--ink)' : a * b === 1 ? 'var(--s2)' : 'var(--s1)'; s += `<circle cx="${X(x).toFixed(1)}" cy="${Y(y).toFixed(1)}" r="${a * b === 1 ? 5 : 3.4}" fill="${col}" data-tip="a = ${a}, b = ${b}: ab = ${a * b}, energy ${(x * x + y * y).toFixed(3)}"/>`; }
  $('plane').innerHTML = `<svg viewBox="0 0 ${W} ${W}" role="img" aria-label="momentum and winding at radius ${R.toFixed(2)}">${s}</svg>`; const p = lev(R), q = lev(1 / R); $('levels').dataset.same = String(JSON.stringify(p) === JSON.stringify(q));
  $('levels').innerHTML = `<table class="n"><tr><th>lowest energies</th><th>at R = ${R.toFixed(2)}</th><th>at 1/R = ${(1 / R).toFixed(2)}</th><th>states</th></tr>${p.map((e, i) => `<tr><td>${i + 1}</td><td>${e[0].toFixed(3)}</td><td>${q[i][0].toFixed(3)}</td><td>${e[1]}</td></tr>`).join('')}</table><p class="note" style="margin:10px 0 0">R and 1/R give one list, with momentum and winding exchanged. This is T-duality. At R = 1 the orange points, where ab = 1, sit on the diagonal.</p>`; }
$('rad').addEventListener('input', drawCircle);

// ---- the walls: pair(a, b) = Σ aᵢbᵢ − (Σa)(Σb)/9
const pair = (a, b) => { const s = x => x.reduce((p, q) => p + q, 0); return dot(a, b) - s(a) * s(b) / 9; }, r9 = x => Math.round(x * 1e9) / 1e9;
{ const unit = i => { const v = new Array(10).fill(0); v[i] = 1; return v; }, S = []; for (let i = 0; i < 9; i++) S.push(unit(i + 1).map((x, j) => x - unit(i)[j])); S.push([1, 1, 1, 0, 0, 0, 0, 0, 0, 0]); const pos = S.map((_, i) => i < 9 ? [30 + 50 * i, 118] : [130, 42]); let s = '', edges = 0, ok = S.every(v => r9(pair(v, v)) === 2 && md(v.reduce((a, b) => a + b, 0), 3) === 0);
  for (let i = 0; i < 10; i++) for (let j = 0; j < i; j++){ const p = r9(pair(S[i], S[j])); if (p === -1){ edges++; s += `<line x1="${pos[i][0]}" y1="${pos[i][1]}" x2="${pos[j][0]}" y2="${pos[j][1]}" stroke="var(--muted)" stroke-width="2"/>`; } else if (p !== 0) ok = false; }
  S.forEach((v, i) => { s += `<circle cx="${pos[i][0]}" cy="${pos[i][1]}" r="10" fill="${i < 9 ? 'var(--s1)' : 'var(--s2)'}" data-tip="${i < 9 ? 'curvature wall β' + (i + 2) + ' − β' + (i + 1) : 'flux wall β1 + β2 + β3'}: ${v.join(' ')}"/><text x="${pos[i][0] + (i < 9 ? 0 : 18)}" y="${pos[i][1] + (i < 9 ? 28 : 4)}" ${i < 9 ? 'text-anchor="middle"' : ''} font-size="12" fill="var(--muted)">${i < 9 ? `β${i + 2}−β${i + 1}` : 'β1+β2+β3'}</text>`; });
  $('e10').innerHTML = `<svg viewBox="0 0 470 158" role="img" aria-label="the diagram of the ten walls">${s}</svg>`; $('e10').dataset.ok = ok + ',' + edges;
  const T = [['curvature', '(F/(XY))²', [1,1,1,0,0,1,1,2,1,1]], ['flux on the five-branes', '1/(UVFZ)²', [1,1,1,1,1,0,0,0,1,0]], ['second flux', '1/(XVWZ)²', [1,1,1,0,1,1,0,1,0,0]], ['third flux', '1/(YUWZ)²', [1,1,1,1,0,0,1,1,0,0]], ['fourth flux', '1/(XYFZ)²', [1,1,1,0,0,1,1,0,1,0]], ['tension of the five-branes', '1/(XYUVZ)', [1,1,1,.5,.5,.5,.5,1,1,.5]]], f0 = T[1][2];
  $('wtab').innerHTML = '<tr><th>energy</th><th>as a function of the lengths</th><th>its wall (space, then X Y U V F W Z)</th><th>length²</th><th>pairing with the first flux</th></tr>' + T.map(([n, f, v]) => `<tr><td>${n}</td><td class="mono">${f}</td><td class="mono">${v.slice(0, 3).join(' ')} · ${v.slice(3).map(x => x === .5 ? '½' : x).join(' ')}</td><td>${r9(pair(v, v))}</td><td>${r9(pair(v, f0))}</td></tr>`).join(''); }

// ---- the eleven-field potential (ReferencePotential.lean), in units of 10⁻³⁵, at the centre of the certified box. The winding sum Σ |b|⁻¹¹ is
//      (1/Γ(11/2)) ∫ x^{9/2} Σ e^{−x|b|²} dx, and inside the integral the sums over u, v and z factor
const PI2 = 2 * Math.PI, QF = PI2 ** 3, KK = PI2 ** 8 / 2, GA = 945 / 32 * Math.sqrt(Math.PI), CC = 256 * KK * GA / (2 * Math.PI ** 5.5), HALF = Array.from({length: 40}, (_, i) => i - 19.5);
function wind(U, V, F, Wd, Zd, d){ let tot = 0; const Nn = 181, h = 15 / (Nn - 1); for (let i = 0; i < Nn; i++){ const x = Math.exp(-9 + i * h) / Wd ** 2, th = L => { let s = 0; for (const k of HALF) s += Math.exp(-x * (L * k) ** 2); return s; }; let ts = 0; for (const s of HALF){ const e = x * (Wd * s) ** 2; if (e > 60) continue; for (const t of HALF){ const g = x * (F * (t - 5 / 6 * s) + d * Wd * s) ** 2 + e; if (g < 60) ts += Math.exp(-g); } } tot += x ** 5.5 * th(U) * th(V) * th(Zd) * ts; } return tot * h / GA; }
function terms([X, Y, U, V, F, Wd, Zd, dx, dy, dw, b]){ const a = 4 * F / (X * Y), l = 8 * QF / (U * V * F * Zd); return {A: .25 * (a - l) ** 2 + .25 * l * l * (dx * dx + dy * dy + dw * dw) + 2 * QF / Zd / (3 * (X * U) ** 2), C: .25 * (QF * (79966 + 16 * b * b) / (X * Y * F * Zd) - l * dx * dy) ** 2,
  f: .25 * (QF * 2 / 3 / (X * V * Wd * Zd) - l * dw * dx) ** 2 + .25 * (QF * 2 / 3 / (Y * U * Wd * Zd) + l * dw * dy) ** 2, w: 2 * QF / Zd * 16 * b * b / (X * Y) ** 2, cas: CC * wind(U, V, F, Wd, Zd, dw), k: KK * 16 / (X * Y * U * V * F * Wd * Zd) * 1e35}; }
const energy = p => { const t = terms(p); return t.k * (t.A + t.C + t.f + t.w - t.cas); };
const P0 = [267756.465904, 1317.228441, 29.492518, 19.515171, 197.912862, 14.839138, 31.272683].map(x => PI2 * x).concat([0, 0, -8960 / 14839138, 0]);
const grow = r => P0.map((x, i) => i < 2 ? x * r ** 2.5 : i < 7 ? x * r : x), T0 = terms(P0), VA = T0.k * T0.A, VB = T0.k * (T0.cas - T0.f), VC = T0.k * T0.C, vol = r => VA / r ** 18 - VB / r ** 21 + VC / r ** 24, RAT = VA * VC / VB ** 2, BAR = (() => { let r = 1, b = [1, vol(1)]; for (r = 1; r < 2; r += .0005) if (vol(r) > b[1]) b = [r, vol(r)]; return b; })();
function drawVol(){ const pts = []; for (let i = 0; i <= 300; i++){ const r = .965 + 1.035 * i / 300; pts.push([r, vol(r)]); }
  plot($('vol'), {aria: 'energy against size', x: {min: .96, max: 2, label: 'size ρ (1 at the certified centre)'}, y: {min: 0, max: Math.ceil(BAR[1] / 5) * 5 + 5, label: 'energy, in 10⁻³⁵ Planck units'}, series: [{pts, line: true, r: 0, color: 'var(--s1)'}, {pts: [[1, vol(1), `the minimum: ${vol(1).toFixed(3)}`]], r: 5, color: 'var(--s2)'}]});
  $('volf').innerHTML = `<div class="kv"><span>energy at the centre</span><b>${energy(P0).toFixed(3)} × 10⁻³⁵</b><span>proved range of the minimum</span><b>6.96 to 7.04 × 10⁻³⁵</b><span>positive terms</span><b>${(T0.k * (T0.A + T0.C + T0.f)).toFixed(0)} × 10⁻³⁵</b><span>Casimir term</span><b>−${(T0.k * T0.cas).toFixed(0)} × 10⁻³⁵</b><span>what is left</span><b>one part in ${num(Math.round(T0.cas * T0.k / energy(P0)))}</b><span>top of the barrier</span><b>${BAR[1].toFixed(1)} × 10⁻³⁵, at ρ = ${BAR[0].toFixed(2)}</b><span>AC/B²</span><b>${RAT.toFixed(5)}, inside (0.25, 0.25521)</b></div>
    <p class="note" style="margin:12px 0 0">Computed in this page from the function in Lean, at the centre of the box where the Lean finds the minimum. The energy is a small difference of two numbers about a thousand times larger, which is why it takes a proof to be sure of its sign.</p>`; }

// x⁶(1 − Bx + Cx²) with B = 1, A = 1, C = ratio: the three cases
function drawReg(){ const q = +$('rat').value, f = x => x ** 6 * (1 - x + q * x * x), disc = 49 - 192 * q, x1 = disc >= 0 ? (7 - Math.sqrt(disc)) / (16 * q) : null, x2 = disc >= 0 ? (7 + Math.sqrt(disc)) / (16 * q) : null, kind = disc <= 0 ? 'no minimum' : q > .25 ? 'a minimum of positive energy' : Math.abs(q - .25) < 1e-9 ? 'a minimum of energy zero' : 'a minimum of negative energy'; $('ratv').textContent = q.toFixed(4) + ': ' + kind;
  const pts = []; for (let i = 0; i <= 260; i++){ const x = 1.3 + i * .0045; pts.push([x, f(x)]); } const mark = x2 ? [[x2, f(x2), 'minimum']] : []; plot($('reg'), {aria: 'three cases of the potential', x: {min: 1.3, max: 2.4, label: 'x = ρ⁻³ (small space to the right)'}, y: {min: -.6, max: 1.6, label: 'x⁶(A − Bx + Cx²)'}, hlines: [{y: 0, label: '', color: 'var(--muted)'}], series: [{pts, line: true, r: 0, color: 'var(--s1)'}, {pts: mark, r: 5, color: 'var(--s2)'}]}); $('reg').dataset.kind = kind; }
$('rat').addEventListener('input', drawReg);
drawCircle(); drawVol(); drawReg();
// ---- the sum over a lattice of free waves: θ₃(iβ)ⁿ for ℤⁿ, E₄(iβ) for E₈, E₄³ for three of them, E₄³ − 720 Δ for Leech, with q = e^(−2πβ)
{ const sg = n => { let s = 0; for (let d = 1; d <= n; d++) if (n % d === 0) s += d ** 3; return s; }, th = b => { let s = 1; for (let n = 1; n < 12; n++) s += 2 * Math.exp(-Math.PI * b * n * n); return s; }, e4m = b => { let s = 0; for (let n = 1; n < 60; n++) s += 240 * sg(n) * Math.exp(-2 * Math.PI * b * n); return s; }, dl = b => { const q = Math.exp(-2 * Math.PI * b); let p = q; for (let n = 1; n < 60; n++) p *= (1 - q ** n) ** 24; return p; };
  const N1 = [1]; { const M = 8, a = Array(M).fill(0); for (let n = 1; n < M; n++) a[n] = 240 * sg(n); a[0] = 1; const mul = (x, y) => { const r = Array(M).fill(0); x.forEach((u, i) => { for (let j = 0; i + j < M; j++) r[i + j] += u * y[j]; }); return r; }; let c = mul(a, mul(a, a)), t = Array(M).fill(0); t[1] = 1; for (let n = 1; n < M; n++) for (let k = 0; k < 24; k++) for (let i = M - 1; i >= n; i--) t[i] -= t[i - n]; N1.e8 = a; N1.e83 = c; N1.lee = c.map((x, i) => x - 720 * t[i]); }
  const less1 = {4: [['ℤ⁸', b => th(b) ** 8 - 1, .5], ['E₈', e4m, 1]], 12: [['ℤ²⁴', b => th(b) ** 24 - 1, .5], ['three E₈', b => (1 + e4m(b)) ** 3 - 1, 1], ['Leech', b => { const x = e4m(b); return 3 * x + 3 * x * x + x ** 3 - 720 * dl(b); }, 2]]}, COL = {4: ['var(--muted)', 'var(--s2)'], 12: ['var(--muted)', 'var(--s1)', 'var(--s2)']};
  const f4 = v => v > 1e4 || v < 1e-3 ? v.toExponential(2).replace('e-', ' · 10^−').replace('e+', ' · 10^').replace(/\^(\S+)/, '<sup>$1</sup>') : String(+v.toPrecision(4));
  const draw = () => { const c = +$('twc').value, b = +$('twb').value / 100, L = less1[c], W = 460, H = 330, lo = c === 4 ? -6 : -10, hi = c === 4 ? 2 : 5, X = u => 50 + (u - .5) * (W - 110) / 2, Y = v => 18 + (hi - v) * (H - 62) / (hi - lo); $('twbv').textContent = b.toFixed(2); let s = '<g class="ax">'; for (let v = lo; v <= hi; v += c === 4 ? 2 : 3) s += `<line x1="50" x2="${W - 60}" y1="${Y(v)}" y2="${Y(v)}"/><text x="44" y="${Y(v) + 4}" text-anchor="end">${v === 0 ? '1' : '10'}${v === 0 ? '' : `<tspan dy="-5" font-size="9">${String(v).replace('-', '−')}</tspan>`}</text>`; [.5, 1, 1.5, 2, 2.5].forEach(u => s += `<text x="${X(u)}" y="${H - 26}" text-anchor="middle">${u}</text>`); s += `<text class="lab" x="${X(1.5)}" y="${H - 6}" text-anchor="middle">β, colder to the right</text></g><line x1="${X(b)}" x2="${X(b)}" y1="18" y2="${H - 44}" stroke="var(--line)" stroke-width="1.5"/>`;
    L.forEach(([n, f], i) => { let p = ''; for (let k = 0; k <= 80; k++){ const u = .5 + 2 * k / 80; p += (k ? 'L' : 'M') + X(u).toFixed(1) + ',' + Y(Math.log10(f(u))).toFixed(1); } s += `<path d="${p}" fill="none" stroke="${COL[c][i]}" stroke-width="2.4"/><circle cx="${X(b)}" cy="${Y(Math.log10(f(b)))}" r="5" fill="${COL[c][i]}"/><text x="${W - 54}" y="${Y(Math.log10(f(2.5))) + 4}" font-size="12" fill="var(--ink)">${n}</text>`; }); $('twin').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the sum over the states less the vacuum, by one over the temperature">${s}</svg>`;
    const st = {'ℤ⁸': 16, 'E₈': 240, 'ℤ²⁴': 48, 'three E₈': 720, 'Leech': 196560}; $('twinf').innerHTML = `<table class="n"><tr><th>lattice</th><th>first state</th><th>how many</th><th>the sum less 1 at β</th></tr>${L.map(([n, f, d]) => `<tr><td>${n}</td><td>Δ = ${d === .5 ? '½' : d}</td><td>${num(st[n])}</td><td>${f4(f(b))}</td></tr>`).join('')}</table><p class="note" style="margin:12px 0 4px">States of ${c === 4 ? 'E₈' : 'Leech'} at Δ = 1, 2, 3, 4: ${(c === 4 ? N1.e8 : N1.lee).slice(1, 5).map(num).join(', ')}.</p>`;
    const mir = L.every(([, f]) => Math.abs((1 + f(1 / 1.7)) / (1.7 ** c * (1 + f(1.7))) - 1) < 1e-9); $('twin').dataset.ok = mir && N1.lee[1] === 0 && N1.lee[2] === 196560 && N1.lee[3] === 16773120 && N1.e8[2] === 2160 && L.every(([n, f, d]) => Math.abs(f(2.5) / (st[n] * Math.exp(-2 * Math.PI * d * 2.5)) - 1) < .02); };
  $('twc').addEventListener('input', draw); $('twb').addEventListener('input', draw); draw(); }
'''


def main():
    need(W + 'Dec24/D16Rung/TwoNeighbours.lean', 'def g2 : Fin 16 → ℤ := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]', 'def v2 : Fin 16 → ℤ := (2 : ℤ) • g2',
         '!![1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;')
    need(W + 'Dec14/CodeLadder/CodeLadder.lean', '0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]')
    need(R18, 'toFun X := (X.1 + X.2.2 • w, X.2.1 - B X.1 w - X.2.2 * (B w w / 2), X.2.2)', 'toFun X := (X.1 + X.2.1 • u, X.2.1, X.2.2 - B X.1 u - X.2.1 * (B u u / 2))', 'toFun X := (X.1, X.2.1 / c, c * X.2.2)',
         '(nbrIso (halfDot 16) 2 (toQ 16 v2) (toQ 16 (BH 0)))')
    need(FD + 'WallLattice.lean', 'def wCurv : Fin 10 → ℚ := ![1, 1, 1, 0, 0, 1, 1, 2, 1, 1]', 'def wFlux : Fin 10 → ℚ := ![1, 1, 1, 1, 1, 0, 0, 0, 1, 0]', 'def wOne : Fin 10 → ℚ := ![1, 1, 1, 0, 1, 1, 0, 1, 0, 0]',
         'def wTwo : Fin 10 → ℚ := ![1, 1, 1, 1, 0, 0, 1, 1, 0, 0]', 'def wThree : Fin 10 → ℚ := ![1, 1, 1, 0, 0, 1, 1, 0, 1, 0]', 'def wTension : Fin 10 → ℚ := ![1, 1, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1, 1, 1 / 2]')
    need(FD + 'ReferencePotential.lean', '1 / 4 * (a - l) ^ 2 + 1 / 4 * l ^ 2 * (p 7 ^ 2 + p 8 ^ 2 + p 9 ^ 2)', '1 / 4 * (fluxUnit * (79966 + 16 * p 10 ^ 2) / (p 0 * p 1 * p 4 * p 6) - l * p 7 * p 8) ^ 2',
         '2 * fluxUnit / p 6 * (1 / (3 * (p 0 * p 2) ^ 2) + 16 * p 10 ^ 2 / (p 0 * p 1) ^ 2)', '256 * kappaSq * Gamma (11 / 2) / (2 * π ^ (11 / 2 : ℝ)) * windSum U V F W Z d', 'kappaSq * refEnergy p / volume7 p',
         '(F * ((j.2.2.1 + 1 / 2) - 5 / 6 * (j.2.2.2.1 + 1 / 2)) + d * W * (j.2.2.2.1 + 1 / 2)) ^ 2')
    need(FD + 'ReferenceCentre.lean', '29492518 / 10 ^ 6', '19515171 / 10 ^ 6', '197912862 / 10 ^ 6', '14839138 / 10 ^ 6', '31272683 / 10 ^ 6')
    need(FD + 'ReferenceChart.lean', '267756465904 / 10 ^ 6', '1317228441 / 10 ^ 6', '8960 / 14839138')
    first = lambda f, head: '\n'.join(N.block(f, head).split('\n')[:2])   # a map's statement and its formula, without the proofs that it is linear
    code = {'__FORMU__': N.block(R18, 'def formU '), '__SHE__': first(R18, 'def shearE'), '__SHF__': first(R18, 'def shearF'), '__BOOST__': first(R18, 'def boostU'), '__NBR__': N.block(R18, 'def nbrIso '),
            '__PAIR__': N.block(FD + 'WallLattice.lean', 'def pair '), '__MIN__': N.statement(FD + 'ReferenceMinimum.lean', 'theorem exists_deSitter_minimum')}
    N.build('strings', 'Strings and M-theory', CITED, BODY, SCRIPT, [('het-s', 'Two heterotic strings'), ('circle-s', 'One lattice'), ('first-s', 'The first step'), ('walls-s', 'Eleven dimensions'), ('vac-s', 'A positive minimum'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
