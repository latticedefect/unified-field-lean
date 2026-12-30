#!/usr/bin/env python3
"""scripts/codesview.py — write dag/viewer/codes.html: Codes: Hamming, Fano, Golay, told as one story.

Tom 2026-11-19: "take their golay hamming codes and stuff they have its very good"; 2026-12-29: "tell a story", "keep going". From Hamming's code to E₈, from
Golay's to the Leech lattice, the two codes of length 24 whose lattices differ by 672 τ(m), the zeta function that a code has, and the Hamming code used on quantum
bits. Until that day the page was a port of ym_gap's code page (the rows of Moxness's appendix B, the thirty Fano planes, the 480 octonions; in git, 9d0c5cb5d and
before; its data are in intake/raw/plans_2026-11-19/ym_gap_codes/). Every number drawn is computed in the browser from the definitions: the Hamming code as the
affine functions on the cube 𝔽₂³ (`RH.CodeLadder.hamGen`), the Golay code from the squares modulo 23 (`qr23_eq_golay`).

The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py; `--axioms` rewrites dag/viewer/codes.axioms.out.
Run from the repo root with /usr/bin/python3 (standard library only)."""
import notepage as N

OC = 'Theorems/Thm_RH_Connect_Octavians_'
CITED = [
    ('Dec14/CodeDescent/CodeDescent', ['ham_steiner', 'golay_steiner']), ('Dec12/OpenaiErh/ConstructionE8', ['constructionA_e8']), ('Dec14/CodeLadder/CodeLadder', ['constrA_hamGen', 'constrA_hamPow_iff']),
    ('Dec24/PackingJoins/KissingEight', ['kissingNumber_eight']), ('Dec24/PackingJoins/Viazovska', ['spherePackingConstant_eight']),
    ('Dec14/PrimeLadder/PrimeLadder', ['qr23_eq_golay']), ('Nov18/TwoSheets', ['golay_enumerator']), ('Dec29/AmplituhedronCodes/FlipTiling', ['golay23_dist', 'golay23_card']),
    ('Dec24/PackingJoins/KissingTwentyFour', ['kissingNumber_twentyFour']), ('Dec24/PackingJoins/LeechOptimal', ['spherePackingConstant_twentyFour']),
    ('Dec25/ShellTwoAdic/TetradTau', ['rA_ham3_sub_golay', 'wEnum_ham3_sub_golay']),
    ('Dec18/TurokCmHartnollMp/CodeZeta', ['hamming_duursma', 'hamming_functional', 'hamming_rh', 'golay_duursma', 'golay_rh']), ('Dec25/TwinObjects/GolayZeta', ['hamming_points', 'hamming_curve', 'golay_points', 'golay_not_curve']),
    ('Dec30/HermiteJoin/Hermite', ['hermite_eight_unimodular', 'hermite_twentyFour_unimodular', 'min_two_iff_leech', 'optimal_centers_lattice']), ('Dec30/HermiteJoin/E8Unique', ['e8_extremal_iff']),
    ('Dec29/SymplecticCodes/Steane', ['steane_one_qubit', 'steane_distance', 'steane_distance_attained']),
    (OC + 'fano_pairs', ['fano_pairs']), (OC + 'fano_aut_card', ['fano_aut_card']), (OC + 'product_on_lines', ['product_on_lines'])]

BODY = N.STORY + r'''
<section class="story" id="mistake">
  <h2>One mistake</h2>
  <p>In 1947 Richard Hamming had the use of a computer at Bell Labs, but only at weekends. The machine could tell when it had made a mistake, and then it stopped, and on Monday nothing was done. If it can see that there is a mistake, he said, why can it not see where?</p>
  <p>His answer fits on a napkin. Write down eight digits, each 0 or 1, at eight places numbered 0 to 7. Allow only those rows in which the number of ones is even and the numbers of their places cancel when you add them in binary without carrying. There are sixteen such rows. Now let one digit go wrong. The count becomes odd, so you know that something is wrong. And the sum of the places is no longer 0. It is the place of the mistake.</p>
  <p>Try it. Every row that is allowed is 0 everywhere, or 1 everywhere, or has four ones. Leave out the place 0 and draw the other seven as points. The rows of four that used the place 0 now have three ones left, and they are the seven lines of the smallest plane there is, named after Gino Fano. Any two points lie on one line ({{fano_pairs}}). With the place 0 put back, any three places lie in exactly one row of four ({{ham_steiner}}).</p>
</section>
<div class="fig"><div class="controls"><button class="btn sm" id="hnew">another row</button> <button class="btn sm" id="hfix">mend it</button> <span class="muted">click a place to spoil it</span></div><div class="two"><div class="chart"><h4>Seven places on Fano’s plane, and the place 0</h4><div class="cap">Filled: 1. Ringed: where the sum of the places points</div><div id="c-ham"></div></div><div class="card"><div class="kv" id="hkv"></div><p class="note" id="hsay" style="margin:12px 0 0"></p></div></div></div>

<section class="story" id="crystal">
  <h2>From a code to a crystal</h2>
  <p>Take space with eight directions, and the points whose eight coordinates are whole numbers. Keep a point only if its coordinates are odd exactly where one of Hamming’s rows has a one. What is left is a lattice, and it is E₈ ({{constrA_hamGen}}, {{constructionA_e8}}).</p>
  <p>Put equal balls on its points, as large as they will go. The ball at the centre touches 16 whose places are ±2 in one direction, and for each of the fourteen rows of four ones it touches 16 more. That makes 240. In eight dimensions no arrangement of balls lets one ball touch more ({{kissingNumber_eight}}), and none fills space more densely ({{spherePackingConstant_eight}}). Maryna Viazovska proved the last of these in 2016, a question that had been open for a
  long time, and her proof has since been checked line by line in Lean.</p>
</section>
<div class="fig two"><div class="chart"><h4>The 240 neighbours, seen from the right side</h4><div class="cap">Eight dimensions laid flat in the direction where the picture has thirty-fold symmetry. Orange: the neighbours that come from the chosen row</div><div id="c-e8"></div></div><div class="card"><p class="note" style="margin:0 0 10px">Choose a row of the code.</p><div id="rows"></div><p class="note" id="rowsay" style="margin:10px 0 0"></p></div></div>

<section class="story" id="golay">
  <h2>Twenty-four digits</h2>
  <p>In 1949 Marcel Golay published a code in a paper less than a page long. It has 23 digits and mends three mistakes at once ({{golay23_dist}}). With one more digit, chosen to make the ones even in number, it has 24, and 4096 rows ({{golay_enumerator}}). One way to make it is with the squares modulo 23. Number the places 0 to 22 and add one more, called ∞. Take the row with ones at the squares 1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18 and at ∞. Turn it round the circle, and combine
  ({{qr23_eq_golay}}).</p>
  <p>It has 759 rows with eight ones, and they do something hard to believe. Choose any five of the 24 places. There is always one of the 759 rows that has ones at all five, and never two ({{golay_steiner}}).</p>
</section>
<div class="fig"><div class="controls"><button class="btn sm" id="grand">five at random</button> <button class="btn sm" id="gclear">clear</button> <span class="muted" id="gsay"></span></div><div class="chart"><h4>Choose five places</h4><div class="cap">Blue: yours. Orange: the three that the code adds</div><div id="c-gol"></div></div></div>
<section class="story">
  <p>In 1979 and 1980 the two Voyager probes used this code to send the colour pictures of Jupiter and Saturn home.</p>
  <p>It makes a crystal too. The recipe is a little cleverer than before, and what comes out is the Leech lattice, with 24 directions. A ball there touches 1104 + 97152 + 98304 others, which is 196560. Again no arrangement has more ({{kissingNumber_twentyFour}}) and none is denser ({{spherePackingConstant_twentyFour}}).</p>
  <p>The two crystals are alone at the top. Take any lattice at all, with one point to each unit of volume. With eight directions it has a step no longer than √2 ({{hermite_eight_unimodular}}), and with 24 directions one no longer than 2 ({{hermite_twentyFour_unimodular}}). Only E₈ keeps all its steps as long as that, and only Leech ({{e8_extremal_iff}}, {{min_two_iff_leech}}). And if balls in 24 directions are packed in a repeating pattern as densely as can be, their centres sit on Leech’s lattice, shifted, turned and
  scaled ({{optimal_centers_lattice}}). Nobody asked for a lattice there. It comes out by itself.</p>
</section>

<section class="story" id="tau">
  <h2>The difference between two codes</h2>
  <p>There is another way to get 24 digits. Write three of Hamming’s rows side by side. So we have two codes of the same length and the same size. Use the simple recipe on both. From the three Hammings it makes three copies of E₈ ({{constrA_hamPow_iff}}), and from Golay’s code a different lattice. Then count the points of each by distance.</p>
  <p>The first counts are 720 and 48. They differ by 672. The second differ by −16128, which is −24 times 672, and the third by 252 times 672. The numbers 1, −24, 252, −1472, 4830 are Ramanujan’s τ, and that is the whole difference, at every distance ({{rA_ham3_sub_golay}}). The two crystals have the same light. They differ in matter, and it is Δ, <a href="tau.html">the matter of which τ is made</a>.</p>
</section>
<div class="fig card"><div style="overflow-x:auto"><table class="n" id="ttab"></table></div></div>

<section class="story" id="zeta">
  <h2>A code has a zeta function</h2>
  <p>In 1999 Iwan Duursma found that a code has a zeta function of its own, made from nothing but the number of rows with each number of ones. For Hamming’s code it comes down to one small polynomial, 1 + 2T + 2T² ({{hamming_duursma}}). It has a mirror, like Riemann’s ({{hamming_functional}}). And it has a Riemann hypothesis, that its zeros have the size 1/√2. For Hamming’s code that is true ({{hamming_rh}}), and for Golay’s
  as well ({{golay_rh}}).</p>
  <p>If you come from <a href="cusp.html#counts">the page on the networks</a>, you have seen 1 + 2T + 2T² before. It is the polynomial of a curve that misses by −2 modulo 2, and so has five points there ({{hamming_points}}, {{hamming_curve}}). Our own curve is such a curve, and the network at 11 has the same −2.</p>
  <p>Does that mean something? We do not know, and no theorem here says that it does. Modulo 2 there are only five numbers that a miss can be, so one coincidence is not much. Golay’s code is a warning. Its polynomial begins like that of a curve too, with 9, 9 and 9 points. The next number would have to be 165/13 ({{golay_points}}), and no curve has that many points ({{golay_not_curve}}).</p>
</section>
<div class="fig two"><div class="chart"><h4>The zeros of Hamming’s code</h4><div class="cap">The circle has radius 1/√2</div><div id="c-zh"></div></div><div class="chart"><h4>The zeros of Golay’s code</h4><div class="cap">Ten of them, on the same circle</div><div id="c-zg"></div></div></div>

<section class="story" id="quantum">
  <h2>The same trick, for a stranger machine</h2>
  <p>A quantum bit can go wrong in two ways that do not add up like digits. In 1996 Andrew Steane used Hamming’s seven places twice, once for each kind of mistake. Seven quantum bits then carry one ({{steane_one_qubit}}), and to change it without being noticed you have to touch three of the seven ({{steane_distance}}, {{steane_distance_attained}}). So one mistake can always be found and undone. It has been run on real machines. The question is still the one
  of 1947.</p>
</section>

<section id="open-s">
  <h2>What is proved, and what is our way of speaking</h2>
  <p class="not"><b>Proved:</b> each step above that carries a name, with the words and hypotheses of its Lean file below. The packing theorems are the work of Viazovska, and in 24 dimensions of Cohn, Kumar, Miller, Radchenko and Viazovska; the Lean that is used here for them is Math Inc’s, and so is the uniqueness of the best pattern in 24 dimensions. What the two bounds say about all lattices was added in this library. <b>Computed on this page:</b> the rows, the counts, the zeros and the picture of the 240. <b>Our way of speaking:</b> light and matter, for the two parts
  into which such a count falls.</p>
  <details class="card"><summary>The lines, and the octonions</summary><p class="note" style="margin-top:12px">Fano’s seven lines are also a table of multiplication. Name seven units after the points. The product of two of them is, up to sign, the third on their line ({{product_on_lines}}). These are the octonions. Of the 5040 ways to rename seven points, 168 keep the lines ({{fano_aut_card}}), so there are 5040/168 = 30 different Fano planes on the same seven points.</p></details>
  <details class="card"><summary>The difference, as a polynomial</summary><p class="note" style="margin-top:12px">Count the rows of a code by their ones, with x for a zero and y for a one. Three Hammings make (x⁸ + 14x⁴y⁴ + y⁸)³ and Golay makes x²⁴ + 759x¹⁶y⁸ + 2576x¹²y¹² + 759x⁸y¹⁶ + y²⁴. The difference is 42 x⁴y⁴(x⁴ − y⁴)⁴ ({{wEnum_ham3_sub_golay}}). Golay’s own zeta polynomial has eleven coefficients, from 13 to 416 over 12597 ({{golay_duursma}}). Without the place ∞ his code has 23 digits and still 4096 rows
    ({{golay23_card}}), and the rows with at most three mistakes from each fill up everything: 4096 · (1 + 23 + 253 + 1771) = 2²³.</p></details>
  <details class="card"><summary>The theorems on this page</summary><p class="note">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files.</p><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + N.NET_JS + r'''
// codes, as a story (scripts/codesview.py)
const bits = w => { let c = 0; while (w){ c += w & 1; w >>= 1; } return c; };
// ---------- Hamming: the affine functions on the cube, a word is a mask on the places 0..7 ----------
const HAM = []; for (let a = 0; a < 8; a++) for (let c = 0; c < 2; c++){ let w = 0; for (let x = 0; x < 8; x++) if ((bits(a & x) + c) % 2) w |= 1 << x; HAM.push(w); } const LINES = [[1, 3, 2], [1, 5, 4], [2, 6, 4], [1, 7, 6], [2, 7, 5], [4, 7, 3], [3, 5, 6]], FP = {1: [180, 36], 2: [44, 268], 4: [316, 268], 3: [112, 152], 5: [248, 152], 6: [180, 268], 7: [180, 190], 0: [404, 60]};
let hw = HAM[9], hgood = hw; const syn = w => { let s = 0; for (let x = 0; x < 8; x++) if (w >> x & 1) s ^= x; return s; };
function drawHam(){ const odd = bits(hw) % 2, s = syn(hw), at = odd ? s : -1; let g = LINES.slice(0, 6).map(l => `<line x1="${FP[l[0]][0]}" y1="${FP[l[0]][1]}" x2="${FP[l[2]][0]}" y2="${FP[l[2]][1]}" stroke="var(--line)" stroke-width="2"/>`).join('') + `<circle cx="180" cy="190" r="78" fill="none" stroke="var(--line)" stroke-width="2"/>`;
  for (let x = 0; x < 8; x++){ const [X, Y] = FP[x], on = hw >> x & 1; g += `<g data-x="${x}" style="cursor:pointer">${x === at ? `<circle cx="${X}" cy="${Y}" r="29" fill="none" stroke="var(--s2)" stroke-width="3"/>` : ''}<circle cx="${X}" cy="${Y}" r="21" fill="var(${on ? '--s1' : '--panel'})" stroke="var(--s1)" stroke-width="2.4"/><text x="${X}" y="${Y + 6}" text-anchor="middle" font-size="16" font-weight="600" fill="var(--ink)">${on}</text><text x="${X + 25}" y="${Y - 14}" font-size="12" fill="var(--muted)">${x}</text></g>`; }
  svg('c-ham', 460, 310, 'eight places, seven of them on the Fano plane', g); $('c-ham').querySelectorAll('[data-x]').forEach(e => e.addEventListener('click', () => { hw ^= 1 << +e.dataset.x; drawHam(); })); const pl = []; for (let x = 0; x < 8; x++) if (hw >> x & 1) pl.push(x);
  kv('hkv', [['the row, places 0 to 7', [0, 1, 2, 3, 4, 5, 6, 7].map(x => hw >> x & 1).join(' ')], ['ones', `${pl.length}, ${odd ? 'odd' : 'even'}`], ['their places', pl.join(', ') || 'none'], ['added without carrying', s]]); $('hsay').textContent = odd ? `Something is wrong, and it is at place ${s}.` : s ? 'The count is even but the places do not cancel: two digits are wrong. The code sees it and cannot say where.' : 'This row is allowed.';
  $('c-ham').dataset.ok = new Set(HAM).size === 16 && HAM.every(w => bits(w) % 2 === 0 && syn(w) === 0) && HAM.filter(w => bits(w) === 4).length === 14 && HAM.every(w => [...Array(8)].every((_, x) => syn(w ^ (1 << x)) === x)) && LINES.every(l => HAM.includes(1 | l.reduce((a, x) => a | 1 << x, 0))); }
$('hnew').onclick = () => { let w; do w = HAM[Math.floor(Math.random() * 16)]; while (w === hw); hw = w; drawHam(); }; $('hfix').onclick = () => { if (bits(hw) % 2) hw ^= 1 << syn(hw); drawHam(); };

// ---------- E8 from the code, in its Coxeter plane ----------
const ROOTS = [], FROM = []; for (let i = 0; i < 8; i++) for (const e of [2, -2]){ const v = Array(8).fill(0); v[i] = e; ROOTS.push(v); FROM.push(0); } HAM.filter(w => bits(w) === 4).forEach(w => { const P = [...Array(8).keys()].filter(x => w >> x & 1); for (let m = 0; m < 16; m++){ const v = Array(8).fill(0); P.forEach((x, k) => v[x] = m >> k & 1 ? 1 : -1); ROOTS.push(v); FROM.push(w); } });
const ip = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0) / 2, XY = (() => { const f = [1, .731, .523, .417, .311, .219, .137, .071].map((x, i) => x + i * .0173), ht = v => v.reduce((s, x, i) => s + x * f[i], 0), pos = ROOTS.filter(v => ht(v) > 0), key = v => v.join(), sums = new Set(); pos.forEach(a => pos.forEach(b => { if (ip(a, b) === -1) sums.add(key(a.map((x, i) => x + b[i]))); })); const S = pos.filter(v => !sums.has(key(v)));
  const G = S.map(a => S.map(b => ip(a, b))), E = jacobi(G), x = E.vecs[0].map(Math.abs), col = [0]; const c = Array(8).fill(-1); c[0] = 0; while (col.length){ const i = col.pop(); G[i].forEach((g, j) => { if (g === -1 && c[j] < 0){ c[j] = 1 - c[i]; col.push(j); } }); }   // Perron vector of the diagram, and its two colours
  const inv = (() => { const A = G.map((r, i) => [...r, ...r.map((_, j) => +(i === j))]); for (let i = 0; i < 8; i++){ let p = i; for (let k = i; k < 8; k++) if (Math.abs(A[k][i]) > Math.abs(A[p][i])) p = k; [A[i], A[p]] = [A[p], A[i]]; const d = A[i][i]; A[i] = A[i].map(v => v / d); for (let k = 0; k < 8; k++) if (k !== i){ const q = A[k][i]; A[k] = A[k].map((v, j) => v - q * A[i][j]); } } return A.map(r => r.slice(8)); })();
  const side = t => { const v = Array(8).fill(0); for (let i = 0; i < 8; i++) if (c[i] === t) for (let j = 0; j < 8; j++) S[j].forEach((s, k) => v[k] += x[i] * inv[i][j] * s); return v; }; let a = side(0), b = side(1); const nrm = v => { const n = Math.sqrt(ip(v, v)); return v.map(t => t / n); }; a = nrm(a); const q = ip(a, b); b = nrm(b.map((t, i) => t - q * a[i])); return ROOTS.map(v => [ip(v, a), ip(v, b)]); })();
let row = HAM.find(w => bits(w) === 4);
function drawE8(){ const W = 460, k = 205 / Math.max(...XY.map(p => Math.hypot(...p))), X = p => W / 2 + k * p[0], Y = p => W / 2 - k * p[1]; let s = ''; const E = []; for (let i = 0; i < 240; i++) for (let j = i + 1; j < 240; j++) if (ip(ROOTS[i], ROOTS[j]) === 1 && FROM[i] === row && FROM[j] === row) E.push([i, j]); s += E.map(([i, j]) => `<line x1="${X(XY[i])}" y1="${Y(XY[i])}" x2="${X(XY[j])}" y2="${Y(XY[j])}" stroke="var(--s2)" stroke-opacity=".28"/>`).join(''); ROOTS.map((_, i) => i).sort((i, j) => (FROM[i] === row) - (FROM[j] === row)).forEach(i => s += `<circle cx="${X(XY[i])}" cy="${Y(XY[i])}" r="${FROM[i] === row ? 6.5 : 4}" fill="var(${FROM[i] === row ? '--s2' : '--s1'})" fill-opacity="${FROM[i] === row ? 1 : .7}" data-tip="(${ROOTS[i].join(', ').replace(/-/g, '−')})"/>`); svg('c-e8', W, W, 'the 240 shortest vectors of E8 in the Coxeter plane', s);
  const rad = {}; XY.forEach(p => { const r = Math.hypot(...p).toFixed(4); rad[r] = (rad[r] || 0) + 1; }); $('c-e8').dataset.ok = ROOTS.length === 240 && ROOTS.every(v => ip(v, v) === 2) && Object.keys(rad).length === 8 && Object.values(rad).every(n => n === 30);
  const all = [0, ...HAM.filter(w => bits(w) === 4)]; $('rows').innerHTML = all.map(w => `<button class="btn sm mono${w === row ? ' on' : ''}" data-w="${w}" style="margin:0 5px 6px 0">${[...Array(8)].map((_, x) => w >> x & 1).join('')}</button>`).join(''); $('rows').querySelectorAll('button').forEach(b => b.onclick = () => { row = +b.dataset.w; drawE8(); }); $('rowsay').textContent = row ? 'Its four ones may each be +1 or −1, and the other coordinates are 0: sixteen neighbours.' : 'The row of zeros gives the sixteen neighbours with a single coordinate, 2 or −2.'; }

// ---------- Golay from the squares modulo 23, place 23 is ∞ ----------
const SQ = [...new Set([...Array(22)].map((_, i) => (i + 1) ** 2 % 23))], GOL = (() => { const b = []; for (let t = 0; t < 23; t++){ let v = 1 << 23; SQ.forEach(x => v |= 1 << (x + t) % 23); for (const w of b) v = Math.min(v, v ^ w); if (v) b.push(v); } let S = [0]; b.forEach(w => S = S.concat(S.map(s => s ^ w))); return S; })(), OCT = GOL.filter(w => bits(w) === 8); let gsel = [0, 5, 7, 11, 23];
function drawGol(){ const W = 900, H = 420, cx = 450, cy = 212, R = 172, at = i => i === 23 ? [cx, cy] : [cx + R * Math.sin(2 * Math.PI * i / 23), cy - R * Math.cos(2 * Math.PI * i / 23)], m = gsel.reduce((a, x) => a | 1 << x, 0), hit = gsel.length === 5 ? OCT.filter(w => (w & m) === m) : [], add = hit.length === 1 ? [...Array(24).keys()].filter(x => hit[0] >> x & 1 && !gsel.includes(x)) : []; let s = `<circle cx="${cx}" cy="${cy}" r="${R}" fill="none" stroke="var(--line)" stroke-width="1.5"/>`; const all = gsel.concat(add); if (add.length){ for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++){ const A = at(all[i]), B = at(all[j]); s += `<line x1="${A[0]}" y1="${A[1]}" x2="${B[0]}" y2="${B[1]}" stroke="var(--s2)" stroke-opacity=".22"/>`; } }
  for (let i = 0; i < 24; i++){ const [X, Y] = at(i), on = gsel.includes(i), ad = add.includes(i); s += `<g data-g="${i}" style="cursor:pointer"><circle cx="${X}" cy="${Y}" r="${on || ad ? 17 : 14}" fill="var(${ad ? '--s2' : on ? '--s1' : '--panel'})" stroke="var(${ad ? '--s2' : '--s1'})" stroke-width="2"/><text x="${X}" y="${Y + 5}" text-anchor="middle" font-size="13" font-weight="600" fill="var(--ink)">${i === 23 ? '∞' : i}</text></g>`; } svg('c-gol', W, H, 'the 24 places of the Golay code', s);
  $('c-gol').querySelectorAll('[data-g]').forEach(e => e.addEventListener('click', () => { const i = +e.dataset.g; if (gsel.includes(i)) gsel = gsel.filter(x => x !== i); else { if (gsel.length === 5) gsel = []; gsel.push(i); } drawGol(); })); $('gsay').textContent = gsel.length < 5 ? `${5 - gsel.length} more` : `${hit.length} row of 759 has ones at all five`; const ct = {}; GOL.forEach(w => { const b = bits(w); ct[b] = (ct[b] || 0) + 1; }); $('c-gol').dataset.ok = GOL.length === 4096 && ct[8] === 759 && ct[12] === 2576 && ct[16] === 759 && ct[24] === 1 && (gsel.length < 5 || hit.length === 1); }
$('grand').onclick = () => { const a = [...Array(24).keys()]; for (let i = 23; i > 0; i--){ const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } gsel = a.slice(0, 5); drawGol(); }; $('gclear').onclick = () => { gsel = []; drawGol(); };

// ---------- the two lattices of length 24, counted by distance ----------
{ const M = 9, n = 4 * M + 1, ev = Array(n).fill(0), od = Array(n).fill(0); for (let k = -20; k <= 20; k++) if (k * k < n) (k % 2 ? od : ev)[k * k]++; const mul = (a, b) => { const r = Array(n).fill(0); a.forEach((x, i) => { if (x) for (let j = 0; i + j < n; j++) r[i + j] += x * b[j]; }); return r; }, pw = (a, e) => { let r = [1, ...Array(n - 1).fill(0)]; for (; e > 0; e--) r = mul(r, a); return r; }, cnt = en => { const t = Array(n).fill(0); Object.entries(en).forEach(([w, c]) => mul(pw(ev, 24 - w), pw(od, +w)).forEach((x, i) => t[i] += c * x)); return [...Array(M + 1)].map((_, m) => t[4 * m]); };
  const h = {0: 1, 4: 14, 8: 1}, h3 = {}; for (const a in h) for (const b in h) for (const c in h){ const k = +a + +b + +c; h3[k] = (h3[k] || 0) + h[a] * h[b] * h[c]; } const g = {}; GOL.forEach(w => { const b = bits(w); g[b] = (g[b] || 0) + 1; }); const A = cnt(h3), B = cnt(g), T = [0, 1]; const s1 = m => { let s = 0; for (let d = 1; d <= m; d++) if (m % d === 0) s += d; return s; }; for (let m = 2; m <= M; m++){ let a = 0; for (let j = 1; j < m; j++) a += s1(j) * T[m - j]; T.push(-24 * a / (m - 1)); }
  const f = x => x.toLocaleString('en-US').replace('-', '−'); $('ttab').innerHTML = '<tr><th>the shell</th><th>three Hammings</th><th>Golay</th><th>difference</th><th>over 672</th></tr>' + A.map((a, m) => m ? `<tr><td>${m}</td><td>${f(a)}</td><td>${f(B[m])}</td><td>${f(a - B[m])}</td><td><b>${f((a - B[m]) / 672)}</b></td></tr>` : '').join(''); $('ttab').dataset.ok = A.every((a, m) => a - B[m] === 672 * T[m]) && A[1] === 720 && B[1] === 48; }

// ---------- the zeros ----------
function zeros(id, c, label){ const mul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], div = (a, b) => { const d = b[0] ** 2 + b[1] ** 2; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; }, p = c.slice().reverse().map(x => x / c[c.length - 1]), ev = z => p.reduce((a, k) => { const m = mul(a, z); return [m[0] + k, m[1]]; }, [0, 0]); let Z = [...Array(c.length - 1)].map((_, i) => [.8 * Math.cos(2 * Math.PI * i / (c.length - 1) + .4), .8 * Math.sin(2 * Math.PI * i / (c.length - 1) + .4)]); for (let it = 0; it < 500; it++) Z = Z.map((z, i) => { let d = [1, 0]; Z.forEach((w, j) => { if (j !== i) d = mul(d, [z[0] - w[0], z[1] - w[1]]); }); const q = div(ev(z), d); return [z[0] - q[0], z[1] - q[1]]; });
  const W = 460, H = 300, k = 160, cx = W / 2, cy = H / 2; svg(id, W, H, label, `<line x1="20" x2="${W - 20}" y1="${cy}" y2="${cy}" stroke="var(--grid)"/><line x1="${cx}" x2="${cx}" y1="14" y2="${H - 14}" stroke="var(--grid)"/><circle cx="${cx}" cy="${cy}" r="${k / Math.SQRT2}" fill="none" stroke="var(--ink)" stroke-width="1.6"/>` + Z.map(z => `<circle cx="${cx + k * z[0]}" cy="${cy - k * z[1]}" r="7" fill="var(--s2)" stroke="var(--panel)" stroke-width="1.5" data-tip="${num(z[0], 4)} ${z[1] < 0 ? '−' : '+'} ${num(Math.abs(z[1]), 4)}i, size ${Math.hypot(...z).toFixed(4)}"/>`).join('')); $(id).dataset.ok = Z.every(z => Math.abs(z[0] ** 2 + z[1] ** 2 - .5) < 1e-7); }
zeros('c-zh', [1, 2, 2], 'the zeros of the zeta polynomial of the Hamming code'); zeros('c-zg', [13, 78, 260, 624, 1182, 1836, 2364, 2496, 2080, 1248, 416], 'the zeros of the zeta polynomial of the Golay code');
hw ^= 1 << 5; drawHam(); drawE8(); drawGol();
'''


def main():
    N.build('codes', 'Codes: Hamming, Fano, Golay', CITED, BODY, SCRIPT,
            [('mistake', 'One mistake'), ('crystal', 'A crystal'), ('golay', 'Twenty-four digits'), ('tau', 'The difference'), ('zeta', 'A zeta function'), ('quantum', 'Quantum bits'), ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
