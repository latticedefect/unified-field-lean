#!/usr/bin/env python3
"""scripts/bsdview.py — write dag/viewer/bsd.html: the rank statement of Birch and Swinnerton-Dyer, and what the tree builds on it.

Tom 2026-12-28: "All four, BSD first". OpenAI's theorem and its statement in Lean; four curves whose points and L-functions are computed here; the
canonical height; the congruent numbers; and what is missing. The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py.
Run from the repo root with /usr/bin/python3; `--axioms` asks Lean again."""
import notepage as N
from dec25view import need

W = N.W
RE, CN = W + 'Dec20/BsdRank/RankEquality.lean', W + 'Dec25/CongruentNumbers/'
CITED = [('Dec24/DensityFunctional/WeakBSDProof', ['weakBSD_rat', 'order_curveL_eq_finrank']), ('Dec20/BsdRank/RankEquality', ['order_unique']),
         ('Dec19/MordellWeil/RankDoor', ['fg_shortWeierstrass']),
         ('Dec24/DensityFunctional/WeakBSDApplied', ['curveL_one_ne_zero_iff_finite', 'sign_eq_neg_one_pow_rank', 'exists_infinite_order_of_sign', 'curveL_zero_re_eq_one', 'card_le_order_unconditional']),
         ('Dec19/MordellWeil/HeightDoor', ['canon_tendsto', 'canon_zsmul', 'canon_eq_zero_iff']),
         ('Dec25/InputJoins/MordellWeilInputOrder', ['integralPoints_le_order_bsd']),
         ('Dec25/CongruentNumbers/SixModEight', ['isCongruent_of_mod_eight']), ('Dec25/CongruentNumbers/Tunnell', ['isCongruent_iff_curveL_eq_zero', 'isCongruent_iff_tunnellCondition_of_vanishing']),
         ('Dec25/CongruentNumbers/Triangle', ['isCongruent_of_eq', 'not_isCongruent_one']), ('Dec25/CongruentNumbers/Genocchi', ['not_isCongruent_prime', 'not_isCongruent_two_mul_prime', 'not_isCongruent_mul_primes']),
         ('Dec25/CongruentNumbers/TunnellGenus', ['isCongruent_iff_tunnellCondition_of_genusRatio']),
         ('Dec29/StrongBSD/Curve', ['sha_eq']), ('Dec29/StrongBSD/ShaDensities', ['sha_from_lseries']), ('Dec29/StrongBSD/CasselsTate', ['sha_card_eq_sq']),
         ('Dec20/BsdRank/FrobeniusGraphs', ['graphPositive_iff']), ('Dec20/BsdRank/QuotientShtuka', ['quotInf_balancedInf_iff']),
         ('Jan01/DeepCentre/InputQuarter', ['explicitFormula_curve']), ('Jan01/DeepCentre/CentreJoin', ['deepRHCentre_exponent', 'deepRHCentre_iff', 'deepRHCentre_of_subGaussian'])]

BODY = r'''
<style>:root{--s3:#00b894;--s4:#f2a600} @media (prefers-color-scheme: dark){:root:where(:not([data-theme="light"])){--s3:#00a888;--s4:#d28e05}} :root[data-theme="dark"]{--s3:#00a888;--s4:#d28e05}
#mult td:nth-child(2){font-family:var(--mono);font-size:12px;word-break:break-all;text-align:left} #mult th:nth-child(2){text-align:left}</style>
<section>
  <h2>How many rational points a curve has</h2>
  <p class="lede">Take a cubic such as y² + y = x³ − x and look for solutions in fractions. Two solutions give a third: draw the line through them and see where else it meets the curve. Starting from a few points, one gets all the others this way. The number of points of infinite order that are needed is the rank of the curve.</p>
  <p class="lede">In the 1960s Birch and Swinnerton-Dyer counted solutions modulo primes instead, and saw that the counts seem to know the rank. In modern form: the counts make a function L(E, s), and the rank is the order to which it vanishes at s = 1. OpenAI proved this in Lean for every elliptic curve over ℚ. The tree has the whole
  proof, 14,697 modules, compiled here ({{weakBSD_rat}}), and builds on it.</p>
  <p class="not"><b>This is the rank half.</b> The full conjecture also gives the first nonzero coefficient of L(E, s) at s = 1, in terms of the heights of the points, the Tate–Shafarevich group and other invariants of the curve. OpenAI proved that half too, in Lean, on 25 December 2026. Its sources are in this tree and its build here is deferred: 11,978 modules are left to compile. So on this page the rank half is compiled, and the second half is their theorem, quoted word for word.</p>
</section>

<section id="def-s">
  <h2>The statement</h2>
  <div class="two"><div class="card"><pre class="lean">__CONT__</pre><pre class="lean">__WEAK__</pre><pre class="lean">__THM__</pre></div>
    <div class="card"><dl class="f"><dt>E.LSeries</dt><dd>Mathlib's L-series of the curve, which converges for Re s &gt; 3/2</dd><dt>HasMeromorphicContinuation</dt><dd>a function on the whole plane that agrees with it there</dd><dt>meromorphicOrderAt L 1</dt><dd>how many times it vanishes at 1</dd><dt>Module.finrank ℤ E.Point</dt><dd>the rank: the size of a basis
      of the points, up to those of finite order</dd></dl>
      <p class="note" style="margin:12px 0 0">The definitions are OpenAI's, word for word. Any two continuations have the same order at 1 ({{order_unique}}). That finitely many points generate all of them is Mordell's theorem, here from Michael Stoll's Lean ({{fg_shortWeierstrass}}).</p></div></div>
</section>

<section id="four-s">
  <h2>Four curves</h2>
  <p class="lede">These four have ranks 0, 1, 2 and 3. For each prime p the page counts the points modulo p, N<sub>p</sub>, and multiplies up the ratios N<sub>p</sub>/p. A curve with more rational points has more points modulo p on average, and the product grows. Birch and Swinnerton-Dyer guessed that it grows like the rank-th power of log X. That
  first form of the guess is stronger than what is proved, and the picture is not a theorem.</p>
  <div class="chart"><h4>The product of N<sub>p</sub>/p over the primes p up to X</h4><div class="cap">Both scales are logarithmic, across in log X, so a power of log X is a straight line and the rank is its slope</div><div id="prod"></div><div class="key" id="prodk"></div></div>
  <p class="lede" style="margin-top:14px">The theorem is about L(E, s) itself. It is a sum over all n that converges fast at s = 1, so its Taylor coefficients there can be computed on this page. A computation can only say that a coefficient is very small. That it is exactly zero, the right number of times, is what the theorem says ({{order_curveL_eq_finrank}}).</p>
  <div class="card" style="overflow-x:auto"><table class="n" id="tay"></table></div>
  <p class="note">Coefficients marked “sign” vanish because of the sign of the functional equation of L(E, s): sign −1 kills the even coefficients, sign +1 the odd ones up to the rank. The sign is always (−1) to the rank ({{sign_eq_neg_one_pow_rank}}).</p>
</section>

<section id="height-s">
  <h2>The size of a point</h2>
  <p class="lede">Points of infinite order get complicated quickly. Take P = (0, 0) on y² + y = x³ − x and add it to itself. The number of digits grows like the square of the number of steps. The canonical height is the exact rate: the limit of the logarithmic size of 2ᵐP over 4ᵐ ({{canon_tendsto}}). It satisfies h(nP) = n² h(P)
  ({{canon_zsmul}}), and it is zero exactly for the points of finite order ({{canon_eq_zero_iff}}).</p>
  <div class="two"><div class="card" style="overflow-x:auto"><table class="n" id="mult"></table></div>
    <div class="chart"><h4>Size of nP, against n²</h4><div class="cap" id="hcap"></div><div id="hplot"></div></div></div>
</section>

<section id="cong-s">
  <h2>Which areas can a right triangle have?</h2>
  <p class="lede">A whole number n is called congruent when it is the area of a right triangle whose three sides are fractions. The question is about a thousand years old. Such a triangle is the same thing as a point on y² = x³ − n²x with y ≠ 0 ({{isCongruent_of_eq}}), so the rank decides it: n is congruent exactly when L(E, 1) = 0 for that curve
  ({{isCongruent_iff_curveL_eq_zero}}).</p>
  <p class="lede"><b>Every squarefree n that leaves remainder 5, 6 or 7 when divided by 8 is congruent</b> ({{isCongruent_of_mod_eight}}). There is no hypothesis left. For these n the functional equation has sign −1, so the rank is odd, so there is a point of infinite order ({{exists_infinite_order_of_sign}}). For a prime, or twice a prime, this was known (Heegner, Monsky); in
  general it had rested on the conjecture.</p>
  <div class="controls"><label for="cn">area n</label> <input id="cn" type="number" min="1" max="100000" value="7"> <button class="btn" type="button" data-n="1">1</button><button class="btn" type="button" data-n="5">5</button><button class="btn" type="button" data-n="6">6</button><button class="btn" type="button" data-n="34">34</button><button class="btn" type="button" data-n="43">43</button><button class="btn" type="button" data-n="101">101</button><button class="btn" type="button" data-n="157">157</button></div>
  <div class="two"><div class="card" id="congf"></div><div class="chart"><div id="tri"></div></div></div>
  <p class="lede">For the other remainders there are both kinds. The tree proves that 1 is not congruent, which is Fermat's theorem ({{not_isCongruent_one}}), and three infinite families: primes p, numbers 2p and products pq in certain classes ({{not_isCongruent_prime}}, {{not_isCongruent_two_mul_prime}}, {{not_isCongruent_mul_primes}}). Tunnell found a test by counting that
  should settle every n. In the tree it rests on one named hypothesis ({{isCongruent_iff_tunnellCondition_of_vanishing}}).</p>
</section>

<section id="centre-s">
  <h2>The product at the centre</h2>
  <p class="lede">Birch and Swinnerton-Dyer first saw the rank in a product: multiply <span class="mono">N<sub>p</sub>/p</span>, the number of points modulo <span class="mono">p</span> over <span class="mono">p</span>, over the primes up to <span class="mono">x</span>, and it grows like <span class="mono">C (log x)<sup>r</sup></span> with <span class="mono">r</span> the rank. The tree now has the sharp explicit formula for every curve ({{explicitFormula_curve}}), and with it: if the product grows like a power of <span class="mono">log x</span>, the power is the rank ({{deepRHCentre_exponent}}, Goldfeld). The reason is the zero at the centre: its wave, summed against the weight it sits on, is exactly <span class="mono">rank · log log x</span> in the logarithm of the product.</p>
  <p>That the product does grow like that is one condition, the same as for characters on the critical line: the curve’s prime sum <span class="mono">Σ Λ<sub>E</sub>(n)/√n</span> is <span class="mono">o(√x log x)</span> ({{deepRHCentre_iff}}), given the prime number theorem for the symmetric square, which is named here. It follows from sub-Gaussian moments of the curve’s sum ({{deepRHCentre_of_subGaussian}}). OpenAI’s proof has the averaged form: the triangular count has the rank as its <span class="mono">T²/2</span> coefficient.</p>
</section>

<section id="more-s">
  <h2>What else follows</h2>
  <ul class="open">
    <li>E has finitely many rational points exactly when L(E, 1) ≠ 0 ({{curveL_one_ne_zero_iff_finite}}).</li>
    <li>If you find m independent points, L(E, s) vanishes at least m times at 1 ({{card_le_order_unconditional}}).</li>
    <li>Every zero of L(E, s) with positive real part is on the line Re s = 1. This is the Riemann hypothesis for the curve, also OpenAI's theorem ({{curveL_zero_re_eq_one}}).</li>
    <li>There is one constant C such that a curve y² = x³ + Ax + B in smallest form has at most C<sup>1 + r</sup> points with whole-number coordinates, where r is the order of vanishing ({{integralPoints_le_order_bsd}}). This also uses OpenAI's abc and Levent Alpöge's proof.</li>
  </ul>
  <p class="lede"><b>On the tree's own objects.</b> OpenAI's proof is modelled on a surface, a curve times itself, with the graphs of the powers of Frobenius drawn on it. In the tree the intersection numbers of those graphs form a positive table exactly when the trace is within Hasse's and Ramanujan's bound, t² ≤ 4 ({{graphPositive_iff}}). The savings the proof makes at all primes are
  one change of a lattice of index N, balanced when the scale at infinity is 1/N ({{quotInf_balancedInf_iff}}), the same kind of step as on the <a href="shtuka.html">shtuka page</a>.</p>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>Building the second half here.</b> The leading coefficient and the finiteness of the Tate–Shafarevich group Ш are proved by OpenAI; what is missing is the compiled copy. The theorems that use them quote OpenAI's statement word for word, so they are proved; only the build is deferred. On it the L-function gives the order of Ш: the leading coefficient times the torsion squared, over the period, the regulator and the Tamagawa numbers ({{sha_eq}}).
      Two curves with the same L-series have the same rank and the same whole quotient, Ω R |Ш| ∏ c<sub>p</sub> over |T|² ({{sha_from_lseries}}). They need not have the same Ш: the first curve's quotient gives the second's Ш only with the second's own period, regulator, Tamagawa numbers and torsion. With the Cassels–Tate pairing, also named, the order of Ш is a square ({{sha_card_eq_sq}}). The <a href="density.html#sbsd-s">density page</a> reads the same number off the primes.</li>
    <li><b>Other number fields.</b> The theorem is for curves over ℚ.</li>
    <li><b>A way to compute the rank.</b> The theorem says that two numbers agree. It gives no method for finding the points, and no bound on how large they are.</li>
    <li><b>Tunnell's test in full.</b> The missing hypothesis can be put as a formula for the central values of the curves y² = x³ − n²x ({{isCongruent_iff_tunnellCondition_of_genusRatio}}). It is known on paper, from Waldspurger's and Tunnell's work. It is not in Lean.</li>
    <li><b>The proof of the main theorem is not ours.</b> Lean accepts OpenAI's proof from the standard axioms, and this tree compiled all of it. The project's part is what is built on top.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the BSD page (scripts/bsdview.py)
const num = x => x.toLocaleString('en-US'), md = (a, p) => ((a % p) + p) % p, LIM = 5000, PR = (() => { const s = new Uint8Array(LIM + 1), r = []; for (let i = 2; i <= LIM; i++){ if (s[i]) continue; r.push(i); for (let j = i * i; j <= LIM; j += i) s[j] = 1; } return r; })();
// y² + a₃y = x³ + a₂x² + a₄x + a₆; conductor, sign, rank (Cremona's tables)
const CV = [{n: 'y² + y = x³ − x²', c: [-1, 1, 0, 0], N: 11, w: 1, r: 0, k: 's1'}, {n: 'y² + y = x³ − x', c: [0, 1, -1, 0], N: 37, w: -1, r: 1, k: 's2'}, {n: 'y² + y = x³ + x² − 2x', c: [1, 1, -2, 0], N: 389, w: 1, r: 2, k: 's3'}, {n: 'y² + y = x³ − 7x + 6', c: [0, 1, -7, 6], N: 5077, w: -1, r: 3, k: 's4'}];
function trace([a2, a3, a4, a6], p){ if (p === 2){ let c = 1; for (let x = 0; x < 2; x++) for (let y = 0; y < 2; y++) if (md(y * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6), 2) === 0) c++; return 3 - c; } const q = new Uint8Array(p); for (let x = 1; x <= p >> 1; x++) q[x * x % p] = 2; q[0] = 1; let s = 0; for (let x = 0; x < p; x++) s += q[md(((4 * x + 4 * a2) * x + 4 * a4) % p * x + 4 * a6 + a3 * a3, p)]; return p - s; }
CV.forEach(e => { e.a = {}; PR.forEach(p => { e.a[p] = trace(e.c, p); }); });
{ const S = CV.map(e => { let v = 0; const pts = []; PR.forEach((p, i) => { v += Math.log((p + 1 - e.a[p]) / p); if (p >= 11 && (i % 6 === 0 || p < 200)) pts.push([Math.log(p), Math.exp(v), `${e.n}, up to ${p}: ${Math.exp(v).toFixed(2)}`]); }); e.prod = Math.exp(v); return {pts, line: true, r: 0, color: `var(--${e.k})`}; });
  plot($('prod'), {w: 760, h: 330, aria: 'the product of point counts', x: {min: Math.log(11), max: Math.log(5000), log: true, label: 'X', ticks: [11, 30, 100, 300, 1000, 5000].map(Math.log), fmt: v => num(Math.round(Math.exp(v)))}, y: {min: 1, max: 3000, log: true, label: 'product', ticks: [1, 10, 100, 1000]}, series: S});
  $('prodk').innerHTML = CV.map(e => `<span><svg viewBox="0 0 12 12"><rect y="4" width="12" height="4" rx="2" fill="var(--${e.k})"/></svg>rank ${e.r}: ${e.n}</span>`).join(''); }

// L^{(r)}(1)/r! = 2 Σ aₙ/n · G_r(2πn/√N) with G_0(x) = e^{−x}, G_r(x) = 1/(r−1)! ∫₀^∞ e^{−x e^u} u^{r−1} du, once the lower coefficients vanish
function coeffs(e, M){ const A = new Float64Array(M + 1); A[1] = 1; const spf = new Int32Array(M + 1); for (const p of PR){ if (p > M) break; for (let j = p; j <= M; j += p) if (!spf[j]) spf[j] = p; } for (let n = 2; n <= M; n++){ const p = spf[n]; let m = n / p, q = p; while (m % p === 0){ m /= p; q *= p; } A[n] = m > 1 ? A[m] * A[q] : q === p ? e.a[p] : e.a[p] * A[q / p] - (e.N % p === 0 ? 0 : p) * A[q / p / p]; } return A; }
function G(r, x){ if (r === 0) return Math.exp(-x); const n = 1200, h = 7 / n; let s = 0; for (let i = 0; i <= n; i++){ const u = i * h, f = Math.exp(-x * Math.exp(u)) * u ** (r - 1); s += f * (i === 0 || i === n ? 1 : i & 1 ? 4 : 2); } return s * h / 3 / [1, 1, 2][r - 1]; }
{ const lead = []; $('tay').innerHTML = '<tr><th>curve</th><th>rank</th><th>L(1)</th><th>L′(1)</th><th>L″(1)/2</th><th>L‴(1)/6</th></tr>' + CV.map(e => { const M = Math.ceil(38 * Math.sqrt(e.N) / (2 * Math.PI)) + 5, A = coeffs(e, M), cell = r => { if (r > e.r) return '<td class="no"></td>'; if ((r - (e.w === 1 ? 0 : 1)) % 2 !== 0) return '<td class="no">0, sign</td>'; let s = 0; for (let n = 1; n <= M; n++) s += A[n] / n * G(r, 2 * Math.PI * n / Math.sqrt(e.N)); s *= 2; if (r === e.r) lead.push(s); return r === e.r ? `<td><b>${s.toFixed(8)}</b></td>` : `<td class="no">${Math.abs(s) < 1e-12 ? 'below 10⁻¹²' : s.toExponential(1)}</td>`; }; return `<tr><td>${e.n}</td><td>${e.r}</td>${[0, 1, 2, 3].map(cell).join('')}</tr>`; }).join(''); $('tay').dataset.lead = lead.map(x => x.toFixed(8)).join(','); }

// multiples of (0, 0) on y² + y = x³ − x, exactly, on Y² = X³ − 16X + 16 with X = 4x (the Lean's height is for curves of this form)
const bg = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; }, fr = (n, d) => { if (d < 0n){ n = -n; d = -d; } const g = bg(n, d) || 1n; return [n / g, d / g]; };
const fs = (a, b) => fr(a[0] * b[1] - b[0] * a[1], a[1] * b[1]), fm = (a, b) => fr(a[0] * b[0], a[1] * b[1]), fd = (a, b) => fr(a[0] * b[1], a[1] * b[0]);
function addP(P, Q){ const [x1, y1] = P, [x2, y2] = Q, same = x1[0] === x2[0] && x1[1] === x2[1]; const l = same ? fd(fs(fm([3n, 1n], fm(x1, x1)), [16n, 1n]), fm([2n, 1n], y1)) : fd(fs(y2, y1), fs(x2, x1)); const x = fs(fs(fm(l, l), x1), x2); return [x, fs(fm(l, fs(x1, x)), y1)]; }
const blog = n => { const s = (n < 0n ? -n : n).toString(); return n === 0n ? -Infinity : Math.log(+('0.' + s.slice(0, 17))) + s.length * Math.LN10; }, hgt = x => Math.max(blog(x[0]), blog(x[1]), 0);
{ const P = [[0n, 1n], [4n, 1n]], M = [null, P]; for (let n = 2; n <= 40; n++) M.push(addP(M[n - 1], P)); let D = P; for (let i = 0; i < 7; i++) D = addP(D, D); const px = Q => fd(Q[0], [4n, 1n]), hc = hgt(px(D)) / 128 ** 2, xs = q => { const [n, d] = fd(q, [4n, 1n]); return d === 1n ? String(n) : n + '/' + d; };
  $('mult').innerHTML = '<tr><th>n</th><th>x-coordinate of nP</th><th>digits</th></tr>' + [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 15, 20, 25, 30].map(n => { const t = xs(M[n][0]); return `<tr><td>${n}</td><td>${t}</td><td>${t.replace(/[^0-9]/g, '').length}</td></tr>`; }).join('');
  plot($('hplot'), {aria: 'height of nP against n squared', x: {min: 0, max: 1600, label: 'n²'}, y: {min: 0, max: Math.ceil(hc * 1600 / 10) * 10 + 5, label: 'logarithmic size of x(nP)'}, series: [{pts: [[0, 0], [1600, hc * 1600]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: M.slice(1).map((Q, i) => [(i + 1) ** 2, hgt(px(Q)), `n = ${i + 1}: ${hgt(px(Q)).toFixed(2)}`]), r: 3.2, color: 'var(--s1)'}]});
  $('hcap').textContent = `The slope of the dashed line is the canonical height, about ${hc.toFixed(4)}, read off 128P`; $('hplot').dataset.h = hc; }

// ---- congruent numbers
const isP = n => { if (n < 2) return false; for (let i = 2; i * i <= n; i++) if (n % i === 0) return false; return true; }, sqf = n => { for (let i = 2; i * i <= n; i++) while (n % (i * i) === 0) n /= i * i; return n; };
function count(m, t, c){ let r = 0; for (let z = 0; c * z * z <= m; z++) for (let y = 0; t * y * y + c * z * z <= m; y++){ const s = m - t * y * y - c * z * z, x = Math.round(Math.sqrt(s)); if (x * x === s) r += (x ? 2 : 1) * (y ? 2 : 1) * (z ? 2 : 1); } return r; }
function family(n){ const m = n % 8; if (m === 5 || m === 6 || m === 7) return [1, `${n} leaves remainder ${m} when divided by 8`]; if (n === 1) return [-1, 'Fermat']; if (n === 2) return [-1, 'by Fermat’s descent']; if (isP(n) && m === 3) return [-1, `${n} is a prime with remainder 3`]; if (n % 2 === 0 && isP(n / 2) && n / 2 % 8 === 5) return [-1, `${n} is twice a prime with remainder 5`];
  for (let p = 3; p * p <= n; p++) if (n % p === 0){ const q = n / p; if (q !== p && isP(p) && isP(q) && p % 8 === 3 && q % 8 === 3) return [-1, `${n} = ${p} · ${q}, two primes with remainder 3`]; break; } return [0, '']; }
function triangle(n){ for (let m = 2; m <= 1400; m++) for (let k = 1 + (m & 1 ? 1 : 0); k < m; k += 2){ let a = m * k; const b = (m - k) * (m + k), g = a * b; if (g % n) continue; const s = Math.round(Math.sqrt(g / n)); if (s * s * n === g && gc(m, k) === 1) return [m * m - k * k, 2 * m * k, m * m + k * k, s, m, k]; } return null; }
const gc = (a, b) => b ? gc(b, a % b) : a, fq = (a, b) => { const g = gc(a, b); return b / g === 1 ? String(a / g) : a / g + '/' + b / g; };
function drawCong(){ const n0 = Math.min(100000, Math.max(1, Math.round(+$('cn').value) || 1)), n = sqf(n0), [f, why] = family(n), odd = n % 2, m = odd ? n : n / 2, t = odd ? 2 : 4, a = count(m, t, 8), b = count(m, t, 32), T = triangle(n), tun = a === 2 * b; let k = Math.round(Math.sqrt(n0 / n));
  $('congf').dataset.s = JSON.stringify({n, f, tun, T});
  const verdict = f === 1 ? '<b style="color:var(--sealed)">congruent, proved</b>' : f === -1 ? '<b style="color:var(--open)">not congruent, proved</b>' : T ? '<b style="color:var(--sealed)">congruent: here is a triangle</b>' : `<b>${tun ? 'congruent' : 'not congruent'}, by Tunnell’s test, which rests on a hypothesis in the tree</b>`;
  $('congf').innerHTML = `<div class="kv"><span>area</span><b>${num(n0)}${n0 !== n ? `, which is ${n} · ${k}²: the same question as ${n}` : ''}</b><span>answer</span>${verdict}<span>reason</span><b>${f ? why : T ? 'the triangle' : 'two counts of points'}</b><span>curve</span><b>y² = x³ − ${num(n * n)}x</b><span>Tunnell’s test</span><b>#{x² + ${t}y² + 8z² = ${m}} = ${a}, #{x² + ${t}y² + 32z² = ${m}} = ${b}: ${tun ? 'first is twice second, so congruent' : 'first is not twice second, so not congruent'}</b><span>triangle</span><b>${T ? `${fq(T[0] * k, T[3])}, ${fq(T[1] * k, T[3])}, ${fq(T[2] * k, T[3])}` : f === -1 || (!f && !tun) ? 'none' : 'none in the range searched here. The proof says that one exists, not how large it is'}</b></div>${n === 157 ? '<p class="note" style="margin:10px 0 0">For 157 Don Zagier found the simplest triangle. Its hypotenuse is a fraction with more than 40 digits above and below the line.</p>' : ''}`;
  if (!T){ $('tri').innerHTML = `<svg viewBox="0 0 420 240" role="img" aria-label="no triangle"><text x="210" y="124" text-anchor="middle" font-size="14" fill="var(--muted)">no triangle to draw</text></svg>`; return; }
  const [p, q, h, s] = T, A = p * k / s, B = q * k / s, sc = Math.min(300 / Math.max(A, B), 170 / Math.min(A, B)), wA = Math.max(A, B) * sc, hB = Math.min(A, B) * sc, L = A >= B ? [p, q] : [q, p], x0 = 60, y0 = 205; $('tri').innerHTML = `<svg viewBox="0 0 420 240" role="img" aria-label="a right triangle of area ${n0}"><path d="M${x0},${y0}h${wA}l${-wA},${-hB}Z" fill="var(--s1)" fill-opacity=".14" stroke="var(--s1)" stroke-width="2"/><path d="M${x0},${y0 - 12}h12v12" fill="none" stroke="var(--s1)"/><text x="${x0 + wA / 2}" y="${y0 + 22}" text-anchor="middle" font-size="14" fill="var(--ink)">${fq(L[0] * k, s)}</text><text x="${x0 - 8}" y="${y0 - hB / 2}" text-anchor="end" font-size="14" fill="var(--ink)">${fq(L[1] * k, s)}</text><text x="${x0 + wA / 2 + 12}" y="${y0 - hB / 2 - 8}" font-size="14" fill="var(--ink)">${fq(h * k, s)}</text><text x="${x0 + wA * .27}" y="${y0 - hB * .22}" text-anchor="middle" font-size="13" fill="var(--muted)">area ${n0}</text></svg>`; }
$('cn').addEventListener('input', drawCong); document.querySelectorAll('[data-n]').forEach(b => b.addEventListener('click', () => { $('cn').value = b.dataset.n; drawCong(); }));
drawCong();
'''


def main():
    need(CN + 'Triangle.lean', 'def IsCongruent (n : ℚ) : Prop :=')
    need(CN + 'SixModEight.lean', '(hsq : Squarefree n) (h : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) : IsCongruent n')
    need(CN + 'Genocchi.lean', '(hp8 : p % 8 = 3) : ¬ IsCongruent p', '(hp8 : p % 8 = 5) : ¬ IsCongruent (2 * p)', '(hp8 : p % 8 = 3) (hq8 : q % 8 = 3) (hpq : p ≠ q)')
    need(CN + 'Two.lean', 'theorem not_isCongruent_two : ¬ IsCongruent 2')
    need(W + 'Dec19/MordellWeil/HeightDoor.lean', 'Tendsto (fun m : ℕ => ((2 ^ m) • P).naiveHeight / 4 ^ m) atTop (𝓝 (canon P))')
    code = {'__CONT__': N.block(RE, 'def HasMeromorphicContinuation'), '__WEAK__': N.block(RE, 'def WeakBSD'), '__THM__': N.statement(W + 'Dec24/DensityFunctional/WeakBSDProof.lean', 'theorem weakBSD_rat')}
    N.build('bsd', 'Birch and Swinnerton-Dyer', CITED, BODY, SCRIPT, [('def-s', 'The statement'), ('four-s', 'Four curves'), ('height-s', 'Heights'), ('cong-s', 'Triangles'), ('centre-s', 'At the centre'), ('more-s', 'What follows'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
