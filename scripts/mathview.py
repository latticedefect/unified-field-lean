#!/usr/bin/env python3
"""scripts/mathview.py — write dag/viewer/math.html: How the Riemann hypothesis was proved, told as one story.

Tom 2026-12-29: "tell a story", "keep going". The product formula as two books that balance; Erdős's binomial coefficient, which notices a surplus of primes only above 40
per cent; the surplus of one part in √x that a zero off the line would make; the four theorems of OpenAI's comparison (Vendor/Whole/Dec12/OpenaiErh/ERHUnder.lean, read with
Ports/OpenaiErh/OAI/NumberTheory/ExtendedRiemannHypothesis/{Comparison, Activation/Statement, Primes/Scale}.lean); the price of a letter known at several places, which the
two proofs share; the project's own road; and what the theorem says in other words. Until 30 December 2026 the page followed the project's own reduction level by level; it
is kept, as it was, on dag/viewer/mathbench.html (scripts/mathbenchview.py).

Everything drawn is computed in the browser. The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py; `--axioms` rewrites
dag/viewer/math.axioms.out. Run from the repo root with /usr/bin/python3 (standard library only)."""
import notepage as N

T = 'Theorems/Thm_RH_'
CITED = [
    ('Dec12/OpenaiErh/OneSitePrice', ['total_drop_le']), ('Dec24/RankCircuitsRH/VonKochConverse', ['psiBound']),
    ('Dec12/OpenaiErh/ERHUnder', ['primeTarget', 'hasDigitPrimes', 'arithmeticBound', 'gainLowerBound', 'criticalLine_of_inputs']),
    ('Dec12/OpenaiErh/ERHNodes', ['dedekindZeta_criticalLine']), (T + 'riemann_hypothesis', ['riemann_hypothesis']),
    ('Dec24/AlpogePortErh/PortErh', ['erh']), (T + 'generalized_riemann_hypothesis', ['generalized_riemann_hypothesis']),
    ('Dec25/PictureJoins/PlaneWidth', ['width_eq_w844658', 'w830936_shared_eq_label_cost']),
    (T + 'Stitch_riemannHypothesis_of_widen_core', ['riemannHypothesis_of_widen_core']), (T + 'Stitch_TransferStep_widen_core_two', ['widen_core_two']), (T + 'Stitch_TransferStep_widen_core_ge_three', ['widen_core_ge_three']),
    ('Dec24/PrimeErrors/MertensSqrt', ['mertensSqrt']), ('Dec24/JensenHyperbolic/Polya', ['jensen_hyperbolic']), ('Nov07/KerrComplexTime', ['rh_iff_resonances_inner_horizon']),
    (T + 'LineCount_riemannHypothesis_iff_count', ['riemannHypothesis_iff_count']), (T + 'DimensionCollapse_rh_iff_d4Lines', ['rh_iff_d4Lines']), (T + 'Thesis_PhotonFree_photonFree_iff_rh', ['photonFree_iff_rh'])]

BODY = N.STORY + r'''
<section class="story" id="books">
  <h2>Two books that must balance</h2>
  <p>Take a whole number and keep two books about it. In the first you write how large it is. In the second you write which primes divide it, and how often. The two books always balance. The logarithm of the number is the sum of the logarithms of its primes, and if you look at only some of the primes, their sum is never more ({{total_drop_le}}).</p>
  <p>That sounds like nothing. But it can tell you something about primes. In 1932 Paul Erdős, who was nineteen, looked at the number of ways to choose n things out of 2n. Every prime between n and 2n divides that number. And the number is smaller than 4<sup>n</sup>. So there cannot be too many primes between n and 2n. They would have to divide a number that is not large enough for them all.</p>
  <p>The proof of the Riemann hypothesis has the same shape.</p>
</section>
<div class="fig"><div class="controls"><label>n = <b id="nv"></b></label> <input id="nn" type="range" min="10" max="2000" step="10" value="500" aria-label="n"> <label>pretend there are <b id="pv"></b> more primes between n and 2n</label> <input id="pp" type="range" min="0" max="80" value="0" aria-label="surplus of primes in per cent"></div>
<div class="chart"><h4 id="hbook"></h4><div class="cap">Above: how large the number is. Below: its primes. Blue: those between n and 2n. Grey: the smaller ones</div><div id="c-book"></div></div><p class="note" id="booksay" style="margin:10px 0 0"></p></div>

<section class="story" id="small">
  <h2>How small a surplus?</h2>
  <p>As a balance this number is coarse. It notices a surplus only if there are about 40 per cent too many primes. A zero off the line would be much quieter than that.</p>
  <p>How quiet? If all the zeros are on the line, the primes up to x are where they should be up to about one part in √x ({{psiBound}}). A zero at the distance δ from the line would push them out of place by one part in x<sup>½−δ</sup>, which is more. It would do so again and again, at larger and larger x, without end. So what you need is a balance that notices a surplus of just over one part in √x. This is where the ½ in the Riemann hypothesis comes from.</p>
</section>
<div class="fig"><div class="chart"><h4>How far the primes up to x are out of place</h4><div class="cap">Blue: the true primes, counted by their logarithms, as a part of x. Line: one part in √x. Dashed: what a zero at the distance δ would do. Both axes go up in powers of ten</div><div id="c-err"></div><div class="controls" style="margin:8px 0 0"><label>δ = <b id="dv"></b></label> <input id="dd" type="range" min="2" max="45" value="20" aria-label="distance of a zero from the line"></div></div></div>

<section class="story" id="fine">
  <h2>The finer balance</h2>
  <p>OpenAI’s proof builds one. It was published on 12 December 2026, with its Lean files, and we have compiled it here. It is a proof by contradiction, and four theorems carry it.</p>
  <p>Suppose there were a zero off the line, for ζ or for one of its relatives, the functions that belong to larger fields of numbers. Then in some such field the primes of one kind would be too many, at scales as large as you like ({{primeTarget}}).</p>
  <p>Next, write numbers with digits, in the base of a prime q, which may be as large as you want ({{hasDigitPrimes}}). Lay the digits out at points of a plane, and put a price on carrying them from place to place. With this price every arrangement of whole numbers has two books, as before. An arrangement of the size m works with primes of about the size m². Among these a surplus of a little more than one part in m, taken m times, is more than the books can hide. So if there were a surplus, no arrangement could make more than a fixed profit in each of its lanes ({{arithmeticBound}}).</p>
  <p>And yet there are arrangements that make as much profit as you like, whatever the primes may do ({{gainLowerBound}}).</p>
  <p>Both cannot be true. So there is no surplus, and no zero off the line ({{criticalLine_of_inputs}}). That holds for every field of numbers ({{dedekindZeta_criticalLine}}), and for the ordinary numbers it is the Riemann hypothesis ({{riemann_hypothesis}}).</p>
</section>

<section class="story" id="price">
  <h2>What a letter costs</h2>
  <p>The price is the heart of it, and one part of it can be drawn. Suppose the same letter has to be known at several places in the plane. What does that cost? Put a rubber band round the places. The cost is half its length, times the logarithm of the number of letters in the alphabet. For two places that is simply the distance between them.</p>
  <p>There is a second proof, by Levent Alpöge. It came out in November 2026, and the people who look after Lean and its library examined it and found it correct. It proves the hypothesis for all fields of numbers too ({{erh}}), and out of it others have made a shorter one for Dirichlet’s functions ({{generalized_riemann_hypothesis}}). It is a different proof, with other tools. But when we put the two side by side, they turned out to charge the same price. One defines it as an average over random directions, the other as half the length of the rubber band. These are one number ({{width_eq_w844658}}, {{w830936_shared_eq_label_cost}}).</p>
</section>
<div class="fig two"><div class="chart"><h4>The rubber band</h4><div class="cap">Drag the places. Orange: the band around them</div><div id="c-band" style="cursor:grab;touch-action:none"></div></div><div class="card"><div class="kv" id="bkv"></div><p class="note" style="margin:12px 0 0">The average is over 100 000 directions with random strength, spread evenly, as the first proof has it: √(2π) times the mean of the largest reach.</p></div></div>

<section class="story" id="road">
  <h2>Our own road</h2>
  <p>Before December this project was on a road of its own. It began with <a href="zeros.html">Weil’s number</a>, which must not be negative for any sound. Take the sounds by their length. We proved that it is enough to go from each whole number n to the next. If the number is not negative for sounds of length log n, show that the first n primes and powers do no harm to sounds that are a little longer, and the Riemann hypothesis follows ({{riemannHypothesis_of_widen_core}}). For n = 2 we proved that step ({{widen_core_two}}). From 3 on we did not. It is true because the hypothesis is true, and it was closed on 13 December by the proof above ({{widen_core_ge_three}}).</p>
  <p>The road was not for nothing. On it we had found the Riemann hypothesis in 86 other forms, each of them proved to be the same as the first. On the day the first was proved, all of them were.</p>
</section>

<section class="story" id="says">
  <h2>What it says</h2>
  <p>Here are some of them. They do not look like one theorem.</p>
  <p>Toss a coin for each number that no square divides. Heads if it has an even number of primes, tails if it has an odd number. Heads less tails stays about as small as it would for an honest coin ({{mertensSqrt}}).</p>
  <p>The echoes of the table with three mirrors all lie on the inner horizon of a spinning hole ({{rh_iff_resonances_inner_horizon}}). The points of ℤ⁴ have a function whose zeros keep to two lines ({{rh_iff_d4Lines}}), as told on <a href="levels.html">One motion</a>. Two counts of zeros agree at every height ({{riemannHypothesis_iff_count}}). Weil’s number is never negative ({{photonFree_iff_rh}}). And a certain endless list of polynomials, which Pólya and Jensen wrote down from ζ about a hundred years ago, has only real roots ({{jensen_hyperbolic}}).</p>
</section>
<div class="fig"><div class="chart"><h4>Heads less tails, up to 100 000</h4><div class="cap">Blue: the primes’ coin. Line: √x above and below</div><div id="c-coin"></div></div></div>

<section class="story" id="open-s">
  <h2>What is proved, and what is our way of speaking</h2>
  <p class="not"><b>Proved</b> in Lean, and compiled here. The Riemann hypothesis, as it stands in Lean’s own library, on the three standard axioms. The four theorems of OpenAI’s proof, and that they give it for every field of numbers. Alpöge’s theorem for every field of numbers, and the one for Dirichlet’s functions. That the two prices charge the same. Our reduction to one step from n to n + 1. The other forms named above.</p>
  <p class="not"><b>Computed</b> in this page. The books of the number of ways to choose n out of 2n, the primes up to ten million, the coin, and the rubber band. The dashed line in the second picture is only the size of the effect. It leaves out a factor that depends on the height of the zero.</p>
  <p class="not"><b>Known, and not proved here.</b> That the limit for Erdős’s number comes down to 2 log 2 − 1 as n grows, which is 38.6 per cent. This is the prime number theorem.</p>
  <p class="not"><b>Our way of speaking.</b> Books, balance, price, profit and lanes. The price, the gain and the lanes are words of the proof itself. What we tell of it is the plan. The work is in the third and fourth theorem, and in how such a price can exist at all. We have read their statements and the parts of the proof that carry them, and the computer has checked the rest.</p>
  <details class="card"><summary>Whose proofs these are</summary><p class="note">The theorem in our library with no hypothesis left rests on OpenAI’s proof (openai/math). Alpöge’s proof is here in the edition that was published with Andrew Sutherland’s report. The proof for Dirichlet’s functions is grh-compact, a rewriting of it. Each is compiled here with our version of Lean. What had to be changed for that is marked in the files.</p></details>
  <details class="card"><summary>Our road, level by level</summary><p class="note">Until 30 December 2026 this page followed our own reduction down to the last step, with a ladder of all levels and an explorer for the sounds. It is kept as <a href="mathbench.html">Our road, level by level</a>.</p></details>
  <details class="card"><summary>The theorems on this page</summary><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + r'''
// ---- the number of ways to choose n out of 2n, and its primes
const LIM = 1e7, SV = new Uint8Array(LIM + 1); for (let i = 2; i * i <= LIM; i++) if (!SV[i]) for (let j = i * i; j <= LIM; j += i) SV[j] = 1; const PRM = []; for (let i = 2; i <= 4000; i++) if (!SV[i]) PRM.push(i);
let NN = 500, SU = 0; const books = n => { let size = 0; for (let k = 1; k <= n; k++) size += Math.log((n + k) / k); let top = 0, low = 0, cnt = 0; for (const p of PRM){ if (p > 2 * n) break; let v = 0; for (let q = p; q <= 2 * n; q *= p) v += Math.floor(2 * n / q) - 2 * Math.floor(n / q); if (p > n){ top += v * Math.log(p); cnt++; if (v !== 1) throw 'v'; } else low += v * Math.log(p); } return {size, top, low, cnt}; };
function drawBook(){ const b = books(NN), t = b.top * (1 + SU / 100), W = 760, H = 168, m = Math.max(NN * Math.log(4), t), X = v => 14 + v / m * (W - 28), bal = t <= b.size + 1e-9, rest = bal ? b.size - t : 0; $('nv').textContent = NN; $('pv').textContent = SU + '%'; $('hbook').textContent = `The number of ways to choose ${NN} out of ${2 * NN}`; let s = `<rect x="${X(0)}" y="26" width="${X(b.size) - X(0)}" height="38" rx="3" fill="var(--ink)" fill-opacity=".22" stroke="var(--ink)"/>` + txt(X(0) + 10, 50, `size: e to the power ${num(b.size, 1)}`, 'font-weight="700" fill="var(--ink)"') + `<line x1="${X(NN * Math.log(4))}" x2="${X(NN * Math.log(4))}" y1="18" y2="72" stroke="var(--muted)" stroke-dasharray="4 3"/>` + txt(X(NN * Math.log(4)), 14, '4ⁿ', 'text-anchor="end"');
  s += `<rect x="${X(0)}" y="84" width="${X(Math.min(t, b.size)) - X(0)}" height="38" rx="3" fill="var(--s1)"/>`; if (bal) s += `<rect x="${X(t)}" y="84" width="${X(b.size) - X(t)}" height="38" rx="3" fill="var(--muted)" fill-opacity=".55"/>`; else s += `<rect x="${X(b.size)}" y="84" width="${X(t) - X(b.size)}" height="38" rx="3" fill="var(--s2)"/>`; s += `<text x="${X(0) + 10}" y="108" font-size="12" font-weight="700" fill="#fff">primes between ${NN} and ${2 * NN}: ${num(t, 1)}</text>`; if (bal && X(b.size) - X(t) > 90) s += txt(X(t) + 10, 108, `smaller primes: ${num(rest, 1)}`, 'font-weight="700" fill="var(--ink)"'); s += `<line x1="${X(b.size)}" x2="${X(b.size)}" y1="20" y2="140" stroke="var(--ink)" stroke-width="1.6"/>`; svg('c-book', W, H, 'the two books of the binomial coefficient', s);
  const lim = (b.size / b.top - 1) * 100; $('booksay').innerHTML = SU === 0 ? `There are ${b.cnt} primes between ${NN} and ${2 * NN}, and each divides the number once. The books balance exactly.` : bal ? `With ${SU}% more such primes the books could still balance, if the smaller primes gave way. They can hide up to ${num(lim, 1)}%.` : `This cannot be. With ${SU}% more, the primes between ${NN} and ${2 * NN} would be worth more than the whole number. The limit is ${num(lim, 1)}%.`; $('c-book').dataset.ok = Math.abs(b.size - b.top - b.low) < 1e-6; }
$('nn').addEventListener('input', () => { NN = +$('nn').value; drawBook(); }); $('pp').addEventListener('input', () => { SU = +$('pp').value; drawBook(); }); drawBook();

// ---- ψ(x) − x as a part of x, the largest in each step of the logarithm, up to ten million
const ERR = (() => { const o = [], st = 220; let psi = 0, k = 0, mx = 0, at = 100, worst = 0; const pw = []; for (let p = 2; p * p <= LIM; p++) if (!SV[p]) for (let q = p * p; q <= LIM; q *= p) pw.push([q, Math.log(p)]); pw.sort((a, b) => a[0] - b[0]); let i = 0; const edge = j => 100 * 10 ** (5 * j / st); let j = 1; for (let n = 2; n <= LIM; n++){ if (!SV[n]) psi += Math.log(n); while (i < pw.length && pw[i][0] === n) psi += pw[i++][1]; if (n < 100) continue; const e = Math.max(Math.abs(psi - n), Math.abs(psi - n - 1)); worst = Math.max(worst, e / Math.sqrt(n)); if (e / n > mx){ mx = e / n; at = n; } if (n >= edge(j)){ o.push([Math.log10(edge(j - .5)), Math.log10(mx)]); mx = 0; j++; } } return {o, worst}; })();
let DD = .2; function drawErr(){ const W = 760, H = 320, X = v => 54 + (v - 2) / 5 * (W - 70), Y = v => 14 + (0 - v) / 4.4 * (H - 48); let s = ''; for (let v = 0; v >= -4; v--) s += `<line x1="54" x2="${W - 16}" y1="${Y(v)}" y2="${Y(v)}" stroke="var(--line)"/>` + txt(48, Y(v) + 4, v ? `10<tspan dy="-5" font-size="9">−${-v}</tspan>` : '1', 'text-anchor="end"'); for (let v = 2; v <= 7; v++) s += txt(X(v), H - 8, `10<tspan dy="-5" font-size="9">${v}</tspan>`, 'text-anchor="middle"'); s += `<path d="${line(ERR.o, X, Y)}" fill="none" stroke="var(--s1)" stroke-width="1.8"/><line x1="${X(2)}" y1="${Y(-1)}" x2="${X(7)}" y2="${Y(-3.5)}" stroke="var(--ink)" stroke-width="2"/><line x1="${X(2)}" y1="${Y(-2 * (.5 - DD))}" x2="${X(7)}" y2="${Y(-7 * (.5 - DD))}" stroke="var(--s2)" stroke-width="2" stroke-dasharray="6 4"/>` + txt(X(5.1), Y(-5.1 * .5) - 14, 'one part in √x', 'font-weight="700"') + txt(X(3.1), Y(-3.1 * (.5 - DD)) - 14, `a zero at ½ + ${num(DD)}`, 'font-weight="700"'); $('dv').textContent = num(DD); svg('c-err', W, H, 'the error in the count of primes against x', s); $('c-err').dataset.ok = ERR.worst < 1 && ERR.o.length > 200; }
$('dd').addEventListener('input', () => { DD = +$('dd').value / 100; drawErr(); }); drawErr();

// ---- the rubber band: half the length of the hull, against √(2π) times the mean of max ⟨g, y⟩ for a standard Gaussian g
let PT = [[.18, .3], [.42, .78], [.66, .2], [.83, .62], [.5, .5]]; const hull = P => { const Q = P.slice().sort((a, b) => a[0] - b[0] || a[1] - b[1]), cr = (o, a, b) => (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]), half = L => { const h = []; for (const p of L){ while (h.length > 1 && cr(h[h.length - 2], h[h.length - 1], p) <= 0) h.pop(); h.push(p); } h.pop(); return h; }; return half(Q).concat(half(Q.slice().reverse())); };
const lenOf = h => h.reduce((s, p, i) => { const q = h[(i + 1) % h.length]; return s + Math.hypot(p[0] - q[0], p[1] - q[1]); }, 0), mean = P => { let s = 0; const A = 400, R = 250; for (let i = 0; i < A; i++){ const t = 2 * Math.PI * (i + .5) / A, m = Math.max(...P.map(p => p[0] * Math.cos(t) + p[1] * Math.sin(t))); for (let j = 0; j < R; j++) s += Math.sqrt(-2 * Math.log((j + .5) / R)) * m; } return Math.sqrt(2 * Math.PI) * s / A / R; };
function drawBand(){ const W = 460, H = 330, X = p => [20 + p[0] * (W - 40), H - 20 - p[1] * (H - 40)], k = (W - 40), U = PT.map(p => [p[0] * 10, p[1] * 10 * (H - 40) / k]), h = hull(PT); let s = `<path d="M${h.map(p => X(p).map(v => v.toFixed(1)).join(',')).join('L')}Z" fill="var(--s2)" fill-opacity=".1" stroke="var(--s2)" stroke-width="3" stroke-linejoin="round"/>`; PT.forEach((p, i) => { s += `<circle data-i="${i}" cx="${X(p)[0]}" cy="${X(p)[1]}" r="10" fill="var(--s1)" stroke="var(--panel)" stroke-width="2"/>`; }); svg('c-band', W, H, 'five places with a rubber band around them', s); const a = lenOf(hull(U)) / 2, b = mean(U); kv('bkv', [['half the length of the band', num(a, 3)], ['the average over directions', num(b, 3)], ['cost of one letter out of 2', num(a * Math.log(2), 3)], ['cost of one letter out of 26', num(a * Math.log(26), 3)]]); $('c-band').dataset.ok = Math.abs(a - b) < .02 * a; }
{ let g = null; const e = $('c-band'), at = v => { const b = e.querySelector('svg').getBoundingClientRect(); return [Math.max(0, Math.min(1, ((v.clientX - b.left) / b.width * 460 - 20) / 420)), Math.max(0, Math.min(1, (310 - (v.clientY - b.top) / b.height * 330) / 290))]; }; e.addEventListener('pointerdown', v => { const p = at(v); let k = 0; PT.forEach((q, i) => { if (Math.hypot(q[0] - p[0], q[1] - p[1]) < Math.hypot(PT[k][0] - p[0], PT[k][1] - p[1])) k = i; }); if (Math.hypot(PT[k][0] - p[0], PT[k][1] - p[1]) < .09){ g = k; e.setPointerCapture(v.pointerId); } }); e.addEventListener('pointermove', v => { if (g !== null){ PT[g] = at(v); drawBand(); } }); e.addEventListener('pointerup', () => { g = null; }); } drawBand();

// ---- the coin: μ(n) by a sieve, and its running sum
{ const M = 100000, mu = new Int8Array(M + 1).fill(1), sv = new Uint8Array(M + 1); for (let p = 2; p <= M; p++) if (!sv[p]) { for (let j = p; j <= M; j += p){ sv[j] = 1; mu[j] = -mu[j]; } for (let j = p * p; j <= M; j += p * p) mu[j] = 0; } let s = 0, ok = true; const p = []; for (let n = 1; n <= M; n++){ s += mu[n]; if (n > 1 && Math.abs(s) >= Math.sqrt(n)) ok = false; if (n % 50 === 0) p.push([n, s]); if (n === 10000 && s !== -23) ok = false; } const W = 760, H = 270, X = v => 44 + v / M * (W - 58), Y = v => H / 2 - 8 - v / 330 * (H / 2 - 22), up = [], dn = []; for (let n = 0; n <= M; n += 500){ up.push([n, Math.sqrt(n)]); dn.push([n, -Math.sqrt(n)]); } let t = `<line x1="44" x2="${W - 14}" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--line)"/>`; [-300, 0, 300].forEach(v => { t += txt(38, Y(v) + 4, num(v), 'text-anchor="end"'); }); [0, 25000, 50000, 75000, 100000].forEach(v => { t += txt(X(v), H - 6, v, v === M ? 'text-anchor="end"' : 'text-anchor="middle"'); }); svg('c-coin', W, H, 'heads less tails against x', t + `<path d="${line(up, X, Y)}" fill="none" stroke="var(--muted)" stroke-width="1.6"/><path d="${line(dn, X, Y)}" fill="none" stroke="var(--muted)" stroke-width="1.6"/><path d="${line(p, X, Y)}" fill="none" stroke="var(--s1)" stroke-width="1.5"/>`); $('c-coin').dataset.ok = ok && s === -48; }
'''

if __name__ == '__main__':
    N.build('math', 'How it was proved', CITED, BODY, SCRIPT,
            [('books', 'Two books'), ('small', 'How small'), ('fine', 'The finer balance'), ('price', 'The price'), ('road', 'Our road'), ('says', 'What it says'), ('open-s', 'What is proved')], {})
