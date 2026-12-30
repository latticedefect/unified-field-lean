#!/usr/bin/env python3
"""scripts/levelsview.py — write dag/viewer/levels.html: One motion, told as one story.

Tom 2026-11-18: "I think it actually transforms from D2 - D36 in one smooth motion and that creates the wick rotation and the swaps"; 2026-12-29: "tell a story",
"keep going". The number of squares D is a knob: the counts r_D(n) are polynomials in D, they multiply exactly at D = 1, 2, 4, 8, Riemann's mirror s ↦ D/2 − s stays at
every setting, and the zeros of Λ_D leave the mirror line in pairs and come to Riemann's numbers at D = 2, 4 and 8. Until that day the page was a slider with all its
instruments; they are kept, as they were, on dag/viewer/bench.html (scripts/benchview.py).

Everything drawn is computed in the browser: r_D(n) from θ^D by the recurrence of a power of a series, Λ_D by Gauss–Legendre on the ray arg v = 1.05 (where nothing
cancels, so the zeros are right to about nine digits up to height 30), the zeros off the line followed by Newton's method, and the number of all zeros by the turning of
Λ_D round the box. The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py; `--axioms` rewrites dag/viewer/levels.axioms.out.
Run from the repo root with /usr/bin/python3 (standard library only)."""
import notepage as N

T = 'Theorems/Thm_RH_'
CITED = [
    ('Dec30/HermiteJoin/MellinBridge', ['e8_spectrum', 'twinZ_e8_mellin_zeta']),
    (T + 'DLadder_Low_two_squares_count', ['two_squares_count']), (T + 'DLadder_Four_jacobi_four_squares', ['jacobi_four_squares']), (T + 'DLadder_rE8_eq', ['rE8_eq']), ('Vendor/Nov01/Octavians', ['normSq_mul_vendored']),
    (T + 'DLadder_Z2_inversion', ['Z2_inversion']), (T + 'DLadder_Z4_inversion', ['Z4_inversion']), (T + 'FoldOrbits_rungRefl_invol', ['rungRefl_invol']), (T + 'FoldOrbits_rungRefl_fixed_iff', ['rungRefl_fixed_iff']),
    (T + 'DLadder_Low_ZZ2_eq_zeta', ['ZZ2_eq_zeta']), ('Dec24/FieldLines/GaussianLines', ['d2Lines']), (T + 'DLadder_Four_ZZ4_eq_zeta', ['ZZ4_eq_zeta']),
    (T + 'DLadder_Four_mellin_P4reg_eq_zero_iff_zeta', ['mellin_P4reg_eq_zero_iff_zeta']), (T + 'DLadder_Four_re_eq_two_of_four_cpow', ['re_eq_two_of_four_cpow']), (T + 'DLadder_ZE8_eq_zeta', ['ZE8_eq_zeta']),
    ('Nov07/KerrComplexTime', ['foldKerr_horizons', 'ergo_touch', 'foldKerr_corner']),
    (T + 'DimensionCollapse_rh_iff_d4Lines', ['rh_iff_d4Lines']), (T + 'DimensionCollapse_rh_iff_e8Lines', ['rh_iff_e8Lines']), (T + 'riemann_hypothesis', ['riemann_hypothesis']),
    ('Dec19/SelbergCounterexample/SelbergZerosFull', ['expanded']), ('Dec25/InputJoins/RestD2', ['epstein_sixteen']), ('Nov17/LeechLock', ['leech_identity'])]

BODY = N.STORY + r'''
<style>#bar{display:flex;flex-wrap:wrap;gap:6px 14px;align-items:center} #bar input{flex:1;min-width:180px} #bar .v{min-width:44px;display:inline-block}</style>
<div id="bar"><span>the number of squares D = <b class="v" id="bd"></b></span><input id="kd" type="range" min="100" max="1000" step="1" value="400" aria-label="the number of squares D"><span id="stops"></span><button class="btn sm" id="play">play</button></div>
<section class="story" id="knob">
  <h2>Two and a half squares</h2>
  <p>In how many ways is 5 a sum of two squares? It is 1 + 4 and 4 + 1, and each number can also be taken with a minus sign. That makes eight. With three squares there are 24 ways, and with four squares 48.</p>
  <p>You would expect a table with a row for one square, a row for two, and nothing in between. But look at how the rows are made. With D squares there are 2D ways to make 1. There are 2D(D − 1) ways to make 2, and 4D(D − 1)(D − 2)/3 ways to make 3. For every number there is a formula like these, and a formula does not mind if D is not whole. Nobody can say what two and a half squares are. Their counts are there all the same, and they run smoothly from one row to the next.</p>
  <p>So the number of squares is a knob, and you can turn it. In November Tom looked at everything this project knew about two, four, eight and twenty-four dimensions and wrote: “I think it actually transforms from D2 - D36 in one smooth motion and that creates the wick rotation and the swaps.” That is a guess about one motion. This page makes the motion and watches.</p>
</section>
<div class="fig"><div class="chart"><h4 id="hbars"></h4><div class="cap">The number of ways to make 1, 2, 3, … Between whole settings a count need not be whole, and it can fall below zero</div><div id="c-bars"></div></div></div>

<section class="story" id="four">
  <h2>One, two, four, eight</h2>
  <p>Now ask the counts a question about multiplication. 6 is 2 times 3. Can you get the count for 6 from the counts for 2 and 3?</p>
  <p>All of them contain the count for 1, so the fair test is this. Multiply the ways to make 6 by the ways to make 1, and the ways to make 2 by the ways to make 3. With four squares both are 768. With three squares they are 144 and 96, and it fails. Take one from the other for every D at once, and out comes</p>
  <p style="text-align:center">8/45 · D³ (D − 1)(D − 2)(D − 4)(D − 8).</p>
  <p>You can read the answer off it. Leave out D = 0, where nothing is counted. The test is passed at 1, 2, 4 and 8, and at no other setting of the knob, whole or not.</p>
</section>
<div class="fig two"><div class="chart"><h4>How far the counts are from multiplying</h4><div class="cap">The ways for 6 and 1, less the ways for 2 and 3, drawn compressed. It is zero at the rings</div><div id="c-miss"></div></div><div class="card"><div class="kv" id="mkv"></div><p class="note" id="msay" style="margin:12px 0 0"></p></div></div>
<section class="story">
  <p>At those four settings it is not only 2 and 3. Any two numbers without a common factor multiply. For two squares the count is four times a sum over the divisors ({{two_squares_count}}). For four squares Jacobi found in 1834 that it is eight times the sum of the divisors that 4 does not divide ({{jacobi_four_squares}}). So the count for a number is put together from its primes. At any other setting it is not.</p>
  <p>1, 2, 4, 8 is an old list. Those are the dimensions in which you can multiply arrows so that lengths multiply too: the ordinary numbers, the complex numbers, Hamilton’s quaternions and the octonions. A sum of eight squares times a sum of eight squares is again a sum of eight squares ({{normSq_mul_vendored}}). In 1898 Adolf Hurwitz proved that there is no fifth.</p>
</section>

<section class="story" id="mirror">
  <h2>The mirror does not care</h2>
  <p>In 1859 Riemann studied the primes through a single function of a complex number s, made from a list of numbers. Do the same with a list of counts. Divide the ways to make n by n to the power s, add up over all n, and multiply by a fixed factor. Call the result Λ, with the D it was made from. For one square it is Riemann’s own function ζ, taken at 2s.</p>
  <p>Riemann found that his function has a mirror, and it comes from heat. Add up e<sup>−πn²v</sup> over all whole numbers n. Put heat on a ring at one point, and this is how much is still at that point at the time v. The sum at 1/v is √v times the sum at v. Two squares give the second power of that sum ({{Z2_inversion}}), and four squares the fourth ({{Z4_inversion}}). And D squares give the power D. You may raise both sides to any power you like, whole or not.</p>
  <p>So the mirror is there at every setting of the knob. It takes s to D/2 − s. Used twice, it does nothing ({{rungRefl_invol}}). The line in its middle, where the real part of s is D/4, is the only one that it leaves in place ({{rungRefl_fixed_iff}}). This is the swap in Tom’s sentence. The motion does not create it. It was there all along, and it slides as you turn.</p>
</section>

<section class="story" id="zeros">
  <h2>Where the zeros go</h2>
  <p>What matters about a function like this is where it is zero. Start with two squares. Here Λ is made of two functions, ζ and the one that belongs to the odd numbers, 1 − 1/3<sup>s</sup> + 1/5<sup>s</sup> − … ({{ZZ2_eq_zeta}}). Every zero lies on the line of the mirror, all the way up, and that is a theorem ({{d2Lines}}). Below the height 27 there are eleven. Three of them are Riemann’s, at 14.13, 21.02 and 25.01.</p>
  <p>Now turn the knob. The zeros slide along the line. One zero cannot leave it alone, because the mirror would show a second one on the other side. It takes two. A little after 2.2 the first two run into each other and part, one to each side. More follow.</p>
  <p>Then stop at 4. Three pairs are off the line, and look where they are: on the lines ½ and 1½, at the heights 14.13, 21.02 and 25.01. They are Riemann’s numbers again, and this time there are two copies of them. The function for four squares is ζ(s) times ζ(s − 1), and a factor that knows only the prime 2 ({{ZZ4_eq_zeta}}). The five zeros that stayed in the middle belong to that factor ({{mellin_P4reg_eq_zero_iff_zeta}}, {{re_eq_two_of_four_cpow}}).</p>
  <p>Turn on. The pairs drift away from Riemann’s numbers, wander, and at 8 they are back, on the lines ½ and 3½.</p>
</section>
<div class="fig two"><div class="chart"><h4 id="hstrip"></h4><div class="cap">On the full line: zeros that keep to the mirror. Orange: zeros off it, with the way they came. Rings: Riemann’s numbers, on the line ½ and on its mirror image</div><div id="c-strip"></div></div><div><div class="card"><div class="kv" id="skv"></div><p class="note" id="ssay" style="margin:12px 0 0"></p></div>
<div class="chart" style="margin-top:14px"><h4 id="hpath"></h4><div class="cap" id="cpath"></div><div id="c-path"></div><div class="controls" style="margin:8px 0 0" id="zbtn"></div></div></div></div>
<section class="story">
  <p>Follow the first of Riemann’s zeros by itself. It begins at ½ with the height 14.1347, slides down, turns off, swings out to the left, and comes back through the very point it started from. That is at 4. It goes round a second time and comes back again at 8. The other two take other ways round, and they are home at the same settings. Between 2 and 36 we found no other setting at which any of the three is at home.</p>
  <p>Put that under the question about multiplication. They are two different questions. One is about counting with small whole numbers, the other about the zeros of a function high up in the plane. They have the same answers.</p>
</section>
<div class="fig"><div class="chart"><h4>Two questions, the same answers</h4><div class="cap">Above: how far the counts are from multiplying, as before. Below: how far each of Riemann’s first three zeros is from its place. At 1 the zeros are Riemann’s too, all at half their height</div><div id="c-both"></div></div></div>

<section class="story" id="wick">
  <h2>A turn by a right angle</h2>
  <p>Look closely at how two zeros part. They come towards each other along the line, meet, and leave across it, at a right angle. Nothing jumps. Take the distance of either one from the point halfway between them, and square it. While they are on the line, count the square as positive, and when they are off it, as negative. The square runs smoothly through zero. Only its root has to turn, because the root of a negative number is i times a number.</p>
  <p>Physicists know this turn. In 1954 Gian Carlo Wick replaced the time in a wave by i times the time. The wave stopped turning and began to grow or to fade. The same happens here. A zero s acts through the powers x<sup>s</sup>. On the line of the mirror its height makes the power turn, and nothing more. Off the line it also stretches, and of two partners one grows as the other shrinks. Turn or stretch: it is the choice that <a href="flow.html">two flips</a> had.</p>
  <p>At 9.25 it happens in its purest form. The lowest zero has been sinking all the while. It reaches the height 0, meets its own reflection coming up from below, and both turn onto the axis of ordinary numbers. No height is left, so nothing turns any more. There is only stretch.</p>
  <p>So the second half of the guess is right. The motion is smooth, and it makes the turn each time two zeros meet.</p>
</section>
<div class="fig two"><div class="chart"><h4>The first pair, near 2.27</h4><div class="cap">The square of the distance from the middle. Before the meeting it is measured along the line, after it (orange) across the line</div><div id="c-w1"></div></div><div class="chart"><h4>The lowest zero, near 9.25</h4><div class="cap">The square of its height. After the meeting, less the square of its distance from the middle</div><div id="c-w2"></div></div></div>

<section class="story" id="hole">
  <h2>Two lines, two horizons</h2>
  <p>We have met these two lines before, in another book. A spinning black hole has two horizons. Give it the mass D/4 and the spin ½√(D − 1), and they lie at ½ and at D/2 − ½ ({{foldKerr_horizons}}). The mirror that exchanges them is the mirror of this page. For D = p + 1 it is <a href="physics.html">the hole of the prime p</a>.</p>
  <p>So when the knob is at 4, Riemann’s zeros stand over the two horizons of the hole of 3. At 8 they stand over the horizons of the hole of 7. At 2 the two horizons are one, and the hole spins as fast as a hole can.</p>
  <p>The hole has the turn too. Around it lie two surfaces, an outer and an inner one, where standing still would take the speed of light. They never touch at any real angle. Let the angle turn into an imaginary one, and they meet, on the line of the mirror ({{ergo_touch}}, {{foldKerr_corner}}).</p>
</section>

<section class="story" id="holds">
  <h2>What holds the zeros?</h2>
  <p>The mirror was there at every setting, and the zeros left the line all the same. So it is not the mirror that holds them. At 2, 4 and 8 the counts are put together from primes, and at 2, 4 and 8 the zeros keep to their lines. For four squares, that sentence is the Riemann hypothesis itself. Each follows from the other ({{rh_iff_d4Lines}}). It is the same for the best lattice in eight dimensions, E₈ ({{rh_iff_e8Lines}}). And it is proved ({{riemann_hypothesis}}).</p>
  <p>The count for E₈ has a second life in physics. Take a theory of free waves whose charges are the points of that lattice. At the level n it has 240 states for the sum of the cubes of the divisors of n ({{e8_spectrum}}). Heat it, add up what it does at every temperature with the right weight, and ζ(w) ζ(w − 3) comes out, with factors that are known ({{twinZ_e8_mellin_zeta}}). So the setting 8 of the knob is also a sum over all temperatures. There is more on <a href="strings.html#first-s">the page about strings</a>.</p>
  <p>It is tempting to stop here and say that the mirror and the primes together hold the zeros. Take one more step. In December 2026 <a href="https://hexagonmath.org/2612.03876v1">a paper by Adam Henriksson</a> described a function that has a mirror, and is also a product over the primes, with twenty-five factors for each prime, every one of size exactly one. You could not ask for better behaviour. And it has zeros off the line. The paper says that a machine wrote most of it and that nobody has reviewed it. But its proof is written in Lean, and we have compiled it here ({{expanded}}).</p>
  <p>This takes nothing away from ζ. The function was built for the purpose. But it tells you what a proof has to do. It is not enough to know that ζ has a mirror and that it is a product over the primes. A proof has to use the primes themselves, the ones we have.</p>
</section>

<section class="story" id="rest">
  <h2>The rest of the way</h2>
  <p>After 8 the counts of squares never multiply again. The pairs that left the line drift back to it. The first arrives at 18.02, the next at 22.23 and 23.35, and at 24 every zero below the height 27 is on the line of the mirror. We have seen this happen in the computer. We do not know a reason.</p>
</section>
<div class="fig"><div class="chart"><h4>The zeros on the mirror line, from 1 to 36</h4><div class="cap">Across: the number of squares. Up: the height. A line that ends is a pair that leaves, and a line that begins is a pair that comes back</div><div id="c-map"></div></div></div>
<section class="story">
  <p>From 8 on there are better points to count than the ones with whole coordinates. In eight dimensions each point of the lattice E₈ has 240 neighbours. Its counts are what these pages call light, a sum over divisors and nothing else: 240 times the sum of the cubes of the divisors ({{rE8_eq}}). Its function is ζ(s) times ζ(s − 3), with nothing left over for the middle ({{ZE8_eq_zeta}}). In sixteen dimensions there are two such lattices, and both have the same function, ζ(s) times ζ(s − 7) ({{epstein_sixteen}}). In twenty-four there are twenty-four of them, and the best is Leech’s. There something enters that is not a sum over divisors, and we call it matter: ζ(s) times ζ(s − 11) is the function of the Leech lattice, times 691/65520, plus the function of Ramanujan’s τ ({{leech_identity}}). That is the story of <a href="codes.html">the codes</a>.</p>
</section>

<section class="story" id="open-s">
  <h2>What is proved, and what is our way of speaking</h2>
  <p class="not"><b>Proved</b> in Lean. The counts for two and for four squares, and for E₈. The product of two sums of eight squares. The mirror for two and four squares, and the line it leaves in place. The function for two squares and for four squares in terms of ζ. That every zero for two squares is on the line. That for four squares and for E₈ the statement about the lines is the Riemann hypothesis, and that the Riemann hypothesis holds. The horizons. The function with a mirror, a product and zeros off the line. In the Lean files the lines of the zeros have twice our numbers, 1 and 3 for four squares, because there s stands for 2s.</p>
  <p class="not"><b>Computed</b> in this page. The counts between the whole numbers, the places of the zeros at every setting, the settings where two meet, and the way back after 8. The number of zeros in the picture is checked against the number that Λ must have there. Nothing above the height 30 was computed.</p>
  <p class="not"><b>Known, and not in this library.</b> The mirror for every D, though it is one line: raise both sides to the power D. That all pairs without a common factor multiply at 1, 2, 4, 8 and only there. The count for eight squares. Hurwitz’s theorem of 1898.</p>
  <p class="not"><b>Our way of speaking.</b> The knob. That a meeting of two zeros is Wick’s turn: it is the same change from a root to i times a root, and no physical time is meant. That Riemann’s zeros “stand over” horizons: the two formulas are the same, and we do not claim that a hole knows about ζ.</p>
  <details class="card"><summary>The function at each stop</summary><div style="overflow-x:auto"><table class="n" id="stab"></table></div></details>
  <details class="card"><summary>How the zeros were found</summary><p class="note" id="how"></p></details>
  <details class="card"><summary>The workbench: the old slider with all its instruments</summary><p class="note">Until 29 December 2026 this page was one slider from 2 to 36 with many instruments on it: the jitterbug that folds twelve points down to a dot, the codes, light and matter as pairs of numbers, Hasse’s bound as a statement about areas, the hole at every setting, and 58 networks with their flow. They are all kept on <a href="bench.html">the workbench</a>.</p></details>
  <details class="card"><summary>The theorems on this page</summary><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + r'''
const GAM = [14.134725141734693, 21.022039638771554, 25.01085758014569], CHI = [6.0209489047, 10.2437703042, 12.9880980123, 16.3426071046, 18.2919931961, 21.450611344, 23.2783765205, 25.7287564251], TOP = 27;
let DV = 4, ZK = 0;
const say = v => num(v), big = v => { const a = Math.abs(v); return (v < -1e-9 ? '−' : '') + (Math.abs(a - Math.round(a)) < 1e-6 ? String(Math.round(a)) : a.toFixed(a < 10 ? 2 : a < 1000 ? 1 : 0)); };

// ---- the counts: θ^D = Σ r_D(n) qⁿ, from n a_n = Σ_k (k(D + 1) − n) t_k a_{n−k}, with t_k = 2 at the squares
function counts(D, n1 = 16){ const a = [1]; for (let n = 1; n <= n1; n++){ let s = 0; for (let m = 1; m * m <= n; m++) s += (m * m * (D + 1) - n) * 2 * a[n - m * m]; a.push(s / n); } return a; }
const missOf = D => { const r = counts(D, 6); return r[6] * r[1] - r[2] * r[3]; }, missPoly = D => 8 / 45 * D ** 3 * (D - 1) * (D - 2) * (D - 4) * (D - 8);
{ // the page's own check: counted one by one for two, three and four squares, and the formula at settings that are not whole
  const by = d => { let c = {0: 1}; for (let i = 0; i < d; i++){ const e = {}; for (const k in c) for (let m = -4; m <= 4; m++) e[+k + m * m] = (e[+k + m * m] || 0) + c[k]; c = e; } return c; };
  const ok = [2, 3, 4].every(d => { const b = by(d), r = counts(d); return r.every((v, n) => Math.abs(v - (b[n] || 0)) < 1e-9); }) && [.5, 1.5, 2.5, 5.3, 7.7, 9.1].every(D => Math.abs(missOf(D) - missPoly(D)) < 1e-6 * (1 + Math.abs(missPoly(D))));
  $('c-bars').dataset.ok = ok; $('c-miss').dataset.ok = ok && [1, 2, 4, 8].every(D => Math.abs(missOf(D)) < 1e-6); }
function drawBars(){ const r = counts(DV), W = 760, H = 230, x0 = 14, bw = (W - 28) / 16, hi = Math.max(...r.slice(1)), lo = Math.min(0, ...r.slice(1)), Y = v => 26 + (hi - v) / (hi - lo) * (H - 62); let s = `<line x1="${x0}" x2="${W - 14}" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--line)"/>`;
  for (let n = 1; n <= 16; n++){ const v = r[n], y = Y(Math.max(v, 0)), h = Math.abs(Y(v) - Y(0)); s += `<rect x="${x0 + (n - 1) * bw + 5}" y="${y}" width="${bw - 10}" height="${Math.max(h, .6)}" rx="2" fill="${v < -1e-9 ? 'var(--s2)' : 'var(--s1)'}" data-tip="${n} in ${big(v)} ways"/>` + txt(x0 + (n - .5) * bw, y - 5, big(v), 'text-anchor="middle"') + txt(x0 + (n - .5) * bw, H - 8, n, 'text-anchor="middle" font-weight="600"'); }
  $('hbars').textContent = `Counting with ${say(DV)} ${DV === 1 ? 'square' : 'squares'}`; svg('c-bars', W, H, 'the number of ways to write n as a sum of D squares', s); }

const sq = v => Math.asinh(v / 6);
function missCurve(X, Y, d1){ let p = []; for (let D = 0; D <= d1 + 1e-9; D += .03) p.push([D, sq(missPoly(D))]); return `<path d="${line(p, X, Y)}" fill="none" stroke="var(--s1)" stroke-width="2"/>`; }
function drawMiss(){ const W = 460, H = 300, X = D => 26 + D / 9.4 * (W - 44), Y = v => H / 2 - 8 - v / 8.6 * (H / 2 - 26); let s = `<line x1="20" x2="${W - 12}" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--muted)" stroke-width="1"/>` + missCurve(X, Y, 9.3);
  [0, 1, 2, 4, 8].forEach(D => { s += `<circle cx="${X(D)}" cy="${Y(0)}" r="6" fill="var(--panel)" stroke="${D ? 'var(--ink)' : 'var(--muted)'}" stroke-width="2"/>`; }); for (let D = 0; D <= 9; D++) s += txt(X(D), H - 8, D, 'text-anchor="middle"' + ([1, 2, 4, 8].includes(D) ? ' font-weight="700"' : ''));
  if (DV <= 9.3) s += `<line x1="${X(DV)}" x2="${X(DV)}" y1="14" y2="${H - 24}" stroke="var(--s2)" stroke-dasharray="4 4"/><circle cx="${X(DV)}" cy="${Y(sq(missPoly(DV)))}" r="5" fill="var(--s2)"/>`; svg('c-miss', W, H, 'the miss of multiplication as the number of squares moves', s);
  const r = counts(DV, 6), a = r[6] * r[1], b = r[2] * r[3], m = Math.abs(a - b) < 1e-6; kv('mkv', [['number of squares', say(DV)], ['ways to make 1', big(r[1])], ['ways to make 2', big(r[2])], ['ways to make 3', big(r[3])], ['ways to make 6', big(r[6])], ['ways for 6 × ways for 1', big(a)], ['ways for 2 × ways for 3', big(b)], ['the difference', big(m ? 0 : a - b)]]);
  $('msay').textContent = m ? 'They multiply.' : 'They do not multiply.'; }

// ---- Λ_D on the ray v = r e^{iφ}: the integral from the ray's foot up, and its mirror image; everything carries e^{−φt}, which is left out, so nothing cancels
const PH = 1.05, NODES = (() => { const x = [], w = [], n = 24; for (let i = 1; i <= n; i++){ let z = Math.cos(Math.PI * (i - .25) / (n + .5)), dp = 1; for (let it = 0; it < 100; it++){ let p0 = 1, p1 = z; for (let k = 2; k <= n; k++){ const p2 = ((2 * k - 1) * z * p1 - (k - 1) * p0) / k; p0 = p1; p1 = p2; } dp = n * (z * p1 - p0) / (z * z - 1); const dz = p1 / dp; z -= dz; if (Math.abs(dz) < 1e-15) break; } x.push(z); w.push(2 / ((1 - z * z) * dp * dp)); }
  const R = []; [[1, 1.4], [1.4, 2], [2, 3], [3, 4.5], [4.5, 7], [7, 11], [11, 17], [17, 26]].forEach(([a, b]) => x.forEach((z, i) => { const r = (b - a) / 2 * z + (a + b) / 2; let re = 1, im = 0; for (let n = 1; n < 9; n++){ const e = 2 * Math.exp(-Math.PI * n * n * r * Math.cos(PH)), f = -Math.PI * n * n * r * Math.sin(PH); re += e * Math.cos(f); im += e * Math.sin(f); }
    R.push([Math.log(r), (b - a) / 2 * w[i] / r, Math.log(re * re + im * im) / 2, Math.atan2(im, re)]); })); return R; })();
const prep = D => NODES.map(([l, w, lr, th]) => { const m = Math.exp(D * lr); return [l, w * (m * Math.cos(D * th) - 1), w * m * Math.sin(D * th)]; });
function lam(D, G, x, t){ // the value and the derivative at s = D/4 + x + it
  const h = D / 4, P = h + x, Q = h - x; let A = 0, B = 0, C = 0, E = 0, A1 = 0, B1 = 0, C1 = 0, E1 = 0; for (const [l, gr, gi] of G){ const p = Math.exp(P * l), q = Math.exp(Q * l), c = Math.cos(t * l), s = Math.sin(t * l); let u = p * (gr * c - gi * s), v = p * (gr * s + gi * c); A += u; B += v; A1 += u * l; B1 += v * l; u = q * (gr * c - gi * s); v = -q * (gr * s + gi * c); C += u; E += v; C1 -= u * l; E1 -= v * l; }
  const d1 = P * P + t * t, d2 = Q * Q + t * t, c1 = Math.cos(PH * P), s1 = Math.sin(PH * P), c2 = Math.cos(PH * Q), s2 = -Math.sin(PH * Q); A -= P / d1; B += t / d1; C -= Q / d2; E -= t / d2; A1 += (P * P - t * t) / d1 ** 2; B1 -= 2 * P * t / d1 ** 2; C1 -= (Q * Q - t * t) / d2 ** 2; E1 -= 2 * Q * t / d2 ** 2;
  const a = A1 - PH * B, b = B1 + PH * A, c = C1 - PH * E, d = E1 + PH * C; return [A * c1 - B * s1 + C * c2 - E * s2, A * s1 + B * c1 + C * s2 + E * c2, a * c1 - b * s1 + c * c2 - d * s2, a * s1 + b * c1 + c * s2 + d * c2]; }
function newton(D, G, x, t){ for (let k = 0; k < 50; k++){ const [a, b, c, d] = lam(D, G, x, t), m = c * c + d * d, dx = (a * c + b * d) / m, dt = (b * c - a * d) / m, q = Math.min(1, .2 / Math.hypot(dx, dt)); x -= q * dx; t -= q * dt; if (Math.hypot(dx, dt) < 1e-9) return [x, t]; } return null; }
function online(D, T, dt = .05){ const G = prep(D), z = [], f = t => lam(D, G, 0, t)[0]; let a = .003, fa = f(a); for (let b = a + dt; a < T; b += dt){ const fb = f(b); if (fb > 0 !== fa > 0){ let l = a, h = b; for (let k = 0; k < 30; k++){ const m = (l + h) / 2; f(m) > 0 === fa > 0 ? l = m : h = m; } if (l < T) z.push((l + h) / 2); } a = b; fa = fb; } return z; }
function allZeros(D, T, n = 500){ const G = prep(D), b = D / 4 + .6, e = .017; let tot = 0, p = null; const go = (x, t) => { const f = lam(D, G, x, t); if (p) tot += Math.atan2(f[1] * p[0] - f[0] * p[1], f[0] * p[0] + f[1] * p[1]); p = f; }, walk = f => { for (let i = 0; i <= n; i++) f(i / n); };
  walk(u => go(-b + 2 * b * u, e)); walk(u => go(b, e + (T - e) * u)); walk(u => go(b - 2 * b * u, T)); walk(u => go(-b, T - (T - e) * u)); return Math.round(tot / 2 / Math.PI); }
// a zero off the line, followed in steps of 0.01, or shorter ones where it moves fast, until it is on the line again
function follow(D0, x, t, dir, end){ let q = newton(D0, prep(D0), x, t), D = D0, h = .01; const R = [[D0, ...q]]; while (dir * (end - D) > 1e-9){ const E = dir > 0 ? Math.min(D + h, end) : Math.max(D - h, end), n = newton(E, prep(E), ...q), far = n ? Math.hypot(n[0] - q[0], n[1] - q[1]) : 9; if (far > .03 || !n || n[0] > -1e-3){ if (h > 4e-4){ h /= 2; continue; } if (far > .2 || n[0] > -1e-3) break; } q = n; D = E; R.push([D, ...q]); h = Math.min(.01, h * 1.5); } return R; }
const meet = (a, b) => { const u = a[1] ** 2, v = b[1] ** 2; return [b[0] + (b[0] - a[0]) * v / (u - v), 0, b[2]]; };
const PAIRS = [[4, -.5, GAM[0]], [4, -.5, GAM[1]], [4, -.5, GAM[2]], [3, -.12, 22.2], [1.65, -.1, 21.15]].map(([D, x, t]) => { const lo = follow(D, x, t, -1, 1).reverse(), hi = follow(D, x, t, 1, 10); let R = lo.concat(hi.slice(1)); R.unshift(meet(R[1], R[0])); if (R.at(-1)[0] < 9.98) R.push(meet(R.at(-2), R.at(-1))); return R; });
const at = (R, D) => { if (D < R[0][0] || D > R.at(-1)[0] + 1e-9) return null; let i = 1; while (i < R.length - 1 && R[i][0] < D) i++; const [a, b] = [R[i - 1], R[i]], u = (D - a[0]) / (b[0] - a[0]); return [a[1] + u * (b[1] - a[1]), a[2] + u * (b[2] - a[2])]; };
// the lowest zero after it has reached height 0: its distance from the middle
const REAL = (() => { const R = []; let x = null; for (let D = 10; D > 9.24; D -= .01){ const G = prep(D), f = y => lam(D, G, y, 1e-9)[0]; let l = .005, h = null; const fl = f(l); for (let y = .02; y < D / 4 - .02; y += .02) if (f(y) > 0 !== fl > 0){ h = y; l = y - .02; break; } if (h === null) break; for (let k = 0; k < 30; k++){ const m = (l + h) / 2; f(m) > 0 === fl > 0 ? l = m : h = m; } R.push([D, (l + h) / 2]); } return R.reverse(); })();
const realAt = D => { if (!REAL.length || D < REAL[0][0]) return null; let b = REAL[0]; for (const r of REAL) if (Math.abs(r[0] - D) < Math.abs(b[0] - D)) b = r; return b[1]; };
// Riemann's three from D = 2: along the line until they meet a neighbour, then off it
const HOME = GAM.map((g, j) => { const R = [[2, 0, g]], D1 = PAIRS[j][0][0]; let t = g; const K = Math.ceil((D1 - 2) / .008); for (let k = 1; k < K; k++){ const D = D1 - (D1 - 2) * (1 - k / K) ** 2, n = newton(D, prep(D), 0, t); if (!n || Math.abs(n[1] - t) > .1 || Math.abs(n[0]) > 1e-6) break; t = n[1]; R.push([D, 0, t]); } return R.concat(PAIRS[j]); });
const away = (j, r) => Math.hypot(r[0] / 4 + r[1] - .5, r[2] - GAM[j]);

{ const near = (a, b, e = 1e-6) => a.length === b.length && a.every((v, i) => Math.abs(v - b[i]) < e), z2 = online(2, TOP), all2 = GAM.concat(CHI).sort((a, b) => a - b), okD = D => allZeros(D, TOP) === online(D, TOP).length + 2 * PAIRS.filter(R => at(R, D)).length;
  $('c-strip').dataset.ok = near(z2, all2) && near(online(4, TOP), [1, 2, 3, 4, 5].map(k => 2 * Math.PI * k / Math.log(4))) && near(online(8, TOP), [0, 1, 2, 3].flatMap(k => [2 * Math.PI * k - Math.acos(.25), 2 * Math.PI * k + Math.acos(.25)]).map(v => v / Math.LN2).filter(v => v > 0 && v < TOP).sort((a, b) => a - b)) && [1, 1.6, 2.5, 3, 3.5, 5, 6.5, 9].every(okD);
  $('c-path').dataset.ok = [4, 8].every(D => GAM.every((g, j) => { const q = at(PAIRS[j], D); return away(j, [D, ...q]) < 1e-6; })); }

function drawStrip(){ const W = 520, H = 640, x0 = -.45, x1 = 5.1, X = s => 40 + (s - x0) / (x1 - x0) * (W - 52), Y = t => H - 36 - t / TOP * (H - 52), D = DV, z = online(D, TOP), off = PAIRS.map(R => at(R, D)), v = (s, st) => `<line x1="${X(s)}" x2="${X(s)}" y1="${Y(TOP)}" y2="${Y(0)}" ${st}/>`; let s = `<rect x="${X(0)}" y="${Y(TOP)}" width="${X(D / 2) - X(0)}" height="${Y(0) - Y(TOP)}" fill="var(--s1)" fill-opacity=".07"/>`;
  s += `<line x1="${X(x0)}" x2="${X(x1)}" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--muted)"/>`; for (let k = 0; k <= 5; k++) s += txt(X(k), H - 18, k, 'text-anchor="middle"'); [0, 5, 10, 15, 20, 25].forEach(t => { s += txt(32, Y(t) + 4, t, 'text-anchor="end"'); }); s += txt(W - 12, H - 2, 'the real part of s', 'text-anchor="end"') + txt(44, 12, 'height');
  s += v(.5, 'stroke="var(--s2)" stroke-dasharray="5 5"') + (D > 2.02 ? v(D / 2 - .5, 'stroke="var(--s2)" stroke-dasharray="5 5"') : '') + v(D / 4, 'stroke="var(--ink)" stroke-width="1.2"');
  PAIRS.forEach(R => { const p = R.filter(r => r[0] <= D); if (p.length < 2 || !at(R, D)) return; for (const g of [1, -1]) s += `<path d="${line(p.map(r => [r[0] / 4 + g * r[1], r[2]]), X, Y)}" fill="none" stroke="var(--s2)" stroke-opacity=".45" stroke-width="1.6"/>`; });
  GAM.forEach(g => { for (const c of D > 2.02 ? [.5, D / 2 - .5] : [.5]) s += `<circle cx="${X(c)}" cy="${Y(g)}" r="8" fill="none" stroke="var(--s2)" stroke-width="1.6"/>`; });
  z.forEach(t => { s += `<circle cx="${X(D / 4)}" cy="${Y(t)}" r="4.4" fill="var(--ink)" data-tip="on the line, height ${t.toFixed(4)}"/>`; }); off.forEach(q => { if (q) for (const g of [1, -1]) s += `<circle cx="${X(D / 4 + g * q[0])}" cy="${Y(q[1])}" r="4.4" fill="var(--s2)" data-tip="${num(D / 4 + g * q[0], 4)}, height ${q[1].toFixed(4)}"/>`; });
  const re = realAt(D); if (re !== null) for (const g of [1, -1]) s += `<circle cx="${X(D / 4 + g * re)}" cy="${Y(0)}" r="4.4" fill="var(--s2)" data-tip="${num(D / 4 + g * re, 4)}, height 0"/>`;
  $('hstrip').textContent = `The zeros with ${say(D)} ${D === 1 ? 'square' : 'squares'}, up to the height 27`; svg('c-strip', W, H, 'the zeros of the function for D squares', s);
  const n = off.filter(q => q).length, home = GAM.filter((g, j) => { const q = Math.abs(D - 2) < 1e-9 ? [0, g] : at(PAIRS[j], D); return q && away(j, [D, ...q]) < 1e-3; }).length; kv('skv', [['the mirror line', num(D / 4, 4)], ['zeros on it', z.length], ['pairs off it', n + (re !== null ? 1 : 0)], ['Riemann’s three in place', home === 3 ? 'all three' : home ? home : 'none']]);
  $('ssay').textContent = D === 1 ? 'One square: ζ(2s). The heights are Riemann’s, divided by two.' : home === 3 ? (D === 2 ? 'All eleven are on one line. Three are Riemann’s.' : `The three pairs are Riemann’s numbers, on ½ and on ${num(D / 2 - .5)}.`) : re !== null ? 'The lowest zero has reached the axis and turned along it.' : n ? 'They have left, and they are not at home.' : 'Every zero is on the line of the mirror.'; }

function drawPath(){ const R = HOME[ZK].filter(r => r[0] <= 8.6), xs = R.map(r => r[0] / 4 + r[1]), ts = R.map(r => r[2]), px = .06 * (Math.max(...xs) - Math.min(...xs)) + .02, pt = .08 * (Math.max(...ts) - Math.min(...ts)), a = Math.min(...xs) - px, b = Math.max(...xs) + px, c = Math.min(...ts) - pt, d = Math.max(...ts) + pt, W = 440, H = 330, X = s => 52 + (s - a) / (b - a) * (W - 66), Y = t => 14 + (d - t) / (d - c) * (H - 50); let s = `<line x1="${X(.5)}" x2="${X(.5)}" y1="${Y(d)}" y2="${Y(c)}" stroke="var(--s2)" stroke-dasharray="5 5"/>`;
  s += `<path d="${line(R.map((r, i) => [xs[i], ts[i]]), X, Y)}" fill="none" stroke="var(--ink)" stroke-width="1.8"/>`; [[2.5, 6, 15], [3, -14, 5], [3.5, 4, -8], [5, -3, -8], [6, -2, 16], [7, 2, 16]].forEach(([D, ax, ay]) => { const r = R.reduce((p, q) => Math.abs(q[0] - D) < Math.abs(p[0] - D) ? q : p); s += `<circle cx="${X(r[0] / 4 + r[1])}" cy="${Y(r[2])}" r="2.6" fill="var(--ink)"/>` + txt(X(r[0] / 4 + r[1]) + ax, Y(r[2]) + ay, num(D)); });
  s += `<circle cx="${X(.5)}" cy="${Y(GAM[ZK])}" r="8" fill="none" stroke="var(--s2)" stroke-width="2"/>` + txt(X(.5) + [13, -13, 14][ZK], Y(GAM[ZK]) + [-9, -9, 20][ZK], '2, 4, 8', 'font-weight="700"' + (ZK === 1 ? ' text-anchor="end"' : '')); [a + px, .5, b - px].forEach(v => { s += txt(X(v), H - 6, num(v), 'text-anchor="middle"'); }); [c + pt, GAM[ZK], d - pt].forEach(v => { s += txt(46, Y(v) + 4, v.toFixed(2), 'text-anchor="end"'); });
  if (DV >= 2 && DV <= 8.6){ const r = R.reduce((p, q) => Math.abs(q[0] - DV) < Math.abs(p[0] - DV) ? q : p); s += `<circle cx="${X(r[0] / 4 + r[1])}" cy="${Y(r[2])}" r="5.5" fill="var(--s2)"/>`; } $('hpath').textContent = `The way of Riemann’s ${['first', 'second', 'third'][ZK]} zero`; $('cpath').textContent = `From 2 to 8.6. The small numbers are settings of the knob. The ring is ½, at the height ${GAM[ZK].toFixed(4)}`; svg('c-path', W, H, 'the path of a zero as the number of squares moves', s); }

function drawBoth(){ const W = 760, H = 400, X = D => 40 + (D - .6) / 8.7 * (W - 56), Y1 = v => 92 - v / 9.6 * 82, col = ['var(--ink)', 'var(--s1)', 'var(--s2)'], Y2 = v => H - 34 - v / 1.05 * 170; let s = ''; [1, 2, 4, 8].forEach(D => { s += `<line x1="${X(D)}" x2="${X(D)}" y1="8" y2="${H - 30}" stroke="var(--line)" stroke-width="1.4"/>`; });
  s += `<line x1="34" x2="${W - 12}" y1="${Y1(0)}" y2="${Y1(0)}" stroke="var(--muted)"/><line x1="34" x2="${W - 12}" y1="${Y2(0)}" y2="${Y2(0)}" stroke="var(--muted)"/>`; let p = []; for (let D = .6; D <= 9.3; D += .02) p.push([D, sq(missPoly(D))]); s += `<path d="${line(p, X, Y1)}" fill="none" stroke="var(--s1)" stroke-width="2"/>`;
  HOME.forEach((R, j) => { s += `<path d="${line(R.filter(r => r[0] <= 9.3).map(r => [r[0], away(j, r)]), X, Y2)}" fill="none" stroke="${col[j]}" stroke-width="2"/>`; }); for (let D = 1; D <= 9; D++) s += txt(X(D), H - 12, D, 'text-anchor="middle"' + ([1, 2, 4, 8].includes(D) ? ' font-weight="700"' : '')); [0, .5, 1].forEach(v => { s += txt(30, Y2(v) + 4, v, 'text-anchor="end"'); });
  [2, 4, 8].forEach(D => { s += `<circle cx="${X(D)}" cy="${Y1(0)}" r="5" fill="var(--panel)" stroke="var(--ink)" stroke-width="2"/><circle cx="${X(D)}" cy="${Y2(0)}" r="5" fill="var(--panel)" stroke="var(--ink)" stroke-width="2"/>`; }); s += `<circle cx="${X(1)}" cy="${Y1(0)}" r="5" fill="var(--panel)" stroke="var(--ink)" stroke-width="2"/>`;
  svg('c-both', W, H, 'the miss of multiplication above, the distances of three zeros from their places below', s); const dist = (j, D) => { const q = at(HOME[j], D); return away(j, [D, ...q]); }; $('c-both').dataset.ok = [0, 1, 2].every(j => [4, 8].every(D => dist(j, D) < 1e-6) && HOME[j].filter(r => r[0] > 4.02 && r[0] < 7.98 || r[0] > 8.02).every(r => away(j, r) > 1e-3)); }

// ---- the square of the distance runs straight through zero
function straight(id, P, D0, xl, tag){ const W = 440, H = 270, lo = Math.min(...P.map(p => p[1])), hi = Math.max(...P.map(p => p[1])), X = D => 48 + (D - xl[0]) / (xl[1] - xl[0]) * (W - 62), Y = v => 14 + (hi - v) / (hi - lo) * (H - 50); const up = P.filter(p => p[1] >= 0), dn = P.filter(p => p[1] < 0); let s = `<line x1="42" x2="${W - 10}" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--muted)"/>`;
  s += `<path d="${line(up.concat([[D0, 0]]), X, Y)}" fill="none" stroke="var(--ink)" stroke-width="2.4"/><path d="${line([[D0, 0]].concat(dn), X, Y)}" fill="none" stroke="var(--s2)" stroke-width="2.4"/><circle cx="${X(D0)}" cy="${Y(0)}" r="5" fill="var(--panel)" stroke="var(--ink)" stroke-width="2"/>` + txt(X(D0) + 9, Y(0) - 9, D0.toFixed(2), 'font-weight="700"'); [xl[0], xl[1]].forEach((v, i) => { s += txt(X(v), H - 6, num(v), i ? 'text-anchor="end"' : ''); }); [lo, 0, hi].forEach(v => { s += txt(38, Y(v) + 4, num(v), 'text-anchor="end"'); });
  svg(id, W, H, tag, s); const sl = (a, b) => (a[1] - b[1]) / (a[0] - b[0]), k1 = sl(up.at(-6), up.at(-1)), k2 = sl(dn[0], dn[5]); $(id).dataset.ok = k1 < 0 && Math.abs(k1 / k2 - 1) < .12; }
{ const D0 = PAIRS[0][0][0], P = []; for (let D = 2; D < D0 - .012; D += .01){ const z = online(D, 14.3).filter(t => t > 12.6); if (z.length === 2) P.push([D, ((z[1] - z[0]) / 2) ** 2]); } PAIRS[0].slice(1).filter(r => r[0] <= 2.54).forEach(r => P.push([r[0], -(r[1] ** 2)])); straight('c-w1', P, D0, [2, 2.54], 'the square of half the distance between two zeros');
  const Q = []; for (let D = 8.5; D < 9.243; D += .01){ const z = online(D, 2, .01); if (z.length) Q.push([D, z[0] ** 2]); } const R = REAL.map(r => [r[0], -(r[1] ** 2)]), a = R[0], b = R[4]; straight('c-w2', Q.concat(R), a[0] - a[1] * (b[0] - a[0]) / (b[1] - a[1]), [8.5, 10], 'the square of the height of the lowest zero'); }

// ---- all the way to 36
{ const W = 760, H = 420, X = D => 34 + (D - 1) / 35 * (W - 46), Y = t => H - 30 - t / TOP * (H - 44), rows = []; let D = 1; svg('c-map', W, H, 'computing', txt(W / 2, H / 2, 'computing …', 'text-anchor="middle"'));
  const step = () => { const t0 = performance.now(); while (D <= 36.0001 && performance.now() - t0 < 30){ rows.push([D, online(D, TOP, .06)]); D += D < 4.5 ? .02 : .1; } if (D <= 36.0001){ setTimeout(step, 0); return; }
    let s = ''; [1, 2, 4, 8, 16, 24, 32, 36].forEach(v => { s += `<line x1="${X(v)}" x2="${X(v)}" y1="${Y(TOP)}" y2="${Y(0)}" stroke="var(--line)"/>` + txt(X(v), H - 12, v, 'text-anchor="middle"'); }); [0, 5, 10, 15, 20, 25].forEach(t => { s += txt(28, Y(t) + 4, t, 'text-anchor="end"'); }); s += `<line x1="${X(1)}" x2="${X(36)}" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--muted)"/>`;
    let d = ''; for (let i = 0; i + 1 < rows.length; i++) for (const t of rows[i][1]){ const nearest = (v, L) => L.reduce((p, q) => p === null || Math.abs(q - v) < Math.abs(p - v) ? q : p, null), b = nearest(t, rows[i + 1][1]); if (b !== null && Math.abs(b - t) < .45 && nearest(b, rows[i][1]) === t) d += `M${X(rows[i][0]).toFixed(1)},${Y(t).toFixed(1)}L${X(rows[i + 1][0]).toFixed(1)},${Y(b).toFixed(1)}`; } s += `<path d="${d}" stroke="var(--ink)" stroke-width="1.8" fill="none"/>`;
    svg('c-map', W, H, 'the zeros on the mirror line from one square to thirty-six', s); $('c-map').dataset.ok = online(24, TOP).length === allZeros(24, TOP) && online(20, TOP).length === allZeros(20, TOP) - 4; }; setTimeout(step, 60); }

$('stab').innerHTML = '<tr><th>squares</th><th style="text-align:left">the function, without its fixed factor</th><th>the zeros of ζ are on</th><th>in the middle</th></tr>' + [['1', '2 ζ(2s)', '¼, at half their height', 'all'], ['2', '4 ζ(s) L(s, χ₄)', '½', 'all'], ['4', '8 (1 − 4<sup>1−s</sup>) ζ(s) ζ(s − 1)', '½ and 1½', 'height 2πk / log 4'], ['8', '16 (1 − 2<sup>1−s</sup> + 2<sup>4−2s</sup>) ζ(s) ζ(s − 3)', '½ and 3½', 'height (2πk ± arccos ¼) / log 2'], ['E₈', '240 · 2<sup>−s</sup> ζ(s) ζ(s − 3)', '½ and 3½', 'none']].map(r => `<tr><td>${r[0]}</td><td style="text-align:left">${r[1]}</td><td>${r[2]}</td><td>${r[3]}</td></tr>`).join('');
$('how').innerHTML = `Λ is an integral over the heat sum, and it falls off so fast with the height that a plain computation loses all its digits near 25. So the path of the integral is turned by an angle of 1.05 in the complex plane, which changes nothing in the value and saves the digits. Zeros on the line are changes of sign. Zeros off the line are followed in steps of 0.01 or less, each time with Newton’s method. At eight settings the page also walks once round the whole region and counts how often Λ turns, which is the number of zeros inside, and the numbers agree. The meetings below the height 27, as this page finds them: ` + PAIRS.map(R => `${R[0][0].toFixed(2)} (height ${R[0][2].toFixed(2)})`).join(', ') + '. The pair that leaves at ' + PAIRS[3][0][0].toFixed(2) + ' is back at ' + PAIRS[3].at(-1)[0].toFixed(2) + ', and the one that leaves at ' + PAIRS[4][0][0].toFixed(2) + ' at ' + PAIRS[4].at(-1)[0].toFixed(2) + '. Neither is one of Riemann’s.';

// ---- the knob
$('stops').innerHTML = [1, 2, 3, 4, 8].map(d => `<button class="btn sm" data-d="${d}">${d}</button>`).join(' '); $('zbtn').innerHTML = ['first', 'second', 'third'].map((w, i) => `<button class="btn sm" data-z="${i}">${w}</button>`).join(' ');
let run = 0; const stop = () => { cancelAnimationFrame(run); run = 0; $('play').textContent = 'play'; };
function draw(){ $('bd').textContent = say(DV); $('kd').value = Math.round(DV * 100); document.querySelectorAll('#stops button').forEach(b => b.classList.toggle('on', +b.dataset.d === DV)); document.querySelectorAll('#zbtn button').forEach(b => b.classList.toggle('on', +b.dataset.z === ZK)); drawBars(); drawMiss(); drawStrip(); drawPath(); }
$('kd').addEventListener('input', () => { stop(); DV = +$('kd').value / 100; draw(); }); $('stops').addEventListener('click', e => { if (e.target.dataset.d){ stop(); DV = +e.target.dataset.d; draw(); } }); $('zbtn').addEventListener('click', e => { if (e.target.dataset.z){ ZK = +e.target.dataset.z; draw(); } });
$('play').addEventListener('click', () => { if (run){ stop(); return; } $('play').textContent = 'stop'; if (DV > 9.4) DV = 2; let d = DV, last = performance.now(), hold = 0; const go = now => { const dt = Math.min(60, now - last); last = now; if (hold > 0) hold -= dt; else { const n = d + dt * 4.2e-4, s = [2, 4, 8].find(v => d < v && n >= v); d = s || n; if (s) hold = 1400; DV = Math.round(d * 100) / 100; draw(); } if (d < 9.6) run = requestAnimationFrame(go); else stop(); }; run = requestAnimationFrame(go); });
draw(); drawBoth();
'''

if __name__ == '__main__':
    N.build('levels', 'One motion', CITED, BODY, SCRIPT,
            [('knob', 'The knob'), ('four', '1, 2, 4, 8'), ('mirror', 'The mirror'), ('zeros', 'The zeros'), ('wick', 'The turn'), ('hole', 'Horizons'), ('holds', 'What holds them'), ('rest', 'To 36'), ('open-s', 'What is proved')], {})
