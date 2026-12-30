#!/usr/bin/env python3
"""scripts/thesis10view.py — write dag/viewer/thesis10.html: the electron of the thesis's chapter 10 on Dirac's matrices, told as one story.

Tom 2026-12-30: "should be a focus here from the thesis mechanism to the mateh we have here on dirac"; "okay great update the new stuff that keeps coming in". The
Lean is Vendor/Whole/Dec30/ThesisDirac (join 444). The story: the golden plane of the network at 167 carries the tree's Dirac matrices; what commutes with the
step at 2 reads the hand and never exchanges the hands; the same step split by colour is the quarter turn that does; the mean of γ⁰ is the rate of proper time; the
hop between the 12 neighbours of the face-centred lattice is Dirac's operator, with one massless electron; and the thesis's two uses of the word mass are two
operators, one of which has the product 11. Its headers say what is a reading and what is not there, and the last section carries that over.

The network, the colour split, the 4 × 4 matrices and the energies of the hop are computed in the page from the Lean's definitions: brandt167 and the green cells are
read from the files. The frame and the axiom check are scripts/notepage.py. Run from the repo root with /usr/bin/python3."""
import json, re, sys
import notepage as N
from dec25view import need, src

W, D = N.W, 'Dec30/ThesisDirac/'
CITED = [
    (D + 'GoldenDirac', ['gold_eq', 'gold_clifford', 'gold_ham', 'tilt_never_closes', 'flip_reads_hand', 'four_is_mirror', 'mirror_hand', 'hecke_on_hands', 'no_hecke_mass_term', 'lap_on_hands', 'wave_masses', 'turn_with_spin', 'turn_against_spin']),
    (D + 'GoldenClock', ['link_eq_clock', 'link_mul', 'link_colour', 'XZ_eq_J', 'link_turns', 'quarter_turn', 'hecke_plane', 'no_hecke_clock', 'colour_turns', 'green_proper', 'green_not_hecke']),
    (D + 'RestClock', ['proper_time', 'velocity', 'rate_and_speed', 'rate_is_proper_time', 'massless_no_clock', 'turn_to_rest']),
    (D + 'FccDirac', ['hop_is_dirac', 'fcc_sq', 'hop_parity', 'tight', 'light_cone', 'one_massless_wave', 'zeros_of_hop', 'extra_point', 'extra_line']),
    ('Dec30/TwinLink/NormPi', ['norm_three_add_phi_ncard']),
]


def cells():
    """brandt167 from Definitions/Def_RH_Thesis_GoldenFive.lean, the golden pair's cells and the green cells from GoldenClock.lean."""
    g = 'Definitions/Def_RH_Thesis_GoldenFive.lean'
    t = re.search(r'def brandt167 [^\n]*?:= !!\[(.*?)\]', src(g), re.S).group(1)
    B = [[int(x) for x in r.split(',')] for r in t.split(';')]
    vec = lambda n: [int(x) for x in re.search(r'def ' + n + r' [^\n]*?!\[([^\]]*)\]', src(g)).group(1).split(',')]
    green = [int(x) for x in re.search(r'def green .*?j ∈ \(\{([\d, ]+)\}', src(W + D + 'GoldenClock.lean'), re.S).group(1).split(',')]
    assert len(B) == 15 and all(len(r) == 15 and sum(r) == 3 for r in B) and len(green) == 6
    return {'B': B, 'g': [vec('gold1'), vec('gold2')], 'green': green}


BODY = N.STORY + r'''
<style>:root{--neg:#e34948;--pos:#2a78d6;--mid:#f0efec;--grn:#2e9e6b} @media (prefers-color-scheme: dark){:root:not([data-theme="light"]){--neg:#e66767;--pos:#3987e5;--mid:#383835;--grn:#3fae7c}} :root[data-theme="dark"]{--neg:#e66767;--pos:#3987e5;--mid:#383835;--grn:#3fae7c} .story sup{line-height:0}</style>
<section class="story" id="hands">
  <h2>Two hands</h2>
  <p>In 1928 Paul Dirac wrote down the equation of the electron. It needs four numbers at every point, and they come as two pairs. The pairs are called the two hands of the electron. A matrix, γ⁵, tells them apart: it is +1 on one hand and −1 on the other. Another, γ⁰, exchanges them ({{mirror_hand}}). The mass of the electron stands in front of γ⁰. So to have mass is to go back and forth between the hands.</p>
  <p>Chapter 10 of the thesis looks for the electron in a network. It is <a href="thesis11.html">the one at the prime 167</a>, with fifteen places and three ways out of each. Two of its waves live on the four places that Frobenius trades, and a step multiplies one of them by 1/φ and the other by −φ. The thesis reads these two waves as the two hands.</p>
  <p>Does this fit Dirac’s equation? The tree had his matrices already. Put the two waves in place of the hands, add the spin, and turn the whole by half the angle whose tangent is 2. Then the golden plane carries the same matrices, entry for entry ({{gold_eq}}, {{gold_clifford}}), and with them Dirac’s energy ({{gold_ham}}). The angle is the plane’s own. However often you turn by it, you never come round ({{tilt_never_closes}}).</p>
</section>

<section class="story" id="read">
  <h2>Reading is not exchanging</h2>
  <p>On that plane the step in two is T₂ = (√5 γ⁵ − 1)/2 ({{flip_reads_hand}}). It reads the hand. The step in four is its mirror image, γ⁰T₂γ⁰ ({{four_is_mirror}}).</p>
  <p>Now take any table of numbers on the fifteen places that can be exchanged with the step in two. On the plane it is a + bγ⁵, and nothing else ({{hecke_plane}}, {{hecke_on_hands}}). So all such steps read the hand. None of them turns one hand into the other ({{no_hecke_clock}}), and none of them is the term with γ⁰ that gives an electron its mass ({{no_hecke_mass_term}}).</p>
  <p>But the same step can do it, once it is split by colour. The thesis colours the fifteen places so that no step joins two of the same colour. Call one of the colours green ({{green_proper}}). Let B be the step and G the part of it that lands on green. Then B − 2G + G(B − G) is a quarter turn of the plane ({{colour_turns}}). It takes the first hand to the second and the second to the first, up to a sign. Of course G cannot be exchanged with B ({{green_not_hecke}}).</p>
  <p>Try it. Start on a hand. The steps keep you there. The split step carries you over.</p>
</section>
<div class="fig"><div class="controls"><span class="muted">start:</span> <button class="btn sm" id="h1">the hand 1/φ</button> <button class="btn sm" id="h2">the hand −φ</button> <button class="btn sm" id="h3">between</button> <span class="muted">then:</span> <button class="btn sm" id="o2">a step in two</button> <button class="btn sm" id="o4">a step in four</button> <button class="btn sm" id="oc">a step split by colour</button></div>
  <div class="two"><div class="chart"><h4>The wave on the fifteen places</h4><div class="cap">Green rings: the green places. Blue and red: the two signs of the wave</div><div id="c-net"></div></div><div class="chart"><h4>The same wave in the golden plane</h4><div class="cap">The two lines are the two hands. Orange: the wave, its size left out</div><div id="c-plane"></div></div></div><p class="note" id="say" style="margin-top:10px"></p></div>
<section class="story">
  <p>The thesis has a second place where such a turn occurs. A link of the lattice of forces is a matrix U in U(3), and it turns a plane by the angle of its determinant ({{link_eq_clock}}). Links in a row add their turns ({{link_mul}}), and a link of pure colour, with determinant 1, does not turn it at all ({{link_colour}}). At det U = i it is the same quarter turn that the split step makes ({{XZ_eq_J}}). It takes the step in two to the step in four ({{quarter_turn}}), and the two flips of <a href="dec30.html#qubit-s">the golden qubit</a> it turns twice as far ({{link_turns}}).</p>
</section>

<section class="story" id="clock">
  <h2>The clock</h2>
  <p>A body that moves has a slow clock. At the speed v, with light at speed 1, it runs at the rate √(1 − v²). For Dirac’s electron this can be read off his matrices. In every state with a definite energy above zero the mean of γ⁰ is that rate, and the means of γ⁰γ¹, γ⁰γ², γ⁰γ³ are the velocity ({{velocity}}, {{proper_time}}, {{rate_is_proper_time}}). So the rate and the speed are the two sides of a right triangle with hypotenuse 1 ({{rate_and_speed}}).</p>
  <p>γ⁰ is the matrix that exchanges the hands. An electron without mass never does, and its clock stands still ({{massless_no_clock}}). And there is a turn that takes a moving electron to the form it has at rest, with all its energy in front of γ⁰. Its angle is half the one whose tangent is the momentum over the mass ({{turn_to_rest}}). On the golden plane it turns one way for a spin along the motion and the other way for a spin against it ({{turn_with_spin}}, {{turn_against_spin}}).</p>
</section>
<div class="fig"><div class="controls"><label for="km">momentum over mass: <b id="kmv"></b></label> <input id="km" type="range" min="0" max="600" value="75" style="flex:1;min-width:180px"></div>
  <div class="two"><div class="chart"><h4>Speed and clock</h4><div class="cap">Across: the mean of γ⁰γ¹, the speed. Up: the mean of γ⁰, the rate of the clock</div><div id="c-clock"></div></div><div class="chart"><h4>Dirac’s energy, before the turn and after it</h4><div class="cap">The 4 × 4 matrix for a motion along the first axis, over the energy. After: γ⁰ alone</div><div id="c-ham"></div></div></div></div>

<section class="story" id="hop">
  <h2>The hop</h2>
  <p>So far the electron does not go anywhere. In the thesis space is made of cells, and each has twelve neighbours, as in a stack of oranges. The electron hops. Give each hop a matrix, and add up the twelve. On a wave this sum is Dirac’s energy ({{hop_is_dirac}}, {{fcc_sq}}). No derivative was put in. The twelve neighbours see every direction alike ({{tight}}), and as the cells get small the energy goes to √(m² + k²), which is Einstein’s ({{light_cone}}).</p>
  <p>Lattices have a well-known trouble here. A wave that changes its sign from cell to cell can also have energy zero, and then there are too many electrons. Kenneth Wilson’s remedy is one more term, of strength r. On this lattice it works like this. For an electron without mass, all the waves of energy zero are one and the same wave, the constant one ({{one_massless_wave}}). At every other place where the hop has no momentum, Wilson’s term is 3r/2a or 2r/a, with a the size of the cells ({{zeros_of_hop}}). Both occur ({{extra_point}}, {{extra_line}}), and both grow without end as a shrinks. Set r to 0 and see what
  it prevents.</p>
</section>
<div class="fig"><div class="controls"><label for="rw">Wilson’s r = <b id="rwv"></b></label> <input id="rw" type="range" min="0" max="150" value="100"> <label for="mw">mass m = <b id="mwv"></b></label> <input id="mw" type="range" min="0" max="100" value="0"> <label for="tw">turn the cell</label> <input id="tw" type="range" min="0" max="360" value="28"></div>
  <div class="two"><div class="chart"><h4>Twelve neighbours</h4><div class="cap">One cell of the face-centred lattice and the cells it hops to</div><div id="c-cub"></div></div><div class="chart"><h4>The energy along a round trip through the waves</h4><div class="cap">Cells of size 1. The corners are wave vectors, in units of π. Dashed: Einstein’s energy near the constant wave</div><div id="c-band"></div></div></div></div>

<section class="story" id="mass">
  <h2>Two things called mass</h2>
  <p>The thesis uses the word mass for two operators, and in Lean they come apart. One is Dirac’s mγ⁰. It joins the hands. The other is 3 − B, light’s number less the step. That one can be exchanged with the step, so it keeps the hands, and it gives them different values, 3 − 1/φ and 3 + φ ({{lap_on_hands}}).</p>
  <p>Multiply the two and you get 11 ({{wave_masses}}). That is the number at the end of <a href="dec30.html#seed-s">the chain from Frobenius to the seed</a>, where 11 is the squared length of 17,280 icosians, the points of one shell of E₈ that the golden window lets through. And 3 + φ by itself is the squared length of 1440 icosians ({{norm_three_add_phi_ncard}}). Whether this is more than one quadratic equation met again, no theorem says.</p>
</section>

<section class="story" id="open-s">
  <h2>What is proved, and what is our way of speaking</h2>
  <p class="not"><b>Proved in Lean.</b> The golden plane carries Dirac’s matrices. What can be exchanged with the step in two is a + bγ⁵ there, and so it is not a turn and not a mass term. The step split by colour is a quarter turn. The mean of γ⁰ is the rate of proper time, and the turn to the form at rest. The hop between the twelve neighbours is Dirac’s operator, with the light cone and one massless wave. The two values of 3 − B and their product.</p>
  <p class="not"><b>Computed in this page.</b> The wave on the fifteen places, step by step with the table of the Lean. The means of the 4 × 4 matrices in a state of definite energy. The energies of the hop, summed over the twelve neighbours.</p>
  <p class="not"><b>In the books already.</b> The clock and the turn to rest are known, the second since Leslie Foldy and Siegfried Wouthuysen in 1950. Any two sets of Dirac’s matrices are related by some matrix, so that the golden plane carries them is no surprise by itself. The part that is about the fifteen places is that nothing exchangeable with their step can join the hands, and that the colours can.</p>
  <p class="not"><b>Our way of speaking.</b> That the golden pair is the electron’s two hands. That a link turns this plane: the thesis assigns it, and here it is a definition. The spin is put in. And the quarter turn uses very little of the colouring, only that the places 4 and 6 are green and 7 and 8 are not. The network has other colourings.</p>
  <p class="not"><b>Not here.</b> Which of the two masses is the electron’s, and what fixes its size. Links on the lattice of the hop, so there is no light and no colour on it. A tie between the lattice of cells in space and the fifteen places of the network, which are another graph. The thesis puts the electron itself at the level 197, where it has a line and not a plane.</p>
  <details class="card"><summary>The formulas</summary><p class="note">The plane is spanned by e₄ − e₆ and e₇ − e₈, and the step in two acts on it by A = [[0, −1], [−1, −1]], A² + A = 1. γ⁵ = Z = (2A + 1)/√5 and γ⁰ = X, the exchange; γᵏ = ZX ⊗ σₖ. The momentum of the hop is K = (1/8a) Σ v sin(a k·v) and Wilson’s term is W = (r/8a) Σ (1 − cos(a k·v)), both over the twelve neighbours v, and the energy is √(|K|² + (m + W)²).</p></details>
  <details class="card"><summary>The theorems on this page</summary><p class="note">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files.</p><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + N.NET_JS + r'''
// the electron of chapter 10 on Dirac's matrices (scripts/thesis10view.py)
const C15 = __CELLS__, F = (1 + Math.sqrt(5)) / 2, GR = new Set(C15.green), hx = v => [1, 3, 5].map(i => parseInt(css(v).slice(i, i + 2), 16)), mixc = (b, u) => { const m = hx('--mid'); return 'rgb(' + m.map((x, i) => Math.round(x + (b[i] - x) * u)).join() + ')'; };
const ap = (M, v) => M.map(r => r.reduce((s, x, j) => s + x * v[j], 0)), mm = (A, B) => A.map(r => B[0].map((_, j) => r.reduce((s, x, k) => s + x * B[k][j], 0))), lc = (a, A, b, B) => A.map((r, i) => r.map((x, j) => a * x + b * B[i][j]));

// ---------- the step, the step in four and the split step on the fifteen places ----------
const B = C15.B, I15 = B.map((_, i) => B.map((_, j) => +(i === j))), G = B.map(r => r.map((x, j) => GR.has(j) ? x : 0)), T4 = lc(1, mm(B, B), -2, I15), REST = lc(1, B, -1, G), SPL = lc(1, lc(1, B, -2, G), 1, mm(G, REST)), of = c => C15.g[0].map((x, i) => c[0] * x + c[1] * C15.g[1][i]), pos = spring(B, .3);
const E1 = [F, -1].map(x => x / Math.hypot(F, 1)), E2 = [1, F].map(x => x / Math.hypot(F, 1)); let c = E1.slice(), said = 'The wave starts on the hand 1/φ. It is zero on eleven places.';
const back = v => [v[4], v[7]], inPlane = v => { const b = back(v), w = of(b); return Math.max(...w.map((x, i) => Math.abs(x - v[i]))) < 1e-9; };
function act(M, name){ const v = ap(M, of(c)), b = back(v), l = Math.hypot(...b), was = shares(c); c = b.map(x => x / l); const now = shares(c); said = `${name}: ${was[0] > .9999 && now[0] > .9999 || was[1] > .9999 && now[1] > .9999 ? 'the wave stays on its hand' : was[0] > .9999 || was[1] > .9999 ? 'the wave has gone over to the other hand' : 'the shares of the two hands go from ' + num(was[0]) + ' and ' + num(was[1]) + ' to ' + num(now[0]) + ' and ' + num(now[1])}. Its size is multiplied by ${num(l, 3)}.`; drawHands(); }
const shares = v => [(v[0] * E1[0] + v[1] * E1[1]) ** 2, (v[0] * E2[0] + v[1] * E2[1]) ** 2];
function drawHands(){ const v = of(c), mx = Math.max(...v.map(Math.abs)), W = 460, H = 400, at = i => [40 + (pos[i][0] + 1) / 2 * (W - 80), 40 + (pos[i][1] + 1) / 2 * (H - 80)]; let s = '';
  for (let i = 0; i < 15; i++) for (let j = i; j < 15; j++){ const n = Math.max(B[i][j], B[j][i]); if (!n) continue; const P = at(i), Q = at(j); if (i === j){ s += `<circle cx="${P[0]}" cy="${P[1] - 15}" r="17" fill="none" stroke="var(--muted)" stroke-opacity=".5"/>`; continue; } const dx = Q[0] - P[0], dy = Q[1] - P[1], d = Math.hypot(dx, dy) + 1e-6; for (let t = 0; t < n; t++){ const o = (t - (n - 1) / 2) * 20; s += `<path d="M${P[0]},${P[1]}Q${(P[0] + Q[0]) / 2 - dy / d * o},${(P[1] + Q[1]) / 2 + dx / d * o} ${Q[0]},${Q[1]}" fill="none" stroke="var(--muted)" stroke-opacity=".55" stroke-width="1.4"/>`; } }
  for (let i = 0; i < 15; i++){ const P = at(i), u = v[i] / mx; s += `<g data-tip="place ${i}${GR.has(i) ? ', green' : ''}: ${num(v[i], 3)}">${GR.has(i) ? `<circle cx="${P[0]}" cy="${P[1]}" r="18.5" fill="none" stroke="var(--grn)" stroke-width="3"/>` : ''}<circle cx="${P[0]}" cy="${P[1]}" r="14" fill="${mixc(hx(u < 0 ? '--neg' : '--pos'), Math.abs(u))}" stroke="var(--ink)" stroke-width="1.1"/><text x="${P[0]}" y="${P[1] + 4}" text-anchor="middle" font-size="11" fill="var(--ink)">${i}</text></g>`; } svg('c-net', W, H, 'the fifteen places of the network at 167 and the wave on them', s);
  const R = 150, cx = W / 2, cy = H / 2, X = w => [cx + R * w[0], cy - R * w[1]], ln = (e, l) => { const a = X(e), b = X(e.map(x => -x)); return `<line x1="${a[0]}" y1="${a[1]}" x2="${b[0]}" y2="${b[1]}" stroke="var(--s1)" stroke-width="1.8"/>` + txt(cx + (R + 24) * e[0], cy - (R + 24) * e[1] + 4, l, 'text-anchor="middle" style="fill:var(--ink)"'); }, p = X(c); svg('c-plane', W, H, 'the wave in the golden plane', `<circle cx="${cx}" cy="${cy}" r="${R}" fill="none" stroke="var(--line)"/>` + ln(E1, '1/φ') + ln(E2, '−φ') + `<line x1="${cx}" y1="${cy}" x2="${p[0]}" y2="${p[1]}" stroke="var(--s2)" stroke-width="3.2"/><circle cx="${p[0]}" cy="${p[1]}" r="7" fill="var(--s2)"/>`); $('say').textContent = said;
  const hand = (M, e, f, k) => { const w = ap(M, of(e)), t = of(f); return w.every((x, i) => Math.abs(x - k * t[i]) < 1e-9); }; $('c-plane').dataset.ok = inPlane(v) && hand(B, E1, E1, 1 / F) && hand(B, E2, E2, -F) && hand(T4, E1, E1, -F) && hand(T4, E2, E2, 1 / F) && hand(SPL, [1, 0], [0, 1], 1) && hand(SPL, [0, 1], [1, 0], -1) && hand(SPL, E1, E2, 1) && hand(SPL, E2, E1, -1); }
$('h1').onclick = () => { c = E1.slice(); said = 'On the hand 1/φ. The wave is zero on eleven places.'; drawHands(); }; $('h2').onclick = () => { c = E2.slice(); said = 'On the hand −φ. The wave is zero on eleven places.'; drawHands(); }; $('h3').onclick = () => { const v = E1.map((x, i) => x + .6 * E2[i]), l = Math.hypot(...v); c = v.map(x => x / l); said = 'Between the hands, with a share of each.'; drawHands(); };
$('o2').onclick = () => act(B, 'A step in two'); $('o4').onclick = () => act(T4, 'A step in four'); $('oc').onclick = () => act(SPL, 'A step split by colour');

// ---------- the clock: H = γ⁰(m + k γ¹), real for a motion along the first axis; the state is (H + E)χ ----------
const g0 = [[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]], g1 = [[0, 0, 0, 1], [0, 0, 1, 0], [0, -1, 0, 0], [-1, 0, 0, 0]], I4 = g0.map((_, i) => g0.map((_, j) => +(i === j))), g01 = mm(g0, g1);
function drawClock(){ const k = +$('km').value / 100, Eg = Math.hypot(1, k), H = lc(1, g0, k, g01), ps = ap(lc(1, H, Eg, I4), [1, .3, .8, -.2]), n = ps.reduce((s, x) => s + x * x, 0), mean = M => ps.reduce((s, x, i) => s + x * ap(M, ps)[i], 0) / n, rate = mean(g0), v = mean(g01), th = Math.atan(k) / 2, turn = t => lc(Math.cos(t), I4, Math.sin(t), g1), HR = mm(mm(turn(th), H), turn(-th)); $('kmv').textContent = num(k);
  const W = 460, R = 300, x0 = 84, y0 = 344, X = u => x0 + R * u, Y = u => y0 - R * u; let s = `<path d="M${X(1)},${Y(0)}A${R},${R} 0 0 0 ${X(0)},${Y(1)}" fill="none" stroke="var(--s1)" stroke-width="2"/><path d="M${X(0)},${Y(1.06)}V${Y(0)}H${X(1.06)}" fill="none" stroke="var(--line)" stroke-width="1.5"/><path d="M${X(0)},${Y(rate)}H${X(v)}V${Y(0)}" fill="none" stroke="var(--muted)" stroke-dasharray="4 4"/><line x1="${X(0)}" y1="${Y(0)}" x2="${X(v)}" y2="${Y(rate)}" stroke="var(--s2)" stroke-width="2.6"/><circle cx="${X(v)}" cy="${Y(rate)}" r="7" fill="var(--s2)"/>` + txt(X(0) - 10, Y(rate) + 4, num(rate, 3), 'text-anchor="end" style="fill:var(--ink)"') + txt(X(v), Y(0) + 20, num(v, 3), 'text-anchor="middle" style="fill:var(--ink)"') + txt(X(1), Y(0) + 38, 'light', 'text-anchor="middle"') + txt(X(0) + 8, Y(1) - 8, 'at rest'); svg('c-clock', W, 392, 'the speed and the rate of the clock on a quarter circle', s);
  const tile = (M, ox, lab) => { let q = txt(ox + 92, 72, lab, 'text-anchor="middle" style="fill:var(--ink)"'); M.forEach((r, i) => r.forEach((x, j) => { const u = x / Eg; q += `<rect x="${ox + j * 46}" y="${88 + i * 46}" width="43" height="43" rx="4" fill="${mixc(hx(u < 0 ? '--neg' : '--pos'), Math.min(1, Math.abs(u)))}" data-tip="${num(u, 3)}"/>` + (Math.abs(u) > 5e-4 ? txt(ox + j * 46 + 21.5, 88 + i * 46 + 26, num(u, 2), 'text-anchor="middle" style="fill:var(--ink)"') : ''); })); return q; }; svg('c-ham', 460, 392, 'the energy matrix before and after the turn to rest', tile(H, 20, 'moving') + tile(HR, 256, 'turned to rest') + txt(230, 320, `energy ${num(Eg, 3)} times the mass; the turn is ${num(th * 180 / Math.PI, 1)}°`, 'text-anchor="middle"'));
  $('c-clock').dataset.ok = Math.abs(rate - Math.sqrt(1 - v * v)) < 1e-12 && Math.abs(v - k / Eg) < 1e-12 && HR.every((r, i) => r.every((x, j) => Math.abs(x - Eg * g0[i][j]) < 1e-12)); }
$('km').addEventListener('input', drawClock);

// ---------- the hop on the face-centred lattice ----------
const NB = []; for (const a of [1, -1]) for (const b of [1, -1]) NB.push([a, b, 0], [a, 0, b], [0, a, b]); const dt = (k, v) => k[0] * v[0] + k[1] * v[1] + k[2] * v[2], KM = k => [0, 1, 2].map(i => NB.reduce((s, v) => s + v[i] * Math.sin(dt(k, v)), 0) / 8), WL = (r, k) => r / 8 * NB.reduce((s, v) => s + 1 - Math.cos(dt(k, v)), 0), EN = (r, m, k) => Math.hypot(...KM(k), m + WL(r, k));
const PTS = [[0, 0, 0], [.5, .5, .5], [1, 1, 1], [1, 1, 0], [1, 0, 0], [0, 0, 0]], LAB = ['0, 0, 0', '½, ½, ½', '1, 1, 1', '1, 1, 0', '1, 0, 0', '0, 0, 0'];
function drawHop(){ const r = +$('rw').value / 100, m = +$('mw').value / 100, W = 460, H = 380; $('rwv').textContent = num(r); $('mwv').textContent = num(m);
  const seg = PTS.slice(1).map((q, i) => Math.PI * Math.hypot(...q.map((x, j) => x - PTS[i][j]))), tot = seg.reduce((a, b) => a + b), cum = [0]; seg.forEach(l => cum.push(cum[cum.length - 1] + l)); const X = u => 38 + u * (W - 56) / tot, top = 3.6, Y = e => H - 44 - Math.min(e, top) * (H - 66) / top; let s = '<g class="ax">' + [0, 1, 2, 3].map(e => `<line x1="38" x2="${W - 18}" y1="${Y(e)}" y2="${Y(e)}"/><text x="32" y="${Y(e) + 4}" text-anchor="end">${e}</text>`).join('') + cum.map((u, i) => `<line x1="${X(u)}" x2="${X(u)}" y1="18" y2="${Y(0)}"/><text x="${X(u)}" y="${H - 26 + (i % 2) * 14}" text-anchor="${i === 0 ? 'start' : i === 5 ? 'end' : 'middle'}" font-size="11">${LAB[i]}</text>`).join('') + '</g>', p = [], ze = [];
  seg.forEach((l, i) => { for (let j = 0; j <= 60; j++){ const k = PTS[i].map((x, a) => Math.PI * (x + (PTS[i + 1][a] - x) * j / 60)); p.push([cum[i] + l * j / 60, EN(r, m, k)]); } }); const cone = (u0, dir) => { let q = []; for (let j = 0; j <= 20; j++){ const d = j * .07; q.push([u0 + dir * d, Math.hypot(m, d)]); } return `<path d="${line(q, X, Y)}" fill="none" stroke="var(--s2)" stroke-width="1.6" stroke-dasharray="5 4"/>`; }; s += cone(0, 1) + cone(cum[2], -1) + cone(cum[2], 1) + cone(tot, -1) + `<path d="${line(p, X, Y)}" fill="none" stroke="var(--s1)" stroke-width="2.6"/>`;
  [[1, .5, .5, .5], [3, 1, 1, 0], [4, 1, 0, 0]].forEach(([i, ...q]) => { const e = EN(r, m, q.map(x => x * Math.PI)); s += `<circle cx="${X(cum[i])}" cy="${Y(e)}" r="6" fill="none" stroke="var(--s2)" stroke-width="2" data-tip="no momentum here; energy ${num(e, 3)}"/>`; }); svg('c-band', W, H, 'the energy of the hopping electron along a path of wave vectors', s);
  const L = [Math.PI / 2, Math.PI / 2, Math.PI / 2], zero = k => Math.hypot(...KM(k)) < 1e-12; $('c-band').dataset.ok = zero(L) && Math.abs(WL(1, L) - 1.5) < 1e-12 && [.3, 1.1, 2.4].every(t => zero([Math.PI, t, 0]) && Math.abs(WL(1, [Math.PI, t, 0]) - 2) < 1e-12) && EN(1, 0, [Math.PI, Math.PI, Math.PI]) < 1e-12 && Math.abs(EN(1, .5, [.01, .02, .01]) - Math.hypot(.5, .01, .02, .01)) < 1e-3; }
function drawCub(){ const a = +$('tw').value * Math.PI / 180, S = 380, tl = .42, pr = ([x, y, z]) => { const u = x * Math.cos(a) - y * Math.sin(a), v = x * Math.sin(a) + y * Math.cos(a); return [230 + 108 * u, 190 - 108 * (z * Math.cos(tl) - v * Math.sin(tl)), v * Math.cos(tl) + z * Math.sin(tl)]; }, P = NB.map(pr), o = pr([0, 0, 0]); let s = ''; const E = []; NB.forEach((u, i) => NB.forEach((v, j) => { if (i < j && u.reduce((t, x, k) => t + (x - v[k]) ** 2, 0) === 2) E.push([i, j]); }));
  E.forEach(([i, j]) => { const d = (P[i][2] + P[j][2]) / 2; s += `<line x1="${P[i][0]}" y1="${P[i][1]}" x2="${P[j][0]}" y2="${P[j][1]}" stroke="var(--s1)" stroke-opacity="${(.45 - .22 * d).toFixed(2)}" stroke-width="1.8"/>`; }); P.map((p, i) => [p, i]).sort((x, y) => y[0][2] - x[0][2]).forEach(([p]) => s += `<line x1="${o[0]}" y1="${o[1]}" x2="${p[0]}" y2="${p[1]}" stroke="var(--s2)" stroke-opacity="${(.6 - .25 * p[2]).toFixed(2)}" stroke-width="2.2"/><circle cx="${p[0]}" cy="${p[1]}" r="${(9 - 2.4 * p[2]).toFixed(1)}" fill="var(--s1)" fill-opacity="${(.8 - .2 * p[2]).toFixed(2)}"/>`); s += `<circle cx="${o[0]}" cy="${o[1]}" r="10" fill="var(--s2)"/>`; svg('c-cub', 460, S, 'a cell and its twelve neighbours', s); $('c-cub').dataset.ok = NB.length === 12 && E.length === 24; }
['rw', 'mw'].forEach(i => $(i).addEventListener('input', drawHop)); $('tw').addEventListener('input', drawCub);
drawHands(); drawClock(); drawHop(); drawCub(); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { drawHands(); drawClock(); });
'''


def main():
    need('Vendor/Whole/Dec26/DiracTwistor/GammaMatrices.lean', '![!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0], !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]')
    need(W + D + 'GoldenClock.lean', '(brandt167 - 2 • green + green * (brandt167 - green)) * goldenR = goldenR * !![0, -1; 1, 0]')
    need(W + D + 'FccDirac.lean', 'r / (2 * a) * (3 - (cos (a * k 0) * cos (a * k 1) + cos (a * k 1) * cos (a * k 2) + cos (a * k 2) * cos (a * k 0)))')
    N.build('thesis10', 'The electron on Dirac’s matrices (thesis chapter 10)', CITED, BODY, SCRIPT.replace('__CELLS__', json.dumps(cells(), separators=(',', ':'))),
            [('hands', 'Two hands'), ('read', 'Reading'), ('clock', 'The clock'), ('hop', 'The hop'), ('mass', 'Two masses'), ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
