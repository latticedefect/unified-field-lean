#!/usr/bin/env python3
"""scripts/brandtview.py — write dag/viewer/brandt.html: Which levels map into which, told as one story.

Tom 2026-12-29: "tell a story", "keep going", "just make sure you really undrestand everything". A map from the network at q to the network at q′ that keeps
light, the flip and the step at 2 (the shape of `map23_67`) needs every block of q's polynomial, with its sign under the flip, at q′. This script decides every
pair of the 58 prime levels by exact division (integers, Faddeev–LeVerrier over ℚ): five pass, besides level 13. It then builds the step at 3 on the same places
from the modular polynomial Φ₃ (ssnetworks.step3) and finds that none of the five survives it, as strong multiplicity one says none can for ever
(Vendor/Whole/Nov07/Joins.lean). What does map is a level into its multiples: 167 into 167·3 and 167·5, whose tables are read from the Lean and re-checked.
The levels whose flip moves nothing are Ogg's primes, the Monster's.

The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py; `--axioms` rewrites dag/viewer/brandt.axioms.out.
Run from the repo root with /usr/bin/python3 (standard library only)."""
import itertools, json, math, re
from fractions import Fraction

import notepage as N
import ssnetworks as SS
from cuspview import levels, SRC  # the Sage tables as the Lean has them, with their integer facts re-checked

P = N.P
FM, DG, MP = 'Theorems/Thm_RH_FillM8_', 'Theorems/Thm_RH_FillM8_Deg501_', 'Theorems/Thm_RH_FillM8_Map23_'
CITED = [(MP + 'map23_67', ['map23_67']), ('Nov07/Joins', ['join17_113', 'join19_37', 'join31_211', 'c17_poly', 'c19_poly', 'c31_poly']),
         (DG + 'fib501', ['fib501']), (DG + 'hecke501', ['hecke501']), (DG + 'fr501', ['fr501']), (DG + 'map167_501', ['map167_501']), (DG + 'map167_835', ['map167_835']),
         ('Dec24/OggTheorem/DeuringEichler', ['oggCurves']), ('Dec14/OggShtuka/OggShtuka', ['primeFactors_monsterOrder']),
         ('Dec30/MeasurementFrobenius/MeasurementFrobenius', ['readout_trivial_iff_monster'])]


# ---------- exact polynomials (integer coefficient lists, leading coefficient first) ----------
def charpoly(M):
    n = len(M)
    if n == 0:
        return [1]
    A = [[Fraction(x) for x in r] for r in M]
    c, Mk = [Fraction(1)], [[Fraction(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        Mk = [[sum(A[i][l] * Mk[l][j] for l in range(n)) + (c[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        c.append(-sum(sum(A[i][l] * Mk[l][i] for l in range(n)) for i in range(n)) / k)
    assert all(x.denominator == 1 for x in c)
    return [int(x) for x in c]


def pdiv(p, d):
    """Exact division of monic integer polynomials; returns the quotient or None."""
    p, q = list(p), []
    while len(p) >= len(d):
        c = p[0]
        q.append(c)
        for i in range(len(d)):
            p[i] -= c * d[i]
        p.pop(0)
    return q if all(x == 0 for x in p) else None


def from_roots(rs):
    c = [1.0]
    for r in rs:
        c = [a - r * b for a, b in zip(c + [0.0], [0.0] + c)]
    return c


# ---------- Fricke sectors and numerical roots ----------
def jacobi(A):
    n, a = len(A), [r[:] for r in A]
    for _ in range(100):
        if sum(a[i][j] ** 2 for i in range(n) for j in range(i + 1, n)) < 1e-26:
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(a[p][q]) < 1e-300:
                    continue
                th = (a[q][q] - a[p][p]) / (2 * a[p][q])
                t = (1 if th >= 0 else -1) / (abs(th) + math.sqrt(th * th + 1)); c = 1 / math.sqrt(t * t + 1); s = t * c
                for k in range(n):
                    akp, akq = a[k][p], a[k][q]; a[k][p] = c * akp - s * akq; a[k][q] = s * akp + c * akq
                for k in range(n):
                    apk, aqk = a[p][k], a[q][k]; a[p][k] = c * apk - s * aqk; a[q][k] = s * apk + c * aqk
    return [a[i][i] for i in range(n)]


def sectors(L):
    """For each Fricke sign: the integer matrix of T₂ on the sector basis e_i ± e_fr(i), and its eigenvalues (from the
    mass-symmetrised matrix, which is similar)."""
    n, B, fr, m = L['n'], L['B'], L['fr'], L['m']
    orb, seen = [], set()
    for i in range(n):
        if i not in seen:
            j = fr[i]; seen |= {i, j}; orb.append((i, j))
    act = lambda v: [sum(B[i][k] * v[i] for i in range(n)) for k in range(n)]   # v ↦ vB, which preserves each sector
    sm = [math.sqrt(x) for x in m]
    S = [[sm[i] * B[i][j] / sm[j] for j in range(n)] for i in range(n)]
    out = {}
    for sg in (1, -1):
        reps = [o for o in orb if o[0] != o[1] or sg == 1]
        basis = []
        for (i, j) in reps:
            v = [0] * n
            if i == j:
                v[i] = 1
            else:
                v[i], v[j] = 1, sg
            basis.append(v)
        M = [[act(v)[i] for (i, _) in reps] for v in basis]
        Q = [[x / math.sqrt(sum(y * y for y in v)) for x in v] for v in basis]
        k = len(Q)
        Ssec = [[sum(Q[a][i] * S[i][j] * Q[b][j] for i in range(n) if Q[a][i] for j in range(n) if Q[b][j]) for b in range(k)] for a in range(k)]
        out[sg] = {'poly': charpoly(M), 'roots': sorted(jacobi(Ssec), reverse=True) if k else []}
    return out


def blocks_of(poly, roots):
    """Split poly into exact factors of degree ≤ 4 guided by the roots; the rest stays one block."""
    rem, rs, out = list(poly), list(roots), []
    found = True
    while found and len(rem) > 1:
        found = False
        for k in range(1, min(4, len(rs)) + 1):
            for comb in itertools.combinations(range(len(rs)), k):
                c = from_roots([rs[i] for i in comb])
                ci = [round(x) for x in c]
                if any(abs(x - y) > 1e-6 for x, y in zip(c, ci)):
                    continue
                q = pdiv(rem, ci)
                if q is not None:
                    out.append({'c': ci, 'r': sorted([rs[i] for i in comb], reverse=True)})
                    rem = q
                    rs = [r for i, r in enumerate(rs) if i not in comb]
                    found = True
                    break
            if found:
                break
    if len(rem) > 1:
        out.append({'c': rem, 'r': rs, 'rest': True})
    return out


def composite():
    with open(P(*SRC.split('/')), encoding='utf-8') as f:
        txt = f.read()
    out = []
    for q in (501, 835):
        m = re.search(rf'def c{q} : BrandtCert (\d+) := ⟨mkMat \d+ (\[\[.*?\]\]),\s*!\[([^\]]*)\],\s*!\[([^\]]*)\]⟩', txt, re.S)
        d = re.search(rf'def deg{q} : Fin \d+ → Fin 15 := !\[([^\]]*)\]', txt)
        if not m:
            continue
        n = int(m.group(1)); rows = json.loads(m.group(2))
        B = [[(rows[i][j] if i < len(rows) and j < len(rows[i]) else 0) for j in range(n)] for i in range(n)]
        mass, fr = [int(x) for x in m.group(3).split(',')], [int(x) for x in m.group(4).split(',')]
        ok = all(sum(r) == 3 for r in B) and all(mass[i] * B[i][j] == mass[j] * B[j][i] for i in range(n) for j in range(n))
        out.append({'q': q, 'n': n, 'B': B, 'm': mass, 'fr': fr, 'deg': [int(x) for x in d.group(1).split(',')] if d else [], 'ok': ok})
    return out


BODY = N.STORY + r'''
<style>:root{--neg:#e34948;--pos:#2a78d6;--mid:#f0efec} @media (prefers-color-scheme: dark){:root:not([data-theme="light"]){--neg:#e66767;--pos:#3987e5;--mid:#383835}} :root[data-theme="dark"]{--neg:#e66767;--pos:#3987e5;--mid:#383835} #lift .btn{margin:0 4px 5px 0}</style>
<section class="story" id="notes">
  <h2>The same notes</h2>
  <p>The networks of <a href="cusp.html">the page before</a> have their numbers, as a drum has its notes. The network at 23 is small. It has three places and three notes: 3, which is light, and 0.618 and −1.618, the golden numbers. The network at 67 has six places and six notes. All three notes of 23 are among them.</p>
  <p>So the patterns of 23 can be laid into the patterns of 67. The map that does it keeps everything we have asked about. Light goes to light. The flip goes to the flip, a step goes to a step, and even the lengths are kept. It has been written down and checked ({{map23_67}}).</p>
  <p>How often does that happen? There are 58 networks on our list, and 1653 pairs of them. Compare the notes exactly, in whole numbers, and with their signs under the flip. Leave out 13, which has nothing but light and fits everywhere. Five pairs are left: 23 fits into 67 and into 199, 17 into 113 ({{join17_113}}), 19 into 37 ({{join19_37}}), and 31 into 211 ({{join31_211}}).</p>
  <p>It looks like the beginning of a ladder, with one network climbing into the next. It is not.</p>
</section>
<section class="story" id="step">
  <h2>Ask for another step</h2>
  <p>All these notes belong to one kind of step, folding a curve in two. Fold it in three instead. There are four ways to do it, so there are four doors, light has the number 4, and the same patterns have new numbers. If 23 really sat inside 67, the two would agree on those as well.</p>
  <p>At 23 the two golden patterns have the new numbers −√5 and √5. At 67 the two patterns that matched them have 1.618 and −0.618. Press the button and watch the threads.</p>
</section>
<div class="fig"><div class="controls"><span id="pairs"></span> <button class="btn sm" id="step3">fold in three</button></div><div class="chart"><h4 id="nt-h"></h4><div class="cap">Every dot is a pattern, at its number. Blue: even under the flip. Orange: odd. The threads tie the patterns that agree on folding in two</div><div id="c-notes"></div></div><p class="cap2" id="nt-cap"></p></div>
<section class="story">
  <p>It goes the same way with all five. They were coincidences of a single step. There is a reason why none of them could last. Patterns of matter from two different primes may agree at many steps, but they always disagree at infinitely many. That is a theorem about modular forms, called strong multiplicity one. It does not say where the first disagreement comes. Here it comes at the very next step.</p>
</section>

<section class="story" id="over">
  <h2>How a network really sits inside another</h2>
  <p>There is a way that is no accident. Take the special curves at 167 and give each a mark: one of its four ways to be folded in three. A curve with a mark is a place in a bigger network, the one at 501 = 3 · 167, which has 56 places. Forget the marks, and every place of 501 stands over one of the fifteen at 167, four over each if you count with weights ({{fib501}}).</p>
  <p>And the doors fit. Behind the doors of a place at 501 are places that stand over the doors of the place below ({{hecke501}}). The flip stands over the flip ({{fr501}}). So whatever pattern 167 can carry, 501 can carry too: let every place repeat the number below it. The new pattern has the same note, and light lies over light ({{map167_501}}). Marking the curves with a folding in five instead gives 835 = 5 · 167, and six
  over each ({{map167_835}}).</p>
  <p>Nothing here depends on folding in two. The marks do not care which other step you take. That is the difference between a map and a coincidence.</p>
</section>
<div class="fig"><div class="controls"><label>marks <select id="up" class="btn sm"><option value="501">folding in 3: the network at 501</option><option value="835">folding in 5: the network at 835</option></select></label></div><div class="chart"><h4 id="ov-h"></h4><div class="cap">Bottom row: the fifteen places at 167. Above each: the places that stand over it, wider when they weigh more. Touch one to see its doors and the doors below</div><div id="c-over"></div><div id="lift" style="margin-top:10px"></div></div><p class="cap2" id="ov-cap"></p></div>

<section class="story" id="fifteen">
  <h2>The fifteen primes</h2>
  <p>Look once more at the five pairs. They begin at 17, 19, 23 and 31. Those networks have something in common: their flip moves nothing. Every j is an ordinary number modulo q, so there are no twins to trade. How many networks are like that? On our list there are eleven, and 71 is the last. The primes below 11 are like that too, which makes fifteen in all: 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71. There
  are no others, however far you go ({{oggCurves}}).</p>
</section>
<div class="fig chart"><h4>How many pairs of places the flip trades</h4><div class="cap">One bar for each of the 58 primes. Orange: none</div><div id="c-ogg"></div></div>
<section class="story">
  <p>Andrew Ogg knew this list when he heard Jacques Tits lecture in Paris in 1975. Tits wrote on the board how many elements a certain group would have, the largest of the exceptional finite groups, if it existed. It was later built, and it is called the Monster:</p>
  <p style="text-align:center">2<sup>46</sup> · 3<sup>20</sup> · 5<sup>9</sup> · 7<sup>6</sup> · 11<sup>2</sup> · 13<sup>3</sup> · 17 · 19 · 23 · 29 · 31 · 41 · 47 · 59 · 71</p>
  <p>The same fifteen primes ({{primeFactors_monsterOrder}}). Ogg offered a bottle of Jack Daniel’s to whoever could explain it. The study of such coincidences came to be known as moonshine. Richard Borcherds proved its main conjecture in 1992, and John Duncan and Ken Ono came back to Ogg’s own question in a paper that they called The Jack Daniels Problem.</p>
  <p>The flip is also the measurement of chapter 11. Ask of each place whether it is an ordinary one or one of a pair of twins, and whether a state is even or odd under the swap of the twins: that is reading the flip out. A state that mixes the even part with the odd part loses that mixture when it is read, and keeps everything else. At Ogg’s fifteen primes there are no twins, so reading the flip out changes nothing at all; at every other prime it erases something. That is proved on the supersingular curves themselves, from Ogg’s theorem ({{readout_trivial_iff_monster}}). On the curves the flip is Frobenius, and on the side of the quaternions it is a shift by an element whose square is the prime, up to a unit.</p>
  <p>Some coincidences dissolve when you take one more step. Some turn out to be the first sight of something. You have to take the step to find out.</p>
</section>

<section id="open-s">
  <h2>What is proved, and what is our way of speaking</h2>
  <p class="not"><b>Proved:</b> each step above that carries a name, with the words and hypotheses of its Lean file below. For 17, 19 and 31 what is proved is that their one block of matter is there at the bigger prime. The maps from 167 are proved for the step in two, on the tables that the Lean carries. <b>Computed:</b> that exactly five of the 1653 pairs pass, by dividing whole-number polynomials; the pair 23 and 199, for which no map is written down in Lean; and all numbers of the step in three, from networks built
  from the polynomial Φ₃ on the same places. <b>Known, and not in this library:</b> strong multiplicity one, and what is said about the Monster beyond the primes of its order. <b>Our way of speaking:</b> notes, doors and marks.</p>
  <details class="card"><summary>Every pair, and how close it comes</summary><p class="note" style="margin-top:12px">Row q, column q′. The shade is the share of the notes of q, counted in exact blocks, that q′ has too. The five full ones are ringed. The bright row is 13, which has nothing but light.</p><div id="c-mat"></div></details>
  <details class="card"><summary>The blocks that come back</summary><p class="note" style="margin-top:12px">Over the whole numbers the polynomial of a network breaks into blocks, and a block is kept or lost as a whole. At 17 there is one besides light, at 19 one and at 31 one ({{c17_poly}}, {{c19_poly}}, {{c31_poly}}). These are the blocks of degree up to four that occur at more than one prime.</p><div style="overflow-x:auto"><table class="n" id="btab"></table></div></details>
  <details class="card"><summary>The theorems on this page</summary><p class="note">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files.</p><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + N.NET_JS + r'''
// which levels map into which, as a story (scripts/brandtview.py)
const X = __DATA__, PAIRS = X.joins, NET = {}; X.nets.forEach(L => NET[L.q] = L); let cur = 0, mode = 0, raf = 0, up = 501, sel = 1;
// joint patterns of the steps in two and in three: the flip and a third of π times the second step split what the first leaves together
function joint(L){ const n = L.B.length, S = A => A.map((r, i) => r.map((b, j) => b * Math.sqrt(L.w[j] / L.w[i]))), A = S(L.B), T = S(L.T), E = jacobi(A.map((r, i) => r.map((x, j) => x + Math.PI / 3 * T[i][j] + (L.fr[i] === j ? 60 : 0)))), q = (M, v) => v.reduce((s, x, i) => s + x * M[i].reduce((t, m, j) => t + m * v[j], 0), 0); return E.vecs.map(v => ({a: q(A, v), b: q(T, v), odd: v.reduce((s, x, i) => s + x * v[L.fr[i]], 0) < 0})).sort((x, y) => y.a - x.a); }
const J = {}; Object.values(NET).forEach(L => J[L.q] = joint(L));

function threads([q, r]){ return J[q].map(s => { const t = J[r].filter(t => Math.abs(t.a - s.a) < 1e-6 && t.odd === s.odd); return {s, t: t[0], n: t.length}; }); }
function drawNotes(){ const [q, r] = PAIRS[cur], m = mode, W = 900, H = 300, e2 = 2 * Math.SQRT2, e3 = 2 * Math.sqrt(3), at = p => p.a + (p.b - p.a) * m, XX = v => 70 + (v + 3.7) * (W - 110) / 8, y0 = 92, y1 = 210, lim = e2 + (e3 - e2) * m, lt = 3 + m; let s = `<rect x="${XX(-lim)}" y="40" width="${XX(lim) - XX(-lim)}" height="${H - 88}" fill="var(--s1)" fill-opacity=".08"/>`; [[q, y0], [r, y1]].forEach(([p, y]) => s += `<line x1="60" x2="${W - 20}" y1="${y}" y2="${y}" stroke="var(--line)"/><text x="16" y="${y + 6}" font-size="17" font-weight="600" fill="var(--ink)">${p}</text>`);
  const T = threads(PAIRS[cur]); T.forEach(({s: a, t}) => { const off = Math.abs(at(a) - at(t)) > 1e-3; s += `<line x1="${XX(at(a))}" y1="${y0}" x2="${XX(at(t))}" y2="${y1}" stroke="var(${off ? '--s2' : '--ink'})" stroke-width="2" ${off ? 'stroke-dasharray="6 4"' : ''}/>`; });
  const dot = (p, y, big) => `<circle cx="${XX(at(p))}" cy="${y}" r="${big ? 8 : 6}" fill="var(${Math.abs(p.a - 3) < 1e-9 && !p.odd ? '--ink' : p.odd ? '--s2' : '--s1'})" stroke="var(--panel)" stroke-width="1.5" data-tip="fold in two: ${num(p.a, 4)}; fold in three: ${num(p.b, 4)}"/>`; J[q].forEach(p => s += dot(p, y0, 1)); J[r].forEach(p => s += dot(p, y1, T.some(x => x.t === p))); T.forEach(({s: a, t}) => { s += txt(XX(at(a)), y0 - 16, num(at(a), 3), 'text-anchor="middle" style="fill:var(--ink)"') + txt(XX(at(t)), y1 + 26, num(at(t), 3), 'text-anchor="middle" style="fill:var(--ink)"'); });
  s += [-3, -2, -1, 0, 1, 2, 3, 4].map(v => txt(XX(v), H - 8, num(v), 'text-anchor="middle"')).join(''); svg('c-notes', W, H, 'the notes of two networks', s); $('nt-h').textContent = `${q} and ${r}, folding in ${m > .5 ? 'three' : 'two'}`; $('step3').textContent = m > .5 ? 'fold in two' : 'fold in three'; $('pairs').innerHTML = PAIRS.map((p, i) => `<button class="btn sm${i === cur ? ' on' : ''}" data-i="${i}">${p[0]} in ${p[1]}</button>`).join(' '); $('pairs').querySelectorAll('button').forEach(b => b.onclick = () => { cur = +b.dataset.i; drawNotes(); });
  const sm = T.filter(x => Math.abs(x.s.b - x.t.b) < 1e-6).length; $('nt-cap').textContent = m > .5 ? `Folding in three, ${sm === 1 ? 'only light still agrees' : sm + ' of the threads still hold'}.` : `Folding in two, every pattern of ${q} has its match at ${r}.`; $('c-notes').dataset.ok = PAIRS.every(p => { const t = threads(p); return t.every(x => x.n === 1) && t.filter(x => Math.abs(x.s.b - x.t.b) < 1e-6).length === 1; }) && Object.values(J).every(l => l.every(p => (Math.abs(p.a - 3) < 1e-9 && Math.abs(p.b - 4) < 1e-9) || (Math.abs(p.a) <= e2 + 1e-9 && Math.abs(p.b) <= e3 + 1e-9))); }
$('step3').onclick = () => { cancelAnimationFrame(raf); const a = mode > .5 ? 1 : 0, t0 = performance.now(), go = t => { const u = Math.min(1, (t - t0) / 1400); mode = a + (1 - 2 * a) * (.5 - .5 * Math.cos(Math.PI * u)); drawNotes(); if (u < 1) raf = requestAnimationFrame(go); }; raf = requestAnimationFrame(go); };

// ---------- 501 and 835 over 167 ----------
const D0 = X.c167, S0 = spectrum({B: D0.B, w: D0.m.map(x => 6 / x), fr: D0.fr}), UP = {}; X.up.forEach(L => UP[L.q] = L);
function drawOver(hot){ const L = UP[up], n = L.B.length, m = S0[sel], W = 900, H = up === 501 ? 330 : 400, cw = (W - 30) / 15, hex = v => [1, 3, 5].map(i => parseInt(css(v).slice(i, i + 2), 16)), mid = hex('--mid'), mx = Math.max(...m.v.map(Math.abs)), lt = Math.abs(m.lam - 3) < 1e-9 && !m.odd, col = v => { if (lt) return 'var(--s2)'; const u = v / mx, b = hex(u < 0 ? '--neg' : '--pos'); return 'rgb(' + mid.map((x, i) => Math.round(x + (b[i] - x) * Math.min(1, Math.abs(u)))).join() + ')'; };
  const fib = D0.B.map(() => []); L.deg.forEach((d, c) => fib[d].push(c)); const pos = {}; let s = ''; fib.forEach((f, j) => f.forEach((c, k) => pos[c] = [15 + cw * (j + .5), H - 92 - 34 * k])); const base = j => [15 + cw * (j + .5), H - 34]; const door = hot === undefined ? [] : L.B[hot], below = hot === undefined ? [] : D0.B[L.deg[hot]];
  fib.forEach((f, j) => { const top = pos[f[f.length - 1]][1]; s += `<line x1="${base(j)[0]}" x2="${base(j)[0]}" y1="${H - 34}" y2="${top}" stroke="var(--line)" stroke-width="2"/>`; }); s += `<line x1="10" x2="${W - 10}" y1="${H - 63}" y2="${H - 63}" stroke="var(--line)"/>`;
  if (hot !== undefined){ door.forEach((k, c) => { if (k) s += `<path d="M${pos[hot][0]},${pos[hot][1]}Q${(pos[hot][0] + pos[c][0]) / 2},${Math.min(pos[hot][1], pos[c][1]) - 40} ${pos[c][0]},${pos[c][1]}" fill="none" stroke="var(--ink)" stroke-width="${1 + k}"/>`; }); below.forEach((k, j) => { const a = base(L.deg[hot]), b = base(j); if (k) s += `<path d="M${a[0]},${a[1]}Q${(a[0] + b[0]) / 2},${a[1] + 34} ${b[0]},${b[1]}" fill="none" stroke="var(--ink)" stroke-width="${1 + k}"/>`; }); }
  for (let c = 0; c < n; c++){ const r = 3.2 * Math.sqrt(L.m[c]) + 5; s += `<circle data-c="${c}" cx="${pos[c][0]}" cy="${pos[c][1]}" r="${r}" fill="${col(m.v[L.deg[c]])}" stroke="var(--ink)" stroke-width="${c === hot || door[c] ? 2.6 : 1}" style="cursor:pointer"/>`; } D0.m.forEach((x, j) => s += `<circle cx="${base(j)[0]}" cy="${base(j)[1]}" r="${3.2 * Math.sqrt(x) + 5}" fill="${col(m.v[j])}" stroke="var(--ink)" stroke-width="${below[j] || (hot !== undefined && L.deg[hot] === j) ? 2.6 : 1}"/>`);
  svg('c-over', W, H, 'the network at ' + up + ' over the network at 167', s); $('c-over').querySelectorAll('[data-c]').forEach(e => { e.addEventListener('pointerenter', () => { if (hot !== +e.dataset.c) drawOver(+e.dataset.c); }); e.addEventListener('click', () => drawOver(+e.dataset.c)); }); $('ov-h').textContent = `The ${n} places at ${up} over the fifteen at 167`;
  const v = L.deg.map(d => m.v[d]), Bv = L.B.map(r => r.reduce((a, b, j) => a + b * v[j], 0)), k = up / 167 + 1; $('c-over').dataset.ok = Bv.every((x, c) => Math.abs(x - m.lam * v[c]) < 1e-6 * mx) && fib.every((f, j) => f.reduce((a, c) => a + L.m[c], 0) === k * D0.m[j]) && L.deg.every((d, c) => L.deg[L.fr[c]] === D0.fr[d]) && L.B.every((r, c) => D0.B[L.deg[c]].every((b, j) => fib[j].reduce((a, x) => a + r[x], 0) === b));
  $('lift').innerHTML = '<span class="muted" style="margin-right:8px">the pattern</span>' + S0.map((e, i) => `<button class="btn sm${i === sel ? ' on' : ''}" data-i="${i}">${num(e.lam, 3)}</button>`).join(''); $('lift').querySelectorAll('button').forEach(b => b.onclick = () => { sel = +b.dataset.i; drawOver(); }); $('ov-cap').textContent = `The pattern with the number ${num(m.lam, 4)}, repeated upwards. A step multiplies it by the same number above and below.`; }
$('up').addEventListener('input', () => { up = +$('up').value; drawOver(); });

// ---------- the primes whose flip moves nothing ----------
{ const W = 900, H = 230, n = X.moved.length, w = (W - 50) / n, mx = Math.max(...X.moved.map(x => x[1])); let s = ''; X.moved.forEach(([q, k], i) => { const x = 36 + i * w, h = k ? (H - 74) * k / mx : 5, zero = k === 0; s += `<rect x="${x}" y="${H - 44 - h}" width="${w - 3}" height="${h}" fill="var(${zero ? '--s2' : '--s1'})" data-tip="q = ${q}: ${k} pair${k === 1 ? '' : 's'}"/>`; if (zero || i % 8 === 7) s += `<text transform="translate(${x + w / 2 + 3},${H - 34}) rotate(60)" font-size="11" fill="var(${zero ? '--s2' : '--muted'})" ${zero ? 'font-weight="600"' : ''}>${q}</text>`; }); [0, 4, 8].filter(v => v <= mx).forEach(v => s += txt(28, H - 40 - (H - 74) * v / mx, v, 'text-anchor="end"')); svg('c-ogg', W, H, 'pairs of places traded by the flip at 58 primes', s); $('c-ogg').dataset.ok = X.moved.filter(x => !x[1]).map(x => x[0]).join() === '11,13,17,19,23,29,31,41,47,59,71'; }

// ---------- folds ----------
{ const Q = X.qs, n = Q.length, W = 760, c = (W - 40) / n; let s = ''; Q.forEach((q, i) => Q.forEach((r, j) => { if (j > i){ const f = X.near[i][j - i - 1], j5 = PAIRS.some(p => p[0] === q && p[1] === r); s += `<rect x="${36 + j * c}" y="${4 + i * c}" width="${c - .6}" height="${c - .6}" fill="var(--s1)" fill-opacity="${(.06 + .94 * f).toFixed(2)}" ${j5 ? 'stroke="var(--s2)" stroke-width="2.4"' : ''} data-tip="${q} in ${r}: ${Math.round(100 * f)} %"/>`; } })); Q.forEach((q, i) => { if (i % 4 === 0) s += txt(32, 4 + i * c + 10, q, 'text-anchor="end"'); }); svg('c-mat', W, W - 30, 'every pair of levels', s); }
{ const poly = c => { const d = c.length - 1, sup = '⁰¹²³⁴⁵⁶⁷⁸⁹'; return c.map((a, i) => { const e = d - i; if (!a) return ''; const m = Math.abs(a); return (a < 0 ? ' − ' : i ? ' + ' : '') + (m === 1 && e ? '' : m) + (e ? 'x' + (e > 1 ? sup[e] : '') : ''); }).join('').trim(); }; $('btab').innerHTML = '<tr><th>block</th><th style="text-align:left">numbers</th><th>under the flip</th><th style="text-align:left">at the primes</th></tr>' + X.shared.map(b => `<tr><td>${poly(b.c)}</td><td style="text-align:left">${b.r.map(x => num(x, 3)).join(', ')}</td><td>${b.s > 0 ? 'even' : 'odd'}</td><td style="text-align:left">${[...new Set(b.at)].join(', ')}</td></tr>`).join(''); }
drawNotes(); drawOver(); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => drawOver());
'''


def main():
    L, bad, primes = levels()
    assert not bad and len(L) == 58
    lev = []
    for x in L:
        s = sectors(x)
        lev.append({'q': x['q'], 'moved': sum(1 for i in range(x['n']) if x['fr'][i] > i), 'sec': {sg: {'poly': s[sg]['poly'], 'blocks': blocks_of(s[sg]['poly'], s[sg]['roots'])} for sg in (1, -1)}})
    joins, near = [], []
    for i, a in enumerate(lev):                                                         # every pair q < q′: exact divisibility in both sectors, and how much of q is there
        row, deg = [], sum(len(a['sec'][sg]['poly']) - 1 for sg in (1, -1))
        for b in lev[i + 1:]:
            if a['q'] != 13 and all(pdiv(b['sec'][sg]['poly'], a['sec'][sg]['poly']) is not None for sg in (1, -1)):
                joins.append([a['q'], b['q']])
            have = 0
            for sg in (1, -1):
                rem = b['sec'][sg]['poly']
                for blk in a['sec'][sg]['blocks']:
                    d = pdiv(rem, blk['c'])
                    if d is not None:
                        rem, have = d, have + len(blk['c']) - 1
            row.append(round(have / deg, 3))
        near.append(row)
    assert joins == [[17, 113], [19, 37], [23, 67], [23, 199], [31, 211]], joins
    joins = [[23, 67], [23, 199], [17, 113], [19, 37], [31, 211]]
    occ = {}
    for x in lev:
        for sg in (1, -1):
            for blk in x['sec'][sg]['blocks']:
                if not blk.get('rest'):
                    occ.setdefault((sg, tuple(blk['c'])), {'s': sg, 'c': list(blk['c']), 'r': [round(v, 6) for v in blk['r']], 'at': []})['at'].append(x['q'])
    shared = sorted([v for v in occ.values() if len(set(v['at'])) > 1 and v['c'] != [1, -3]], key=lambda v: (len(v['c']), -len(v['at']), v['c']))
    nets = []
    for q in sorted({q for p in joins for q in p}):
        pl, _, B, w, fr = SS.network(q)
        T, r = SS.step3(q, pl), range(len(pl))
        assert all(T[i][j] * w[j] == T[j][i] * w[i] and T[fr[i]][fr[j]] == T[i][j] and sum(B[i][k] * T[k][j] for k in r) == sum(T[i][k] * B[k][j] for k in r) for i in r for j in r)
        nets.append({'q': q, 'B': B, 'T': T, 'w': w, 'fr': fr})
    up = composite()
    assert [u['q'] for u in up] == [501, 835] and all(u['ok'] for u in up)
    c167 = next(x for x in L if x['q'] == 167)
    data = {'joins': joins, 'near': near, 'qs': [x['q'] for x in lev], 'moved': [[x['q'], x['moved']] for x in lev], 'shared': shared, 'nets': nets,
            'up': [{k: u[k] for k in ('q', 'B', 'm', 'fr', 'deg')} for u in up], 'c167': {k: c167[k] for k in ('B', 'm', 'fr')}}
    print(f'brandtview: {len(lev) * (len(lev) - 1) // 2} pairs, {len(joins)} joins besides level 13, none of them kept by the step in three')
    N.build('brandt', 'Which levels map into which', CITED, BODY, SCRIPT.replace('__DATA__', json.dumps(data, ensure_ascii=False, separators=(',', ':'))),
            [('notes', 'The same notes'), ('step', 'Another step'), ('over', 'One inside another'), ('fifteen', 'The fifteen primes'), ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
