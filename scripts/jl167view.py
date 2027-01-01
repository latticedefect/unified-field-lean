#!/usr/bin/env python3
"""scripts/jl167view.py — write dag/viewer/jl167.html: Jacquet–Langlands at 167, live.

`RH.JL167` (Vendor/Whole/Dec31/JL167/): charpoly(T_q | S₂(Γ₀(167)))·(X − (q + 1)) = charpoly(B_q(167)) at every prime q ≠ 167, one eigenform to each pattern of the network.
Two sides that are computed apart. The network: the matrices B_q(167), q < 100, read from the tree's Lean on every run (isoNbr167, B3_167, brandt167q5 … q97); the page finds the patterns of the step at 2
and applies every other step to them. The forms: scripts/data/jl167_forms.json, from PARI's modular symbols, which use no supersingular curve. The page compares the two lists and the integer polynomials.
Theorems are read from the Lean files on every run, with their axioms (dag/viewer/jl167.axioms.out, which `--axioms` rewrites, one Lean process under scripts/memguard.sh).
No library, no network access. Run from the repo root with /usr/bin/python3."""
import json, math, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
sys.path.insert(0, P('scripts'))
import racketview as RV, receiptlib as RL, viewer_nav

OUT, AXF = P('dag', 'viewer', 'jl167.html'), P('dag', 'viewer', 'jl167.axioms.out')
CITED = [('Bridge', ['sj_mem', 'hecke_entry']), ('JL', ['jl167_charpoly', 'jl167_charpoly_explicit']), ('Pair', ['brandt_kill_pair', 'brandt_pair_eigen']), ('AllPrimes', ['cq_eq_dq', 'jl167_joint', 'jl167_every_prime'])]
Y = 'Vendor/Whole/Nov17/YmGapNewer/'


def network():
    """B_q(167) for the 25 primes q < 100, and the fifteen j's, from the Lean sources."""
    read = lambda f: open(P(f), encoding='utf-8').read()
    c = read(Y + 'Level167Curves.lean')
    nb = [[int(x) for x in r.split(',')] for r in re.findall(r'!\[(\d+, \d+, \d+)\]', c[c.index('def isoNbr167'):c.index('theorem brandt167_eq_card_isoNbr')])]
    j = [(int(a), int(b)) for a, b in re.findall(r'⟨(\d+), (\d+)⟩', c[c.index('def ssJ167'):c.index('theorem ssJ167_zero')])]
    N = {2: [[r.count(k) for k in range(15)] for r in nb]}
    b = read('Vendor/Nov01/RicciBrandt/BrandtMatrix167.lean')
    b = b[b.index('def B3_167'):]
    N[3] = [[int(x) for x in r.split(',')] for r in b[b.index('!![') + 3:b.index(']')].split(';')]
    for f in 'ab':
        for m in re.finditer(r'def brandt167q(\d+) : Fin 15 → Fin 15 → ℕ :=\s*(!\[.*?\]\])', read(f'{Y}Ramanujan167{f}.lean'), re.S):
            N[int(m.group(1))] = [[int(x) for x in re.findall(r'\d+', r)] for r in re.findall(r'!\[([\d,\s]+)\]', m.group(2))]
    for q, m in N.items():
        if len(m) != 15 or any(len(r) != 15 or sum(r) != q + 1 for r in m):
            sys.exit(f'jl167: the matrix at {q} is not 15 by 15 with rows adding to {q + 1}')
    if len(j) != 15 or len(N) != 25:
        sys.exit('jl167: the Lean sources do not give 15 curves and 25 primes')
    return N, [str(a) + (f'+{b}i' if b else '') for a, b in j]


def layout(B):
    """Places for the fifteen curves: distances on the page as near as can be to distances along the steps at 2."""
    n, far = 15, 99
    d = [[0 if a == b else 1 if B[a][b] or B[b][a] else far for b in range(n)] for a in range(n)]
    for k in range(n):
        for a in range(n):
            for b in range(n):
                d[a][b] = min(d[a][b], d[a][k] + d[k][b])
    best = None
    for s in range(12):
        x = [[3 * math.cos(2 * math.pi * ((i * (s + 1) * 7 + s) % 15) / 15 + s), 2 * math.sin(2 * math.pi * ((i * (s + 1) * 7 + s) % 15) / 15 + s)] for i in range(n)]
        for it in range(500):
            for i in range(n):
                X = Y_ = W = 0
                for k in range(n):
                    if k != i:
                        w, r = d[i][k] ** -2, math.hypot(x[i][0] - x[k][0], x[i][1] - x[k][1]) or 1e-6
                        X += w * (x[k][0] + d[i][k] * (x[i][0] - x[k][0]) / r); Y_ += w * (x[k][1] + d[i][k] * (x[i][1] - x[k][1]) / r); W += w
                x[i] = [X / W, Y_ / W]
        e = sum((math.hypot(x[i][0] - x[k][0], x[i][1] - x[k][1]) / d[i][k] - 1) ** 2 for i in range(n) for k in range(i))
        if best is None or e < best[0]:
            best = (e, x)
    x = best[1]
    for _ in range(300):   # no two curves closer than three quarters of a step
        for i in range(n):
            for k in range(i):
                dx, dy = x[i][0] - x[k][0], x[i][1] - x[k][1]
                r = math.hypot(dx, dy) or 1e-6
                if r < .85:
                    u = (.85 - r) / 2 / r
                    x[i] = [x[i][0] + u * dx, x[i][1] + u * dy]; x[k] = [x[k][0] - u * dx, x[k][1] - u * dy]
    mx, my = (sum(p[i] for p in x) / n for i in (0, 1))
    t = .5 * math.atan2(2 * sum((p[0] - mx) * (p[1] - my) for p in x), sum((p[0] - mx) ** 2 - (p[1] - my) ** 2 for p in x))
    x = [((p[0] - mx) * math.cos(t) + (p[1] - my) * math.sin(t), (p[1] - my) * math.cos(t) - (p[0] - mx) * math.sin(t)) for p in x]
    lo, hi = [min(p[i] for p in x) for i in (0, 1)], [max(p[i] for p in x) for i in (0, 1)]
    return [[round((p[i] - lo[i]) / (hi[i] - lo[i]), 4) for i in (0, 1)] for p in x]


def main():
    T = RV.theorems('jl167', 'Vendor/Whole/Dec31/JL167/', CITED, AXF)
    N, j = network()
    F = json.load(open(P('scripts', 'data', 'jl167_forms.json'), encoding='utf-8'))
    if F['primes'] != sorted(N):
        sys.exit('jl167: the two sides do not have the same primes')
    if max(v for m in N.values() for r in m for v in r) > 74:
        sys.exit('jl167: an entry is too large for the page\'s packing')
    blob = {'P': F['primes'], 'B': [''.join(chr(48 + v) for r in N[q] for v in r) for q in F['primes']], 'j': j, 'xy': layout(N[2]), 'poly': F['charpoly'], 'forms': [f['a'] for f in F['forms']], 'gold': [f['deg'] == 2 for f in F['forms']]}
    footer = ('Generated by <span class="mono">scripts/jl167view.py</span>; the theorems and the 25 step matrices are read from the Lean files on every run, the axioms from <span class="mono">dag/viewer/jl167.axioms.out</span>. '
              'The forms are PARI’s, in <span class="mono">scripts/data/jl167_forms.json</span>. The comparisons made in the page illustrate the theorem at 25 primes; the theorem is for all of them.')
    out = RL.page('jl167.html', 'Fifteen curves, fourteen waves', [('net-s', 'The network'), ('score-s', 'Every prime'), ('why-s', 'Who is whose'), ('exact-s', 'Digit for digit'), ('open-s', 'What is not here'), ('thm-s', 'The theorems')],
                  RV.fill('jl167', RV.CSS + BODY, T), footer, blob, SCRIPT)
    with open(OUT, 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'jl167: {len(T)} theorems named, all on the standard axioms; 25 primes; wrote dag/viewer/jl167.html ({len(out) // 1024} KB)')
    viewer_nav.main()


BODY = r'''
<style>.big{font-size:17px;line-height:1.6;max-width:820px;margin:0 0 14px} .eq{font-family:var(--mono);font-size:15.5px;text-align:center;margin:16px 0;overflow-x:auto}
#tones{display:flex;flex-wrap:wrap;gap:5px} #tones button,#chips button{font:12.5px var(--mono);padding:4px 8px;border-radius:7px;border:1px solid var(--line);background:var(--panel);color:var(--ink);cursor:pointer} #tones button[aria-pressed="true"],#chips button[aria-pressed="true"]{border-color:var(--accent);box-shadow:inset 0 0 0 1px var(--accent);font-weight:600}
#tones button.g{color:#b8860b} @media (prefers-color-scheme: dark){#tones button.g{color:#e6b94a}} #chips{display:flex;flex-wrap:wrap;gap:5px;margin:10px 0} #chips button .ok{color:var(--s3)} table.poly{border-collapse:collapse;font:12.5px var(--mono);width:100%} table.poly td,table.poly th{text-align:right;padding:3px 10px;border-top:1px solid var(--line)} table.poly th{font-family:var(--sans);font-weight:500;color:var(--muted);border:0}
.stage.net{grid-template-columns:7fr 4fr} @media (max-width:820px){.stage.net{grid-template-columns:1fr}}</style>
<section id="net-s">
  <h2>A network that keeps fourteen secrets</h2>
  <p class="big">Here are fifteen curves. They are all the supersingular elliptic curves in characteristic 167, and each prime <span class="mono">q</span> joins every one of them to <span class="mono">q + 1</span> neighbours. Paint the curves any way you like, blue for too much and orange for too little. A step replaces each curve’s paint by the average over its neighbours.</p>
  <p class="big">Most paintings are scrambled by a step. Fourteen are not: they come back in the same shape, only fainter, some with the colours exchanged. These are the network’s tones. Choose one and take a step. Then take a step at another prime.</p>
  <div id="tones" role="group" aria-label="which pattern"></div>
  <div class="ctl"><label>step at the prime <select id="q"></select></label><button id="step">Take a step</button><button id="fresh">Paint it again</button><button id="mix">Scramble the paint</button></div>
  <div class="stage net">
    <div class="chart"><h4>The fifteen curves</h4><div class="cap" id="netcap"></div><canvas id="net" width="980" height="600" role="img" aria-label="the network of fifteen curves with a pattern painted on it"></canvas></div>
    <div class="chart"><h4>Before the step, and after</h4><div class="cap">One bar for each curve. The faint bars are the paint before</div><div id="bars"></div><p class="say" id="say"></p></div>
  </div>
  <p class="note">The even coat is a fifteenth: it never changes at all. Everything else fades, and how fast is the network’s gap. The two tones in gold paint only four curves, the ones whose <span class="mono">j</span> is not a plain number mod 167. Those come in two mirror pairs, and the two gold patterns are the only ones that count a curve against its mirror image.</p>
</section>

<section id="score-s">
  <h2>The same pattern, at every prime, is a modular form</h2>
  <p class="big">The pattern was found with the step at 2. Nothing you can see obliges it to survive the step at 3, where the curves have other neighbours, or at 97, where nearly everyone is joined to everyone. It survives them all. So each tone has a number at each prime: how much is left, and with which sign.</p>
  <p class="big">Now forget the curves. A modular form is a function on the upper half-plane with a great deal of symmetry, and the forms of level 167 can be worked out without ever meeting a supersingular curve. There are fourteen basic ones. Each comes with one number for every prime.</p>
  <div class="chart"><h4 id="scoreh"></h4><div class="cap"><span class="ax1">Dots</span>: what the step leaves of this pattern, worked out in this page from the network. <span class="ax2">Rings</span>: the numbers of one modular form, worked out elsewhere. Click a prime to step there</div><div id="score"></div></div>
  <p class="say" id="sayscore"></p>
  <p class="big" style="margin-top:14px">Every dot sits in its ring. That is a theorem, for every prime but 167 itself and not only for the 25 drawn: one form for each pattern, and the same one for all primes at once ({{jl167_joint}}, {{cq_eq_dq}}). Each number is also smaller than <span class="mono">2√q</span>, the edge of the chart, which is Ramanujan’s bound.</p>
</section>

<section id="why-s">
  <h2>How do you know who is whose?</h2>
  <p class="big">Suppose you have only the two lists at one prime, fourteen numbers from the curves and fourteen from the forms, and they agree. That is less than it seems. It does not say that the pattern which has the third number at 2 is the one which has the third number at 5. Perhaps each prime shuffles the partners.</p>
  <p class="big">The proof asks a better question. Do a step at <span class="mono">q</span> and add <span class="mono">k</span> steps at 2. For a pattern that gives the number <span class="mono">a<sub>q</sub> + k·a<sub>2</sub></span>, which is a straight line in <span class="mono">k</span>, with the slope given by the step at 2. On the other side stand the forms’ own numbers for the same mixture. Any relation they satisfy, the network satisfies too ({{brandt_kill_pair}}), so at every whole number <span class="mono">k</span> the line has to pass through one of them ({{brandt_pair_eigen}}).</p>
  <div class="ctl"><label>the prime q <select id="wq"></select></label><button id="wrong" aria-pressed="false">Shuffle the partners</button></div>
  <div class="chart"><h4>Fourteen lines through fourteen numbers, again and again</h4><div class="cap"><span class="ax1">Lines</span>: the network. <span class="ax2">Rings</span>: the forms, at each whole k. A red cross is a place where a line misses them all</div><div id="lines"></div></div>
  <p class="say" id="saylines"></p>
  <p class="big" style="margin-top:14px">Two lines with different slopes meet once. So a wrong partner can pass the test at a few values of <span class="mono">k</span>, and there are infinitely many. Only the right one passes them all.</p>
</section>

<section id="exact-s">
  <h2>Digit for digit</h2>
  <p class="big">Fourteen numbers that agree to twelve decimals could still be a near miss. Whole numbers cannot. Multiply out the fifteen tones of the step at <span class="mono">q</span>, and the result is a polynomial with whole coefficients. Do the same with the forms, and put in one factor for the even coat:</p>
  <p class="eq">charpoly(T<sub>q</sub> on the forms) · (X − (q + 1)) = charpoly(the step at q)</p>
  <p class="big">This is the theorem, for every prime <span class="mono">q ≠ 167</span> ({{jl167_every_prime}}). Below, the right side is multiplied out in this page from the network, in exact arithmetic. The left side comes from the forms.</p>
  <div id="chips" role="group" aria-label="which prime"></div>
  <div class="chart scroll"><table class="poly"><thead><tr><th>power of X</th><th>from the curves</th><th>from the forms</th><th></th></tr></thead><tbody id="poly"></tbody></table></div>
  <p class="say" id="sayexact"></p>
  <p class="note">At 2 the polynomial of the forms is <span class="mono">X² + X − 1</span> times one of degree 12 ({{jl167_charpoly_explicit}}). The first factor is the golden ratio’s: those two tones, marked in gold above, are <span class="mono">1/φ</span> and <span class="mono">−φ</span>, and at every prime their numbers stay in <span class="mono">ℤ[φ]</span>.</p>
</section>

<section id="open-s">
  <h2>What is not here</h2>
  <ul class="open">
    <li><b>Other levels, with this precision.</b> At every prime level the network’s tones are known to be tones of the forms (<span class="mono">RH.Physics.brandt_hecke_exact_every_level</span>), and so is every real tone of the networks at a level <span class="mono">L</span> more (<span class="mono">RH.JLEveryLevel.jl_every_level_real</span>). That the two lists are the same, each as often as the other, is proved here at 167, where the step at 2 has no tone twice.</li>
    <li><b>The prime 167 itself</b>, where the step is Frobenius and not a walk.</li>
    <li>The correspondence is Jacquet and Langlands’s, and for these networks Eichler’s. The proof here stands on Anthropic’s Fermat library, which carries relations from the forms to the curves. That the fifteen curves are all of them, and that the library’s step at 2 is this network’s, is checked on the way ({{sj_mem}}, {{hecke_entry}}).</li>
    <li>The matrices for <span class="mono">q > 2</span> drawn here are the tree’s explicit tables. The theorem is about the steps themselves.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean file.</p>
  <div class="card scroll"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// Jacquet–Langlands at 167 (scripts/jl167view.py). Network: D.B[t] is B_q(167) at q = D.P[t], row i the neighbours of curve i. Forms: D.forms[r][t] is a_q of the r-th eigenform, D.poly[t] charpoly(T_q).
const css = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim(), still = matchMedia('(prefers-reduced-motion: reduce)').matches, n = 15, P = D.P, M = D.B.map(s => [...Array(n)].map((_, i) => [...Array(n)].map((_, k) => s.charCodeAt(i * n + k) - 48)));
const apply = (B, v) => B.map(r => r.reduce((s, b, k) => s + b * v[k], 0)), R = [...Array(n).keys()];
// weights that make every step symmetric: w_i B_ik = w_k B_ki (a curve with more symmetry weighs less)
const w = Array(n).fill(0); w[0] = 1; for (let go = true; go;){ go = false; for (const i of R) for (const k of R) if (w[i] && !w[k] && M[0][i][k]){ w[k] = w[i] * M[0][i][k] / M[0][k][i]; go = true; } } const ws = w.reduce((a, b) => a + b); for (const i of R) w[i] /= ws;
const dot = (a, b) => a.reduce((s, x, i) => s + w[i] * x * b[i], 0), norm = v => Math.sqrt(dot(v, v));
// the patterns: Jacobi's rotations on the symmetric form of the step at 2, and nothing else
const U = (() => { const A = R.map(i => R.map(k => Math.sqrt(w[i] / w[k]) * M[0][i][k])), V = R.map(i => R.map(k => +(i === k))); for (let s = 0; s < 60; s++) for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ if (Math.abs(A[p][q]) < 1e-16) continue; const t = (A[q][q] - A[p][p]) / (2 * A[p][q]), h = (t < 0 ? -1 : 1) / (Math.abs(t) + Math.sqrt(t * t + 1)), c = 1 / Math.sqrt(h * h + 1), z = h * c; for (const k of R){ const a = A[k][p], b = A[k][q]; A[k][p] = c * a - z * b; A[k][q] = z * a + c * b; } for (const k of R){ const a = A[p][k], b = A[q][k]; A[p][k] = c * a - z * b; A[q][k] = z * a + c * b; } for (const k of R){ const a = V[k][p], b = V[k][q]; V[k][p] = c * a - z * b; V[k][q] = z * a + c * b; } } return R.map(r => ({ l: A[r][r], v: R.map(i => V[i][r] / Math.sqrt(w[i])) })).sort((a, b) => b.l - a.l); })();
const tone = (v, t) => dot(v, apply(M[t], v)) / dot(v, v);          // what the step at P[t] multiplies the pattern by
const E = U.map(u => P.map((_, t) => tone(u.v, t))), blur = Math.max(...U.flatMap((u, r) => P.map((_, t) => Math.max(...apply(M[t], u.v).map((x, i) => Math.abs(x - E[r][t] * u.v[i]))))));
const form = E.map((e, r) => r === 0 ? null : D.forms.findIndex(f => Math.abs(f[0] - e[0]) < 1e-9)), gap = Math.max(...E.slice(1).flatMap((e, r) => e.map((x, t) => Math.abs(x - D.forms[form[r + 1]][t]))));
let r = 2, t = 0, cur, prev, strength, anim = null, mixed = false, wq = 2, shuffle = false, eq = 1;
const sgn = x => (x < 0 ? '−' : '') + Math.abs(x).toFixed(3), col = x => x >= 0 ? css('--s1') : css('--s2'), peak = v => Math.max(...v.map(Math.abs));
function start(){ cur = U[r].v.slice(); const m = peak(cur); cur = cur.map(x => x / m); prev = cur.slice(); strength = 1; mixed = false; anim = null; draw(); }

// ---------- the network ----------
const XY = D.xy.map(([x, y]) => [80 + 820 * x, 62 + 470 * y]);
function net(s = 1){ const g = $('net').getContext('2d'), B = M[t], q = P[t]; g.clearRect(0, 0, 980, 600); g.lineCap = 'round'; for (const i of R) for (const k of R) if (k > i && (B[i][k] || B[k][i])){ const f = (B[i][k] + B[k][i]) / 2 / (q + 1); g.strokeStyle = css('--muted'); g.globalAlpha = Math.min(.75, .1 + 1.3 * f); g.lineWidth = Math.max(.8, 14 * f); g.beginPath(); g.moveTo(...XY[i]); g.lineTo(...XY[k]); g.stroke(); } g.globalAlpha = 1;
  for (const i of R) if (B[i][i]){ g.strokeStyle = css('--muted'); g.globalAlpha = .6; g.lineWidth = 2; g.beginPath(); g.arc(XY[i][0], XY[i][1] - 30, 17, 0, 7); g.stroke(); g.globalAlpha = 1; }
  // while a step runs, each neighbour's share travels to its curve
  if (anim !== null && s < 1){ for (const i of R) for (const k of R) if (B[i][k] && i !== k){ const e = Math.min(1, s * 1.6), x = XY[k][0] + (XY[i][0] - XY[k][0]) * e, y = XY[k][1] + (XY[i][1] - XY[k][1]) * e; g.fillStyle = col(prev[k]); g.globalAlpha = .9 * (1 - Math.max(0, s - .62) / .38); g.beginPath(); g.arc(x, y, 1.5 + 17 * Math.sqrt(Math.abs(prev[k]) * B[i][k] / (q + 1)), 0, 7); g.fill(); } g.globalAlpha = 1; }
  const e = anim === null ? 1 : Math.max(0, (s - .55) / .45); for (const i of R){ const x = prev[i] + (cur[i] - prev[i]) * e, [X, Y] = XY[i]; g.fillStyle = css('--panel'); g.strokeStyle = css('--muted'); g.lineWidth = 2; g.beginPath(); g.arc(X, Y, 30, 0, 7); g.fill(); g.stroke(); g.fillStyle = col(x); g.beginPath(); g.arc(X, Y, 29 * Math.sqrt(Math.min(1, Math.abs(x))), 0, 7); g.fill(); g.fillStyle = css('--muted'); g.font = '15px ui-monospace,Menlo,monospace'; g.textAlign = 'center'; g.fillText('j = ' + D.j[i], X, Y + 49); }
  $('netcap').innerHTML = `Joined by the step at ${q}: each has ${q + 1} neighbours, some counted more than once. Size is how much paint, <span class="ax1">blue</span> too much, <span class="ax2">orange</span> too little`; }
function bars(){ const W = 400, H = 470, b = W / n, y = v => H / 2 - v * (H / 2 - 14); $('bars').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the paint on each curve before and after the step"><line x1="0" x2="${W}" y1="${H / 2}" y2="${H / 2}" stroke="var(--line)"/>` + R.map(i => { const bar = (v, o, d) => `<rect x="${(i * b + d).toFixed(1)}" width="${(b - 2 * d).toFixed(1)}" y="${Math.min(y(v), y(0)).toFixed(1)}" height="${Math.abs(y(v) - y(0)).toFixed(1)}" fill="var(${v >= 0 ? '--s1' : '--s2'})" opacity="${o}"/>`; return bar(prev[i], .25, 2) + bar(cur[i], 1, 7); }).join('') + '</svg>'; }
function draw(){ net(); bars(); const same = norm(cur) ? Math.abs(dot(cur, prev)) / norm(cur) / norm(prev) : 0, q = P[t]; $('say').innerHTML = prev.every((x, i) => x === cur[i]) ? (mixed ? 'Scrambled paint. Take a step and watch the shape.' : r === 0 ? 'The even coat. Take a step: nothing will happen.' : 'Take a step.') : mixed ? `The shape has changed: after the step at ${q} it is ${(100 * same).toFixed(0)}% like the one before.` : r === 0 ? 'Nothing changed. It never does.' : `Same shape, times <span class="mono">${sgn(E[r][t] / (q + 1))}</span>. ${E[r][t] < 0 ? 'The colours have changed places. ' : ''}Of the first coat, ${(100 * strength).toPrecision(2)}% is left.`; }
function step(){ if (anim !== null) return; prev = cur.slice(); cur = apply(M[t], cur).map(x => x / (P[t] + 1)); if (!mixed) strength *= Math.abs(E[r][t]) / (P[t] + 1); if (still){ draw(); return; } anim = 0; $('say').textContent = ''; }

// ---------- the score ----------
function score(){ const W = 1120, H = 380, x = i => 62 + (W - 90) * i / (P.length - 1), y = v => H / 2 - 8 - v * (H / 2 - 44), e = E[r], f = r ? D.forms[form[r]] : null; let s = `<rect x="40" width="${W - 50}" y="${y(1)}" height="${y(-1) - y(1)}" fill="var(--s3)" opacity=".07"/>` + [1, 0, -1].map(v => `<line x1="40" x2="${W - 10}" y1="${y(v)}" y2="${y(v)}" stroke="var(--line)"/><text x="34" y="${y(v) + 5}" text-anchor="end" font-size="13" fill="var(--muted)">${['−2√q', '0', '2√q'][v + 1]}</text>`).join('');
  P.forEach((q, i) => { const v = e[i] / (2 * Math.sqrt(q)), Y = y(Math.min(1.09, v)); s += `<g class="hit" data-t="${i}" tabindex="0" role="button" aria-label="step at ${q}" style="cursor:pointer"><rect x="${x(i) - 20}" y="0" width="40" height="${H}" fill="var(--accent)" opacity="${i === t ? .12 : 0}"/><line x1="${x(i)}" x2="${x(i)}" y1="${y(0)}" y2="${Y}" stroke="var(--s1)" stroke-width="2" opacity=".45"/>` + (f ? `<circle cx="${x(i)}" cy="${y(f[i] / (2 * Math.sqrt(q)))}" r="10.5" fill="none" stroke="var(--s2)" stroke-width="3"/>` : '') + (v > 1.09 ? `<path d="M${x(i) - 7} ${Y + 6} L${x(i)} ${Y - 6} L${x(i) + 7} ${Y + 6} Z" fill="var(--s1)"/>` : `<circle cx="${x(i)}" cy="${Y}" r="5.5" fill="var(--s1)"/>`) + `<text x="${x(i)}" y="${H - 6}" text-anchor="middle" font-size="14" font-weight="${i === t ? 700 : 400}" fill="var(--ink)">${q}</text></g>`; });
  $('score').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the tone's number at each prime, from the network and from a modular form">${s}</svg>`; $('scoreh').textContent = r ? `The tone that is ${sgn(E[r][0])} at 2, at every prime below 100` : 'The even coat, at every prime below 100';
  $('sayscore').innerHTML = r ? `At ${P[t]}: the network gives <span class="mono">${sgn(e[t])}</span>, the form <span class="mono">${sgn(f[t])}</span>. Over all fourteen tones and 25 primes the largest difference is ${gap.toExponential(0).replace('e-', ' × 10⁻').replace(/⁻(\d+)/, (_, d) => '⁻' + [...d].map(c => '⁰¹²³⁴⁵⁶⁷⁸⁹'[c]).join(''))}, the rounding of the arithmetic.` : 'The even coat is off the chart at every prime: its number is q + 1. It is no cusp form, and it is the one factor X − (q + 1) further down.';
  $('score').querySelectorAll('.hit').forEach(h => { const go = () => { setq(+h.dataset.t); }; h.onclick = go; h.onkeydown = ev => { if (ev.key === 'Enter' || ev.key === ' '){ ev.preventDefault(); go(); } }; }); }

// ---------- who is whose ----------
function lines(){ const W = 1120, H = 470, q = P[wq], K = [-3, -2, -1, 0, 1, 2, 3], a2 = E.slice(1).map(e => e[0]), aq = E.slice(1).map(e => e[wq]), m = aq.length, pick = i => shuffle ? aq[(i + 5) % m] : aq[i], hi = 2 * Math.sqrt(q) + 3 * 2.83, x = k => 60 + (W - 100) * (k + 3) / 6, y = v => H / 2 - 10 - v / hi * (H / 2 - 24); let s = '', miss = 0, hit0 = 0;
  for (const k of K){ s += `<line x1="${x(k)}" x2="${x(k)}" y1="8" y2="${H - 32}" stroke="var(--line)"/><text x="${x(k)}" y="${H - 8}" text-anchor="middle" font-size="14" fill="var(--muted)">${k === 0 ? 'k = 0' : k < 0 ? '−' + -k : k}</text>`; for (const f of D.forms) s += `<circle cx="${x(k)}" cy="${y(f[wq] + k * f[0])}" r="6.5" fill="none" stroke="var(--s2)" stroke-width="2.4"/>`; }
  for (let i = 0; i < m; i++){ const g = D.gold[form[i + 1]]; s += `<line x1="${x(-3)}" y1="${y(pick(i) - 3 * a2[i])}" x2="${x(3)}" y2="${y(pick(i) + 3 * a2[i])}" stroke="var(--s1)" stroke-width="${g ? 3 : 1.7}" opacity="${g ? 1 : .65}"/>`; for (const k of K){ const v = pick(i) + k * a2[i]; if (!D.forms.some(f => Math.abs(f[wq] + k * f[0] - v) < 1e-7)){ miss++; s += `<path d="M${x(k) - 5} ${y(v) - 5} l10 10 m0 -10 l-10 10" stroke="#d33" stroke-width="2.6"/>`; } else if (k === 0) hit0++; } }
  $('lines').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="lines from the network through the numbers of the forms at whole k">${s}</svg>`; $('lines').dataset.miss = miss; $('wrong').setAttribute('aria-pressed', shuffle); $('wrong').textContent = shuffle ? 'Put the partners back' : 'Shuffle the partners';
  $('saylines').innerHTML = shuffle ? `Shuffled. At k = 0 nothing looks wrong: all ${hit0} lines still go through the list at ${q}. Elsewhere they miss ${miss} times out of ${m * 6}.` : `Every line goes through a number of the forms at every k: ${m * 7} places, no miss.`; }

// ---------- digit for digit ----------
const curvePoly = {}, mulB = (A, B) => A.map(a => R.map(k => a.reduce((s, x, i) => x ? s + x * B[i][k] : s, 0n)));
function charpoly(i){ if (curvePoly[i]) return curvePoly[i]; const A = M[i].map(a => a.map(BigInt)), c = [1n]; let X = R.map(a => R.map(b => a === b ? 1n : 0n)); for (let k = 1; k <= n; k++){ const Y = mulB(A, X), tr = R.reduce((s, a) => s + Y[a][a], 0n); c.push(-tr / BigInt(k)); X = Y.map((a, p) => a.map((v, b) => p === b ? v + c[k] : v)); } return curvePoly[i] = c; }
const formPoly = i => { const f = D.poly[i].map(BigInt), e = BigInt(P[i] + 1); return [...f, 0n].map((v, k) => v - (k ? e * f[k - 1] : 0n)); }, agree = i => { const a = charpoly(i), b = formPoly(i); return a.length === b.length && a.every((v, k) => v === b[k]); };
const show = v => (v < 0n ? '−' : '') + (v < 0n ? -v : v).toString().replace(/\B(?=(\d{3})+$)/g, ' ');
function exact(){ const a = charpoly(eq), b = formPoly(eq); $('poly').innerHTML = a.map((v, k) => `<tr><td>${n - k}</td><td>${show(v)}</td><td>${show(b[k])}</td><td style="color:${v === b[k] ? 'var(--s3)' : '#d33'}">${v === b[k] ? '✓' : '✗'}</td></tr>`).join(''); [...$('chips').children].forEach((c, i) => c.setAttribute('aria-pressed', i === eq)); }

// ---------- controls ----------
$('tones').innerHTML = U.map((u, i) => `<button data-r="${i}" class="${i && D.gold[form[i]] ? 'g' : ''}">${i ? sgn(u.l) : 'even'}</button>`).join(''); const press = () => [...$('tones').children].forEach((b, i) => b.setAttribute('aria-pressed', i === r)); $('tones').onclick = ev => { const b = ev.target.closest('button'); if (!b) return; r = +b.dataset.r; press(); start(); score(); };
$('q').innerHTML = P.map((q, i) => `<option value="${i}">${q}</option>`).join(''); $('wq').innerHTML = P.slice(1, 12).map((q, i) => `<option value="${i + 1}">${q}</option>`).join('');
function setq(i){ t = i; $('q').value = i; anim = null; prev = cur.slice(); draw(); score(); } $('q').onchange = () => setq(+$('q').value); $('step').onclick = step; $('fresh').onclick = start; $('mix').onclick = () => { cur = R.map(() => 2 * Math.random() - 1); const m = cur.reduce((s, x, i) => s + w[i] * x, 0); cur = cur.map(x => x - m); const h = peak(cur); cur = cur.map(x => x / h); prev = cur.slice(); mixed = true; anim = null; draw(); };
$('wq').value = wq; $('wq').onchange = () => { wq = +$('wq').value; lines(); }; $('wrong').onclick = () => { shuffle = !shuffle; lines(); };
$('chips').innerHTML = P.map((q, i) => `<button data-i="${i}">${q}<span class="ok"></span></button>`).join(''); $('chips').onclick = ev => { const b = ev.target.closest('button'); if (b){ eq = +b.dataset.i; exact(); } };
press(); start(); score(); lines(); exact(); let done = 0, good = 0; (function next(){ if (done < P.length){ const ok = agree(done); good += ok; $('chips').children[done].querySelector('.ok').textContent = ok ? ' ✓' : ' ✗'; done++; $('sayexact').textContent = `${good} of ${done} primes agree in all sixteen coefficients.`; $('sayexact').dataset.ok = good === P.length; setTimeout(next, 30); } })();
document.body.dataset.check = JSON.stringify({ blur, gap, pairs: new Set(form.slice(1)).size });
let last = 0; function frame(now){ const dt = Math.min(.05, (now - last) / 1000); last = now; if (anim !== null){ anim += dt / 1.25; if (anim >= 1){ anim = null; draw(); } else net(anim); } requestAnimationFrame(frame); } requestAnimationFrame(frame); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { net(); });
'''

if __name__ == '__main__':
    main()
