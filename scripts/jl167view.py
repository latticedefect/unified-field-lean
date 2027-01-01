#!/usr/bin/env python3
"""scripts/jl167view.py — write dag/viewer/jl167.html: Jacquet–Langlands at 167, live.

`RH.JL167` (Vendor/Whole/Dec31/JL167/): charpoly(T_q | S₂(Γ₀(167)))·(X − (q + 1)) = charpoly(B_q(167)) at every prime q ≠ 167, one eigenform to each pattern of the network.
Two sides that are computed apart. The network: the matrices B_q(167), q < 100, read from the tree's Lean on every run (isoNbr167, B3_167, brandt167q5 … q97); the page finds the patterns of the step at 2
and applies every other step to them. The forms: scripts/data/jl167_forms.json, from PARI's modular symbols, which use no supersingular curve. The page compares the two lists and the integer polynomials.
`RH.EdgeModes` (Vendor/Whole/Dec31/EdgeModes/): the 42 links of the step at 2 with the two curves of each and its reverse (`src`, `tgt`, `flp`, read from the Lean), and the modes that live on the links
alone. The page finds them by elimination over ℚ and counts them: 6 currents, reversed by turning a link round, and 7 tensions, which are not.
Theorems are read from the Lean files on every run, with their axioms (dag/viewer/jl167.axioms.out, which `--axioms` rewrites, one Lean process under scripts/memguard.sh).
No library, no network access. Run from the repo root with /usr/bin/python3."""
import json, math, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
sys.path.insert(0, P('scripts'))
import racketview as RV, receiptlib as RL, viewer_nav

OUT, AXF = P('dag', 'viewer', 'jl167.html'), P('dag', 'viewer', 'jl167.axioms.out')
CITED = [('OneLoop/UniverseTransfer', ['potential_det', 'twisted_iff_rotation', 'recollapse_iff_boost', 'mode_universe', 'modes_are_twisted_universes', 'photon_recollapses']), ('ThesisCh7/H167', ['h167']), ('JL167/Bridge', ['sj_mem', 'hecke_entry']), ('JL167/JL', ['jl167_charpoly', 'jl167_charpoly_explicit']), ('JL167/Pair', ['brandt_kill_pair', 'brandt_pair_eigen']), ('JL167/AllPrimes', ['cq_eq_dq', 'jl167_joint', 'jl167_every_prime']),
         ('EdgeModes/Network167', ['edges_are_B167', 'flp_fixed', 'net167_split']), ('EdgeModes/Flip', ['flip_split']), ('EdgeModes/EveryLevel', ['ss_connected', 'ss_nonBipartite', 'split_every_level']), ('EdgeModes/Fricke', ['fricke_sq', 'ssNet_edge', 'fricke_split']), ('OnePrimeDecides/OnePrimeDecides', ['every_level']), ('JLEveryLevel/Level334', ['split_334'])]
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


def links():
    """The 42 links of the step at 2, from the Lean: the curve each starts at, the one it ends at, and its reverse."""
    s = open(P('Vendor/Whole/Dec31/EdgeModes/Network167.lean'), encoding='utf-8').read()
    L = [[int(x) for x in re.search(r'def ' + n + r' : Fin 42 → Fin \d+ := !\[(.*?)\]', s, re.S).group(1).split(',')] for n in ('src', 'tgt', 'flp')]
    a, b, r = L
    if any(len(x) != 42 for x in L) or any(a[r[e]] != b[e] or r[r[e]] != e for e in range(42)):
        sys.exit('jl167: the links in the Lean are not 42 with a reverse each')
    return L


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
    T = RV.theorems('jl167', 'Vendor/Whole/Dec31/', CITED, AXF)
    N, j = network()
    F = json.load(open(P('scripts', 'data', 'jl167_forms.json'), encoding='utf-8'))
    if F['primes'] != sorted(N):
        sys.exit('jl167: the two sides do not have the same primes')
    if max(v for m in N.values() for r in m for v in r) > 74:
        sys.exit('jl167: an entry is too large for the page\'s packing')
    blob = {'L': links(), 'P': F['primes'], 'B': [''.join(chr(48 + v) for r in N[q] for v in r) for q in F['primes']], 'j': j, 'xy': layout(N[2]), 'poly': F['charpoly'], 'forms': [f['a'] for f in F['forms']], 'gold': [f['deg'] == 2 for f in F['forms']]}
    footer = ('Generated by <span class="mono">scripts/jl167view.py</span>; the theorems and the 25 step matrices are read from the Lean files on every run, the axioms from <span class="mono">dag/viewer/jl167.axioms.out</span>. '
              'The forms are PARI’s, in <span class="mono">scripts/data/jl167_forms.json</span>. The comparisons made in the page illustrate the theorem at 25 primes; the theorem is for all of them.')
    out = RL.page('jl167.html', 'Fifteen curves, fourteen waves', [('net-s', 'The network'), ('score-s', 'Every prime'), ('why-s', 'Who is whose'), ('exact-s', 'Digit for digit'), ('link-s', 'The links ring too'), ('uni-s', 'Each tone is a universe'), ('open-s', 'What is not here'), ('thm-s', 'The theorems')],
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
  <p class="big" style="margin-top:14px">Every dot sits in its ring. That is a theorem, for every prime but 167 itself and not only for the 25 drawn: one form for each pattern, and the same one for all primes at once ({{jl167_joint}}, {{cq_eq_dq}}). Each number is also smaller than <span class="mono">2√q</span>, the edge of the chart, which is Ramanujan’s bound. One prime is enough to know: a pattern that stays inside the edge at one prime stays inside at all of them, and the only one that does not is the even coat ({{every_level}}).</p>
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

<section id="link-s">
  <h2>The links ring too</h2>
  <p class="big">So far the paint was on the curves. Put it on the links instead. At the step at 2 there are 42 of them, each link counted once in each direction ({{edges_are_B167}}). Most of what you can paint there is old news: a pattern of the curves, read off at the start of each link or at its end. That makes 29 patterns, the even coat and two copies of the fourteen tones.</p>
  <p class="big">Thirteen are new. They belong to the links alone, and no curve can hear them, because at every curve they add up to nothing ({{net167_split}}). They come in two kinds.</p>
  <div class="ctl" id="kinds"><button data-k="-1" aria-pressed="true">Currents</button><button data-k="1" aria-pressed="false">Tensions</button><span id="picks" style="display:flex;gap:5px"></span><button id="lstir">Stir them together</button></div>
  <div class="stage net">
    <div class="chart"><h4 id="lh"></h4><div class="cap" id="lcap"></div><canvas id="links" width="980" height="620" role="img" aria-label="the network with a pattern on its links"></canvas></div>
    <div class="chart"><h4>Forty-two links</h4><div class="cap">Counted in this page from the list of links</div><div id="lcount"></div><p class="say" id="lsay"></p></div>
  </div>
  <p class="big" style="margin-top:14px"><b>A current</b> runs round a loop and piles up nowhere. Walk a link the other way, and it changes sign. So there is one for each loop of the network that is not put together from others: six. <b>A tension</b> does not care which way you walk. It pushes on some links and pulls on others, and at every curve the two cancel. Seven ({{flip_split}}).</p>
  <p class="big">Six and seven, and not the same, because of two links that are their own reverse: the loop at <span class="mono">j = 58</span>, which is 1728, and the loop at <span class="mono">j = 151</span>, which is 8000 ({{flp_fixed}}). They come from the two curves on which 2 is a square times a unit. Nothing can run round them, since running backwards is the same as running forwards.</p>
  <p class="big">Now look at the modular forms of level <span class="mono">334 = 2 · 167</span>. There are 41 dimensions of them: two copies of the fourteen from level 167, and thirteen new ({{split_334}}). Those thirteen also come in two kinds, by a sign called Atkin and Lehner’s, and a computer says seven and six. The new music of level 334 has exactly the shape of the links of level 167.</p>
  <p class="big">None of this is special to 167. Take the curves at any prime <span class="mono">p</span> and the steps at any other prime. Every such network hangs together in one piece ({{ss_connected}}), and its curves cannot be sorted into two camps with every link going across ({{ss_nonBipartite}}). Both are Ramanujan’s bound at work: a pattern that broke either rule would be too loud. So the links of every one of them ring in the same two ways, in numbers you can read off by counting ({{split_every_level}}).</p>
  <p class="big">And the links are not just a drawing. Each is a point of a modular curve, one of its supersingular points, and every step of the network is carried by one ({{ssNet_edge}}). To walk a link the other way is a symmetry of that curve, Fricke’s, which undoes itself ({{fricke_sq}}). At every pair of primes, the tensions outnumber the currents by one less than the links which are their own reverse ({{fricke_split}}). At 167 there are two of those: seven and six.</p>
</section>

<section id="uni-s">
  <h2>Each tone is a universe</h2>
  <p class="big">Boyle and Turok describe a universe by its size <span class="mono">a</span>, and by one number <span class="mono">K</span> that says how it is curved. It starts at nothing and grows by the rule</p>
  <p class="eq">a′² = a⁴ − K a² + 1.</p>
  <p class="big">A wave that goes along a network is carried from step to step by a little matrix, two numbers by two. Write down its characteristic polynomial, at the square of the size, and you get the right side of that rule ({{potential_det}}). So every tone <span class="mono">λ</span> of the step at 2 is a universe, the one with <span class="mono">K = λ/√2</span> ({{mode_universe}}). Here are the fifteen.</p>
  <div class="ctl" id="ut"></div>
  <div class="ctl"><label>or tune K yourself <input id="uk" type="range" min="-3" max="3" step="0.01" value="0"><span id="ukv" class="mono"></span></label><button id="ug">Begin again</button></div>
  <div class="stage"><div class="chart"><h4>Its size, from the beginning</h4><div class="cap">Time across, size up. Faint: the other tones</div><canvas id="ua" width="820" height="560" role="img" aria-label="the size of each universe against time"></canvas></div>
    <div class="chart"><h4>Where it would turn round</h4><div class="cap">The squares of the sizes at which growth stops. Only a real one can be reached</div><canvas id="ur" width="620" height="560" role="img" aria-label="the two turning points in the complex plane"></canvas></div></div>
  <p class="say" id="us"></p>
  <p class="big">A universe can only turn back at a size that is a real number. For the fourteen waves the turning points are on the circle, off the real line, and so they never do. That is Ramanujan’s bound, said about universes: at every odd prime level, every tone but the even one is a universe that never turns ({{modes_are_twisted_universes}}), and its matrix is a rotation ({{twisted_iff_rotation}}). The even tone, the coat that is the same everywhere, is outside the bound. Its matrix is a boost, and its universe stops growing and falls back ({{recollapse_iff_boost}}, {{photon_recollapses}}).</p>
  <p class="note">The two kinds meet at <span class="mono">K = 2</span>, Einstein’s universe that stands still. The theorem is for the step at 2, at every odd prime level, and leaves out that edge.</p>
</section>

<section id="open-s">
  <h2>What is not here</h2>
  <ul class="open">
    <li><b>Other levels, with this precision.</b> At every prime level the network’s tones are known to be tones of the forms (<span class="mono">RH.Physics.brandt_hecke_exact_every_level</span>), and so is every real tone of the networks at a level <span class="mono">L</span> more (<span class="mono">RH.JLEveryLevel.jl_every_level_real</span>). That the two lists are the same, each as often as the other, is proved here at 167, where the step at 2 has no tone twice.</li>
    <li><b>The thirteen forms one by one.</b> That the new patterns on the links <i>are</i> the new forms of level 334 is not proved in Lean. The counts agree, and so do the signs, which on the side of the forms were computed in Sage.</li>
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

// ---------- the links ring too ----------
const [LS, LT, LF] = D.L, NE = 42, EE = [...Array(NE).keys()];
// reduced echelon form over ℚ (small integers: doubles are exact enough, and every entry is checked below); the null vectors, one for each free column, in the column order given
function nul(rows, m, ord){ const A = rows.map(x => ord.map(c => x[c])), piv = []; let r0 = 0; for (let c = 0; c < m && r0 < A.length; c++){ let p = -1; for (let i = r0; i < A.length; i++) if (Math.abs(A[i][c]) > 1e-9 && (p < 0 || Math.abs(A[i][c]) > Math.abs(A[p][c]))) p = i; if (p < 0) continue; [A[r0], A[p]] = [A[p], A[r0]]; const v = A[r0][c]; A[r0] = A[r0].map(x => x / v); for (let i = 0; i < A.length; i++) if (i !== r0 && Math.abs(A[i][c]) > 1e-12){ const f = A[i][c]; A[i] = A[i].map((x, k) => x - f * A[r0][k]); } piv.push(c); r0++; } const out = []; for (let c = 0; c < m; c++) if (!piv.includes(c)){ const v = Array(m).fill(0); v[ord[c]] = 1; piv.forEach((p, i) => { v[ord[p]] = -A[i][c]; }); out.push(v); } return out; }
const rank = rows => rows[0].length - nul(rows, rows[0].length, [...Array(rows[0].length).keys()]).length;
const inc = [...R.map(v => EE.map(e => +(LS[e] === v))), ...R.map(v => EE.map(e => +(LT[e] === v)))], turnRows = s => EE.map(e => EE.map(k => +(k === LF[e]) - s * +(k === e)));
// the patterns with the fewest links: many orders of the columns, then the shortest independent ones
function modes(s){ const rows = [...inc, ...turnRows(s)], seen = new Map(); let sd = 7; const rnd = () => (sd = (sd * 48271) % 2147483647) / 2147483647; for (let k = 0; k < 90; k++){ const ord = EE.slice(); if (k) for (let i = NE - 1; i > 0; i--){ const j = Math.floor(rnd() * (i + 1)); [ord[i], ord[j]] = [ord[j], ord[i]]; } for (let v of nul(rows, NE, ord)){ const h = peak(v), f = v.find(x => Math.abs(x) > 1e-9); v = v.map(x => Math.abs(x) < 1e-9 ? 0 : x / h * Math.sign(f)); seen.set(v.map(x => x.toFixed(3)).join(), v); } } const all = [...seen.values()].sort((a, b) => a.filter(x => x).length - b.filter(x => x).length), B = []; for (const v of all){ if (rank([...B, v]) > B.length) B.push(v); } return B; }
const MD = {'-1': modes(-1), '1': modes(1)}, dims = {old: rank(inc), neu: NE - rank(inc), cur: MD[-1].length, ten: MD[1].length};
let kind = -1, which = 0, mode, clock = 0; const pairs = EE.filter(e => LF[e] >= e);   // one of each pair of directions
const bulge = (e, s) => { const a = LS[e], b = LT[e]; if (a !== b){ const [x0, y0] = XY[a], [x1, y1] = XY[b]; return [x0 + (x1 - x0) * s, y0 + (y1 - y0) * s]; } const [x, y] = XY[a], dir = a === 0 ? 1 : -1, rr = 21, an = 2 * Math.PI * s; return [x + rr * Math.sin(an), y + dir * (12 + rr - rr * Math.cos(an))]; };
function linkDraw(){ const g = $('links').getContext('2d'), cur = kind < 0; g.clearRect(0, 0, 980, 620); g.lineCap = 'round'; for (const e of pairs){ const v = mode[e], on = Math.abs(v) > 1e-9; g.strokeStyle = on ? (cur ? css('--s3') : col(v)) : css('--muted'); g.globalAlpha = on ? (cur ? .35 : .8 + .2 * Math.sin(clock * 3) * Math.sign(v)) : .22; g.lineWidth = on ? (cur ? 9 : 4 + 9 * Math.abs(v)) : 2.5; g.beginPath(); for (let i = 0; i <= 30; i++){ const p = bulge(e, i / 30); i ? g.lineTo(...p) : g.moveTo(...p); } g.stroke(); g.globalAlpha = 1;
    if (on && cur){ const d = Math.sign(v), n0 = LS[e] === LT[e] ? 5 : Math.max(3, Math.round(Math.hypot(XY[LS[e]][0] - XY[LT[e]][0], XY[LS[e]][1] - XY[LT[e]][1]) / 34)); g.fillStyle = css('--s3'); for (let i = 0; i < n0; i++){ let s = ((i + clock * 1.5 * Math.abs(v)) / n0) % 1; if (d < 0) s = 1 - s; g.beginPath(); g.arc(...bulge(e, s), 3.5 + 4.5 * Math.sqrt(Math.abs(v)), 0, 7); g.fill(); } } }
  for (const i of R){ const [X, Y] = XY[i]; g.fillStyle = css('--panel'); g.strokeStyle = css('--muted'); g.lineWidth = 2; g.beginPath(); g.arc(X, Y, 15, 0, 7); g.fill(); g.stroke(); g.fillStyle = css('--muted'); g.font = '15px ui-monospace,Menlo,monospace'; g.textAlign = i ? 'center' : 'left'; g.fillText(D.j[i], i ? X : X + 24, i ? Y + 34 : Y + 6); } }
function linkSet(){ const sums = inc.map(x => x.reduce((s, c, e) => s + c * mode[e], 0)), bad = peak(sums), n = pairs.filter(e => Math.abs(mode[e]) > 1e-9).length, flip = Math.max(...EE.map(e => Math.abs(mode[LF[e]] - kind * mode[e]))); $('links').dataset.ok = bad < 1e-9 && flip < 1e-9; $('lh').textContent = kind < 0 ? 'A current' : 'A tension'; $('lcap').innerHTML = kind < 0 ? 'Beads run the way the current goes. Grey links carry none' : '<span class="ax1">Blue</span> pushes, <span class="ax2">orange</span> pulls. Width is how much. Grey links do neither'; $('lsay').innerHTML = kind < 0 ? `It runs on ${n} link${n > 1 ? 's' : ''}. At every curve, as much comes in as goes out.` : `It is on ${n} links. At every curve, push and pull add up to nothing.`;
  $('picks').innerHTML = MD[kind].map((_, i) => `<button data-i="${i}" aria-pressed="${i === which}">${i + 1}</button>`).join(''); document.querySelectorAll('#kinds [data-k]').forEach(b => b.setAttribute('aria-pressed', +b.dataset.k === kind)); linkDraw(); }
const choose = (k, i) => { kind = k; which = i; mode = MD[k][i]; linkSet(); }; $('kinds').onclick = ev => { const b = ev.target.closest('button'); if (!b) return; if (b.dataset.k) choose(+b.dataset.k, 0); else if (b.dataset.i) choose(kind, +b.dataset.i); }; $('lstir').onclick = () => { const c = MD[kind].map(() => 2 * Math.random() - 1); mode = EE.map(e => MD[kind].reduce((s, v, i) => s + c[i] * v[e], 0)); const h = peak(mode); mode = mode.map(x => x / h); which = -1; linkSet(); };
(() => { const rows = [[1, 'the even coat', '--muted'], [14, 'tones, at the start of a link', '--s1'], [14, 'tones, at its end', '--s1'], [dims.cur, 'currents', '--s3'], [dims.ten, 'tensions', '--s2']]; let y = 6, s = ''; rows.forEach(([n, t, c], k) => { for (let i = 0; i < n; i++) s += `<rect x="${8 + 22 * i}" y="${y + 20}" width="18" height="18" rx="4" fill="var(${c})" opacity="${k === 2 ? .55 : .9}"/>`; s += `<text x="8" y="${y + 13}" font-size="14" fill="var(--ink)">${n} ${t}</text>`; y += 52; if (k === 2){ y += 12; s += `<line x1="8" x2="330" y1="${y}" y2="${y}" stroke="var(--line)"/><text x="330" y="${y - 6}" text-anchor="end" font-size="13" fill="var(--muted)">${dims.old} old</text>`; y += 10; } }); $('lcount').innerHTML = `<svg viewBox="0 0 340 ${y + 6}" style="max-width:400px" role="img" aria-label="42 links: 29 old patterns, 6 currents and 7 tensions">${s}<text x="330" y="${y - 2}" text-anchor="end" font-size="13" fill="var(--muted)">${dims.neu} new</text></svg>`; $('lcount').dataset.dims = [dims.old, dims.neu, dims.cur, dims.ten]; })();
choose(-1, Math.min(2, MD[-1].length - 1)); let vl = false; new IntersectionObserver(x => { vl = x[0].isIntersecting; }).observe($('links')); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', linkDraw);

// ---------- controls ----------
$('tones').innerHTML = U.map((u, i) => `<button data-r="${i}" class="${i && D.gold[form[i]] ? 'g' : ''}">${i ? sgn(u.l) : 'even'}</button>`).join(''); const press = () => [...$('tones').children].forEach((b, i) => b.setAttribute('aria-pressed', i === r)); $('tones').onclick = ev => { const b = ev.target.closest('button'); if (!b) return; r = +b.dataset.r; press(); start(); score(); };
$('q').innerHTML = P.map((q, i) => `<option value="${i}">${q}</option>`).join(''); $('wq').innerHTML = P.slice(1, 12).map((q, i) => `<option value="${i + 1}">${q}</option>`).join('');
function setq(i){ t = i; $('q').value = i; anim = null; prev = cur.slice(); draw(); score(); } $('q').onchange = () => setq(+$('q').value); $('step').onclick = step; $('fresh').onclick = start; $('mix').onclick = () => { cur = R.map(() => 2 * Math.random() - 1); const m = cur.reduce((s, x, i) => s + w[i] * x, 0); cur = cur.map(x => x - m); const h = peak(cur); cur = cur.map(x => x / h); prev = cur.slice(); mixed = true; anim = null; draw(); };
$('wq').value = wq; $('wq').onchange = () => { wq = +$('wq').value; lines(); }; $('wrong').onclick = () => { shuffle = !shuffle; lines(); };
$('chips').innerHTML = P.map((q, i) => `<button data-i="${i}">${q}<span class="ok"></span></button>`).join(''); $('chips').onclick = ev => { const b = ev.target.closest('button'); if (b){ eq = +b.dataset.i; exact(); } };
press(); start(); score(); lines(); exact(); let done = 0, good = 0; (function next(){ if (done < P.length){ const ok = agree(done); good += ok; $('chips').children[done].querySelector('.ok').textContent = ok ? ' ✓' : ' ✗'; done++; $('sayexact').textContent = `${good} of ${done} primes agree in all sixteen coefficients.`; $('sayexact').dataset.ok = good === P.length; setTimeout(next, 30); } })();
document.body.dataset.check = JSON.stringify({ blur, gap, pairs: new Set(form.slice(1)).size });
let last = 0; function frame(now){ const dt = Math.min(.05, (now - last) / 1000); last = now; if (anim !== null){ anim += dt / 1.25; if (anim >= 1){ anim = null; draw(); } else net(anim); } if (vl && !still){ clock += dt; linkDraw(); } requestAnimationFrame(frame); } requestAnimationFrame(frame); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { net(); });
// ---------- each tone is a universe: a'² = a⁴ − K a² + 1 from a = 0, so a'' = 2a³ − K a, a'(0) = 1; K = λ/√2; turning points y = a² with y² − K y + 1 = 0 ----------
const UK = E.map(e => e[0] / Math.SQRT2), grow = K => { const p = [[0, 0]], h = .004; let a = 0, b = 1; for (let i = 1; i < 2500; i++){ const f = x => 2 * x * x * x - K * x, k1 = f(a), a2 = a + h / 2 * b, b2 = b + h / 2 * k1, k2 = f(a2), a3 = a + h / 2 * b2, b3 = b + h / 2 * k2, k3 = f(a3), a4 = a + h * b3, b4 = b + h * k3, k4 = f(a4); a += h / 6 * (b + 2 * b2 + 2 * b3 + b4); b += h / 6 * (k1 + 2 * k2 + 2 * k3 + k4); if (a < 0){ p.push([i * h, 0]); break; } p.push([i * h, a]); if (a > 4) break; } return p; }, UP = UK.map(grow), TM = 1.06 * Math.max(...UP.map(p => p[p.length - 1][0]), 3);
let ur = 0, uK = UK[0], uP = UP[0], uc = 0, uvis = false; const ux = t => 50 + 740 * t / TM, uy = a => 520 - 480 * Math.min(1.02, a / 3);
function uni(){ const g = $('ua').getContext('2d'), end = uP[uP.length - 1][0], tt = Math.min(uc, end), line = (p, c, w, al, T) => { g.strokeStyle = c; g.lineWidth = w; g.globalAlpha = al; g.beginPath(); for (let i = 0; i < p.length && p[i][0] <= T; i += 2) i ? g.lineTo(ux(p[i][0]), uy(p[i][1])) : g.moveTo(ux(0), uy(0)); g.stroke(); g.globalAlpha = 1; }; g.clearRect(0, 0, 820, 560); g.strokeStyle = css('--line'); g.lineWidth = 2; g.beginPath(); g.moveTo(50, 20); g.lineTo(50, 520); g.lineTo(800, 520); g.stroke(); UP.forEach((p, i) => line(p, css(i ? '--s1' : '--s2'), 2, .28, 99)); const c = css(uK > 2 ? '--s2' : '--s1'); line(uP, c, 5, 1, tt); const q = uP[Math.min(uP.length - 1, Math.round(tt / .004))]; g.fillStyle = c; g.globalAlpha = .18; g.beginPath(); g.arc(640, 150, Math.min(118, 44 * q[1]), 0, 7); g.fill(); g.globalAlpha = 1; g.strokeStyle = c; g.lineWidth = 3; g.stroke(); g.fillStyle = c; g.beginPath(); g.arc(ux(q[0]), uy(q[1]), 8, 0, 7); g.fill(); g.fillStyle = css('--muted'); g.font = '18px ' + css('--sans'); g.fillText('time', 756, 546); g.fillText('size', 58, 34); }
function turn(){ const g = $('ur').getContext('2d'), s = 150, X = z => 310 + s * z, d = uK * uK - 4; g.clearRect(0, 0, 620, 560); g.strokeStyle = css('--line'); g.lineWidth = 2; g.beginPath(); g.moveTo(20, 280); g.lineTo(600, 280); g.moveTo(310, 20); g.lineTo(310, 540); g.stroke(); g.strokeStyle = css('--s1'); g.lineWidth = 2.5; g.beginPath(); g.arc(310, 280, s, 0, 7); g.stroke(); const R2 = d < 0 ? [[uK / 2, Math.sqrt(-d) / 2], [uK / 2, -Math.sqrt(-d) / 2]] : [[(uK + Math.sqrt(d)) / 2, 0], [(uK - Math.sqrt(d)) / 2, 0]]; g.fillStyle = css(d >= 0 ? '--s2' : '--s1'); R2.forEach(r => { g.beginPath(); g.arc(X(r[0]), 280 - s * r[1], 12, 0, 7); g.fill(); }); g.fillStyle = css('--muted'); g.font = '18px ' + css('--sans'); g.fillText('real sizes →', 496, 270); $('ur').dataset.mod = R2.map(r => Math.hypot(...r)).join(); }
function utell(){ $('ukv').textContent = uK.toFixed(3); $('us').textContent = uK > 2 ? `K = ${uK.toFixed(3)}, past 2. The universe grows to ${Math.sqrt((uK - Math.sqrt(uK * uK - 4)) / 2).toFixed(3)}, stops, and falls back to nothing.${ur === 0 ? ' This is the even tone.' : ''}` : uK < -2 ? `K = ${uK.toFixed(3)}. The turning points are real, but negative, and the square of a size is not. It grows for ever.` : `K = ${uK.toFixed(3)}, between −2 and 2. The turning points are on the circle, where no size is. The universe grows for ever.`; [...$('ut').children].forEach((b, i) => b.setAttribute('aria-pressed', i === ur)); }
const uset = (K, r) => { uK = K; ur = r; uP = r >= 0 ? UP[r] : grow(K); $('uk').value = K; uc = still ? 99 : 0; uni(); turn(); utell(); }; $('ut').innerHTML = UK.map((_, i) => `<button>${i ? sgn(E[i][0]) : 'even, 3'}</button>`).join(''); $('ut').onclick = e => { const i = [...$('ut').children].indexOf(e.target.closest('button')); if (i >= 0) uset(UK[i], i); }; $('uk').oninput = () => uset(+$('uk').value, -1); $('ug').onclick = () => { uc = 0; uni(); }; uset(UK[0], 0);
new IntersectionObserver(e => { uvis = e[0].isIntersecting; }).observe($('ua')); if (!still){ let l = 0; const go = now => { const d = Math.min(.05, (now - l) / 1000); l = now; if (uvis && uc < uP[uP.length - 1][0]){ uc += d * .8; uni(); } requestAnimationFrame(go); }; requestAnimationFrame(go); }
'''

if __name__ == '__main__':
    main()
