#!/usr/bin/env python3
"""scripts/chapter7view.py — write dag/viewer/chapter7.html: thesis chapter 7, the mass spectrum, told as one story: what makes things heavy?

The chapter is docs/thesis_ch7_mass_spectrum_september_2026-09-25.md; its Lean is Vendor/Whole/Dec30/ThesisCh7 and Vendor/Whole/Dec31/ThesisCh7. The catalogue, section by section, is thesis7.html.
Live: fifteen hands turning at the eigenvalues of ΔL = (q₂ − q₁) − (B_q₂ − B_q₁) (`photon_closed`, `kernel_is_photon`); a walker on a line at the angle θ and its squared distance 1 − at + qt² from home (`depth_eq_sin_sq`, `golden_shares`);
the product of λ² + λ − 1 over the tones of a level (`golden_det`, `lepton_dets`); a ladder of any step against the three leptons, and Kohnen's coefficients below 200 read from Kohnen.lean (`norms_below_200`);
the closed trips of one, two and three steps on the coloured network (`colour_proper`, `walk_counts`, `orbit_b_values`); and every whole number that two or three of the counts can make, with a number spelled in base 240 (`digits_forced`).
Theorems are read from the Lean files on every run, with their axioms (dag/viewer/chapter7.axioms.out, which `--axioms` rewrites, one Lean process under scripts/memguard.sh).
No library, no network. Run from the repo root with /usr/bin/python3."""
import math, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
sys.path.insert(0, P('scripts'))
import racketview as RV, receiptlib as RL, viewer_nav, jl167view as J, ssnetworks as SS

OUT, AXF = P('dag', 'viewer', 'chapter7.html'), P('dag', 'viewer', 'chapter7.axioms.out')
CITED = [('Dec31/ThesisCh7/Spectral', ['photon_closed', 'kernel_is_photon']), ('Dec31/ThesisCh7/Golden', ['phase_closes_somewhere']),
         ('Dec30/ThesisCh7/PairInterference', ['depth_eq_sin_sq', 'photon_condenses', 'inside_never_condenses', 'golden_never_condenses']), ('Dec30/ThesisCh7/GoldenAngles', ['golden_values', 'golden_shares']),
         ('Dec31/ThesisCh7/GoldenDet', ['golden_det', 'lepton_dets']), ('Dec31/ThesisCh7/Spectral', ['golden_remainders', 'remainder_norms']),
         ('Dec31/ThesisCh7/Kohnen', ['hecke_3', 'plus_space', 'inert_zero', 'norms_below_200']),
         ('Dec30/ThesisCh7/QuarkDynkin', ['colour_proper']), ('Dec31/ThesisCh7/Backbones', ['walk_counts', 'orbit_b_values', 'proton_backbone']), ('Dec31/ThesisCh7/Digits', ['digits_forced', 'proton_constraints'])]
LEVELS = {167: 0, 197: -319, 263: 142351, 349: 7684864, 191: 0, 223: None, 269: None, 337: None}


def tones(q):
    """The tones of the step at 2 at level q, and det(1 − B − B²) from the characteristic polynomial, exactly."""
    _, _, B, w, _ = SS.network(q)
    n = len(B)
    for u in (w, [1 / x for x in w]):                                                  # the weights balance the steps one way or the other
        A = [[math.sqrt(u[k] / u[i]) * B[i][k] for k in range(n)] for i in range(n)]
        if max(abs(A[i][k] - A[k][i]) for i in range(n) for k in range(n)) < 1e-9:
            break
    else:
        sys.exit(f'chapter7: the network at {q} is not balanced')
    for _ in range(60):
        for p in range(n):
            for r in range(p + 1, n):
                if abs(A[p][r]) < 1e-15:
                    continue
                h = (A[r][r] - A[p][p]) / (2 * A[p][r])
                t = (1 if h >= 0 else -1) / (abs(h) + math.sqrt(1 + h * h))
                c = 1 / math.sqrt(1 + t * t)
                z = t * c
                for k in range(n):
                    a, b = A[k][p], A[k][r]
                    A[k][p], A[k][r] = c * a - z * b, z * a + c * b
                for k in range(n):
                    a, b = A[p][k], A[r][k]
                    A[p][k], A[r][k] = c * a - z * b, z * a + c * b
    co, M = [1], [[int(i == j) for j in range(n)] for i in range(n)]                  # Faddeev–LeVerrier, in whole numbers
    for k in range(1, n + 1):
        X = [[sum(B[i][l] * M[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        co.append(-sum(X[i][i] for i in range(n)) // k)
        M = [[X[i][j] + (co[-1] if i == j else 0) for j in range(n)] for i in range(n)]
    r = s = 0
    for c in co:                                                                       # the remainder rX + s modulo X² + X − 1
        r, s = s - r, r + c
    d = (-1) ** n * (s * s - r * s - r * r)
    if LEVELS[q] is not None and d != LEVELS[q]:
        sys.exit(f'chapter7: at {q} the determinant is {d}, and the Lean has {LEVELS[q]}')
    return [round(A[i][i], 9) for i in range(n)], d


def lean_data():
    """The colours of the fifteen curves from QuarkDynkin.lean, and Kohnen's coefficients c(n) = A + Bφ, n < 200, from Kohnen.lean."""
    t = open(P('Vendor/Whole/Dec30/ThesisCh7/QuarkDynkin.lean'), encoding='utf-8').read()
    col = [int(x) for x in re.search(r'def colour : .*? := !\[([\d, ]+)\]', t).group(1).split(',')]
    k = open(P('Vendor/Whole/Dec31/ThesisCh7/Kohnen.lean'), encoding='utf-8').read()
    k = k[k.index('def kTab'):k.index('/-- The coefficient')]
    K = [[int(x) for x in m] for m in re.findall(r'\((\d+), (-?\d+), (-?\d+)\)', k)]
    if len(col) != 15 or K[0] != [15, 0, -1] or K[-1][0] != 1000:
        sys.exit('chapter7: the Lean files do not give fifteen colours and the table of coefficients')
    return col, [e for e in K if e[0] < 200]


def main():
    T = RV.theorems('chapter7', 'Vendor/Whole/', CITED, AXF)
    N = J.network()[0]
    col, K = lean_data()
    lv = {q: tones(q) for q in LEVELS}
    blob = {'B': {str(q): N[q] for q in (2, 3, 5, 7)}, 'xy': J.layout(N[2]), 'col': col, 'K': K, 'L': {q: v[0] for q, v in lv.items()}, 'd': {q: v[1] for q, v in lv.items()}}
    footer = ('Generated by <span class="mono">scripts/chapter7view.py</span>; the theorems are read from the Lean files on every run, the axioms from <span class="mono">dag/viewer/chapter7.axioms.out</span>. '
              'The pictures are computed in this page from the definitions in the Lean.')
    out = RL.page('chapter7.html', 'What makes things heavy? (thesis chapter 7)', [('ask-s', 'The question'), ('turn-s', 'Light comes home'), ('door-s', 'The rest walk past'), ('left-s', 'What is left over'), ('lad-s', 'A ladder'), ('trip-s', 'Round trips'), ('luck-s', 'Could it be luck?'), ('end-s', 'Where this stands'), ('thm-s', 'The theorems')],
                  RV.fill('chapter7', RV.CSS + BODY, T), footer, blob, SCRIPT)
    with open(OUT, 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'chapter7: {len(T)} theorems named, all on the standard axioms; wrote dag/viewer/chapter7.html ({len(out) // 1024} KB)')
    viewer_nav.main()


BODY = r'''
<style>.big{font-size:17px;line-height:1.6;max-width:820px;margin:0 0 14px} .lead{font-size:21px;line-height:1.55;max-width:820px;margin:0 0 18px} .step{color:var(--muted);font-size:14px;letter-spacing:.04em;margin:0 0 4px}
.num{font-family:var(--mono);font-size:clamp(17px,2.8vw,28px);text-align:center;margin:12px 0;overflow-wrap:anywhere;font-variant-numeric:tabular-nums} .num b{color:var(--s2)} .read{border-left:3px solid var(--s2);padding-left:14px}
:root{--cr:#cf3f4a} @media (prefers-color-scheme: dark){:root:where(:not([data-theme="light"])){--cr:#f0747c}} :root[data-theme="dark"]{--cr:#f0747c}
.ctl input[type=range]{width:min(260px,52vw)} .say{min-height:3.1em;font-size:15px;margin-bottom:14px} .stage{margin-bottom:14px} .stage .say{margin-bottom:0} table.sp{border-collapse:collapse;font:14px var(--mono);width:100%} table.sp td{padding:5px 8px 5px 0;border-top:1px solid var(--line)} table.sp td{white-space:nowrap} table.sp td:last-child{text-align:right;color:var(--muted)} @media (max-width:520px){table.sp{font-size:11px} .ctl input[type=range]{width:42vw}} .stage>.chart{min-width:0} .big span.mono{font-size:.97em}</style>
<section id="ask-s">
  <h2>What makes things heavy?</h2>
  <p class="lead">Pick up a book. Nearly all of what you feel is protons and neutrons. A proton weighs as much as 1836 electrons, and a neutron a shade more. Light, which lets you see the book, weighs nothing at all.</p>
  <p class="big">Why 1836? It goes back, in the end, to a list of about twenty numbers that physics has measured with enormous care and then written in by hand. Nobody knows why they are what they are.</p>
  <p class="big">Chapter 7 wants to do without the list. It has the network of fifteen curves from <a href="thesis6.html">chapter 6</a>, and one idea about it. Light is what goes round and comes back exactly as it was. Mass is what does not. So at each step below, look for something that nearly closes, and ask by how much it misses.</p>
  <p class="big">There is a trap on this road. With enough numbers in your pocket you can hit any target. The last step is about that. And where you see a bar beside a paragraph, it is what the chapter reads into the mathematics, not what has been proved.</p>
</section>

<section id="turn-s">
  <p class="step">One. Set them turning</p>
  <h2>Light comes home unchanged</h2>
  <p class="big">A drum has tones. The network has fifteen. In one of them all the curves do the same thing, and the chapter takes that one for light.</p>
  <p class="big">You can cross the network in steps of several sizes, and every tone answers each size in its own way. Compare two sizes. Give each tone a hand that turns by how far its two answers differ, once what light does is taken away. Now start the clock.</p>
  <div class="ctl"><button id="tp">Pause</button><label>clock <input id="tc" type="range" min="0" max="12" step="0.01" value="0"><span id="tcv" class="mono"></span></label><span id="tq" class="ctl" style="margin:0"></span></div>
  <div class="stage"><div class="chart"><h4>Fifteen tones, fifteen hands</h4><div class="cap">The blue one is light. Under each, how fast it turns</div><canvas id="hd" role="img" aria-label="fifteen hands turning at different rates, one standing still"></canvas></div>
    <div class="chart"><h4>All the hands laid end to end</h4><div class="cap">How long that is, as the clock runs. Fifteen when they all agree</div><canvas id="zt" role="img" aria-label="length of the sum of the hands against time"></canvas></div></div>
  <p class="say" id="ts"></p>
  <p class="big">Light’s hand never moves. That is so for any two sizes of step, and for any network in which every curve has equally many ways out ({{photon_closed}}). For sizes 2 and 3 no other hand stands still, and no mixture of them does either ({{kernel_is_photon}}). Each of the others passes the top now and then ({{phase_closes_somewhere}}). Only one never leaves it.</p>
  <p class="big read">The chapter’s first thought was to read the length on the right as a mass, counted in electrons. The dashed lines are the up and the down quark. And yes, there are moments when the length is right. But it comes down from fifteen through nearly every value there is, so there always will be. The chapter found its moments by looking for them, sometimes letting the hands grow and fade as well, and says so.</p>
  <p class="big">So do not ask when a wave looks right. Ask how near it can ever come.</p>
</section>

<section id="door-s">
  <p class="step">Two. Aim for the door</p>
  <h2>Everything else walks past</h2>
  <p class="big">A tone is two waves running opposite ways. They cancel completely only if they meet in the right way, and you can draw that as a walk. You set out in a straight line. The door is one unit off. The two waves cancel when you are in the doorway.</p>
  <div class="ctl"><button id="dl">Light</button><span class="muted">the golden wave, steps of size</span><button data-g="3">3</button><button data-g="5">5</button><button data-g="7">7</button><button id="dm" aria-pressed="false">its twin</button></div>
  <div class="ctl"><label>or aim it yourself <input id="da" type="range" min="0" max="90" step="0.1" value="47"><span id="dav" class="mono"></span></label></div>
  <div class="stage"><div class="chart"><canvas id="dr" role="img" aria-label="a straight walk that passes a door at some distance"></canvas></div>
    <div class="chart"><h4>Distance from the door, squared</h4><div class="cap">Along the walk. At zero the two waves cancel</div><canvas id="dc" role="img" aria-label="squared distance along the walk"></canvas></div></div>
  <p class="say" id="ds"></p>
  <p class="big">Press Light. Its two waves keep to one line, straight at the door, and go through it one after the other ({{photon_condenses}}). Nothing else here can. Every other wave keeps to a limit named after Ramanujan, and below that limit its line is tilted. It passes at a distance, and however long it walks the two waves never cancel ({{inside_never_condenses}}). The nearest it gets, squared, is <span class="mono">sin²</span> of the tilt. How far along it was by then, squared, is <span class="mono">cos²</span> ({{depth_eq_sin_sq}}).</p>
  <p class="big">Two of the network’s waves, twins, belong to the golden ratio <span class="mono">φ = 1.618…</span> For them everything is exact ({{golden_values}}, {{golden_shares}}, {{golden_never_condenses}}). Take how far along each was, squared. For one of them, at 7, it is <span class="mono">5φ²/28 = 0.4675</span>. For both, at 5, <span class="mono">1/20</span>. For the twin, at 3, <span class="mono">φ²/12 = 0.2182</span>.</p>
  <p class="big read">Now look up how the quarks compare in weight. Up to down: 0.465, give or take 0.024. Down to strange: about 1/19.95. Charm to bottom: 0.2184, to within 0.0004. So three of the golden wave’s numbers are three of the quarks’ ratios, within what can be measured. Which number goes with which pair was chosen after looking. The same search on 1062 other waves never found three. Why these three belong here is not known. The quarks have <a href="quarks.html">a page of their own</a>.</p>
</section>

<section id="left-s">
  <p class="step">Three. See if it fits</p>
  <h2>What is left over</h2>
  <p class="big">The golden wave belongs to the network at 167. Would it fit at another prime? There is a simple test. A tone <span class="mono">λ</span> is golden when <span class="mono">λ² + λ − 1</span> is zero. So put every tone of a network into that, and multiply the answers. One golden tone is enough to make the product zero. Otherwise something is left over.</p>
  <div class="ctl" id="lv"></div>
  <div class="ctl"><span class="muted">primes the chapter does not use</span><span id="lw" class="ctl" style="margin:0"></span></div>
  <div class="chart"><canvas id="pb" role="img" aria-label="each tone placed on the curve y = x squared plus x minus 1"></canvas></div>
  <p class="num" id="lp"></p>
  <p class="say" id="lt"></p>
  <p class="big">What is left is always a whole number ({{golden_det}}, {{golden_remainders}}). Light’s own tone is 3, and it misses by <span class="mono">9 + 3 − 1 = 11</span> in every network, so every leftover divides by 11 ({{remainder_norms}}).</p>
  <p class="big read">The chapter gives light the prime 167, the electron 197, the muon 263 and the tau 349. The leftovers are 0, then 319, then 142,351, then 7,684,864 ({{lepton_dets}}). That is the right order: nothing, light, heavy, heaviest. It reads this as mass.</p>
  <p class="big">It is only the order. The muon weighs 207 electrons, and its leftover is 446 times the electron’s. Try the other primes too. At 191 nothing is left, and no particle goes with it. At 269 there is more than at 263, and at 337 very little. The idea is a good one. It does not yet give a weight.</p>
</section>

<section id="lad-s">
  <p class="step">Four. Climb</p>
  <h2>A ladder, and who stands on it</h2>
  <p class="big">For the weights themselves the chapter tries a ladder. The electron stands at the foot, and each rung is <span class="mono">φ</span> times as heavy as the one below. The muon comes out close to the eleventh rung, and the tau close to the seventeenth.</p>
  <p class="big">Close is not on. Change the spacing and see whether <span class="mono">φ</span> is special.</p>
  <div class="ctl"><label>each rung × <input id="lb" type="range" min="1.4" max="2" step="0.0001" value="1.618034"><span id="lbv" class="mono"></span></label><button id="lphi">φ</button><button id="lbet">Find a better one</button></div>
  <div class="chart"><h4>The electron, the muon and the tau</h4><div class="cap">Weight runs from left to right, each mark ten times the last. The rungs are the thin lines</div><canvas id="ld" role="img" aria-label="rungs of a ladder against the masses of three leptons"></canvas></div>
  <p class="say" id="ls"></p>
  <p class="big">So a step of <span class="mono">φ</span> does well, and two others do better. The particles stand near its rungs, the muon 4% above one and the tau nearly 3% below. The chapter has an equation that moves them to the right places, and it admits that one number in it, for the tau, was set with the answer in view.</p>
  <p class="big">And yet the ladder is real. It is somewhere else. The golden wave has a partner, a list of numbers <span class="mono">c(1), c(2), c(3), …</span> found by way of a theorem of Kohnen. It answers to steps of size 3 just as the golden wave does ({{hecke_3}}). Run through it.</p>
  <div class="ctl"><button id="kp">Run</button><label>n <input id="kn" type="range" min="1" max="199" step="1" value="43"></label></div>
  <div class="chart"><h4>c(n), for n up to 199</h4><div class="cap">Height is size, in golden rungs. The row at the bottom is for the zeros</div><canvas id="kc" role="img" aria-label="coefficients on the golden ladder"></canvas></div>
  <p class="say" id="ks"></p>
  <p class="big">Most are zero, and there are rules for when ({{plus_space}}, {{inert_zero}}). Forty are not. Of those, thirty-six stand on a rung exactly: <span class="mono">1</span>, <span class="mono">φ</span>, <span class="mono">φ²</span> and so on, or one over them, up to a sign. The other four are 2 and <span class="mono">√5</span> ({{norms_below_200}}). By a theorem of Gross, Kohnen and Zagier these numbers count: one point on a certain surface, multiplied by <span class="mono">φ</span> again and again.</p>
  <p class="big">There is a golden ladder with someone standing on its rungs, and they are points, not particles. What the one has to do with the other is a question the chapter leaves open.</p>
</section>

<section id="trip-s">
  <p class="step">Five. Go round</p>
  <h2>Heavy things are round trips</h2>
  <p class="big">The proton is another matter. It is far too heavy to be a wave that nearly closed. It is made of three quarks that cannot be pulled apart, and the chapter says: then look for things in the network that are tied in a loop.</p>
  <p class="big">Set three of the fifteen curves aside. The other twelve can be painted in three colours so that no step joins two of the same colour ({{colour_proper}}). Now count trips that end where they began.</p>
  <div class="ctl" id="tk"></div>
  <div class="stage"><div class="chart"><canvas id="tr" role="img" aria-label="a walker making closed trips on the coloured network"></canvas></div>
    <div class="chart"><h4>Trips that come home</h4><canvas id="tt" role="img" aria-label="how many closed trips of each length"></canvas><p class="say" id="tw"></p></div></div>
  <p class="big">There are 4 trips of one step, 50 of two, and 34 of three ({{walk_counts}}). Most of the 34 are dull: waiting at a loop, or stepping out and back. Only six really go round. All six are the same triangle, from each of its corners and in both directions, and its corners are red, green and blue. They have to be. No step joins two of a colour, so a round trip of three must use all three.</p>
  <p class="big read">It is a pretty picture of why nobody has seen a quark alone. One colour has nowhere to go. Three can go round.</p>
  <p class="big read">Then the chapter multiplies. The trips of three, times the trips of one and two together:</p>
  <p class="num">34 × (4 + 50) = <b>1836</b></p>
  <p class="big">({{proton_backbone}}, {{orbit_b_values}}). A proton weighs 1836.15 electrons. Nobody has shown why the thing to do with these counts is to multiply them. But look at the size of that number, and then ask the next question.</p>
</section>

<section id="luck-s">
  <p class="step">Six. Be careful</p>
  <h2>Could it be luck?</h2>
  <p class="big">The chapter makes other weights the same way. The pion is <span class="mono">278 − 5</span>. The Z is <span class="mono">50 + 47</span> protons, and the Higgs is <span class="mono">144 − 11</span>. How hard is that? Take the counts 4, 50, 34, 278, 54 and 144 and the small numbers 3, 5, 7, 11 and 47 that the chapter likes. Add, subtract or multiply any two. Here is every whole number you can make. Touch one.</p>
  <div class="ctl"><button id="u2" aria-pressed="true">two at a time</button><button id="u3" aria-pressed="false">allow a third</button><span id="up" class="ctl" style="margin:0"></span></div>
  <div class="chart"><div class="cap">Each row is 300 numbers. A filled place can be made</div><canvas id="st" style="cursor:pointer" role="img" aria-label="which whole numbers up to 2100 can be made from the counts"></canvas></div>
  <p class="say" id="us"></p>
  <p class="big">Down among the small numbers about one in three can be made, so the pion, the Z and the Higgs prove little. Up at 1836 it is lonely. Of the 367 numbers nearest to it, three can be made. Then allow a third count, as the neutron’s <span class="mono">34 × 54 + 3</span> needs, and a quarter of them can.</p>
  <p class="big">The chapter goes further. It adds eight digits after the whole number, in base 240, and matches the measured weights to eight or nine figures. That sounds like the best part. Try it on a number that means nothing.</p>
  <div class="ctl" id="sb"></div>
  <div class="chart" style="max-width:760px"><div id="sp"></div></div>
  <p class="say" id="ss"></p>
  <p class="big">Digits can spell anything. Once eight sums of the digits are fixed, the digits are fixed ({{digits_forced}}). But nothing in the network says what those sums must be. In the Lean they are worked out from the digits, and not the other way round ({{proton_constraints}}). For all three particles here the chapter’s first two digits are the two you see. For the proton the next six do not help: they end at 1836.1526709, and the measured number is 1836.1526734.</p>
  <p class="big">The chapter also tested one of its own patterns, sums between pairs of particles. Twelve of sixty-six came out special. Chance would have given about fourteen. It printed that.</p>
  <p class="big">So throw away the digits, and the small numbers. What is left is 1836, a triangle in three colours, and a wave that stops short by the right amounts.</p>
</section>

<section id="end-s">
  <h2>Where this stands</h2>
  <p class="big">Proved: light’s hand stands still, and between sizes 2 and 3 it is the only one. Every other wave walks past the door, and the golden one by exact amounts. The golden wave fits at 167 and leaves a whole number over at 197, 263 and 349. The ladder of points has golden rungs. The twelve take three colours, and the trips number 4, 50 and 34.</p>
  <p class="big">The chapter’s readings: that what does not close is mass; that those three primes are the electron, the muon and the tau; that the golden amounts are ratios of quarks; that 34 × 54 is the proton.</p>
  <p class="big">What it owes: a rule that says which number belongs to which particle before anyone looks, and the weight of one particle, any one, that is not put in by hand. Here the electron’s is.</p>
  <p class="big">Everything else the chapter tries, section by section, is in <a href="thesis7.html">the catalogue</a>. Next: <a href="chapter8.html">chapter 8</a>, which asks where the three colours come from.</p>
</section>
<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files.</p>
  <div class="card scroll"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
const css = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim(), still = matchMedia('(prefers-reduced-motion: reduce)').matches, TAU = 2 * Math.PI, PHI = (1 + Math.sqrt(5)) / 2;
const neg = s => String(s).replace(/-/g, '−'), fx = (v, d) => neg(v.toFixed(d)), big = v => neg(Math.round(v).toLocaleString('en-US'));
// a canvas drawn at the size it is shown, so that its words stay readable on a phone
const fit = (id, hh) => { const c = $(id), w = Math.max(240, c.clientWidth || 600), h = Math.round(hh(w)), k = Math.min(2, devicePixelRatio || 1); if (c.width !== Math.round(w * k) || c.height !== Math.round(h * k)){ c.width = Math.round(w * k); c.height = Math.round(h * k); } const g = c.getContext('2d'); g.setTransform(k, 0, 0, k, 0, 0); g.clearRect(0, 0, w, h); g.font = '13px ' + css('--sans'); g.lineCap = 'round'; g.lineJoin = 'round'; return [g, w, h]; };
const SEEN = id => { const s = {on: false}; new IntersectionObserver(e => { s.on = e[0].isIntersecting; }).observe($(id)); return s; }, word = (g, t, x, y, a = 'center', c = '--muted') => { g.fillStyle = css(c); g.textAlign = a; g.fillText(t, x, y); }, seg = (g, x, y, X, Y, c, w = 2) => { g.strokeStyle = css(c); g.lineWidth = w; g.beginPath(); g.moveTo(x, y); g.lineTo(X, Y); g.stroke(); }, dot = (g, x, y, r, c) => { g.fillStyle = css(c); g.beginPath(); g.arc(x, y, r, 0, 7); g.fill(); };
const press = (el, on) => el.setAttribute('aria-pressed', on);
const R = [...Array(15).keys()], B2 = D.B[2];
// weights from detailed balance m_i B_ik = m_k B_ki; the same ones balance every step
const m = Array(15).fill(0); m[1] = 1; for (let go = true; go;){ go = false; for (const i of R) for (const k of R) if (m[i] && !m[k] && B2[i][k]){ m[k] = m[i] * B2[i][k] / B2[k][i]; go = true; } }
const eig = M => { const A = R.map(i => R.map(k => Math.sqrt(m[i] / m[k]) * M[i][k])); for (let s = 0; s < 80; s++) for (let p = 0; p < 15; p++) for (let q = p + 1; q < 15; q++){ if (Math.abs(A[p][q]) < 1e-15) continue; const h = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = Math.sign(h || 1) / (Math.abs(h) + Math.sqrt(1 + h * h)), c = 1 / Math.sqrt(1 + t * t), z = t * c; for (let k = 0; k < 15; k++){ const a = A[k][p], b = A[k][q]; A[k][p] = c * a - z * b; A[k][q] = z * a + c * b; } for (let k = 0; k < 15; k++){ const a = A[p][k], b = A[q][k]; A[p][k] = c * a - z * b; A[q][k] = z * a + c * b; } } return R.map(i => A[i][i]); };
// ---------- one: ΔL = (q₂ − q₁) − (B_q₂ − B_q₁), hands at the angle μτ ----------
const PAIR = [[2, 3], [3, 5], [5, 7]], MU = PAIR.map(([a, b]) => eig(R.map(i => R.map(k => (i === k ? b - a : 0) - D.B[b][i][k] + D.B[a][i][k]))).sort((x, y) => Math.abs(x) - Math.abs(y))), LEN = (mu, t) => Math.hypot(mu.reduce((s, u) => s + Math.cos(u * t), 0), mu.reduce((s, u) => s + Math.sin(u * t), 0)), QK = [['up', 2.16 / .51099895], ['down', 4.67 / .51099895]];
let pr = 0, tc = 0, tplay = !still; $('tq').innerHTML = '<span class="muted">sizes</span>' + PAIR.map(([a, b]) => `<button>${a} and ${b}</button>`).join(''); $('tq').onclick = e => { const b = e.target.closest('button'); if (b){ pr = [...$('tq').querySelectorAll('button')].indexOf(b); hands(); } };
function hands(){ const mu = MU[pr], [g, w, h] = fit('hd', w => w * .66), cw = w / 5, ch = h / 3, r = Math.min(cw * .36, ch * .36); let up = 0; mu.forEach((u, i) => { const x = cw * (i % 5 + .5), y = ch * (Math.floor(i / 5) + .44), a = u * tc, L = i === 0; const off = Math.abs(Math.atan2(Math.sin(a), Math.cos(a))); if (off < .09) up++; g.fillStyle = css(L ? '--s1' : '--muted'); g.globalAlpha = L ? .16 : .09; g.beginPath(); g.arc(x, y, r, 0, 7); g.fill(); if (!L){ g.globalAlpha = .3; g.fillStyle = css('--s2'); g.beginPath(); g.moveTo(x, y); const e = Math.atan2(Math.sin(a), Math.cos(a)); g.arc(x, y, r, -Math.PI / 2, -Math.PI / 2 + e, e < 0); g.fill(); } g.globalAlpha = 1; seg(g, x, y - r, x, y - r + 5, '--muted', 2); seg(g, x, y, x + r * .9 * Math.sin(a), y - r * .9 * Math.cos(a), L ? '--s1' : '--s2', 3.5); dot(g, x, y, 3, L ? '--s1' : '--s2'); word(g, L ? 'light: 0' : fx(u, 2), x, y + r + 16, 'center', L ? '--s1' : '--muted'); });
  const [z, W, H] = fit('zt', w => Math.max(210, w * .95)), X = t => 30 + (W - 40) * t / 12, Y = v => H - 26 - (H - 40) * v / 15.5; seg(z, 30, 8, 30, H - 26, '--line'); seg(z, 30, H - 26, W - 6, H - 26, '--line'); [0, 5, 10, 15].forEach(v => word(z, v, 24, Y(v) + 4, 'right')); word(z, 'clock →', W - 8, H - 8, 'right'); z.setLineDash([5, 5]); QK.forEach(([n, v]) => { seg(z, 30, Y(v), W - 6, Y(v), '--s3', 1.5); word(z, n + ' quark', W - 8, Y(v) - 5, 'right', '--s3'); }); z.setLineDash([]); z.strokeStyle = css('--s2'); z.lineWidth = 2; z.beginPath(); for (let t = 0; t <= 12.001; t += .02) z.lineTo(X(t), Y(LEN(mu, t))); z.stroke(); const now = LEN(mu, tc); dot(z, X(tc), Y(now), 6, '--ink');
  $('tcv').textContent = tc.toFixed(2); $('tc').value = tc; [...$('tq').querySelectorAll('button')].forEach((b, i) => press(b, i === pr)); $('ts').textContent = tc < .005 ? 'The clock has not started. All fifteen hands agree.' : `${up === 1 ? 'Only light’s hand is at the top.' : up === 2 ? 'Light’s hand is at the top, and one more is just passing.' : `Light’s hand is at the top, and ${up - 1} more are just passing.`} End to end the hands come to ${now.toFixed(2)}.`; $('hd').dataset.zero = MU.map(M => M.filter(u => Math.abs(u) < 1e-9).length).join(); }
$('tc').oninput = () => { tplay = false; $('tp').textContent = 'Run'; tc = +$('tc').value; hands(); }; $('tp').onclick = () => { tplay = !tplay; $('tp').textContent = tplay ? 'Pause' : 'Run'; }; if (still) $('tp').textContent = 'Run';
// ---------- two: 1 − 2cr + r², r = √q t, c = a/2√q; for light c = (q + 1)/2√q ----------
const GA = (q, tw) => { const u = tw ? 1 - PHI : PHI; return {3: u - 1, 5: -1, 7: -2 - u}[q]; }; let dq = 7, dw = 'g', twin = false, dr = 0; const cosv = () => dw === 'l' ? (dq + 1) / (2 * Math.sqrt(dq)) : dw === 'g' ? Math.abs(GA(dq, twin)) / (2 * Math.sqrt(dq)) : Math.cos(+$('da').value * Math.PI / 180);
function door(){ const c = cosv(), L = dw === 'l', s2 = Math.max(0, 1 - c * c), th = L ? 0 : Math.acos(Math.min(1, c)), [g, w, h] = fit('dr', w => Math.min(w * .78, 470)), S = Math.min((w - 90) / 1.25, (h - 60) / 1.02), ox = 44, oy = L ? h * .55 : h - 40, P = (x, y) => [ox + S * x, oy - S * y], ln = 1.3, clip = Math.min(ln, (h - 52) / S / Math.max(.02, Math.sin(th)));
  g.setLineDash([2, 7]); seg(g, ...P(0, 0), ...P(1.2, 0), '--muted', 1.5); g.setLineDash([]); seg(g, ...P(0, 0), ...P(clip * Math.cos(th), clip * Math.sin(th)), L ? '--s1' : '--s2', 3); const [hx, hy] = P(1, 0), dh = 44; g.fillStyle = css('--s3'); g.globalAlpha = .22; g.fillRect(hx - 13, hy - dh, 26, dh); g.globalAlpha = 1; g.strokeStyle = css('--s3'); g.lineWidth = 3; g.strokeRect(hx - 13, hy - dh, 26, dh); word(g, 'the door', hx, hy + 20, 'center', '--s3'); word(g, 'start', ox, oy + 20);
  if (!L){ const f = P(c * Math.cos(th), c * Math.sin(th)); g.setLineDash([6, 5]); seg(g, ...f, hx, hy, '--ink', 2); g.setLineDash([]); word(g, 'nearest', f[0] - 8, f[1] - 10, 'right', '--ink'); } const pos = L ? dr * Math.sqrt(dq) : dr; if (pos <= clip){ dot(g, ...P(pos * Math.cos(th), pos * Math.sin(th)), 9, '--ink'); if (L) word(g, 'the faster', P(pos, 0)[0], oy - 58, 'center', '--ink'); } if (L && dr / Math.sqrt(dq) <= clip){ dot(g, ...P(dr / Math.sqrt(dq), 0), 9, '--s1'); word(g, 'the slower', P(dr / Math.sqrt(dq), 0)[0], oy + 42, 'center', '--s1'); }
  const [z, W, H] = fit('dc', w => Math.max(220, w * .95)), rm = L ? Math.sqrt(dq) * 1.08 : 1.3, lo = L ? 1 - c * c - .15 : -.3, hi = L ? 1.15 : 1.55, X = r => 34 + (W - 44) * r / rm, Y = v => H - 24 - (H - 36) * (v - lo) / (hi - lo), f = r => 1 - 2 * c * r + r * r; seg(z, 34, 8, 34, H - 20, '--line'); seg(z, 34, Y(0), W - 6, Y(0), '--muted', 1.5); [-1, 0, 1].filter(v => v > lo).forEach(v => word(z, neg(v), 28, Y(v) + 4, 'right')); z.strokeStyle = css(L ? '--s1' : '--s2'); z.lineWidth = 3; z.beginPath(); for (let i = 0; i <= 200; i++){ const r = rm * i / 200; z.lineTo(X(r), Y(Math.min(hi, f(r)))); } z.stroke(); if (L) [1 / Math.sqrt(dq), Math.sqrt(dq)].forEach((r, i) => { z.strokeStyle = css('--s3'); z.lineWidth = 2.5; z.beginPath(); z.arc(X(r), Y(0), 7, 0, 7); z.stroke(); word(z, i ? 'the slower' : 'the faster', X(r) + (i ? -12 : 12), Y(0) - 12, i ? 'right' : 'left', '--s3'); }); else { z.setLineDash([5, 5]); seg(z, 34, Y(s2), W - 6, Y(s2), '--ink', 1.3); z.setLineDash([]); word(z, `nearest: ${s2.toFixed(4)}`, W - 8, Y(s2) + (s2 > .1 ? 17 : -7), 'right', '--ink'); } if (dr <= rm) dot(z, X(dr), Y(Math.min(hi, f(dr))), 6, '--ink');
  press($('dl'), L); document.querySelectorAll('[data-g]').forEach(b => press(b, dw === 'g' && +b.dataset.g === dq)); press($('dm'), twin && dw === 'g'); if (dw !== 's') $('da').value = th * 180 / Math.PI; $('dav').textContent = (L ? 0 : th * 180 / Math.PI).toFixed(1) + '°'; $('ds').textContent = L ? `Light, steps of size ${dq}. One wave is ${dq} times as fast as the other. Each goes straight through the door, and each time they cancel.` : s2 < 1e-9 ? 'Dead on. Only at the very limit can a wave do this.' : `${dw === 'g' ? `The golden wave${twin ? '’s twin' : ''}, steps of size ${dq}. ` : ''}It misses by ${Math.sqrt(s2).toFixed(4)}, which squared is ${s2.toFixed(4)}. Along the way it has gone ${c.toFixed(4)}, squared ${(c * c).toFixed(4)}.`; $('dr').dataset.share = c * c; }
$('dl').onclick = () => { dw = 'l'; dr = still ? .35 : 0; door(); }; document.querySelectorAll('[data-g]').forEach(b => { b.onclick = () => { dq = +b.dataset.g; dw = 'g'; dr = still ? cosv() : 0; door(); }; }); $('dm').onclick = () => { twin = dw === 'g' ? !twin : twin; dw = 'g'; dr = still ? cosv() : 0; door(); }; $('da').oninput = () => { dw = 's'; door(); };
// ---------- three: the product of λ² + λ − 1 over the tones ----------
const WHO = {167: 'light', 197: 'the electron', 263: 'the muon', 349: 'the tau'}, OTH = [191, 223, 269, 337]; let lv = 197, lk = 99; const gold = v => v * v + v - 1; $('lv').innerHTML = Object.keys(WHO).map(p => `<button data-p="${p}">${p}: ${WHO[p]}</button>`).join(''); $('lw').innerHTML = OTH.map(p => `<button data-p="${p}">${p}</button>`).join('');
function para(){ const T = [...D.L[lv]].sort((a, b) => a - b), n = T.length, k = Math.min(n, Math.floor(lk)), [g, w, h] = fit('pb', w => Math.max(270, Math.min(400, w * .5))), X = v => 16 + (w - 32) * (v + 3) / 6.25, Y = v => h - 48 - (h - 66) * v / 11.6; seg(g, 10, Y(0), w - 10, Y(0), '--muted', 1.5); g.strokeStyle = css('--line'); g.lineWidth = 3; g.beginPath(); for (let v = -3; v <= 3.1; v += .02) g.lineTo(X(v), Y(gold(v))); g.stroke(); [1 / PHI, -PHI].forEach((v, i) => { dot(g, X(v), Y(0), 4, '--s2'); word(g, i ? '−φ' : '1/φ', X(v), Y(0) + 34, 'center', '--s2'); }); let pd = 1; T.forEach((v, i) => { const L = Math.abs(v - 3) < 1e-6, au = Math.abs(gold(v)) < 1e-6, on = i < k; if (on) pd *= au ? 0 : gold(v); g.globalAlpha = on ? 1 : .25; seg(g, X(v), Y(0), X(v), Y(gold(v)), L ? '--s1' : au ? '--s2' : '--s3', 3); dot(g, X(v), Y(gold(v)), au ? 9 : 6, L ? '--s1' : au ? '--s2' : '--s3'); g.globalAlpha = 1; }); word(g, 'light, 11', X(3) - 12, Y(11) + 4, 'right', '--s1'); word(g, 'on this line: golden', X(2.05), Y(0) + 20);
  const done = k === n, ex = Math.abs(D.d[lv]); $('lp').innerHTML = done ? `left over: <b>${big(ex)}</b>` : `so far: ${Math.abs(pd) < 100 ? Math.abs(pd).toFixed(3) : big(Math.abs(pd))}`; $('lt').textContent = done ? (ex ? `${n} tones at ${lv}, and none of them golden. ${big(ex)} = 11 × ${big(ex / 11)}.` : `${n} tones at ${lv}, and two of them are golden. Nothing is left.`) : `Multiplying the heights, sign aside: ${k} of ${n}.`; document.querySelectorAll('[data-p]').forEach(b => press(b, +b.dataset.p === lv)); if (done) $('pb').dataset['e' + lv] = Math.abs(Math.abs(pd) - ex) / Math.max(1, ex); }
const lset = e => { const b = e.target.closest('[data-p]'); if (b){ lv = +b.dataset.p; lk = still ? 99 : 0; para(); } }; $('lv').onclick = lset; $('lw').onclick = lset;
// ---------- four: the leptons against a ladder of any step; Kohnen's c(n) = A + Bφ ----------
const LEP = [['electron', 1], ['muon', 206.7682827], ['tau', 3477.23]], miss = b => LEP.slice(1).map(([, v]) => { const x = Math.log(v) / Math.log(b); return x - Math.round(x); }), worst = b => Math.max(...miss(b).map(Math.abs)); let base = PHI, bi = 0; const BET = (() => { const o = [], z = worst(PHI) - .02; for (let i = 14000; i < 20000; i++){ const b = i / 1e4; if (worst(b) < z && worst(b) <= worst(b - 1e-4) && worst(b) < worst(b + 1e-4)) o.push(b); } return o; })();
function ladder(){ const [g, w, h] = fit('ld', w => w < 500 ? 190 : 200), X = v => 26 + (w - 60) * Math.log10(v) / 3.75, y = h * .5, lb = Math.log(base); for (let k = 0; k * lb / Math.LN10 <= 3.75; k++){ const x = X(base ** k), near = LEP.some(([, v]) => Math.round(Math.log(v) / lb) === k); seg(g, x, y - 46, x, y + 46, near ? '--s2' : '--muted', near ? 2.5 : 1); if (near || w > 600) word(g, k, x, y + 62, 'center', near ? '--s2' : '--muted'); } seg(g, X(1), y, w - 10, y, '--line', 2); [1, 10, 100, 1000].forEach(v => { word(g, w < 500 ? v : v === 1000 ? '1000 electrons' : v === 1 ? '1 electron' : v, X(v) - (v === 1 ? 7 : 0), h - 6, v === 1 ? 'left' : 'center'); }); LEP.forEach(([n, v], i) => { dot(g, X(v), y, 7, '--s1'); word(g, n, X(v), y - 54, i ? 'center' : 'left', '--s1'); });
  const isP = Math.abs(base - PHI) < 1e-5, x = LEP.slice(1).map(([, v]) => Math.log(v) / lb), pc = x.map((u, i) => (LEP[i + 1][1] / base ** Math.round(u) - 1) * 100), q = v => `${Math.abs(v).toFixed(1)}% ${v > 0 ? 'above' : 'below'}`; $('lb').value = base; $('lbv').textContent = base.toFixed(4) + (isP ? ' = φ' : ''); $('ls').textContent = `The muon is at ${x[0].toFixed(2)} rungs, ${q(pc[0])} the nearest. The tau is at ${x[1].toFixed(2)}, ${q(pc[1])}.${!isP && worst(base) < worst(PHI) ? ' Better than φ, and it means nothing that anyone knows of.' : ''}`; $('ld').dataset.x = x.join(); }
$('lb').oninput = () => { base = +$('lb').value; if (Math.abs(base - PHI) < .0012) base = PHI; ladder(); }; $('lphi').onclick = () => { base = PHI; ladder(); }; $('lbet').onclick = () => { base = BET[bi++ % BET.length]; ladder(); };
const KM = new Map(D.K.map(([n, a, b]) => [n, [a, b]])), powm = (a, e, p) => { let r = 1; a %= p; for (; e; e >>= 1){ if (e & 1) r = r * a % p; a = a * a % p; } return r; }, inert = n => n % 167 !== 0 && powm(167 - n % 167, 83, 167) !== 1, NAME = (a, b) => { const v = a + b * PHI, N = Math.abs(a * a + a * b - b * b), mu = {1: 1, 4: 2, 5: Math.sqrt(5)}[N], k = Math.round(Math.log(Math.abs(v) / mu) / Math.log(PHI)), p = ['1/φ²', '1/φ', '1', 'φ', 'φ²'][k + 2]; return [(v < 0 ? '−' : '') + (N === 1 ? p : N === 4 ? '2' : '√5'), N === 1, k]; }; let kn = 43, kt = 43, krun = false;
function kohn(){ const [g, w, h] = fit('kc', w => Math.max(250, Math.min(330, w * .42))), X = n => 44 + (w - 56) * n / 200, Y = k => 24 + (h - 84) * (2.3 - k) / 4.6, zy = h - 30; ['1/φ²', '1/φ', '1', 'φ', 'φ²'].forEach((t, i) => { seg(g, 44, Y(i - 2), w - 8, Y(i - 2), '--line', 2); word(g, t, 36, Y(i - 2) + 4, 'right', '--s2'); }); word(g, '0', 36, zy + 4, 'right'); for (let n = 1; n < 200; n++){ const c = KM.get(n), a = n <= kn ? 1 : .16; g.globalAlpha = a; if (!c) dot(g, X(n), zy, 1.6, '--muted'); else { const [, unit] = NAME(...c), y = Y(Math.log(Math.abs(c[0] + c[1] * PHI)) / Math.log(PHI)); if (unit) dot(g, X(n), y, n === kn ? 9 : 5.5, '--s2'); else { g.strokeStyle = css('--s1'); g.lineWidth = 2.5; g.beginPath(); g.arc(X(n), y, n === kn ? 8 : 5, 0, 7); g.stroke(); } } } g.globalAlpha = .5; seg(g, X(kn), 10, X(kn), zy + 8, '--ink', 1); g.globalAlpha = 1; word(g, 'n = ' + kn, Math.min(w - 40, Math.max(70, X(kn))), h - 6, 'center', '--ink');
  const c = KM.get(kn); $('kn').value = kn; $('ks').textContent = c ? `c(${kn}) = ${NAME(...c)[0]}. ${NAME(...c)[1] ? 'On a rung.' : 'Not a rung.'}` : `c(${kn}) = 0. ${[1, 2].includes(kn % 4) ? `${kn} leaves ${kn % 4} when you divide by 4, and then it is always zero.` : inert(kn) ? `−${kn} is not a square in the arithmetic of 167, and then it is always zero.` : 'Neither rule asks for it. It happens to vanish.'}`; $('kc').dataset.u = [...KM.values()].filter(c => NAME(...c)[1]).length + ' of ' + KM.size; }
$('kn').oninput = () => { krun = false; $('kp').textContent = 'Run'; kn = kt = +$('kn').value; kohn(); }; $('kp').onclick = () => { krun = !krun; if (krun && kn >= 199) kt = 0; $('kp').textContent = krun ? 'Pause' : 'Run'; if (still){ krun = false; $('kp').textContent = 'Run'; kn = kt = kn % 199 + 1; kohn(); } };
// ---------- five: closed trips ----------
const HUE = ['--cr', '--s3', '--s1', '--muted'], LET = ['R', 'G', 'B', ''], CNAME = ['red', 'green', 'blue', 'set aside'], TRIPS = [1, 2, 3].map(k => { const o = [], go = (p, mult) => { if (p.length === k){ const c = mult * B2[p[k - 1]][p[0]]; for (let i = 0; i < c; i++) o.push(p.slice()); return; } for (const j of R) if (B2[p[p.length - 1]][j]) go([...p, j], mult * B2[p[p.length - 1]][j]); }; R.forEach(i => go([i], 1)); return o.sort((a, b) => new Set(a).size - new Set(b).size); }), ROUND = TRIPS[2].filter(p => new Set(p).size === 3); let tm = 2, ti = 0, tu = 0, tdone = 0; $('tk').innerHTML = ['one step', 'two steps', 'three steps', 'only the ones that go round'].map(t => `<button>${t}</button>`).join(''); const list = () => tm === 3 ? ROUND : TRIPS[tm];
function trip(){ const [g, w, h] = fit('tr', w => w * .74), xy = D.xy.map(([x, y]) => [34 + (w - 68) * x, 38 + (h - 72) * y]), P = list(), p = P[Math.min(ti, P.length - 1)], k = p.length, loopc = i => { const a = Math.atan2(xy[i][1] - h / 2, xy[i][0] - w / 2); return [xy[i][0] + 19 * Math.cos(a), xy[i][1] + 19 * Math.sin(a), a]; }, tri = new Set(ROUND[0]), rnd = new Set(p).size === 3;
  for (const i of R) for (const j of R) if (j > i && (B2[i][j] || B2[j][i])) seg(g, ...xy[i], ...xy[j], '--line', 2.5); R.forEach(i => { if (B2[i][i]){ const [x, y] = loopc(i); g.strokeStyle = css('--line'); g.lineWidth = 2.5; g.beginPath(); g.arc(x, y, 13, 0, 7); g.stroke(); } }); const s = Math.min(k - 1e-6, tu), at = Math.floor(s), fr = s - at; for (let a = 0; a <= at; a++){ const i = p[a], j = p[(a + 1) % k], f = a < at ? 1 : fr; if (i === j){ const [x, y, t] = loopc(i); g.strokeStyle = css('--s2'); g.lineWidth = 4.5; g.beginPath(); g.arc(x, y, 13, t + Math.PI, t + Math.PI + TAU * f); g.stroke(); } else seg(g, ...xy[i], xy[i][0] + f * (xy[j][0] - xy[i][0]), xy[i][1] + f * (xy[j][1] - xy[i][1]), '--s2', 5); }
  R.forEach(i => { const c = D.col[i], on = p.includes(i); g.fillStyle = css('--panel'); g.beginPath(); g.arc(...xy[i], 13, 0, 7); g.fill(); g.globalAlpha = c === 3 ? .35 : 1; dot(g, ...xy[i], 12, HUE[c]); g.globalAlpha = 1; if (on){ g.strokeStyle = css('--s2'); g.lineWidth = 3; g.beginPath(); g.arc(...xy[i], 15, 0, 7); g.stroke(); } g.font = '600 12px ' + css('--sans'); g.fillStyle = css('--panel'); g.textAlign = 'center'; g.fillText(LET[c], xy[i][0], xy[i][1] + 4.5); g.font = '13px ' + css('--sans'); }); { const i = p[at], j = p[(at + 1) % k]; if (i === j){ const [x, y, t] = loopc(i), a = t + Math.PI + TAU * fr; dot(g, x + 13 * Math.cos(a), y + 13 * Math.sin(a), 7, '--ink'); } else dot(g, xy[i][0] + fr * (xy[j][0] - xy[i][0]), xy[i][1] + fr * (xy[j][1] - xy[i][1]), 7, '--ink'); }
  const [z, W, H] = fit('tt', w => Math.max(170, w * .7)), N = TRIPS.map(t => t.length); N.forEach((n, i) => { const y = 14 + i * (H - 20) / 3, bw = (W - 130) * n / 50, now = Math.min(tm, 2) === i; word(z, ['one step', 'two steps', 'three steps'][i], 84, y + 19, 'right', now ? '--ink' : '--muted'); z.globalAlpha = .25; z.fillStyle = css('--s2'); z.fillRect(92, y, bw, 28); z.globalAlpha = 1; if (now) z.fillRect(92, y, bw * (tm === 3 ? 6 * Math.min(1, (tdone) / 6) / n : tdone / n), 28); word(z, n, 98 + bw, y + 19, 'left', '--ink'); });
  [...$('tk').children].forEach((b, i) => press(b, i === tm)); const kind = rnd ? `It goes round: ${p.map(i => CNAME[D.col[i]]).join(', ')}.` : new Set(p).size === 1 ? 'It stays at a loop.' : k === 2 ? 'Out and back.' : 'It waits at a loop, and steps out and back.'; $('tw').textContent = tdone >= P.length ? `${P.length} trips, all home.` : `Trip ${ti + 1} of ${P.length}. ${kind}`; $('tt').dataset.n = N.join() + ' round ' + ROUND.length; }
$('tk').onclick = e => { const i = [...$('tk').children].indexOf(e.target.closest('button')); if (i >= 0){ tm = i; ti = tu = tdone = 0; if (still){ ti = list().length - 1; tu = 99; tdone = list().length; } trip(); } };
// ---------- six: what the counts can make ----------
const CNT = [4, 50, 34, 278, 54, 144, 3, 5, 7, 11, 47], OPS = [['+', (a, b) => a + b], ['−', (a, b) => a - b], ['×', (a, b) => a * b]], M2 = new Map(); for (const [s, f] of OPS) for (const a of CNT) for (const b of CNT){ const v = f(a, b); if (v > 0 && !M2.has(v)) M2.set(v, `${a} ${s} ${b}`); } M2.set(1836, '34 × 54'); M2.set(97, '50 + 47'); M2.set(133, '144 − 11'); M2.set(273, '278 − 5'); const M3 = new Map(M2); for (const [v, t] of M2) for (const [s, f] of OPS) for (const c of CNT){ for (const [x, tx] of [[f(v, c), s === '×' ? `(${t}) × ${c}` : `${t} ${s} ${c}`], [s === '−' ? c - v : 0, `${c} − (${t})`]]) if (x > 0 && x < 2100 && !M3.has(x)) M3.set(x, tx); } M3.set(1839, '34 × 54 + 3');
const PT = [['pion', 273, 273.13244, 'electrons'], ['proton', 1836, 1836.1526734, 'electrons'], ['neutron', 1839, 1838.6836617, 'electrons'], ['Z', 97, 97.186734, 'protons'], ['Higgs', 133, 133.49006, 'protons']]; let three = false, pick = 1836; $('up').innerHTML = PT.map(([n, v]) => `<button data-v="${v}">${n}</button>`).join('');
function strip(){ const M = three ? M3 : M2, [g, w, h] = fit('st', w => 7 * (w < 500 ? 36 : 44) + 8), rh = (h - 8) / 7, L = w < 500 ? 42 : 46, cw = (w - L - 6) / 300, xy = v => [L + cw * (v % 300), 4 + rh * Math.floor(v / 300)], W = Math.max(20, Math.floor(pick / 10)); for (let r = 0; r < 7; r++){ word(g, r * 300, L - 8, 4 + rh * (r + .6), 'right'); g.fillStyle = css('--soft'); g.fillRect(L, 4 + rh * r + 9, cw * 300, rh - 15); } g.fillStyle = css('--s1'); for (const v of M.keys()) if (v < 2100){ const [x, y] = xy(v); g.fillRect(x, y + 9, Math.max(1.1, cw * .9), rh - 15); } PT.forEach(([, v]) => { const [x, y] = xy(v); g.fillStyle = css('--s2'); g.beginPath(); g.moveTo(x + cw / 2, y + 9); g.lineTo(x + cw / 2 - 5, y); g.lineTo(x + cw / 2 + 5, y); g.fill(); }); { const [x, y] = xy(pick); g.strokeStyle = css('--ink'); g.lineWidth = 2; g.strokeRect(x + cw / 2 - 5, y + 6, 10, rh - 9); }
  let c = 0; for (let v = pick - W; v <= pick + W; v++) c += M.has(v); const who = PT.find(p => p[1] === pick); press($('u2'), !three); press($('u3'), three); document.querySelectorAll('[data-v]').forEach(b => press(b, +b.dataset.v === pick)); $('us').textContent = `${who ? `The ${who[0]} weighs ${who[2].toFixed(2)} ${who[3]}. ` : ''}${M.has(pick) ? `${pick} = ${M.get(pick)}.` : `${pick} cannot be made.`} Of the ${2 * W + 1} numbers nearest to it, ${c} can.`; $('st').dataset.r = [M2.size, c, 2 * W + 1].join(); }
$('u2').onclick = () => { three = false; strip(); }; $('u3').onclick = () => { three = true; strip(); }; $('up').onclick = e => { const b = e.target.closest('button'); if (b){ pick = +b.dataset.v; if (pick === 1839) three = true; strip(); } }; $('st').onpointerdown = e => { const r = $('st').getBoundingClientRect(), L = r.width < 500 ? 42 : 46, v = Math.floor((e.clientX - r.left - L) / ((r.width - L - 6) / 300)), q = Math.floor((e.clientY - r.top - 4) / ((r.height - 8) / 7)); if (v >= 0 && v < 300 && q >= 0 && q < 7){ pick = Math.max(1, 300 * q + v); strip(); } };
const SPELL = [['the proton', 1836.1526734], ['the pion', 273.13244], ['the Z', 97.186734]]; let sn = 0, sv = SPELL[0][1]; $('sb').innerHTML = SPELL.map(([n]) => `<button>${n}</button>`).join('') + '<button>a number that means nothing</button>';
function spell(){ let v = Math.round(sv), e = sv - v; const o = [`<tr><td>${v}</td><td></td><td>off by ${Math.abs(e).toFixed(7)}</td></tr>`]; let s = v, t = ''; for (let k = 1; k <= 3; k++){ const c = Math.round(e * 240 ** k); s += c / 240 ** k; e = sv - s; o.push(`<tr><td>${c < 0 ? '−' : '+'} ${Math.abs(c)}/240${['', '²', '³'][k - 1]}</td><td>${s.toFixed(7)}</td><td>off by ${Math.abs(e).toFixed(7)}</td></tr>`); } $('sp').innerHTML = `<table class="sp">${o.join('')}</table>`; [...$('sb').children].forEach((b, i) => press(b, i === sn)); $('ss').textContent = sn < 3 ? `${SPELL[sn][0][0].toUpperCase() + SPELL[sn][0].slice(1)}: ${sv}. Each digit brings it about 240 times nearer.` : `${sv.toFixed(7)}, made up on the spot. It is spelled just as well.`; $('sp').dataset.e = e; }
$('sb').onclick = e => { const i = [...$('sb').children].indexOf(e.target.closest('button')); if (i >= 0){ sn = i; sv = i < 3 ? SPELL[i][1] : 100 + Math.random() * 1900; spell(); } };
const all = () => { hands(); door(); para(); ladder(); kohn(); trip(); strip(); spell(); }; if (still){ dr = cosv(); tc = 1; ti = 33; tu = 99; tdone = 34; } all(); { let w0 = innerWidth; addEventListener('resize', () => { if (innerWidth !== w0){ w0 = innerWidth; all(); } }); }
{ const a = SEEN('hd'), b = SEEN('dr'), c = SEEN('pb'), d = SEEN('kc'), e = SEEN('tr'); let was = false, l = 0; if (!still){ const go = now => { const t = Math.min(.05, (now - l) / 1000); l = now; if (a.on && tplay){ tc += .35 * t; if (tc > 12) tc = 0; hands(); } if (b.on){ dr += (dw === 'l' ? .5 : .32) * t; if (dr > (dw === 'l' ? Math.sqrt(dq) * 1.15 : 1.45)) dr = 0; door(); } if (c.on){ if (!was){ was = true; lk = 0; } if (lk < 40){ lk += 7 * t; para(); } } if (d.on && krun){ kt += 14 * t; if (kt >= 199){ kt = 199; krun = false; $('kp').textContent = 'Run'; } if (Math.floor(kt) !== kn){ kn = Math.max(1, Math.floor(kt)); kohn(); } } if (e.on && tdone < list().length){ const P = list(), v = tm === 3 ? 1.6 : ti < 2 || P[ti].length === 3 && new Set(P[ti]).size === 3 ? 2 : 9; tu += v * t; if (tu >= P[ti].length + .25){ tdone++; tu = 0; if (ti < P.length - 1) ti++; else tu = 99; } trip(); } requestAnimationFrame(go); }; requestAnimationFrame(go); } }
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', all);
'''

if __name__ == '__main__':
    main()
