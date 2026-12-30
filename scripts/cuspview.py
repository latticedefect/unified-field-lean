#!/usr/bin/env python3
"""scripts/cuspview.py — write dag/viewer/cusp.html: Light and matter on the networks, told as one story.

Tom 2026-12-29: "tell a story", "keep going", "just make sure you really undrestand everything". The networks of supersingular curves are built here from the
modular polynomial Φ₂ alone (scripts/ssnetworks.py) and compared with the Sage tables that the Lean carries (Definitions/Def_RH_Tower_FillM8.lean, `levels`):
same spectrum, same even part under the flip, same weights, at all 58 levels. Their numbers are then met again in the counting of curves, in the round trips,
and in the law they settle to. The curves of prime conductor and their ranks are LMFDB's (queried 2026-12-29); that a pattern is odd under the flip exactly when
the curve's rank is odd is checked in `parity` on those 26 and on two of rank 2, and is not a theorem of the page.

The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py; `--axioms` rewrites dag/viewer/cusp.axioms.out.
Run from the repo root with /usr/bin/python3 (standard library only)."""
import json, re
import notepage as N
import ssnetworks as SS

P, FT = N.P, 'Theorems/Thm_RH_Thesis_FrobeniusTrace_'
SRC = 'Definitions/Def_RH_Tower_FillM8.lean'
CITED = [
    ('Dec29/SupersingularQ/Hasse', ['dvd_traceOfFrobenius_iff']), ('Dec29/SupersingularQ/SsJ', ['card_ssJ_of_even']), ('Dec27/PastExtremal/EntryMult', ['entry_eq_rootMult', 'serreMoments_supersingular']),
    ('Dec29/ThesisCh14/EveryLevel', ['graph_rh_every_level']), ('Theorems/Thm_RH_FillM8_tower_levels', ['tower_levels']), ('Nov12/CertTowerGap', ['tower11_T_two', 'tower11_cusp_eigen']),
    ('Dec29/RHPhysics/HeckeLattice', ['brandt_hecke_exact_every_level']), ('Dec29/RHPhysics/BrandtFrobenius', ['frobenius_trace_every_level']), ('Dec25/InputJoins/Modularity', ['x011_modular']),
    ('Dec29/RicciMirror/RicciMirror', ['entry_mirror']), ('Dec26/EichlerW2/RootNumber', ['eichler_link_root_number']), ('Dec23/FltInputs/IharaEveryLevel', ['ihara_rh_every_level']),
    (FT + 'frobTrace_eq_T_sub', ['frobTrace_eq_T_sub']), (FT + 'frobTrace_photon', ['frobTrace_photon']), ('Dec25/PictureJoins/WalkRatio', ['brandt_cluster_every_level_supplied']), ('Nov03/FillM3M7', ['cosTransform_heckeW']),
    ('Dec30/BrandtCommute/EveryLevel', ['ss_hecke_comm_every_level']), ('Dec30/BrandtCommute/CommonEigenform', ['common_cusp_eigenvector']), ('Dec30/BrandtCommute/HeckeField', ['hecke_field_every_level']),
    ('Dec30/BrandtCommute/LocalRH', ['local_rh_every_level']), ('Dec30/OneRule/GoldenPlane', ['golden_traces'])]
MANY = (23, 37, 61, 89, 167)                                                          # the networks drawn with the steps in 2, 3, 5 and 7
# LMFDB, 2026-12-29: the first curve of every isogeny class of prime conductor below 294: conductor, [a1, a2, a3, a4, a6], rank
CURVES = [(11, (0, -1, 1, -10, -20), 0), (17, (1, -1, 1, -1, -14), 0), (19, (0, 1, 1, -9, -15), 0), (37, (0, 0, 1, -1, 0), 1), (37, (0, 1, 1, -23, -50), 0), (43, (0, 1, 1, 0, 0), 1), (53, (1, -1, 1, 0, 0), 1),
          (61, (1, 0, 0, -2, 1), 1), (67, (0, 1, 1, -12, -21), 0), (73, (1, -1, 0, 4, -3), 0), (79, (1, 1, 1, -2, 0), 1), (83, (1, 1, 1, 1, 0), 1), (89, (1, 1, 1, -1, 0), 1), (89, (1, 1, 0, 4, 5), 0), (101, (0, 1, 1, -1, -1), 1),
          (109, (1, -1, 0, -8, -7), 0), (113, (1, 1, 1, 3, -4), 0), (131, (0, -1, 1, 1, 0), 1), (139, (1, 1, 0, -3, -4), 0), (163, (0, 0, 1, -2, 1), 1), (179, (0, 0, 1, -1, -1), 0), (197, (0, 0, 1, -5, 4), 1), (229, (1, 0, 0, -2, -1), 1),
          (233, (1, 0, 1, 0, 11), 0), (269, (0, 0, 1, -2, -1), 1), (277, (1, 0, 1, 0, -1), 1)]


RANK_TWO = [(389, (0, 1, 1, -2, 0), 2), (433, (1, 0, 0, 0, 1), 2)]


def parity(q, a, rank):
    """The miss of the curve modulo 2 is a number of the network at q, on a pattern that is odd under the flip exactly when the rank is odd."""
    k, big = SS.network(q), (1 << 61) - 1
    B, f, n = k[2], k[4], len(k[0])
    lam = 2 - sum((y * y + a[0] * x * y + a[2] * y - (x ** 3 + a[1] * x * x + a[3] * x + a[4])) % 2 == 0 for x in (0, 1) for y in (0, 1))
    dims = []
    for e in (1, -1):
        M, r = [[(B[i][j] - lam * (i == j)) % big for j in range(n)] for i in range(n)] + [[((f[i] == j) - e * (i == j)) % big for j in range(n)] for i in range(n)], 0
        for j in range(n):
            t = next((i for i in range(r, len(M)) if M[i][j]), None)
            if t is not None:
                M[r], M[t] = M[t], M[r]
                v = pow(M[r][j], -1, big)
                M[r + 1:] = [[(x - row[j] * v * y) % big for x, y in zip(row, M[r])] if row[j] else row for row in M[r + 1:]]
                r += 1
        dims.append(n - r)
    return dims[rank % 2] >= 1 and dims[1 - rank % 2] == 0


def ss_count(q):  # Def_RH_Tower_FillM8.lean, ssCount
    return q // 12 + (0 if q % 12 == 1 else 2 if q % 12 == 11 else 1)


def levels():
    """The Sage tables as the Lean has them: `c<q> : BrandtCert n` for every q of `levelPrimes`, with the facts `BrandtCert.Good` states re-checked."""
    with open(P(*SRC.split('/')), encoding='utf-8') as f:
        txt = f.read()
    m = re.search(r'def levelPrimes : List ℕ := \[([\d,\s]+)\]', txt)
    primes = [int(x) for x in m.group(1).split(',')] if m else []
    out, bad = [], []
    for mm in re.finditer(r'def c(\d+) : BrandtCert (\d+) := ⟨mkMat \d+ (\[\[.*?\]\]),\s*!\[([^\]]*)\],\s*!\[([^\]]*)\]⟩', txt, re.S):
        q, n = int(mm.group(1)), int(mm.group(2))
        if q not in primes:   # the 167·N Eichler levels of FillM8 Parts 5–6: not prime levels, other checks apply
            continue
        rows = json.loads(mm.group(3))
        B = [[(rows[i][j] if i < len(rows) and j < len(rows[i]) else 0) for j in range(n)] for i in range(n)]
        mass = [int(x) for x in mm.group(4).split(',')]
        fr = [int(x) for x in mm.group(5).split(',')]
        ok = (n == ss_count(q) and len(mass) == n and len(fr) == n and 2 * sum(mass) == q - 1
              and all(x > 0 for x in mass) and all(v >= 0 for r in B for v in r) and all(sum(r) == 3 for r in B)
              and all(mass[i] * B[i][j] == mass[j] * B[j][i] for i in range(n) for j in range(n))
              and all(fr[fr[i]] == i for i in range(n)) and all(mass[fr[i]] == mass[i] for i in range(n))
              and all(B[fr[i]][fr[j]] == B[i][j] for i in range(n) for j in range(n)))
        (out if ok else bad).append({'q': q, 'n': n, 'B': B, 'm': mass, 'fr': fr})
    out.sort(key=lambda L: L['q'])
    return out, bad, primes


def networks():
    """The 58 networks from Φ₂, each compared with the table in the Lean."""
    L, bad, primes = levels()
    assert not bad and [x['q'] for x in L] == sorted(primes)
    out, even = [], lambda B, f: [[B[i][j] + B[i][f[j]] for j in range(len(B))] for i in range(len(B))]
    for t in L:
        k = SS.checked(t['q'])
        assert SS.charpoly_mod(k['B']) == SS.charpoly_mod(t['B']) and SS.charpoly_mod(even(k['B'], k['fr'])) == SS.charpoly_mod(even(t['B'], t['fr'])) and sorted(k['w']) == sorted(6 // m for m in t['m']), t['q']
        out.append(k)
    return out


BODY = N.STORY + r'''
<style>:root{--neg:#e34948;--pos:#2a78d6;--mid:#f0efec} @media (prefers-color-scheme: dark){:root:not([data-theme="light"]){--neg:#e66767;--pos:#3987e5;--mid:#383835}} :root[data-theme="dark"]{--neg:#e66767;--pos:#3987e5;--mid:#383835}
#chips .btn{margin:0 4px 5px 0;font-variant-numeric:tabular-nums} table.n tr[data-q]{cursor:pointer} table.n tr[data-q]:hover td{background:var(--soft)} table.n tr.on td{background:var(--soft)}</style>
<section class="story" id="special">
  <h2>The special curves</h2>
  <p>Take a prime q and count curves modulo q, as <a href="physics.html">the first page</a> does. Each has its miss. For most curves q does not divide the miss. For a few it does ({{dvd_traceOfFrobenius_iff}}), and these are called supersingular. You can extend the numbers modulo q as far as you like, and the list of them comes to an end. It has about q/12 entries ({{card_ssJ_of_even}}).</p>
  <p>Every curve has a number of its own, called j. A curve can also be folded in two. There are three ways to do it, what you get is a curve again, and folding a special one gives a special one. So the special curves form a network, with three doors at each place. Which doors? The answer is one polynomial, the same for every q. Put in the j of the place where you are, and its three roots are the
  places next door ({{entry_eq_rootMult}}). The networks below were built from that polynomial and nothing else.</p>
</section>
<div class="fig"><div class="controls"><label>the prime q <select id="lvl" class="btn sm"></select></label> <button class="btn sm" id="flip">flip</button> <span class="muted" id="linfo"></span></div>
  <div class="two"><div class="chart"><h4 id="net-h"></h4><div class="cap">Every place carries its j. Blue and red are the two signs of the pattern picked on the right</div><div id="c-net"></div></div><div class="card"><p class="note" style="margin:0 0 8px">The patterns of this network, by the number that a step multiplies them by. Pick one.</p><div id="chips"></div><p class="note" id="pinfo" style="margin:8px 0 0"></p></div></div></div>

<section class="story" id="light">
  <h2>Light and matter</h2>
  <p>Write a number at every place, and let a step replace it by the sum of the numbers behind its three doors. If all the numbers are equal, they are simply multiplied by 3. That pattern is light. Every other pattern that keeps its form is matter. It has both signs, and a step multiplies it by some number λ.</p>
  <p>Below are all of them, for the first 58 of these networks. Light stands alone at 3. Matter never gets past 2√2 = 2.83. This is not a fact about 58 networks. It is a theorem for every prime q, and for folding in ℓ instead of in two, with ℓ + 1 for light and 2√ℓ for the edge ({{graph_rh_every_level}}).</p>
</section>
<div class="fig chart"><h4>The numbers of 58 networks</h4><div class="cap">One line for each prime q, from 11 at the top to 293. Blue: even under the flip. Orange: odd. Click a line to see its network above</div><div id="c-all"></div></div>

<section class="story" id="counts">
  <h2>Two counts</h2>
  <p>Look at the first of these networks, q = 11. It has two places. Modulo 11 the special curves are j = 0 and j = 1. From 0 all three doors lead to 1. From 1, two lead to 0 and one leads back. So there is one pattern of matter, 3 at one place and −2 at the other, and a step multiplies it by −2 ({{tower11_cusp_eigen}}).</p>
  <p>Now forget the network, and take the curve of the first page, y² + y = x³ − x² − 10x − 20. Count it modulo 2. It has five points where the fair guess is three. It misses by −2.</p>
</section>
<div class="fig two"><div class="chart"><h4>The network at 11</h4><div class="cap">Arrows: the doors. Orange: what a step makes of the pattern</div><div id="c-elev"></div></div><div class="chart"><h4>The curve modulo 2</h4><div class="cap">Every dot is a solution. The ring is the point at infinity</div><div id="c-two"></div></div></div>
<section class="story">
  <p>The same number, out of two counts that seem to have nothing to do with each other. It is no accident. The matter of these networks is made of modular forms: every number of a network at q, at the step ℓ, is a number of the same step on the forms of level q ({{brandt_hecke_exact_every_level}}), and each is a trace of a Frobenius, just as a miss is ({{frobenius_trace_every_level}}). Our curve belongs to a form of level 11 ({{x011_modular}}), and there is only one of those. So the network at 11 knows what the
  curve does modulo every other prime, and 11 is the one prime where the curve breaks down. Below are the elliptic curves that break down at one of our primes, in the mildest way, and nowhere else. There are 26, counting one from each family, and each stands beside its network.</p>
</section>
<div class="fig two"><div class="card" style="max-height:430px;overflow:auto"><table class="n" id="ctab"></table></div><div class="card"><p class="note" style="margin:0 0 8px">Our curve once more, and the network at 11 at other steps. At the step ℓ the doors from j = 1 back to itself are a quarter of the ways to write ℓ as x² + xz + 3z² + y² + yw + 3w², and the other doors follow, since there are ℓ + 1 from each place and they balance. Last, the only form of level 11, X ∏ (1 − X<sup>n</sup>)² (1 − X<sup>11n</sup>)², multiplied out.</p><table class="n" id="ftab"></table></div></div>

<section class="story" id="one">
  <h2>One pattern for every step</h2>
  <p>So far a step has meant folding in two. You can also fold in three, in five, in seven. The places stay the same and the doors change. For a prime ℓ there are ℓ + 1 of them at each place. So over the same places there are endlessly many networks, one for each ℓ, and each has patterns of its own. They could all be different.</p>
  <p>They are not. If you fold in three and then in five, you get what you get in the other order ({{ss_hecke_comm_every_level}}). And steps that can be exchanged share their patterns. So wherever there is matter at all, there is a pattern that keeps its form under every step at once, for all primes ℓ but q itself ({{common_cusp_eigenvector}}). Pick a network and a pattern, blue borders for even ones and orange for odd. Then change the step.</p>
</section>
<div class="fig"><div class="controls"><span class="muted">q:</span> <span id="oq"></span> <span class="muted">the step in</span> <span id="ol"></span></div><p class="controls" style="margin-top:8px"><span class="muted">pattern, by its number at the step in two:</span> <span id="op"></span></p>
  <div class="two"><div class="chart"><h4 id="o-h"></h4><div class="cap">The places do not move. Only the doors do</div><div id="c-one"></div></div><div class="chart"><h4>Before the step and after it</h4><div class="cap">One dot for each place. Across: its number before. Up: after. On a line through the middle the pattern has kept its form</div><div id="c-keep"></div></div></div>
  <div class="two"><div class="card"><table class="n" id="otab"></table></div><div class="chart"><h4>The zeros of its four factors</h4><div class="cap">Across: the height. Every one of them has the real part ½</div><div id="c-comb1"></div></div></div></div>
<section class="story">
  <p>So one pattern has a whole list of numbers, c₂, c₃, c₅, c₇ and so on, one for each prime. None of them is an accident of its own. All of them lie in one number field ({{hecke_field_every_level}}). At 167 two patterns belong to the field of the golden ratio φ. Take the table of steps in two that the Lean carries for 167, and any table of whole numbers that can be exchanged with it: on these two its numbers are a + bφ, and the second has 1 − φ in place of φ ({{golden_traces}}). Look where they live. They are zero on eleven of the fifteen places, and only the four that the flip trades carry anything. <a href="dec30.html#qubit-s">The page for 30 December</a> follows this pair further.</p>
  <p>Each number also makes a small factor of a zeta function, 1 − c<sub>ℓ</sub>ℓ<sup>−s</sup> + ℓ<sup>1−2s</sup>. Because c<sub>ℓ</sub> is never larger than 2√ℓ, all the zeros of this factor are on the line ½ ({{local_rh_every_level}}). This is Riemann’s hypothesis for one prime at a time. The real one is about all the factors multiplied together.</p>
</section>

<section class="story" id="flips">
  <h2>What the flip knows</h2>
  <p>The network has a flip. Some of the places on the map have a j with a root in it. They come in twins, a + b√d and a − b√d, and the flip trades the twins. The other places stay. In one rule: raise every j to the q-th power. Doors are carried to doors ({{entry_mirror}}). So the patterns of matter sort themselves into even and odd ones.</p>
  <p>Look at the last two columns of the table. Some of these equations have only a few solutions in whole numbers and fractions, and some have endless ones. In this table, every even pattern goes with a few and every odd one with endless.</p>
  <p>The reason runs through zeta. Every curve has a zeta function with a mirror of its own, and the sign of the flip is the sign of that mirror. With one sign the function has to vanish at the centre, and an odd number of times. With the other it vanishes an even number of times, which may be none. And how often it vanishes is how many independent families of endless solutions there are. That last step is <a href="bsd.html">a theorem too</a>.</p>
  <p>So what the flip knows is odd or even. For these small primes the number of families is 0 or 1, and odd or even is all there is to know. At q = 389 a curve comes with two families. Its pattern is even, though its solutions are endless. A few dozen places with three doors each, and they know the parity of an equation’s solutions.</p>
</section>

<section class="story" id="trips">
  <h2>Round trips</h2>
  <p>Fold not in two but in 2, 4, 8, 16 parts, in every possible way, and count how often you come home, over all the places together. That is a whole number, and there are two ways to it. You can go from door to door on the map. Or you can use the numbers of the patterns: light brings its share, 2<sup>k+1</sup> − 1, and each pattern of matter adds or takes away something that is never more than (k + 1)√2<sup>k</sup>.</p>
</section>
<div class="fig two"><div class="chart"><h4 id="trip-h"></h4><div class="cap">Dots: the count. Line: light’s share alone</div><div id="c-trip"></div></div><div class="chart"><h4>What matter adds</h4><div class="cap">The count less light’s share, over √2ᵏ. Shaded: all that the theorem allows</div><div id="c-err"></div></div></div>
<section class="story">
  <p>This is the bargain that Riemann found for the primes. There is a smooth part that anyone can compute, and an error that comes from the zeros and has the size of a square root. Here the numbers of matter play the zeros, and for them it is a theorem at every prime level that the size is right ({{ihara_rh_every_level}}).</p>
</section>

<section class="story" id="law">
  <h2>The shape of all matter</h2>
  <p>One network’s numbers look like chance. Take many. As q grows they fill the whole stretch from −2√2 to 2√2, and they settle into one curve. It is the curve of a tree that branches for ever, with three branches at every fork. A large network looks like that tree from wherever you stand, because short ways round become rare. Jean-Pierre Serre proved this in 1997. It is proved here, for every ℓ, taking the
  prime levels one after another ({{serreMoments_supersingular}}).</p>
</section>
<div class="fig"><div class="controls"><label for="qm">networks up to q = <b id="qmv"></b></label> <input id="qm" type="range" min="1" max="58" value="58" style="width:240px"></div><div class="chart"><h4 id="law-h"></h4><div class="cap">Bars: the numbers of matter in these networks. Line: the tree</div><div id="c-law"></div></div></div>
<section class="story">
  <p>And you get lost quickly there. Because no pattern of matter comes near light, whatever you knew about where you started shrinks at every step, at least by the factor 2√2/3 = 0.94 ({{brandt_cluster_every_level_supplied}}). No network with three doors to each place can do much better in the long run. In 2006 Denis Charles, Eyal Goren and Kristin Lauter turned that into cryptography: walk through such a network with a very large q,
  tell everyone where you ended, and nobody knows a quick way to find the path you took.</p>
</section>

<section id="open-s">
  <h2>What is proved, and what is our way of speaking</h2>
  <p class="not"><b>Proved:</b> each step above that carries a name, with the words and hypotheses of its Lean file below. <b>Known, and not taken from this library:</b> that there is one form of level 11; that the flip’s sign is the sign of the mirror at prime level and weight two; and that networks with three doors cannot do better in the long run, which is due to Noga Alon and Ravi Boppana. The library has that second step for level two and weights above two ({{eichler_link_root_number}}). <b>Checked by computer:</b> even and few, odd and endless,
  for the 26 curves in the table, and even with two families at 389 and 433. The equations and the numbers of families are from the LMFDB. The doors for the steps in 3, 5 and 7 come from the modular polynomials Φ₃, Φ₅ and Φ₇, and that the four tables can be exchanged was checked at the five primes shown. The networks were compared with the 58 tables that the Lean carries, whose bound was first proved one by one ({{tower_levels}}). <b>Our way of speaking:</b> light, matter, doors, and coming home.</p>
  <details class="card"><summary>More</summary>
    <p class="note" style="margin-top:12px">The polynomial is Φ₂(X, Y) = X³ + Y³ − X²Y² + 1488(X²Y + XY²) − 162000(X² + Y²) + 40773375 XY + 8748000000(X + Y) − 157464000000000. At X = 0 it is (Y − 54000)³, and 54000 is 1 modulo 11. That is why all three doors of j = 0 lead to 1. The matrix of the network at 11 is in the Lean as [[0, 3], [2, 1]] ({{tower11_T_two}}).</p>
    <p class="note">A door can be counted with a weight, because the curves j = 0 and j = 1728 have more symmetries than the others, 3 and 2 times as many. That is also why the doors from 0 to 1 and from 1 to 0 are not equal in number. The round trips are the traces of T(2ᵏ), where T(2ᵏ⁺¹) = T(2) T(2ᵏ) − 2 T(2ᵏ⁻¹). Taking T(2ᵏ) − 2 T(2ᵏ⁻²) instead ({{frobTrace_eq_T_sub}}) makes light’s share 2ᵏ + 1
    ({{frobTrace_photon}}).</p>
    <p class="note">The same step acts on functions on the line. At a prime p it multiplies the cosine transform at the height τ by 2√p cos(τ log p) ({{cosTransform_heckeW}}). So on the line ½ every wave is matter. At s = 1 the factor is p + 1, light.</p></details>
  <details class="card"><summary>The theorems on this page</summary><p class="note">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files.</p><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + N.NET_JS + r'''
// light and matter on the networks, as a story (scripts/cuspview.py)
const NETS = __NETS__, CURVES = __CURVES__, EDGE = 2 * Math.SQRT2, SP = NETS.map(spectrum), POS = {}; let cur = 0, sel = 1, turned = 0, fraf = 0;
const jn = (L, i) => { const [a, b] = L.j[i], c = b > L.q / 2 ? b - L.q : b; return b === 0 ? String(a) : `${a || ''}${c < 0 ? '−' : a ? '+' : ''}${Math.abs(c) === 1 ? '' : Math.abs(c)}√${L.d}`; }, light = m => Math.abs(m.lam - 3) < 1e-9 && !m.odd, matter = k => SP[k].filter(m => !light(m)), nm = v => num(v, 4);
$('lvl').innerHTML = NETS.map((L, i) => `<option value="${i}">${L.q}</option>`).join('');

// ---------- the network ----------
function drawNet(){ const L = NETS[cur], n = L.B.length, m = SP[cur][Math.min(sel, n - 1)], W = 460, H = 420, pos = POS[cur] || (POS[cur] = spring(L.B, .3)), at = i => { const a = pos[i], b = pos[L.fr[i]], x = a[0] + (b[0] - a[0]) * turned, y = a[1] + (b[1] - a[1]) * turned; return [48 + (x + 1) / 2 * (W - 96), 48 + (y + 1) / 2 * (H - 96)]; }, mx = Math.max(...m.v.map(Math.abs)), hex = v => [1, 3, 5].map(i => parseInt(css(v).slice(i, i + 2), 16)), mid = hex('--mid'), mix = (b, u) => 'rgb(' + mid.map((x, i) => Math.round(x + (b[i] - x) * u)).join() + ')', big = n < 16;
  let s = ''; for (let i = 0; i < n; i++) for (let j = i; j < n; j++){ const c = Math.max(L.B[i][j], L.B[j][i]); if (!c) continue; const A = at(i), B = at(j); if (i === j){ for (let t = 0; t < L.B[i][i]; t++) s += `<circle cx="${A[0]}" cy="${A[1]}" r="${20 + 6 * t}" fill="none" stroke="var(--muted)" stroke-opacity=".55" transform="translate(0,-${14 + 5 * t})"/>`; continue; } const dx = B[0] - A[0], dy = B[1] - A[1], l = Math.hypot(dx, dy) + 1e-6; for (let t = 0; t < c; t++){ const o = (t - (c - 1) / 2) * 26; s += `<path d="M${A[0]},${A[1]}Q${(A[0] + B[0]) / 2 - dy / l * o},${(A[1] + B[1]) / 2 + dx / l * o} ${B[0]},${B[1]}" fill="none" stroke="var(--muted)" stroke-opacity=".6" stroke-width="1.4"/>`; } }
  for (let i = 0; i < n; i++){ const A = at(i), u = light(m) ? 1 : m.v[i] / mx, r = big ? 17 : 12; s += `<g data-tip="j = ${jn(L, i)}; doors to ${L.B[i].map((c, j) => c ? jn(L, j) + (c > 1 ? ' (' + c + ' of them)' : '') : '').filter(Boolean).join(', ')}"><circle cx="${A[0]}" cy="${A[1]}" r="${r}" fill="${light(m) ? 'var(--s2)' : mix(hex(u < 0 ? '--neg' : '--pos'), Math.min(1, Math.abs(u)))}" stroke="var(--ink)" stroke-width="1.2"/>` + (!big ? '' : L.j[i][1] ? `<text x="${A[0]}" y="${A[1] + r + 13}" text-anchor="middle" font-size="11" fill="var(--ink)" style="paint-order:stroke;stroke:var(--panel);stroke-width:4px">${jn(L, i)}</text>` : `<text x="${A[0]}" y="${A[1] + 4}" text-anchor="middle" font-size="12" font-weight="600" fill="var(--ink)">${jn(L, i)}</text>`) + '</g>'; }
  svg('c-net', W, H, 'the network at ' + L.q, s); $('net-h').textContent = `The network at ${L.q}: ${n} place${n > 1 ? 's' : ''}`; const mv = L.fr.filter((f, i) => f > i).length; $('linfo').textContent = mv ? `the flip trades ${mv} pair${mv > 1 ? 's' : ''} of places` : 'the flip moves nothing here';
  const Bv = L.B.map(r => r.reduce((a, b, j) => a + b * m.v[j], 0)); $('c-net').dataset.ok = Bv.every((x, i) => Math.abs(x - m.lam * m.v[i]) < 1e-6 * mx) && m.v.every((x, i) => Math.abs(m.v[L.fr[i]] - (m.odd ? -x : x)) < 1e-6 * mx);
  $('chips').innerHTML = SP[cur].map((e, i) => `<button class="btn sm${i === Math.min(sel, n - 1) ? ' on' : ''}" data-i="${i}" ${light(e) ? '' : `style="border-color:var(${e.odd ? '--s2' : '--s1'})"`}>${nm(e.lam)}</button>`).join(''); $('chips').querySelectorAll('button').forEach(b => b.onclick = () => { sel = +b.dataset.i; drawNet(); });
  $('pinfo').innerHTML = light(m) ? 'Light: the same number at every place.' : `Matter, ${m.odd ? 'odd: under the flip every number changes its sign' : 'even: the flip leaves it alone'}. Blue borders are even patterns, orange ones odd.`; if (n === 1) $('pinfo').innerHTML += ' With a single place there is no matter.'; }
$('flip').onclick = () => { cancelAnimationFrame(fraf); const a = turned > .5 ? 1 : 0, t0 = performance.now(), go = t => { const u = Math.min(1, (t - t0) / 1300); turned = a + (1 - 2 * a) * (.5 - .5 * Math.cos(Math.PI * u)); drawNet(); if (u < 1) fraf = requestAnimationFrame(go); }; fraf = requestAnimationFrame(go); };
function go(i, s = 1){ cur = i; sel = s; turned = 0; $('lvl').value = i; drawNet(); drawTrip(); table(); mark(); }
$('lvl').addEventListener('input', () => go(+$('lvl').value));

// ---------- all the numbers ----------
function drawAll(){ const W = 900, h = 9, H = 58 * h + 60, X = v => 60 + (v + 3) * (W - 90) / 6.15; let s = `<rect x="${X(-EDGE)}" y="22" width="${X(EDGE) - X(-EDGE)}" height="${58 * h + 6}" fill="var(--s1)" fill-opacity=".09"/>`, ok = true; [[-EDGE, '−2√2'], [0, '0'], [EDGE, '2√2'], [3, '3']].forEach(([v, t], i) => { s += txt(X(v) + (i === 2 ? -8 : i === 3 ? 6 : 0), 14, t, 'text-anchor="middle"'); });
  NETS.forEach((L, i) => { const y = 30 + i * h; s += `<g style="cursor:pointer" data-k="${i}"><rect class="ln" x="0" y="${y - h / 2}" width="${W}" height="${h}" fill="var(--ink)" fill-opacity="0"/>${i % 6 === 0 ? txt(44, y + 4, L.q, 'text-anchor="end"') : ''}`; SP[i].forEach(m => { const l = light(m); ok = ok && (l || Math.abs(m.lam) <= EDGE + 1e-9); s += `<circle cx="${X(m.lam)}" cy="${y}" r="${l ? 3.8 : 3}" fill="var(${l ? '--ink' : m.odd ? '--s2' : '--s1'})" data-tip="q = ${L.q}: ${nm(m.lam)}, ${l ? 'light' : m.odd ? 'odd' : 'even'}"/>`; }); s += '</g>'; });
  svg('c-all', W, H, 'the numbers of light and matter at 58 primes', s + txt(X(3) + 6, H - 12, 'light', 'text-anchor="middle"') + txt(X(0), H - 12, 'matter', 'text-anchor="middle"')); $('c-all').querySelectorAll('[data-k]').forEach(g => g.addEventListener('click', () => { go(+g.dataset.k); $('special').nextElementSibling.scrollIntoView({behavior: 'smooth', block: 'start'}); })); $('c-all').dataset.ok = ok && SP.every((e, i) => e.filter(light).length === 1 && e.length === NETS[i].B.length); }
const mark = () => $('c-all').querySelectorAll('[data-k]').forEach(g => g.querySelector('.ln').setAttribute('fill-opacity', +g.dataset.k === cur ? .16 : 0));

// ---------- the curves ----------
const cnt = (a, p) => { let c = 1; for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) if ((((y * y + a[0] * x * y + a[2] * y - x * x * x - a[1] * x * x - a[3] * x - a[4]) % p) + p) % p === 0) c++; return c; };
const eq = a => { const t = (c, s, first) => c === 0 ? '' : (c < 0 ? ' − ' : first ? '' : ' + ') + (Math.abs(c) === 1 && s ? '' : Math.abs(c)) + s; return 'y²' + t(a[0], 'xy') + t(a[2], 'y') + ' = x³' + t(a[1], 'x²') + t(a[3], 'x') + t(a[4], ''); };
const MATCH = CURVES.map(([q, a, r]) => { const k = NETS.findIndex(L => L.q === q), lam = 3 - cnt(a, 2), i = SP[k].findIndex(m => !light(m) && Math.abs(m.lam - lam) < 1e-7); return {q, a, r, k, lam, i, m: SP[k][i]}; });
function table(){ $('ctab').innerHTML = '<tr><th>q</th><th style="text-align:left">the curve</th><th>its miss modulo 2</th><th>on the network</th><th>under the flip</th><th>solutions</th></tr>' + MATCH.map((c, i) => `<tr data-q="${i}"${c.k === cur ? ' class="on"' : ''}><td>${c.q}</td><td style="text-align:left;white-space:nowrap">${eq(c.a)}</td><td>${num(c.lam)}</td><td>${c.m ? num(c.m.lam) : '?'}</td><td>${c.m.odd ? 'odd' : 'even'}</td><td>${c.r ? 'endless' : 'a few'}</td></tr>`).join(''); $('ctab').querySelectorAll('[data-q]').forEach(r => r.onclick = () => { const c = MATCH[+r.dataset.q]; go(c.k, c.i); });
  $('ctab').dataset.ok = MATCH.length === 26 && MATCH.every(c => c.m && Math.abs(c.m.lam - c.lam) < 1e-7 && c.m.odd === (c.r % 2 === 1)); }
{ const N = 60; let f = Array(N).fill(0); f[1] = 1; const mul = k => { for (let i = N - 1; i >= k; i--) f[i] -= f[i - k]; }; for (let n = 1; n < N; n++){ mul(n); mul(n); if (11 * n < N){ mul(11 * n); mul(11 * n); } } const h = Array(N).fill(0); for (let x = -9; x <= 9; x++) for (let z = -9; z <= 9; z++){ const v = x * x + x * z + 3 * z * z; if (v < N) h[v]++; } const net = l => { let r = 0; for (let i = 0; i <= l; i++) r += h[i] * h[l - i]; const back = r / 4, from0 = 3 * (l + 1 - back) / 2; return back - from0; };   // back: doors 1→1; balance: 2·(doors 0→1) = 3·(doors 1→0); the number of matter is l + 1 less the doors 0→1 and 1→0
  const ps = [2, 3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], a = [0, -1, 1, -10, -20]; $('ftab').innerHTML = '<tr><th>modulo</th><th>points</th><th>the miss</th><th>on the network</th><th>in the form</th></tr>' + ps.map(p => { const c = cnt(a, p); return `<tr><td>${p}</td><td>${c}</td><td>${num(p + 1 - c)}</td><td>${num(net(p))}</td><td>${num(f[p])}</td></tr>`; }).join(''); $('ftab').dataset.ok = ps.every(p => p + 1 - cnt(a, p) === f[p] && net(p) === f[p]); }

// ---------- round trips: tr T(2ᵏ) ----------
function drawTrip(){ const L = NETS[cur], n = L.B.length, K = 12, I = L.B.map((_, i) => L.B.map((_, j) => +(i === j))), mul = (A, B) => A.map(r => B[0].map((_, j) => r.reduce((a, v, k) => a + v * B[k][j], 0))), tr = A => A.reduce((a, r, i) => a + r[i], 0); let a = I, b = L.B; const T = [n, tr(b)]; for (let k = 2; k <= K; k++){ const c = mul(L.B, b).map((r, i) => r.map((x, j) => x - 2 * a[i][j])); a = b; b = c; T.push(tr(b)); }
  const li = k => 2 ** (k + 1) - 1, er = T.map((t, k) => (t - li(k)) / 2 ** (k / 2)), ok = T.every((t, k) => Math.abs(t - SP[cur].reduce((s, m) => { let u = 1, v = m.lam; if (k === 0) return s + 1; for (let i = 2; i <= k; i++) [u, v] = [v, m.lam * v - 2 * u]; return s + v; }, 0)) < 1e-4 * Math.max(1, li(k)) && Math.abs(er[k]) <= (n - 1) * (k + 1) + 1e-9);
  const W = 460, H = 300, X = k => 46 + k * (W - 64) / K, Y = t => H - 34 - (H - 56) * Math.log2(Math.max(t, .7) / .7) / Math.log2(2 ** 13 / .7); let s = ''; [1, 16, 256, 4096].forEach(v => s += `<line x1="40" x2="${W - 12}" y1="${Y(v)}" y2="${Y(v)}" stroke="var(--grid)"/>` + txt(34, Y(v) + 4, v, 'text-anchor="end"')); s += `<path d="${line(T.map((_, k) => [k, li(k)]), X, Y)}" fill="none" stroke="var(--ink)" stroke-width="1.6"/>`; T.forEach((t, k) => s += `<circle cx="${X(k)}" cy="${Y(t)}" r="5.5" fill="var(--s2)" data-tip="${2 ** k} parts: home ${t} times; light’s share ${li(k)}"/>` + (k % 2 === 0 ? txt(X(k), H - 12, 2 ** k, 'text-anchor="middle"') : '')); svg('c-trip', W, H, 'round trips by the number of parts', s); $('trip-h').textContent = `Coming home on the network at ${L.q}`;
  const mx = Math.max(1, (n - 1) * (K + 1)), Y2 = v => H / 2 - 8 - v * (H / 2 - 30) / mx; let u = `<path d="M${X(0)},${Y2(n - 1)}L${X(K)},${Y2(mx)}L${X(K)},${Y2(-mx)}L${X(0)},${Y2(1 - n)}Z" fill="var(--s1)" fill-opacity=".1"/><line x1="40" x2="${W - 12}" y1="${Y2(0)}" y2="${Y2(0)}" stroke="var(--muted)"/>`; u += `<path d="${line(er.map((e, k) => [k, e]), X, Y2)}" fill="none" stroke="var(--s2)" stroke-opacity=".5"/>`; er.forEach((e, k) => u += `<circle cx="${X(k)}" cy="${Y2(e)}" r="5" fill="var(--s2)" data-tip="k = ${k}: ${num(e, 3)}"/>` + (k % 2 === 0 ? txt(X(k), H - 12, 2 ** k, 'text-anchor="middle"') : '')); u += [mx, 0, -mx].map(v => txt(34, Y2(v) + 4, num(v, 0), 'text-anchor="end"')).join(''); svg('c-err', W, H, 'the share of matter', u); $('c-trip').dataset.ok = ok; }

// ---------- the law of the tree: (3/2π) √(8 − λ²)/(9 − λ²) ----------
function drawLaw(){ const K = +$('qm').value, v = []; for (let i = 0; i < K; i++) matter(i).forEach(m => v.push(m.lam)); $('qmv').textContent = NETS[K - 1].q; const NB = Math.max(8, Math.min(28, Math.round(1.2 * Math.sqrt(v.length)))), w = 2 * EDGE / NB, ct = Array(NB).fill(0); v.forEach(x => ct[Math.max(0, Math.min(NB - 1, Math.floor((x + EDGE) / w)))]++); const W = 900, H = 320, X = x => 50 + (x + 3) * (W - 80) / 6, d = ct.map(c => c / Math.max(1, v.length) / w), top = Math.max(.3, ...d) * 1.05, Y = y => H - 34 - y * (H - 56) / top, f = x => 3 / (2 * Math.PI) * Math.sqrt(Math.max(0, 8 - x * x)) / (9 - x * x);
  let s = d.map((y, i) => `<rect x="${X(-EDGE + i * w) + 1}" y="${Y(y)}" width="${X(w) - X(0) - 2}" height="${H - 34 - Y(y)}" fill="var(--s1)" fill-opacity=".75" data-tip="${ct[i]} of ${v.length}"/>`).join(''); const L = []; let area = 0; for (let i = 0; i <= 400; i++){ const x = -EDGE + 2 * EDGE * i / 400; L.push([x, f(x)]); if (i) area += (f(x) + L[i - 1][1]) / 2 * 2 * EDGE / 400; } s += `<path d="${line(L, X, Y)}" fill="none" stroke="var(--s2)" stroke-width="3"/>` + [[-EDGE, '−2√2'], [0, '0'], [EDGE, '2√2']].map(([x, t]) => txt(X(x), H - 12, t, 'text-anchor="middle"')).join('') + `<circle cx="${X(3)}" cy="${H - 34}" r="6" fill="var(--ink)"/>` + txt(X(3), H - 46, 'light', 'text-anchor="middle"'); svg('c-law', W, H, 'the distribution of the numbers of matter', s); $('law-h').textContent = `${v.length} patterns of matter`; $('c-law').dataset.ok = Math.abs(area - 1) < 2e-3; }
$('qm').addEventListener('input', drawLaw);
{ // the two counts, side by side
  const L = NETS[0], v = [3, -2], Bv = L.B.map(r => r[0] * v[0] + r[1] * v[1]), A = [120, 150], B = [340, 150], ar = (d, x, y, a) => `<path d="${d}" fill="none" stroke="var(--muted)" stroke-width="1.6"/><path d="M0,0L-9,-4.5L-9,4.5Z" fill="var(--muted)" transform="translate(${x},${y}) rotate(${a})"/>`; let s = '';
  [-62, -40, -18].forEach(o => { s += ar(`M${A[0]},${A[1]}Q230,${150 + 1.6 * o} ${B[0]},${B[1]}`, 230 + 8, 150 + .8 * o, 0); }); [30, 58].forEach(o => { s += ar(`M${B[0]},${B[1]}Q230,${150 + 1.6 * o} ${A[0]},${A[1]}`, 230 - 8, 150 + .8 * o, 180); }); s += ar(`M${B[0] + 14},${B[1] - 22}C${B[0] + 90},${B[1] - 70} ${B[0] + 90},${B[1] + 70} ${B[0] + 14},${B[1] + 22}`, B[0] + 71, B[1] + 5, 90);
  [[A, 'j = 0', 0], [B, 'j = 1', 1]].forEach(([P, t, i]) => { s += `<circle cx="${P[0]}" cy="${P[1]}" r="30" fill="var(${v[i] > 0 ? '--pos' : '--neg'})" stroke="var(--ink)" stroke-width="1.4"/><text x="${P[0]}" y="${P[1] + 7}" text-anchor="middle" font-size="20" font-weight="600" fill="var(--ink)">${num(v[i])}</text>` + txt(P[0], P[1] - 42, t, 'text-anchor="middle" style="fill:var(--ink)"') + `<text x="${P[0]}" y="${P[1] + 62}" text-anchor="middle" font-size="17" font-weight="600" fill="var(--s2)">${num(Bv[i])}</text>`; });
  s += txt(230, 262, 'the step adds up what is behind the doors: −2 times the pattern', 'text-anchor="middle"'); svg('c-elev', 460, 280, 'the network at 11 and its matter pattern', s); $('c-elev').dataset.ok = L.q === 11 && L.j[0][0] === 0 && L.j[1][0] === 1 && Bv.every((x, i) => x === -2 * v[i]);
  const a = [0, -1, 1, -10, -20], pts = []; for (let x = 0; x < 2; x++) for (let y = 0; y < 2; y++) if ((((y * y + y - x * x * x + x * x + 10 * x + 20) % 2) + 2) % 2 === 0) pts.push([x, y]); let g = ''; for (let i = 0; i <= 2; i++) g += `<path d="M${130 + 80 * i},40V200M130,${40 + 80 * i}H290" stroke="var(--line)" stroke-width="1.4"/>`; [0, 1].forEach(i => { g += txt(170 + 80 * i, 220, 'x = ' + i, 'text-anchor="middle"') + txt(120, 165 - 80 * i, 'y = ' + i, 'text-anchor="end"'); }); pts.forEach(([x, y]) => g += `<circle cx="${170 + 80 * x}" cy="${160 - 80 * y}" r="14" fill="var(--s1)"/>`); g += `<circle cx="350" cy="60" r="13" fill="none" stroke="var(--s1)" stroke-width="4"/>` + txt(230, 262, `${pts.length} and 1 make ${cnt(a, 2)}; the fair guess is 3; the miss is ${num(3 - cnt(a, 2))}`, 'text-anchor="middle"'); svg('c-two', 460, 280, 'the solutions modulo 2', g); $('c-two').dataset.ok = pts.length === 4 && cnt(a, 2) === 5; }
// ---------- one pattern for every step ----------
const MANY = __MANY__, LS = [2, 3, 5, 7]; let oq = MANY.length - 1, ol = 1, op = 0; const MP = MANY.map(L => spectrum(L).filter(m => !light(m)).sort((a, b) => b.odd - a.odd || b.lam - a.lam)), opos = {};
const keepNum = (L, l, v) => { const T = L.S[l], y = T.map(r => r.reduce((s, b, j) => s + b * v[j], 0)), c = y.reduce((s, a, i) => s + a * v[i] / L.w[i], 0) / v.reduce((s, a, i) => s + a * a / L.w[i], 0); return {y, c, off: Math.max(...y.map((a, i) => Math.abs(a - c * v[i]))) / Math.max(...v.map(Math.abs))}; };
const golden = c => { for (let b = -6; b <= 6; b++){ const a = Math.round(c - b * 1.618033988749895); if (Math.abs(a) < 13 && Math.abs(c - a - b * 1.618033988749895) < 1e-7) return b === 0 ? num(a) : `${a ? num(a) : ''}${b < 0 ? (a ? ' − ' : '−') : a ? ' + ' : ''}${Math.abs(b) === 1 ? '' : Math.abs(b)}φ`; } return '–'; };
function drawOne(){ const L = MANY[oq], n = L.j.length, m = MP[oq][op], l = LS[ol], T = L.S[l], W = 460, H = 420, pos = opos[oq] || (opos[oq] = spring(L.B, .3)), at = i => [44 + (pos[i][0] + 1) / 2 * (W - 88), 44 + (pos[i][1] + 1) / 2 * (H - 88)], mx = Math.max(...m.v.map(Math.abs)), hx = v => [1, 3, 5].map(i => parseInt(css(v).slice(i, i + 2), 16)), mid = hx('--mid'), mixc = (b, u) => 'rgb(' + mid.map((x, i) => Math.round(x + (b[i] - x) * u)).join() + ')'; let s = '';
  for (let i = 0; i < n; i++) for (let j = i; j < n; j++){ const c = Math.max(T[i][j], T[j][i]); if (!c) continue; const A = at(i), B = at(j); if (i === j){ for (let t = 0; t < T[i][i]; t++) s += `<circle cx="${A[0]}" cy="${A[1] - 14 - 4 * t}" r="${17 + 5 * t}" fill="none" stroke="var(--muted)" stroke-opacity=".5"/>`; continue; } const dx = B[0] - A[0], dy = B[1] - A[1], d = Math.hypot(dx, dy) + 1e-6; for (let t = 0; t < c; t++){ const o = (t - (c - 1) / 2) * 20; s += `<path d="M${A[0]},${A[1]}Q${(A[0] + B[0]) / 2 - dy / d * o},${(A[1] + B[1]) / 2 + dx / d * o} ${B[0]},${B[1]}" fill="none" stroke="var(--muted)" stroke-opacity=".5" stroke-width="1.3"/>`; } }
  for (let i = 0; i < n; i++){ const A = at(i), u = m.v[i] / mx; s += `<circle cx="${A[0]}" cy="${A[1]}" r="14" fill="${mixc(hx(u < 0 ? '--neg' : '--pos'), Math.abs(u))}" stroke="var(--ink)" stroke-width="1.2" data-tip="j = ${jn(L, i)}: ${num(u, 3)}; doors to ${T[i].map((c, j) => c ? jn(L, j) + (c > 1 ? ' (' + c + ')' : '') : '').filter(Boolean).join(', ')}"/>`; } svg('c-one', W, H, 'the network at ' + L.q + ' at the step ' + l, s); $('o-h').textContent = `The network at ${L.q}, folded in ${({2: 'two', 3: 'three', 5: 'five', 7: 'seven'})[l]}: ${l + 1} doors at each place`;
  const K = LS.map(x => keepNum(L, x, m.v)); let k = ''; K.forEach((r, i) => { const x0 = 12 + (i % 2) * 226, y0 = 10 + Math.floor(i / 2) * 206, S = 196, cx = x0 + S / 2, cy = y0 + S / 2, g = 84, e = Math.max(2.2, Math.abs(r.c) * 1.1), X = v => cx + g * v / 1.1, Y = v => cy - g * v / e; k += `<rect x="${x0}" y="${y0}" width="${S}" height="${S}" rx="8" fill="${i === ol ? 'var(--s2)' : 'none'}" fill-opacity=".08" stroke="${i === ol ? 'var(--s2)' : 'var(--line)'}" data-l="${i}" style="cursor:pointer"/><path d="M${x0 + 8},${cy}H${x0 + S - 8}M${cx},${y0 + 8}V${y0 + S - 8}" stroke="var(--line)"/><path d="M${X(-1.05)},${Y(-1.05 * r.c)}L${X(1.05)},${Y(1.05 * r.c)}" stroke="var(--s2)" stroke-width="1.6"/>` + m.v.map((v, j) => `<circle cx="${X(v / mx).toFixed(1)}" cy="${Y(r.y[j] / mx).toFixed(1)}" r="3.6" fill="var(--s1)"/>`).join('') + txt(x0 + 10, y0 + 20, `in ${LS[i]}: times ${num(r.c, 3)}`, 'style="fill:var(--ink)" font-weight="600"'); }); svg('c-keep', W, H, 'each place before and after the four steps', k); $('c-keep').querySelectorAll('[data-l]').forEach(r => r.onclick = () => { ol = +r.dataset.l; drawOne(); });
  $('otab').innerHTML = '<tr><th>step</th><th>its number c</th><th>the limit 2√ℓ</th><th>as a + bφ</th></tr>' + K.map((r, i) => `<tr${i === ol ? ' class="on"' : ''}><td>${LS[i]}</td><td>${num(r.c, 5)}</td><td>${num(2 * Math.sqrt(LS[i]), 3)}</td><td>${golden(r.c)}</td></tr>`).join('');
  const X = t => 34 + t * 412 / 20; let z = ''; K.forEach((r, i) => { const y = 34 + i * 52, th = Math.acos(r.c / 2 / Math.sqrt(LS[i])), lg = Math.log(LS[i]); z += `<line x1="34" x2="446" y1="${y}" y2="${y}" stroke="var(--line)"/>` + txt(24, y + 4, LS[i], 'text-anchor="end" style="fill:var(--ink)"'); for (let a = -1; a < 9; a++) for (const e of [th, -th]){ const h = (e + 2 * Math.PI * a) / lg; if (h >= 0 && h <= 20) z += `<line x1="${X(h).toFixed(1)}" x2="${X(h).toFixed(1)}" y1="${y - 13}" y2="${y + 13}" stroke="var(${i === ol ? '--s2' : '--s1'})" stroke-width="2.4" data-tip="ℓ = ${LS[i]}: a zero at ½ + ${num(h, 3)}i"/>`; } }); z += [0, 5, 10, 15, 20].map(t => txt(X(t), 226, t, 'text-anchor="middle"')).join(''); svg('c-comb1', 460, 236, 'the zeros of the local factors', z);
  $('c-keep').dataset.ok = MANY.every((N0, a) => MP[a].every(p => LS.every(x => { const r = keepNum(N0, x, p.v); return r.off < 1e-6 && Math.abs(r.c) <= 2 * Math.sqrt(x) + 1e-9; })));
  $('oq').querySelectorAll('button').forEach((b, i) => b.classList.toggle('on', i === oq)); $('ol').querySelectorAll('button').forEach((b, i) => b.classList.toggle('on', i === ol)); $('op').innerHTML = MP[oq].map((p, i) => `<button class="btn sm${i === op ? ' on' : ''}" ${i === op ? '' : `style="border-color:var(${p.odd ? '--s2' : '--s1'})"`}>${num(p.lam, 3)}</button>`).join(' '); $('op').querySelectorAll('button').forEach((b, i) => b.onclick = () => { op = i; drawOne(); }); }
$('oq').innerHTML = MANY.map(L => `<button class="btn sm">${L.q}</button>`).join(' '); $('oq').querySelectorAll('button').forEach((b, i) => b.onclick = () => { oq = i; op = 0; drawOne(); }); $('ol').innerHTML = ['two', 'three', 'five', 'seven'].map(x => `<button class="btn sm">${x}</button>`).join(' '); $('ol').querySelectorAll('button').forEach((b, i) => b.onclick = () => { ol = i; drawOne(); });
drawOne(); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', drawOne);

drawAll(); go(NETS.findIndex(L => L.q === 83)); drawLaw(); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', drawNet);
'''


def main():
    nets = networks()
    assert all(parity(*c) for c in CURVES + RANK_TWO)
    js = SCRIPT.replace('__NETS__', json.dumps(nets, separators=(',', ':'))).replace('__CURVES__', json.dumps(CURVES, separators=(',', ':'))).replace('__MANY__', json.dumps([dict({x: k[x] for x in ('q', 'j', 'd', 'B', 'w', 'fr')}, S=k['steps']) for k in map(SS.steps, MANY)], separators=(',', ':')))
    print(f'cuspview: {len(nets)} networks built from Φ₂, {sum(len(x["B"]) for x in nets)} places, the same as the Lean tables; {len(CURVES)} curves of rank 0 or 1 and {len(RANK_TWO)} of rank 2 keep the parity')
    N.build('cusp', 'Light and matter on the networks', CITED, BODY, js,
            [('special', 'The special curves'), ('light', 'Light and matter'), ('counts', 'Two counts'), ('one', 'Every step'), ('flips', 'What the flip knows'), ('trips', 'Round trips'), ('law', 'The shape of matter'), ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
