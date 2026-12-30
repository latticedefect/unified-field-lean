#!/usr/bin/env python3
"""scripts/flowview.py — write dag/viewer/flow.html: Flip, flow, triangles, told as one story.

Tom 2026-12-29: "we need to explain this stuff", "and tell a story", "write the next one, flip flow triangles and keep going". The page before it
(physicsview.py) splits a miss into two halves whose product is p. Here one move is followed, X ↦ p/X, which trades the halves. One flip is a mirror; two are
a turn or a stretch, as the mirrors cross or not; repeated on a network they leave light alone; three make a table, and the star of the triangle (2, 3, n) asks
the question of the two mirrors again: E₈ turns, E₉ slides, E₁₀ stretches by Lehmer's number. The pictures of the page as it was until that day (the strip and
the Satake pairs, the flow at level 167, the tilings, the orbits, the elliptic kernels) are kept, most of them in the folds.

The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py; `--axioms` rewrites dag/viewer/flow.axioms.out.
Run from the repo root with /usr/bin/python3 (standard library only)."""
import json, re
import notepage as N

P, W = N.P, N.W
FO, PP, RB = 'Theorems/Thm_RH_FoldOrbits_', 'Theorems/Thm_RH_PrimePath_', 'Theorems/Thm_RH_Thesis_RicciBrandt167_'
CITED = [
    ('Dec24/InversionPath/HoleJoin', ['kerr_inversion']), ('Dec26/HalfTurns/HalfTurns', ['dual_eq_conj_iff', 'wOf_one_sub', 'zeros_on_cardioid_edge', 'frob_is_boosted_dual', 'fricke_is_boosted_crossover']),
    ('Dec29/DimensionVelocity/Ramanujan', ['card_shell']), (FO + 'eis_dirichlet', ['eis_dirichlet']), (FO + 'rungRefl_fixed_iff', ['rungRefl_fixed_iff']),
    (FO + 'rungM_copy_zero', ['rungM_copy_zero']), (FO + 'levelOne_funcEq', ['levelOne_funcEq']),
    ('Dec25/PenroseSky/Sky', ['ramanujan_iff_sky_turns']), ('Dec13/BoostRotation/BoostRotation', ['vacuum_eq']),
    (RB + 'ricci_flow_tendsto_167', ['ricci_flow_tendsto_167']), (RB + 'ricci_flow_gap_167', ['ricci_flow_gap_167']), ('Dec29/ThesisCh14/EveryLevel', ['graph_rh_every_level']),
    ('Dec29/RicciMirror/RicciMirror', ['ricci_mirror_every_level', 'ricci_mirror_supplied']), (RB + 'brandt167_annihilated', ['brandt167_annihilated']),
    ('Dec25/HalphenFlow/ClosedUniverse', ['aniso_antitone']), ('Dec25/HalphenFlow/UniverseLife', ['universe_life']), ('Dec25/HalphenFlow/WholeLife', ['ricci_flow_whole_life']),
    ('Dec24/GravityLaw/BianchiNine', ['table_of_bianchiNine']), ('Dec24/GravityLaw/Root/Recollapse', ['every_vacuum_approaches']),
    ('Theorems/Thm_RH_TriangleFamily_klein_riemann_hurwitz', ['klein_riemann_hurwitz']),
    ('Dec24/PlaneJoins/TriangleStar', ['star_dimension', 'walls_eight_nine_ten']), ('Dec29/LehmerMahler/Salem', ['coxStar_spectral', 'lehmerNumber_bounds']), ('Dec24/PlaneJoins/AE3Star', ['coxAE3_eigen']),
    (PP + 'copies_mirror', ['copies_mirror']), (PP + 'copies_merge_iff', ['copies_merge_iff']), (PP + 'second_copy_not_summable', ['second_copy_not_summable']),
    ('Theorems/Thm_ellipticKernel_limit', ['ellipticKernel_limit'])]
REC = 'compute/receipts/2026-10-31_ricci_levels'


def lean_matrix(path, name):
    m = re.search(r'def ' + name + r' : Matrix \(Fin 15\) \(Fin 15\) ℤ := !!\[(.*?)\]', open(P(path), encoding='utf-8').read(), re.S)
    rows = [[int(x) for x in r.split(',')] for r in m.group(1).split(';')]
    assert len(rows) == 15 and all(len(r) == 15 for r in rows)
    return rows


def lean_vector(path, name):
    m = re.search(r'def ' + name + r' : Fin 15 → ℤ :=\s*!\[(.*?)\]', open(P(path), encoding='utf-8').read(), re.S)
    v = [int(x) for x in m.group(1).split(',')]
    assert len(v) == 15
    return v


def network():
    """The Brandt matrix at 167, its weights and its flip, read from the Lean and checked."""
    B, w = lean_matrix('Definitions/Def_RH_Thesis_Ramanujan167.lean', 'brandt167'), lean_vector('Definitions/Def_RH_Thesis_BrandtData_Eichler.lean', 'eichlerWeights')
    mass, r = lean_vector('Definitions/Def_RH_Thesis_Ramanujan167.lean', 'mass167'), range(15)
    flip = [int(x) for x in re.search(r'frob167 i = !\[(.*?)\] i', open(P('Vendor/Whole/Nov07/MonsterFlip.lean'), encoding='utf-8').read()).group(1).split(',')]
    assert all(sum(x) == 3 for x in B)                                                    # every place has three neighbours: light's number is 3
    assert all(mass[i] * w[i] == 6 for i in r)                                            # the Eichler weights are 6 over the masses
    assert all(B[i][j] * w[j] == B[j][i] * w[i] for i in r for j in r)                    # B·D is symmetric, so M = 3D − BD is too
    assert all(flip[flip[i]] == i and w[flip[i]] == w[i] for i in r) and all(B[flip[i]][flip[j]] == B[i][j] for i in r for j in r)
    assert [i for i in r if flip[i] != i] == [4, 6, 7, 8]
    lv = json.load(open(P(REC, 'data', 'levels.json'), encoding='utf-8'))['167']
    verdict = re.search(r'^VERDICT:\s*(\w+)', open(P(REC, 'RESULTS.md'), encoding='utf-8').read(), re.M).group(1)
    return {'B': B, 'w': w, 'flip': flip, 'dead': lv['dead'], 'shed': lv['shed'], 'verdict': verdict}


BODY = N.STORY + r'''
<style>:root{--band:rgba(98,102,110,.12);--neg:#e34948;--pos:#2a78d6;--mid:#f0efec} @media (prefers-color-scheme: dark){:root:not([data-theme="light"]){--band:rgba(154,160,168,.14);--neg:#e66767;--pos:#3987e5;--mid:#383835}}
:root[data-theme="dark"]{--band:rgba(154,160,168,.14);--neg:#e66767;--pos:#3987e5;--mid:#383835} #tile{display:block;width:100%;max-width:520px;margin:0 auto}</style>
<section class="story" id="move">
  <h2>One move</h2>
  <p>Take two numbers whose product is 5, say 2 and 2½. One move makes them change places: send X to 5/X. Do it once more and they are back.</p>
  <p><a href="physics.html">The hole of a prime</a> is about pairs like this one. Counting a curve modulo a prime p misses the fair guess by some number λ, and the miss has two halves, which add up to λ and multiply to p. Up to a factor of two, they are also the two horizons of a spinning black hole. So the move X ↦ p/X trades the two halves of a miss, and on a hole
  it trades the outer horizon with the inner one ({{kerr_inversion}}). We call it the flip. This page follows it.</p>
  <p>What does a flip leave in place? It turns the plane inside out. What was far from 0 comes close, what was close goes far, and the circle of radius √p stays where it is. On that circle, and nowhere else, turning inside out is the same as looking in a mirror ({{dual_eq_conj_iff}}).</p>
  <h2>Riemann’s mirror</h2>
  <p>In 1859 Riemann found a flip in the zeta function, the function that knows where the primes are. Put 1 − s in the place of s and, once a factor for infinity is included, nothing changes. It does not look like our move until you write w = 1 − 1/s. Then 1 − s becomes 1/w ({{wOf_one_sub}}), and the line where the real part of s is ½ becomes the circle |w| = 1.</p>
  <p>His hypothesis was that every zero he cared about is on that line. In our words: on the circle, where the flip is a mirror. That is a theorem now ({{zeros_on_cardioid_edge}}).</p>
  <p>You can watch the flip carry zeros about. Count the points of the lattice E₈ by their distance from the centre. There are 240, then 2160, then 6720. The n-th count is 240 times the sum of the cubes of the divisors of n ({{card_shell}}). Turn the counts into a series, the way zeta is made, and it splits into ζ(w) · ζ(w − 3) ({{eis_dirichlet}}): zeta twice, the second copy
  three steps to the right. The flip is now w ↦ 4 − w. Its mirror stands half way between them ({{rungRefl_fixed_iff}}), and it lays each copy on the other.</p>
</section>
<div class="fig"><div class="controls"><span id="fseg"></span> <button class="btn sm" id="fplay">flip</button> <button class="btn sm" id="floop">keep flipping</button> <label for="fd">rank <b id="fdv"></b></label> <input id="fd" type="range" min="2" max="32" step="0.01" value="8" style="width:180px"></div>
  <div class="two"><div class="chart"><h4 id="strip-h"></h4><div class="cap" id="strip-cap"></div><div id="c-strip"></div></div><div class="chart"><h4>The same flip, prime by prime</h4><div class="cap" id="sat-cap"></div><div id="c-sat"></div></div></div>
  <p class="cap2" id="flip-note"></p></div>
<section class="story">
  <p>The right-hand picture is the flip as the primes see it. Every prime has a pair of its own from the lattice’s light, one member outside the circle and one inside, and the flip trades them. At rank 4 it is the pair that the last page called the hole of the prime, p and 1, here measured in units of √p.</p>
  <p>Now go up to rank 24, the Leech lattice. Something new is there, in orange. It is called Δ, and it is the first matter on this ladder of lattices. Its pairs are on the circle. That they always are is Deligne’s theorem, and <a href="tau.html">the page on Ramanujan’s τ</a> says how much of it is proved here. On light the flip is an exchange. On matter it is a mirror.</p>
</section>

<section class="story" id="two">
  <h2>Two mirrors</h2>
  <p>One flip is a mirror. What are two?</p>
  <p>Anyone who has sat in a barber’s chair knows half of the answer. Between two mirrors that face each other you see yourself again and again, in a row that runs off without end. Between two mirrors that meet in a corner, your images stand in a ring.</p>
  <p>The halves of a miss have two such mirrors. They multiply to p, so each is p divided by the other. They add up to λ, so each is λ minus the other. Draw the two moves as mirrors in the half-plane, the geometry where a half-circle counts as a straight line. The first is the half-circle of radius √p. The second is the upright line at λ/2. The flag is you. Slide λ.</p>
</section>
<div class="fig"><div class="controls"><label>p = <select id="mp" class="btn sm"><option>2</option><option>3</option><option selected>5</option><option>7</option><option>13</option></select></label> <label for="ml">λ = <b id="mlv"></b></label> <input id="ml" type="range" min="0" max="1000" step="any" value="170" style="width:260px"> <button class="btn sm" id="m0">a miss</button> <button class="btn sm" id="m1">the edge</button> <button class="btn sm" id="m2">light</button> <button class="btn sm" id="mplay">play</button></div>
  <div class="chart"><h4 id="mh"></h4><div class="cap">Orange flags are images that read the right way round, blue ones are reversed. The thin circle runs through all of them</div><div id="c-mir"></div></div><p class="cap2" id="mcap"></p></div>
<section class="story">
  <p>As long as λ is below 2√p the mirrors cross, and the place where they cross is the half of the miss itself. Two flips turn you round it. Past 2√p the mirrors no longer meet. Now two flips carry you along, from the smaller half to the larger. On the hole, that is from the inner horizon to the outer one.</p>
  <p>Hasse’s theorem says that a miss is never more than 2√p. So it says that the two mirrors of a curve always meet, and that two flips are a turn ({{ramanujan_iff_sky_turns}}). Light’s number is p + 1, which is too large. Its mirrors stand apart, by ½ log p, and p + 1 is 2√p times the hyperbolic cosine of that distance ({{vacuum_eq}}). Matter is a turn. Light is a stretch.</p>
</section>

<section class="story" id="flow">
  <h2>What lasts</h2>
  <p>Now let a whole network take a step, and another, and another. Below are fifteen places, the supersingular curves at the prime 167, each with three neighbours. Put an amount at one place. At every tick each place evens out a little with its neighbours, the way heat spreads in metal. What is there after a long time?</p>
  <p>Light. Every other pattern is matter, and matter fades, whatever you began with ({{ricci_flow_tendsto_167}}). How fast it fades is the comparison we have just made. Light’s number here is 3, and matter’s is never above 2√2, so a tick of length dt takes off at least the share dt · (3 − 2√2) ({{ricci_flow_gap_167}}). That is (√2 − 1)², the distance from the last turn to the stretch. It is there at
  every prime level, for the step at any other prime ℓ: at least (√ℓ − 1)² ({{graph_rh_every_level}}).</p>
</section>
<div class="fig"><div class="controls"><span>begin with</span> <span id="rstart"><button class="btn sm on" data-s="vertex">one place</button> <button class="btn sm" data-s="random">anything</button> <button class="btn sm" data-s="odd">opposites</button> <button class="btn sm" data-s="slow">the slowest pattern</button></span> <button class="btn sm" id="rplay">run</button> <button class="btn sm" id="rreset">again</button></div>
  <div class="two"><div class="chart"><h4>Fifteen places at the prime 167</h4><div class="cap" id="rg-cap"></div><div id="c-rgraph"></div></div><div><div class="chart"><h4>What is left that is not light</h4><div class="cap">On a scale of powers of ten, tick by tick. Dashed: the bound in the theorem. The faint line is what is to come</div><div id="c-rdecay"></div></div><div class="card" style="margin-top:14px"><div class="kv" id="rkv"></div></div></div></div>
  <p class="cap2">Blue is more than light’s share, red is less, grey is light. Click a place to begin there. The dotted arcs join the places that the network’s own flip trades.</p></div>
<section class="story">
  <p>The network has a flip of its own. It trades place 4 with 6, and 7 with 8, and leaves the others alone. Begin with opposite amounts at the traded places, and they stay opposite until they are gone: the flow cannot tell a place from its image.</p>
  <p>There is a second flow on these networks, one that changes the connections themselves and cuts the ones that are bent the most. For that one it is a theorem at every prime level from 5 on. Whatever it cuts, it cuts together with its mirror image ({{ricci_mirror_every_level}}). And when one piece of what is left is larger than every other, the places it sheds are their own mirror image too ({{ricci_mirror_supplied}}).</p>
  <p>That second flow is the network’s version of a famous one. In 1982 Richard Hamilton let space itself flow, so that its curvature evens out as heat does, and twenty years later Grigori Perelman used his Ricci flow to settle Poincaré’s question about the sphere. Give it a closed universe that is alike at every point but has three unequal sides. The universe never gets less round
  ({{aniso_antitone}}), and it does not last. If it is curved like a ball at the start, more than like a saddle, it is gone before a time that you can read off that curvature ({{universe_life}}).</p>
</section>
<div class="fig"><div class="controls"><label for="un">how unequal at the start: 1 to <b id="unv"></b></label> <input id="un" type="range" min="1" max="1.95" step="0.01" value="1.7" style="width:220px"></div>
  <div class="two"><div class="chart"><h4>The three sides under the Ricci flow</h4><div class="cap">Dashed: the time it cannot reach</div><div id="c-uni"></div></div><div class="chart"><h4>Its shape</h4><div class="cap">Each side against the average of the three</div><div id="c-shape"></div></div></div></div>
<section class="story">
  <p>There is more in it than smoothing. If the three sides differ, modular functions give them at every moment of its life ({{ricci_flow_whole_life}}), read along the straight line above 0 in the half-plane. Those functions belong to a table, and the table has three mirrors.</p>
</section>

<section class="story" id="three">
  <h2>Three mirrors</h2>
  <p>Take the upright lines at 0 and at ½, and the half-circle of radius 1. The circle meets the first line at 90° and the second at 60°, and the two lines meet only at infinity. Let a ball run in the space between them. The further back you follow an empty closed universe that is alike at every point, the more closely it moves like that ball
  ({{table_of_bianchiNine}}, {{every_vacuum_approaches}}). <a href="hartnoll.html">That story has its own page.</a></p>
  <p>Now bring the last corner in from infinity and give it the angle 180°/n. Reflect the table in its own walls, reflect the copies in theirs, and go on. What you get depends on n alone. With n = 5 the copies close up into a ball, 120 of them. With n = 6 they pave the plane. From n = 7 on there is too much room for a plane, and they fill the hyperbolic disk.</p>
</section>
<div class="fig"><div class="controls"><span>the last angle is 180° over</span> <span id="nseg"></span></div>
  <div class="two"><div class="chart"><h4 id="tile-h"></h4><div class="cap" id="tile-cap"></div><canvas id="tile"></canvas></div><div><div class="chart"><h4 id="star-h"></h4><div class="cap" id="star-cap"></div><div id="c-star"></div></div><div class="chart" style="margin-top:14px"><h4 id="cox-h"></h4><div class="cap" id="cox-cap"></div><div id="c-cox"></div></div></div></div></div>
<section class="story">
  <p>At n = 7, 336 copies have exactly the area of a surface with three holes ({{klein_riemann_hurwitz}}), and in 1878 Felix Klein found the surface they close up into.</p>
  <p>The numbers 2, 3 and n have a second life. Draw three arms from one dot, 2, 3 and n dots long, with the middle dot counted in each. That makes n + 3 dots ({{star_dimension}}). Let every dot be a mirror in a space of that many dimensions, at 60° to the dots it is joined to and at 90° to the others. For n = 5 this is E₈, the lattice whose points we counted at the start.</p>
  <p>Flip once in every mirror, one after the other, and ask what we asked of two. Is it a turn, or a stretch?</p>
  <p>With eight mirrors it is a turn, and after thirty rounds you are back where you began. With nine you never come back, and thirty rounds are a slide. With ten it is a stretch, by 1.17628… ({{walls_eight_nine_ten}}, {{coxStar_spectral}}). Derrick Lehmer met that number in 1933, when he asked how small a stretch of this kind can be. Nobody has found a smaller one.</p>
  <p>Mirrors that cross, touch, or stand apart. A ball, a plane, or a disk. A turn, a slide, or a stretch. And the table with its corner at infinity, the one the universe plays on, stretches too when you flip once in each of its three walls: by the square of the golden ratio ({{coxAE3_eigen}}).</p>
</section>

<section id="open-s">
  <h2>What is proved, and what is our way of speaking</h2>
  <p class="not"><b>Proved:</b> each step above that carries a name, with the words and hypotheses of its Lean file below. <b>Worked out on this page:</b> the picture of the two mirrors, which is school geometry in the half-plane, and the numbers for other n than 5, 6 and 7. <b>Our way of speaking:</b> flip, light, matter, and telling these as one story. The flips of a hole, of a prime and of zeta are one move seen
  from different places ({{frob_is_boosted_dual}}, {{fricke_is_boosted_crossover}}, {{wOf_one_sub}}). The two mirrors and the ten are asked one question; no theorem here ties the answers to each other.</p>
  <details class="card"><summary>More about the flip on the primes</summary>
    <p class="note" style="margin-top:12px">At rank D the series is ζ(w) ζ(w − D/2 + 1), and every zero of ζ appears in it twice ({{rungM_copy_zero}}). For the even unimodular lattices, ranks 8, 16, 24 and 32, it is exactly the light part of the counts; for ℤ⁴ it is so away from the prime 2. Between the named ranks the slider only follows the formula. Forms without light have the flip as well, up to a sign ({{levelOne_funcEq}}).</p>
    <div class="controls" style="margin-top:10px"><label for="orbd">rank <b id="orbdv"></b></label> <input id="orbd" type="range" min="2" max="8" step="0.05" value="4"> <label for="orbm">winding <b id="orbmv"></b></label> <input id="orbm" type="range" min="1" max="3" step="1" value="1"> <button class="btn sm" id="orbflip">flip</button></div>
    <div class="two"><div class="chart"><h4>Each prime as an orbit of length log p</h4><div class="cap">◆ the weight log p · p<sup>−m/2</sup> of its m-th winding; ● and ○ its two copies on the mirror line, at the exponents mD/4 and m(1 − D/4)</div><div id="c-orb"></div></div>
    <div class="chart"><h4>Where Δ’s angles fall</h4><div class="cap">The first 109 primes. Dashed: the Sato–Tate law (2/π) sin²θ, a theorem in the literature that this library does not have</div><div id="c-st"></div></div></div>
    <p class="note">The two copies are mirror images about the weight ({{copies_mirror}}). They meet only at rank 2 ({{copies_merge_iff}}). At every rank above it the sum over the primes in the second copy does not converge ({{second_copy_not_summable}}).</p></details>
  <details class="card"><summary>More about the flow</summary>
    <div class="two" style="margin-top:12px"><div class="chart"><h4>How fast each pattern fades</h4><div class="cap">The fifteen eigenvalues of M = 3D − BD, D the weights and B the network. The first is 0: light. Dashed: 3 − 2√2</div><div id="c-rspec"></div></div>
    <div class="card"><p class="note" style="margin:0">One tick is x ↦ x − dt·Mx, with dt at most 1/18. The two patterns that are opposite at the traded places fade at the golden rates (7 − √5)/2 and (7 + √5)/2, because on them the network satisfies B² + B = 1 ({{brandt167_annihilated}}).</p>
    <p class="note">The second flow was computed for the thesis at 167. It cuts four connections and sheds the places <span id="shed"></span>. That is a computation and not a theorem; the general claim it was run for came out as <span class="mono" id="rverdict"></span> (<span class="mono">compute/receipts/2026-10-31_ricci_levels</span>). <label><input type="checkbox" id="rthesis"> mark them on the network above</label></p></div></div></details>
  <details class="card"><summary>More about the triangles</summary>
    <div class="chart" style="margin-top:12px"><h4>A corner going off to infinity</h4><div class="cap">What a corner of angle π/n adds to the spectrum of its table, less log n/π, for n = 2, 3, 5, 7, 12, 30, 100. Dashed: the limit −(Re ψ(½ + ir) + log 2π)/π</div><div id="c-ker"></div></div><p class="note">As n grows the corner becomes a cusp, and its part of the spectrum tends to the digamma function on the line ½ + ir ({{ellipticKernel_limit}}).</p></details>
  <details class="card"><summary>The theorems on this page</summary><p class="note">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files.</p><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = r'''
// flip, flow, triangles, as a story (scripts/flowview.py)
(() => {
const NET = __NET__, TAU = 2 * Math.PI, S2 = Math.SQRT2;
const svg = (id, w, h, aria, s) => { $(id).innerHTML = `<svg viewBox="0 0 ${w} ${h}" role="img" aria-label="${aria}">${s}</svg>`; };
const num = (v, d = 2) => String(+v.toFixed(d)).replace('-', '−'), css = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim();
const txt = (x, y, t, o = '') => `<text x="${x.toFixed(1)}" y="${y.toFixed(1)}" font-size="12" fill="var(--muted)" ${o}>${t}</text>`;
const line = (pts, sx, sy) => pts.map((p, i) => (i ? 'L' : 'M') + sx(p[0]).toFixed(1) + ',' + sy(p[1]).toFixed(1)).join('');
const ease = u => .5 - .5 * Math.cos(Math.PI * u);
const matmul = (A, B) => A.map(r => B[0].map((_, j) => r.reduce((a, v, k) => a + v * B[k][j], 0))), eye = n => [...Array(n)].map((_, i) => [...Array(n)].map((_, j) => +(i === j)));

// ---------- log Γ, ψ, ζ on the line, τ(n) ----------
function lgam(x, y){ let sr = 0, si = 0; while (x < 10){ sr += .5 * Math.log(x * x + y * y); si += Math.atan2(y, x); x += 1; } const lr = .5 * Math.log(x * x + y * y), li = Math.atan2(y, x); let re = (x - .5) * lr - y * li - x + .5 * Math.log(TAU), im = (x - .5) * li + y * lr - y;
  const d = x * x + y * y, ir = x / d, ii = -y / d, zr = ir * ir - ii * ii, zi = 2 * ir * ii; let pr = ir, pi = ii; for (const c of [1/12, -1/360, 1/1260, -1/1680, 1/1188, -691/360360, 1/156]){ re += c * pr; im += c * pi; [pr, pi] = [pr * zr - pi * zi, pr * zi + pi * zr]; } return [re - sr, im - si]; }
function digammaRe(x, y){ let acc = 0; while (x < 12){ acc -= x / (x * x + y * y); x += 1; } const r2 = x * x + y * y, ix = x / r2, iy = -y / r2; let re = .5 * Math.log(r2) - .5 * ix; const zr = ix * ix - iy * iy, zi = 2 * ix * iy; let pr = zr, pi = zi;
  for (const c of [1/12, -1/120, 1/252, -1/240, 1/132, -691/32760, 1/12]){ re -= c * pr; [pr, pi] = [pr * zr - pi * zi, pr * zi + pi * zr]; } return re + acc; }
const BERN = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6, -3617/510, 43867/798, -174611/330, 854513/138, -236364091/2730], FACT = [1]; for (let i = 1; i <= 30; i++) FACT[i] = FACT[i - 1] * i;
function zetaHalf(t){ const sr = .5, si = t, N = Math.floor(t / Math.PI) + 12; let re = 0, im = 0; for (let n = 1; n < N; n++){ const l = Math.log(n), m = 1 / Math.sqrt(n); re += m * Math.cos(t * l); im -= m * Math.sin(t * l); }
  const lN = Math.log(N), mN = 1 / Math.sqrt(N), a = mN * Math.cos(t * lN), b = -mN * Math.sin(t * lN), dd = .25 + t * t; re += (N * a * -.5 + N * b * t) / dd + a / 2; im += (N * b * -.5 - N * a * t) / dd + b / 2;
  let pr = sr, pi = si, Tr = a / N, Ti = b / N; for (let k = 0; k < 12; k++){ const B = BERN[k] / FACT[2 * k + 2]; re += B * (pr * Tr - pi * Ti); im += B * (pr * Ti + pi * Tr); for (const j of [2 * k + 1, 2 * k + 2]) [pr, pi] = [pr * (sr + j) - pi * si, pr * si + pi * (sr + j)]; Tr /= N * N; Ti /= N * N; } return [re, im]; }
const Zh = t => { const [r, i] = zetaHalf(t), th = lgam(.25, t / 2)[1] - t / 2 * Math.log(Math.PI); return Math.cos(th) * r - Math.sin(th) * i; };
const ZZ = []; { let t = 1, prev = Zh(t); while (t < 50){ const t2 = Math.min(50, t + .05), z2 = Zh(t2); if (prev * z2 < 0){ let a = t, b = t2, fa = prev; for (let i = 0; i < 46; i++){ const m = (a + b) / 2, fm = Zh(m); if (fa * fm <= 0) b = m; else { a = m; fa = fm; } } ZZ.push((a + b) / 2); } t = t2; prev = z2; } }
const NT = 600, sig = (n, k) => { let s = 0n; for (let d = 1; d <= n; d++) if (n % d === 0) s += BigInt(d) ** BigInt(k); return s; }, TB = [0n, 1n]; { const s1 = [0n]; for (let m = 1; m <= NT; m++) s1.push(sig(m, 1)); for (let n = 2; n <= NT; n++){ let a = 0n; for (let m = 1; m < n; m++) a += s1[m] * TB[n - m]; TB.push(-24n * a / BigInt(n - 1)); } }
const E4 = [1n]; for (let m = 1; m <= NT; m++) E4.push(240n * sig(m, 3)); const DE = [0n]; for (let n = 1; n <= NT; n++){ let v = 0n; for (let m = 0; m < n; m++) v += E4[m] * TB[n - m]; DE.push(v); }
const PRIMES = []; for (let n = 2; n <= NT; n++){ let ok = true; for (let q = 2; q * q <= n; q++) if (n % q === 0){ ok = false; break; } if (ok) PRIMES.push(n); }
const angle = (a, k, p) => Math.acos(Math.max(-1, Math.min(1, Number(a[p]) / (2 * Math.pow(p, (k - 1) / 2)))));

// ---------- the flip on the strip and on the primes ----------
const NAME = {2: 'rank 2', 4: 'ℤ⁴', 8: 'E₈', 16: 'D₁₆⁺', 24: 'Leech', 32: 'rank 32'}, PR = PRIMES.slice(0, 12); let FD = 8, FH = 0, fraf = 0, floop = false;
function drawFlip(){ const key = Math.round(FD * 100) / 100, name = NAME[key], half = FD / 2, mid = FD / 4, out = half - .5, mm = half - 1; $('fdv').textContent = num(FD);
  $('fseg').innerHTML = Object.keys(NAME).map(d => `<button class="btn sm${+d === key ? ' on' : ''}" data-d="${d}">${NAME[d]}</button>`).join(' '); $('fseg').querySelectorAll('button').forEach(b => b.onclick = () => { FD = +b.dataset.d; $('fd').value = FD; drawFlip(); });
  { const W = 460, H = 360, X = v => 34 + (v + .6) * (W - 54) / (half + 1.2), Y = g => H - 34 - g * (H - 56) / 50, mv = x => (1 - FH) * x + FH * (half - x);
    let s = `<rect x="${X(0)}" y="20" width="${X(half) - X(0)}" height="${H - 54}" fill="var(--band)"/><line x1="${X(mid)}" x2="${X(mid)}" y1="20" y2="${H - 34}" stroke="var(--s2)" stroke-width="2" stroke-dasharray="6 4"/>`;
    [.5, out].forEach(x => s += `<line x1="${X(x)}" x2="${X(x)}" y1="20" y2="${H - 34}" stroke="var(--s1)" stroke-opacity=".55"/>`); ZZ.forEach(g => { s += `<circle cx="${X(mv(.5))}" cy="${Y(g)}" r="5" fill="var(--s1)" data-tip="a zero of ζ at ½ + ${g.toFixed(4)}i"/><circle cx="${X(mv(out))}" cy="${Y(g)}" r="5" fill="var(--panel)" stroke="var(--s1)" stroke-width="2" data-tip="its copy at ${num(out)} + ${g.toFixed(4)}i"/>`; });
    [[.5, '½'], [out, num(out)]].forEach(([x, t]) => { if (mm > .3 || x === .5) s += txt(X(x), H - 14, t, 'text-anchor="middle"'); }); if (mm > 1.2) s += txt(X(mid), H - 14, num(mid), 'text-anchor="middle"'); s += txt(X(mid), 13, 'the mirror', 'text-anchor="middle"'); svg('c-strip', W, H, 'the zeros of the two copies of zeta and the mirror between them', s);
    $('strip-h').textContent = mm < .005 ? 'ζ(w) · ζ(w): the two copies lie on each other' : `ζ(w) · ζ(w − ${num(mm)}), the light of ${name || 'rank ' + num(FD)}`; $('strip-cap').textContent = `The first ${ZZ.length} zeros, and the same zeros in the second copy. The flip is w ↦ ${num(half)} − w`; }
  const cusp = key === 24 ? [TB, 12, 'Δ'] : key === 32 ? [DE, 16, 'ΔE₄'] : null;
  { const W = 460, c = W / 2, R = 96, top = c - 20, L = Math.max(1, mm / 2 * Math.log(PR[PR.length - 1])), rad = la => la >= 0 ? R + (top - R) * la / L : R * Math.exp(3 * la / L);
    let s = `<circle cx="${c}" cy="${c}" r="${R}" fill="none" stroke="var(--ink)" stroke-width="1.6"/>`; PR.forEach((p, i) => { const a = -Math.PI / 2 + TAU * (i + .5) / PR.length, la = mm / 2 * Math.log(p), at = r => [c + r * Math.cos(a), c + r * Math.sin(a)], A = at(rad((1 - 2 * FH) * la)), B = at(rad((2 * FH - 1) * la)), T = at(rad(la) + 13);
      s += `<line x1="${A[0]}" y1="${A[1]}" x2="${B[0]}" y2="${B[1]}" stroke="var(--s1)" stroke-opacity=".35"/><circle cx="${A[0]}" cy="${A[1]}" r="5" fill="var(--s1)" data-tip="p = ${p}: ${Math.exp(la).toPrecision(4)}"/><circle cx="${B[0]}" cy="${B[1]}" r="4.4" fill="var(--panel)" stroke="var(--s1)" stroke-width="2" data-tip="p = ${p}: ${Math.exp(-la).toPrecision(4)}"/>` + txt(T[0], T[1] + 4, p, 'text-anchor="middle"');
      if (cusp){ const th = angle(cusp[0], cusp[1], p); [1, -1].forEach(e => { const b = a + e * (1 - 2 * FH) * th * .16; s += `<circle cx="${c + R * Math.cos(b)}" cy="${c + R * Math.sin(b)}" r="4.6" fill="var(--s2)" data-tip="${cusp[2]} at p = ${p}: turned by ${(th * 180 / Math.PI).toFixed(1)}° either way"/>`; }); } });
    svg('c-sat', W, W, 'the pair of each prime and the unit circle', s); $('c-sat').dataset.ok = !cusp || PR.every(p => Math.abs(Number(cusp[0][p])) < 2 * Math.pow(p, (cusp[1] - 1) / 2)); }
  $('sat-cap').innerHTML = `The first ${PR.length} primes, each on its own ray, with its pair p<sup>${num(mm / 2)}</sup> and p<sup>−${num(mm / 2)}</sup>. The circle has radius 1` + (cusp ? `. Orange: ${cusp[2]}, its angles drawn small` : '');
  $('flip-note').textContent = mm < .005 ? 'At rank 2 the two copies are the same and every pair sits at 1: outside and inside have met, as the two horizons do on a hole that spins as fast as it can.' : `Outside and inside are ${num(mm)} power${mm === 1 ? '' : 's'} of p apart.` + (cusp ? '' : FD < 24 ? ' There is no matter yet: below rank 24 the lattice’s light is alone.' : ''); }
const fstop = () => { cancelAnimationFrame(fraf); fraf = 0; floop = false; $('floop').textContent = 'keep flipping'; };
$('fd').addEventListener('input', () => { FD = +$('fd').value; drawFlip(); });
$('fplay').onclick = () => { fstop(); const a = FH > .5 ? 1 : 0, t0 = performance.now(), go = t => { const u = Math.min(1, (t - t0) / 1600); FH = a + (1 - 2 * a) * ease(u); drawFlip(); if (u < 1) fraf = requestAnimationFrame(go); }; fraf = requestAnimationFrame(go); };
$('floop').onclick = () => { if (floop) return fstop(); fstop(); floop = true; $('floop').textContent = 'stop'; const t0 = performance.now() - Math.acos(1 - 2 * FH) / Math.PI * 1800, go = t => { if (!floop) return; FH = ease((t - t0) / 1800); drawFlip(); fraf = requestAnimationFrame(go); }; fraf = requestAnimationFrame(go); };

// ---------- two mirrors in the half-plane: X ↦ p/X̄ and X ↦ λ − X̄; (|X|² − λ Re X + p)/Im X is kept by both ----------
const MISS = {2: 2, 3: 1, 5: 1, 7: 2, 13: 4}, FLAG = [[0, 0], [0, .52], [.34, .52], [.34, .4], [.13, .4], [.13, .3], [.27, .3], [.27, .18], [.13, .18], [.13, 0]];   // sizes of a_p of y² + y = x³ − x² − 10x − 20
let mraf = 0;
function drawMir(){ const p = +$('mp').value, L = (p + 1) * +$('ml').value / 1000, q = Math.sqrt(p), D = L * L - 4 * p, W = 900, H = 430, x0 = -q - .9, x1 = p + 1.4 + .25 * p, k = (W - 30) / (x1 - x0), X = x => 15 + k * (x - x0), Y = y => H - 40 - k * y; $('mlv').textContent = num(L);
  const A = ([x, y]) => { const n = x * x + y * y; return [p * x / n, p * y / n]; }, B = ([x, y]) => [L - x, y], z0 = [-.32 * q, 1.3 * q], you = FLAG.map(([u, v]) => [z0[0] + z0[1] * (u - .15) * .5, z0[1] * Math.exp((v - .25) * .5)]), inv = ([x, y]) => (x * x + y * y - L * x + p) / y, f0 = inv(z0);
  let s = `<defs><clipPath id="mc"><rect x="0" y="0" width="${W}" height="${H - 40}"/></clipPath></defs><line x1="0" x2="${W}" y1="${H - 40}" y2="${H - 40}" stroke="var(--muted)"/><g clip-path="url(#mc)"><circle cx="${X(L / 2)}" cy="${Y(f0 / 2)}" r="${k * Math.sqrt(Math.max(0, L * L / 4 + f0 * f0 / 4 - p))}" fill="none" stroke="var(--line)" stroke-width="1.5"/>`;
  s += `<circle cx="${X(0)}" cy="${Y(0)}" r="${k * q}" fill="none" stroke="var(--ink)" stroke-width="2.4"/><line x1="${X(L / 2)}" x2="${X(L / 2)}" y1="0" y2="${H - 40}" stroke="var(--ink)" stroke-width="2.4"/>`; let ok = true;
  [[A, B], [B, A]].forEach(M => { let P = you, z = z0; for (let i = 0; i < 11; i++){ P = P.map(M[i % 2]); z = M[i % 2](z); ok = ok && Math.abs(inv(z) - f0) < 1e-6 * f0; s += `<path d="${line(P, X, Y)}Z" fill="var(${i % 2 ? '--s2' : '--s1'})" fill-opacity="${(.95 - .065 * i).toFixed(2)}"/>`; } }); s += `<path d="${line(you, X, Y)}Z" fill="var(--ink)"/></g>`;
  s += txt(X(0), H - 22, '0', 'text-anchor="middle"') + txt(X(q), H - 22, '√' + p, 'text-anchor="middle"'); const edge = Math.abs(D) < 1e-6;
  if (edge){ s += `<circle cx="${X(q)}" cy="${Y(0)}" r="6" fill="var(--s2)" stroke="var(--panel)" stroke-width="1.5"/>`; $('mh').textContent = 'The mirrors touch, on the ground line, infinitely far away'; $('mcap').textContent = `λ = 2√${p} = ${num(L)}. The angle has gone to 0. Two flips neither turn nor stretch: everything slides towards the one point where the halves have met.`; }
  else if (D < 0){ const y = Math.sqrt(-D) / 2, th = Math.acos(L / (2 * q)) * 180 / Math.PI; ok = ok && Math.abs(Math.hypot(L / 2, y) - q) < 1e-9; s += `<circle cx="${X(L / 2)}" cy="${Y(y)}" r="7" fill="var(--s2)" stroke="var(--panel)" stroke-width="1.5" data-tip="the half: ${num(L / 2)} + ${num(y)}i"/>`; $('mh').textContent = `The mirrors cross at ${num(th, 1)}°, at the half of the miss`; $('mcap').textContent = `λ = ${num(L)}. Two flips turn you by ${num(2 * th, 1)}° about the orange point, the half ${num(L / 2)} + ${num(y)}i.`; }
  else { const a = (L - Math.sqrt(D)) / 2, b = (L + Math.sqrt(D)) / 2, d = Math.acosh(L / (2 * q)), C = z => L - p / z; ok = ok && Math.abs(C(a) - a) + Math.abs(C(b) - b) < 1e-8 && Math.abs(Math.log(b / a) - 2 * d) < 1e-9; [a, b].forEach(v => s += `<circle cx="${X(v)}" cy="${Y(0)}" r="7" fill="var(--s2)" stroke="var(--panel)" stroke-width="1.5"/>` + txt(X(v), H - 22, num(v), 'text-anchor="middle" style="fill:var(--ink)"'));
    $('mh').textContent = Math.abs(L - p - 1) < 1e-9 ? `Light: the mirrors stand ½ log ${p} = ${num(d, 3)} apart` : `The mirrors stand ${num(d, 3)} apart`; $('mcap').textContent = `λ = ${num(L)}. Two flips carry you ${num(2 * d, 3)} further, away from the half ${num(a)} and towards the half ${num(b)}. On the hole these are the inner and the outer horizon.`; }
  svg('c-mir', W, H, 'a flag reflected again and again in two mirrors', s); $('c-mir').dataset.ok = ok; }
const mstop = () => { cancelAnimationFrame(mraf); mraf = 0; $('mplay').textContent = 'play'; }, setM = v => { $('ml').value = 1000 * v / (+$('mp').value + 1); drawMir(); };
$('ml').addEventListener('input', () => { mstop(); drawMir(); }); $('mp').addEventListener('input', () => { mstop(); setM(MISS[$('mp').value]); }); $('m0').onclick = () => { mstop(); setM(MISS[$('mp').value]); }; $('m1').onclick = () => { mstop(); setM(2 * Math.sqrt(+$('mp').value)); }; $('m2').onclick = () => { mstop(); setM(+$('mp').value + 1); };
$('mplay').onclick = () => { if (mraf) return mstop(); $('mplay').textContent = 'stop'; const t0 = performance.now(), T = +$('mp').value + 1, go = t => { const u = (t - t0) / 11000; if (u >= 1){ setM(T); return mstop(); } setM(T * ease(u)); mraf = requestAnimationFrame(go); }; mraf = requestAnimationFrame(go); };

// ---------- the flow on the network at 167: x ↦ x − dt·Mx, M = 3D − BD ----------
const RB = NET.B, RW = NET.w, RN = 15, RM = RB.map((r, i) => r.map((b, j) => (i === j ? 3 * RW[j] : 0) - b * RW[j])), PH = RW.map(x => 1 / x), PHN = PH.reduce((a, b) => a + b * b, 0), GAP = 3 - 2 * S2, DT = .05, norm = v => Math.sqrt(v.reduce((a, b) => a + b * b, 0));
function jacobi(A0){ const n = A0.length, A = A0.map(r => r.slice()), V = eye(n); for (let sw = 0; sw < 100; sw++){ let off = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) off += A[i][j] ** 2; if (off < 1e-26) break;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ if (Math.abs(A[p][q]) < 1e-300) continue; const th = .5 * Math.atan2(2 * A[p][q], A[q][q] - A[p][p]), c = Math.cos(th), s = Math.sin(th); for (let k = 0; k < n; k++) [A[k][p], A[k][q]] = [c * A[k][p] - s * A[k][q], s * A[k][p] + c * A[k][q]]; for (let k = 0; k < n; k++) [A[p][k], A[q][k]] = [c * A[p][k] - s * A[q][k], s * A[p][k] + c * A[q][k]]; for (let k = 0; k < n; k++) [V[k][p], V[k][q]] = [c * V[k][p] - s * V[k][q], s * V[k][p] + c * V[k][q]]; } }
  const e = A.map((r, i) => r[i]), ix = e.map((_, i) => i).sort((a, b) => e[a] - e[b]); return {vals: ix.map(i => e[i]), vecs: ix.map(i => V.map(r => r[i]))}; }
const EIG = jacobi(RM), POS = (() => { const E = []; for (let i = 0; i < RN; i++) for (let j = i + 1; j < RN; j++) if (RB[i][j] > 0) E.push([i, j]); let P = [...Array(RN)].map((_, i) => [Math.cos(TAU * i / RN), Math.sin(TAU * i / RN)]);
  for (let it = 0; it < 900; it++){ const F = P.map(() => [0, 0]), k = .55, cool = .08 * (1 - it / 900) + .004; for (let i = 0; i < RN; i++) for (let j = 0; j < RN; j++) if (i !== j){ const dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1], d = Math.hypot(dx, dy) + 1e-6; F[i][0] += dx / d * k * k / d; F[i][1] += dy / d * k * k / d; }
    for (const [i, j] of E){ const dx = P[i][0] - P[j][0], dy = P[i][1] - P[j][1], d = Math.hypot(dx, dy) + 1e-6, a = d / k; F[i][0] -= dx * a; F[i][1] -= dy * a; F[j][0] += dx * a; F[j][1] += dy * a; } P = P.map((p, i) => { const f = Math.hypot(...F[i]) + 1e-9, st = Math.min(f, cool); return [p[0] + F[i][0] / f * st, p[1] + F[i][1] / f * st]; }); }
  const fit = k => { const v = P.map(p => p[k]), a = Math.min(...v), b = Math.max(...v); return x => 2 * (x - a) / (b - a) - 1; }, fx = fit(0), fy = fit(1); return P.map(p => [fx(p[0]), fy(p[1])]); })();
let rs = 'vertex', rv = 3, X0, RX, tick, hist, ghost, rraf = 0; const dev = x => { const c = x.reduce((a, v, i) => a + v * PH[i], 0) / PHN; return {c, d: x.map((v, i) => v - c * PH[i])}; };
function rInit(){ cancelAnimationFrame(rraf); rraf = 0; $('rplay').textContent = 'run'; let x = Array(RN).fill(0); if (rs === 'vertex') x[rv] = 1; else if (rs === 'random'){ let sd = 12345; x = x.map(() => { sd = (sd * 1103515245 + 12345) % 2147483648; return sd / 2147483648 - .5; }); } else if (rs === 'odd'){ x[4] = 1; x[6] = -1; x[7] = -.6; x[8] = .6; } else x = EIG.vecs[1].slice(); X0 = x.slice(); RX = x; tick = 0; hist = [[0, Math.log10(norm(dev(x).d) / norm(x))]]; for (let i = 0; i < 80; i++) step(); ghost = hist; hist = [hist[0]]; RX = X0.slice(); tick = 0; }
const step = () => { RX = RX.map((v, i) => v - DT * RM[i].reduce((a, m, j) => a + m * RX[j], 0)); tick++; hist.push([tick, Math.log10(Math.max(1e-300, norm(dev(RX).d) / norm(X0)))]); };
function drawNet(){ const {c, d} = dev(RX), sc = Math.max(...dev(X0).d.map(Math.abs)) || 1, W = 460, H = 400, X = p => 34 + (p[0] + 1) / 2 * (W - 68), Y = p => 34 + (p[1] + 1) / 2 * (H - 68), hex = v => [1, 3, 5].map(i => parseInt(css(v).slice(i, i + 2), 16)), mix = (a, b, u) => 'rgb(' + a.map((x, i) => Math.round(x + (b[i] - x) * u)).join(',') + ')', th = $('rthesis').checked, dead = new Set(NET.dead.map(e => e.join('-')));
  let s = ''; for (let i = 0; i < RN; i++) for (let j = i + 1; j < RN; j++) if (RB[i][j] > 0){ const cut = th && (dead.has(i + '-' + j) || dead.has(j + '-' + i)); s += `<line x1="${X(POS[i])}" y1="${Y(POS[i])}" x2="${X(POS[j])}" y2="${Y(POS[j])}" stroke="var(${cut ? '--neg' : '--muted'})" stroke-width="${cut ? 2.4 : 1.4}" ${cut ? 'stroke-dasharray="4 3"' : 'stroke-opacity=".7"'}/>`; }
  for (let i = 0; i < RN; i++) if (RB[i][i] > 0) s += `<circle cx="${X(POS[i])}" cy="${Y(POS[i]) - 15}" r="9" fill="none" stroke="var(--muted)" data-tip="place ${i} is its own neighbour"/>`;
  for (let i = 0; i < RN; i++) if (NET.flip[i] > i){ const a = POS[i], b = POS[NET.flip[i]], mx = (X(a) + X(b)) / 2, my = (Y(a) + Y(b)) / 2, dx = X(b) - X(a), dy = Y(b) - Y(a); s += `<path d="M${X(a)},${Y(a)}Q${mx - dy * .3},${my + dx * .3} ${X(b)},${Y(b)}" fill="none" stroke="var(--ink)" stroke-width="1.6" stroke-dasharray="1.5 5" stroke-linecap="round"/>`; }
  for (let i = 0; i < RN; i++){ const u = Math.max(-1, Math.min(1, d[i] / sc)); s += `<g style="cursor:pointer" data-v="${i}" data-tip="place ${i}: ${RX[i].toFixed(4)}, light’s share ${(c * PH[i]).toFixed(4)}"><circle cx="${X(POS[i])}" cy="${Y(POS[i])}" r="${8 + 3 * RW[i]}" fill="${mix(hex('--mid'), hex(u < 0 ? '--neg' : '--pos'), Math.abs(u))}" stroke="var(${th && NET.shed.includes(i) ? '--neg' : '--ink'})" stroke-width="${th && NET.shed.includes(i) ? 2.8 : 1.2}"/><text x="${X(POS[i])}" y="${Y(POS[i]) + 4}" text-anchor="middle" font-size="11" font-weight="600" fill="var(--ink)">${i}</text></g>`; }
  svg('c-rgraph', W, H, 'the network at 167', s); $('c-rgraph').querySelectorAll('[data-v]').forEach(g => g.addEventListener('click', () => { rs = 'vertex'; rv = +g.dataset.v; pick(); })); const left = norm(d) / norm(X0); $('rg-cap').textContent = `Tick ${tick}`;
  const Nm = Math.max(80, tick), W2 = 460, H2 = 230, A = v => 44 + v * (W2 - 58) / Nm, C = v => 14 - Math.max(-6, v) * (H2 - 48) / 6; let t = ''; [0, -2, -4, -6].forEach(v => t += `<line x1="44" x2="${W2 - 14}" y1="${C(v)}" y2="${C(v)}" stroke="var(--grid)"/>` + txt(38, C(v) + 4, v ? '10' + ['⁻²', '⁻⁴', '⁻⁶'][-v / 2 - 1] : '1', 'text-anchor="end"')); const lb = Math.log10(1 - DT * GAP);
  t += `<path d="${line([[0, 0], [Math.min(Nm, -6 / lb), Math.max(-6, Nm * lb)]], A, C)}" fill="none" stroke="var(--ink)" stroke-width="1.5" stroke-dasharray="6 4"/><path d="${line(ghost, A, C)}" fill="none" stroke="var(--s1)" stroke-width="1.4" stroke-opacity=".4"/><path d="${line(hist, A, C)}" fill="none" stroke="var(--s1)" stroke-width="2.6"/>` + txt(W2 - 14, H2 - 8, Nm + ' ticks', 'text-anchor="end"') + txt(44, H2 - 8, '0'); svg('c-rdecay', W2, H2, 'the part that is not light', t); $('c-rdecay').dataset.ok = hist.every(([n, v]) => v <= n * lb + 1e-9);
  $('rkv').innerHTML = [['what is left', left < 1e-6 ? 'less than a millionth' : (100 * left).toPrecision(3) + ' %'], ['light, 3', 'kept'], ['the slowest matter pattern loses', (100 * DT * EIG.vals[1]).toFixed(2) + ' % a tick'], ['the theorem promises', (100 * DT * GAP).toFixed(2) + ' % a tick']].map(([a, b]) => `<span>${a}</span><b>${b}</b>`).join(''); }
function pick(){ $('rstart').querySelectorAll('button').forEach(b => b.classList.toggle('on', b.dataset.s === rs)); rInit(); drawNet(); }
$('rstart').querySelectorAll('button').forEach(b => b.onclick = () => { rs = b.dataset.s; pick(); }); $('rreset').onclick = pick; $('rthesis').addEventListener('change', drawNet);
$('rplay').onclick = () => { if (rraf){ cancelAnimationFrame(rraf); rraf = 0; $('rplay').textContent = 'run'; return; } $('rplay').textContent = 'stop'; let last = 0; const go = t => { if (t - last > 45){ last = t; step(); drawNet(); } if (tick < 400) rraf = requestAnimationFrame(go); else { rraf = 0; $('rplay').textContent = 'run'; } }; rraf = requestAnimationFrame(go); };
$('shed').textContent = NET.shed.join(', '); $('rverdict').textContent = NET.verdict;
{ const W = 460, H = 200, m = Math.max(...EIG.vals) * 1.08, Y = v => H - 24 - v * (H - 40) / m, bw = (W - 60) / RN, gold = [(7 - Math.sqrt(5)) / 2, (7 + Math.sqrt(5)) / 2]; let s = ''; [0, 2, 4, 6, 8].filter(v => v < m).forEach(v => s += `<line x1="40" x2="${W - 10}" y1="${Y(v)}" y2="${Y(v)}" stroke="var(--grid)"/>` + txt(34, Y(v) + 4, v, 'text-anchor="end"'));
  EIG.vals.forEach((v, i) => s += `<rect x="${44 + i * bw}" y="${Y(Math.max(v, .03))}" width="${bw - 5}" height="${H - 24 - Y(Math.max(v, .03))}" fill="var(${gold.some(g => Math.abs(g - v) < 1e-9) ? '--s2' : '--s1'})" data-tip="${v.toFixed(5)}"/>`); s += `<line x1="40" x2="${W - 10}" y1="${Y(GAP)}" y2="${Y(GAP)}" stroke="var(--ink)" stroke-dasharray="6 4"/>` + txt(40, H - 6, 'light') + txt(W - 10, H - 6, 'orange: the two golden patterns', 'text-anchor="end"'); svg('c-rspec', W, H, 'the eigenvalues of M', s); $('c-rspec').dataset.ok = Math.abs(EIG.vals[0]) < 1e-9 && EIG.vals[1] >= GAP && gold.every(g => EIG.vals.some(v => Math.abs(v - g) < 1e-9)); }

// ---------- the Ricci flow of a closed universe with three sides: cᵢ' = −Ricᵢ, the sides e^{cᵢ} ----------
function drawUni(){ const u = +$('un').value; $('unv').textContent = num(u); const ric = c => { const A = c.map(x => Math.exp(2 * x)), V = 2 * A[0] * A[1] * A[2]; return [0, 1, 2].map(i => (A[i] ** 2 - (A[(i + 1) % 3] - A[(i + 2) % 3]) ** 2) / V); }, add = (c, k, h) => c.map((x, i) => x - h * k[i]);
  let c = [0, Math.log((1 + u) / 2), Math.log(u)], t = 0, R0 = ric(c).reduce((a, b) => a + b, 0), T = [], an = 1e9, ok = true; const av = c => c.reduce((a, x) => a + Math.exp(x), 0) / 3;
  for (let i = 0; i < 20000 && av(c) > .015; i++){ if (i % 12 === 0){ T.push([t, c.map(Math.exp), c.map(x => Math.exp(x) / av(c))]); const a = (c[0] - c[1]) ** 2 + (c[1] - c[2]) ** 2 + (c[2] - c[0]) ** 2; ok = ok && a <= an + 1e-9; an = a; } const h = .004 * Math.exp(2 * Math.min(...c)), k1 = ric(c), k2 = ric(add(c, k1, h / 2)), k3 = ric(add(c, k2, h / 2)), k4 = ric(add(c, k3, h)); c = c.map((x, j) => x - h * (k1[j] + 2 * k2[j] + 2 * k3[j] + k4[j]) / 6); t += h; }
  const end = t, wall = 3 / (2 * R0), xm = Math.max(end, R0 > 0 ? Math.min(wall, end * 2.2) : 0) * 1.06, W = 460, H = 260, X = v => 40 + v * (W - 54) / xm, col = ['--s1', '--muted', '--s2'];
  const chart = (id, k, lo, hi, tk, extra) => { const Y = v => H - 30 - (v - lo) * (H - 48) / (hi - lo); let s = ''; tk.forEach(v => s += `<line x1="40" x2="${W - 14}" y1="${Y(v)}" y2="${Y(v)}" stroke="var(--grid)"/>` + txt(34, Y(v) + 4, num(v, 1), 'text-anchor="end"')); [0, 1, 2].forEach(i => s += `<path d="${line(T.map(r => [r[0], r[k][i]]), X, Y)}" fill="none" stroke="var(${col[i]})" stroke-width="2.6"/>`); svg(id, W, H, 'the three sides under the Ricci flow', s + extra + txt(W - 14, H - 8, 'time', 'text-anchor="end"')); };
  chart('c-uni', 1, 0, 2, [0, .5, 1, 1.5, 2], R0 > 0 && wall < xm ? `<line x1="${X(wall)}" x2="${X(wall)}" y1="14" y2="${H - 30}" stroke="var(--ink)" stroke-width="1.6" stroke-dasharray="6 4"/>` : ''); chart('c-shape', 2, .5, 1.5, [.5, 1, 1.5], ''); $('c-uni').dataset.ok = ok && end < wall; }
$('un').addEventListener('input', drawUni);

// ---------- the triangles (2, 3, n) on the ball, in the plane, in the disk ----------
const NS = [3, 4, 5, 6, 7, 8, 12, Infinity]; let NN = 5;
const cdiv = (a, b) => { const d = b[0] ** 2 + b[1] ** 2; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; }, cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
function disk(n){ const a = Math.acosh(2 * Math.cos(Math.PI / n) / Math.sqrt(3)), r = n === Infinity ? 1 : Math.tanh(Math.acosh(1 / (Math.tan(Math.PI / n) * Math.sqrt(3))) / 2), T0 = [[0, 0], [Math.tanh(a / 2), 0], [r / 2, r * Math.sqrt(3) / 2]];
  const refl = (p, q) => { const cr = p[0] * q[1] - p[1] * q[0]; if (Math.abs(cr) < 1e-12){ const v = Math.hypot(...p) > 1e-9 ? p : q, th = 2 * Math.atan2(v[1], v[0]), e = [Math.cos(th), Math.sin(th)]; return z => cmul(e, [z[0], -z[1]]); } const w = Math.hypot(...p) > 1e-9 ? p : q, m = w[0] ** 2 + w[1] ** 2, b1 = (1 + p[0] ** 2 + p[1] ** 2) / 2, b2 = (1 + q[0] ** 2 + q[1] ** 2) / 2, cx = (b1 * q[1] - b2 * p[1]) / cr, cy = (p[0] * b2 - q[0] * b1) / cr, R2 = cx * cx + cy * cy - 1; return z => { const d = [z[0] - cx, -(z[1] - cy)], v = cdiv([R2, 0], d); return [cx + v[0], cy + v[1]]; }; };
  const seg = (p, q) => { if (p[0] ** 2 + p[1] ** 2 > .99999) return seg(q, p).reverse(); const f = cdiv([q[0] - p[0], q[1] - p[1]], (z => [1 - z[0], -z[1]])(cmul([p[0], -p[1]], q))), o = []; for (let i = 0; i <= 8; i++){ const w = [f[0] * i / 8, f[1] * i / 8], t = cmul([p[0], -p[1]], w); o.push(cdiv([w[0] + p[0], w[1] + p[1]], [1 + t[0], t[1]])); } return o; };
  return {T0, refl, seg, keep: v => Math.hypot(v[0][0] - v[1][0], v[0][1] - v[1][1]) + Math.hypot(v[1][0] - v[2][0], v[1][1] - v[2][1]) > .005 && v.every(z => z[0] ** 2 + z[1] ** 2 < (n === Infinity ? 1.0001 : .99995)), max: 6000, key: 4000}; }
function plane(){ const s = .19, T0 = [[0, 0], [s, 0], [s, s * Math.sqrt(3)]]; return {T0, refl: (p, q) => { const d = [q[0] - p[0], q[1] - p[1]], m = d[0] ** 2 + d[1] ** 2; return z => { const k = 2 * ((z[0] - p[0]) * d[0] + (z[1] - p[1]) * d[1]) / m; return [2 * p[0] + k * d[0] - z[0], 2 * p[1] + k * d[1] - z[1]]; }; }, seg: (p, q) => [p, q], keep: v => v.some(z => Math.max(Math.abs(z[0]), Math.abs(z[1])) < 1), max: 4000, key: 4000}; }
function ball(n){ const cb = Math.cos(Math.PI / n) / Math.sin(Math.PI / 3), co = 1 / (Math.tan(Math.PI / 3) * Math.tan(Math.PI / n)), sb = Math.sqrt(1 - cb * cb), so = Math.sqrt(1 - co * co), T0 = [[0, 0, 1], [sb, 0, cb], [so / 2, so * Math.sqrt(3) / 2, co]], dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
  return {T0, refl: (p, q) => { const m = [p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0]], l = dot(m, m); return z => { const k = 2 * dot(z, m) / l; return z.map((x, i) => x - k * m[i]); }; }, seg: (p, q) => { const o = []; for (let i = 0; i <= 8; i++){ const v = p.map((x, j) => x + (q[j] - x) * i / 8), l = Math.hypot(...v); o.push(v.map(x => x / l)); } return o; }, keep: () => true, max: 500, key: 400}; }
function tiling(G){ const out = [{v: G.T0, par: 0}], key = v => v[0].map((_, j) => Math.round((v[0][j] + v[1][j] + v[2][j]) / 3 * G.key)).join(), seen = new Set([key(G.T0)]); for (let i = 0; i < out.length && out.length < G.max; i++) for (let s = 0; s < 3; s++){ const {v, par} = out[i], nv = v.map(G.refl(v[s], v[(s + 1) % 3])); if (!G.keep(nv)) continue; const k = key(nv); if (seen.has(k)) continue; seen.add(k); out.push({v: nv, par: 1 - par}); } return out; }
function drawTile(){ const cv = $('tile'), W = 520, dpr = window.devicePixelRatio || 1, c = W / 2, R = c - 10; cv.width = cv.height = W * dpr; const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, W, W); const sph = NN < 6, G = sph ? ball(NN) : NN === 6 ? plane() : disk(NN), T = tiling(G);
  const tilt = z => { const a = .45, b = -.35, y = z[1] * Math.cos(a) - z[2] * Math.sin(a), w = z[1] * Math.sin(a) + z[2] * Math.cos(a); return [z[0] * Math.cos(b) + w * Math.sin(b), y, w * Math.cos(b) - z[0] * Math.sin(b)]; }, P = z => { let v = sph ? tilt(z) : z; if (sph && v[2] < 0){ const m = Math.hypot(v[0], v[1]); v = [v[0] / m, v[1] / m]; } return [c + R * v[0], c - R * v[1]]; }, front = v => !sph || v.some(z => tilt(z)[2] > 1e-6);
  const path = v => { g.beginPath(); for (let s = 0; s < 3; s++) G.seg(v[s], v[(s + 1) % 3]).forEach((z, i) => { const [x, y] = P(z); s === 0 && i === 0 ? g.moveTo(x, y) : g.lineTo(x, y); }); g.closePath(); }; g.save(); g.beginPath(); NN === 6 ? g.rect(8, 8, W - 16, W - 16) : g.arc(c, c, R, 0, TAU); g.clip();
  T.filter(t => front(t.v)).forEach(({v, par}) => { path(v); g.fillStyle = css(par ? '--s1' : '--panel'); g.globalAlpha = par ? .38 : 1; g.fill(); g.globalAlpha = 1; g.strokeStyle = css('--line'); g.lineWidth = .6; g.stroke(); }); path(G.T0); g.fillStyle = css('--s2'); g.fill(); g.restore(); g.strokeStyle = css('--ink'); g.lineWidth = 1.4; g.beginPath(); NN === 6 ? g.rect(8, 8, W - 16, W - 16) : g.arc(c, c, R, 0, TAU); g.stroke();
  const nn = NN === Infinity ? '∞' : NN; $('tile-h').textContent = sph ? `180°/${NN}: a ball of ${T.length} triangles` : NN === 6 ? '180°/6: the plane' : NN === Infinity ? 'The corner at infinity: the table of the universe' : `180°/${NN}: the hyperbolic disk`; $('tile-cap').textContent = `Orange: the table, with corners 90°, 60° and ${NN === Infinity ? '0°, on the rim' : num(180 / NN, 1) + '°'}. Blue: the copies that are reversed`; cv.dataset.ok = !sph || T.length === 24 * NN / (6 - NN); cv.dataset.n = T.length; }

// the star of (2, 3, n), and one flip in each of its mirrors: the product of the reflections, its characteristic polynomial and the roots
function star(n){ const N = n + 3, G = eye(N).map(r => r.map(x => 2 * x)), join = (a, b) => { G[a][b] = G[b][a] = -1; }; join(0, 1); join(0, 2); join(2, 3); let l = 0; for (let i = 4; i < N; i++){ join(l, i); l = i; } let C = eye(N); for (let i = 0; i < N; i++) C = matmul(C, eye(N).map((r, a) => r.map((x, b) => x - (a === i ? G[i][b] : 0)))); return C; }
function charpoly(C){ const n = C.length, c = [1]; let M = eye(n); for (let k = 1; k <= n; k++){ const A = matmul(C, M), q = Math.round(-A.reduce((s, r, i) => s + r[i], 0) / k); c.push(q); M = A.map((r, i) => r.map((x, j) => x + (i === j ? q : 0))); } return c; }   // integers, highest power first
function roots(c){ const n = c.length - 1, ev = z => c.reduce((a, k) => { const m = cmul(a, z); return [m[0] + k, m[1]]; }, [0, 0]); let Z = [...Array(n)].map((_, i) => { const a = TAU * i / n + .4; return [1.05 * Math.cos(a), 1.05 * Math.sin(a)]; }); for (let it = 0; it < 600; it++) Z = Z.map((z, i) => { let d = [1, 0]; Z.forEach((w, j) => { if (j !== i) d = cmul(d, [z[0] - w[0], z[1] - w[1]]); }); const q = cdiv(ev(z), d); return [z[0] - q[0], z[1] - q[1]]; }); return Z; }
function drawStar(){ const inf = NN === Infinity, n = inf ? 16 : NN; { const W = 460, H = 118, dx = Math.min(44, (W - 110) / (n - 1)), x0 = 68, y0 = 56, dots = [[x0, y0], [x0, y0 - 38], [x0 - 27, y0 + 32], [x0 - 54, y0 + 52]]; for (let i = 1; i < n; i++) dots.push([x0 + i * dx, y0]); const E = [[0, 1], [0, 2], [2, 3]]; let l = 0; for (let i = 4; i < n + 3; i++){ E.push([l, i]); l = i; }
    let s = E.map(([a, b]) => `<line x1="${dots[a][0]}" y1="${dots[a][1]}" x2="${dots[b][0]}" y2="${dots[b][1]}" stroke="var(--ink)" stroke-width="1.8"/>`).join('') + dots.map((d, i) => `<circle cx="${d[0]}" cy="${d[1]}" r="7" fill="var(${i ? '--s1' : '--s2'})" stroke="var(--panel)" stroke-width="1.5"/>`).join('') + (inf ? txt(W - 14, y0 + 26, 'and so on', 'text-anchor="end"') : ''); svg('c-star', W, H, 'the star with arms 2, 3 and n', s);
    $('star-h').textContent = inf ? 'The star has no end' : `The star of 2, 3, ${NN}: ${NN + 3} dots` + ({3: ', E₆', 4: ', E₇', 5: ', E₈', 6: ', E₉', 7: ', E₁₀'}[NN] || ''); $('star-cap').textContent = inf ? 'So the picture below uses the three walls of the table itself' : 'Every dot is a mirror'; }
  const C = inf ? [[3, 0, -2], [2, 0, -1], [0, 1, -1]] : star(NN), c = charpoly(C), Z = roots(c), big = Math.max(...Z.map(z => Math.hypot(...z))), W = 460, H = 250, k = inf ? 46 : 92, cx = inf ? 170 : 200, cy = H / 2, st = big > 1.0005; let s = `<circle cx="${cx}" cy="${cy}" r="${k}" fill="none" stroke="var(--line)" stroke-width="2"/><line x1="20" x2="${W - 20}" y1="${cy}" y2="${cy}" stroke="var(--grid)"/>`;
  Z.forEach(z => { const off = Math.abs(Math.hypot(...z) - 1) > 5e-4; s += `<circle cx="${cx + k * z[0]}" cy="${cy - k * z[1]}" r="6.5" fill="var(${off ? '--s2' : '--s1'})" stroke="var(--panel)" stroke-width="1.2" data-tip="size ${Math.hypot(...z).toFixed(5)}"/>`; if (off && z[0] > 1) s += txt(cx + k * z[0] + 12, cy - 10, z[0].toFixed(5), 'style="fill:var(--ink)" font-weight="600"'); }); svg('c-cox', W, H, 'the eigenvalues of one flip in each mirror', s);
  let ord = 0; if (!st && NN < 6){ let M = C; for (let i = 1; i < 200 && !ord; i++){ if (M.every((r, a) => r.every((x, b) => x === +(a === b)))) ord = i; else M = matmul(M, C); } }
  $('cox-h').textContent = st ? `One flip in each ${inf ? 'wall' : 'mirror'}: a stretch by ${big.toFixed(5)}` : NN === 6 ? 'One flip in each mirror: a slide' : `One flip in each mirror: a turn, home after ${ord} rounds`; $('cox-cap').textContent = st ? (inf ? 'The square of the golden ratio. Two of the three numbers have left the circle' : 'The numbers it multiplies by, in the plane. All sit on the circle but two, and they pull in opposite ways') : NN === 6 ? 'The numbers it multiplies by, in the plane. All are on the circle, and two have met at 1' : 'The numbers it multiplies by, in the plane. All sit on the circle';
  const En = m => { const a = Array(m + 2).fill(0), set = (d, v) => a[m + 1 - d] += v; set(m + 1, 1); set(m - 1, -1); set(m - 2, -1); set(3, 1); set(2, 1); set(0, -1); const q = [a[0]]; for (let i = 1; i <= m; i++) q.push(a[i] + q[i - 1]); return q; }; $('c-cox').dataset.ok = inf ? Math.abs(big - (3 + Math.sqrt(5)) / 2) < 1e-9 : En(NN + 3).join() === c.join() && (NN !== 7 || (big > 1.17628 && big < 1.17629)) && (NN !== 5 || ord === 30); }
function drawTri(){ $('nseg').innerHTML = NS.map(n => `<button class="btn sm${n === NN ? ' on' : ''}" data-n="${n}">${n === Infinity ? '∞' : n}</button>`).join(' '); $('nseg').querySelectorAll('button').forEach(b => b.onclick = () => { NN = +b.dataset.n; drawTri(); }); drawTile(); drawStar(); }

// ---------- in the folds ----------
let orb = 0, oraf = 0;
function drawOrb(){ const Dd = +$('orbd').value, k = +$('orbm').value, W = 460, H = 330, lo = -8, hi = 5, X = v => 34 + (v - lo) * (W - 48) / (hi - lo), cl = v => Math.max(lo, Math.min(hi, v)), e = ease(orb); $('orbdv').textContent = num(Dd); $('orbmv').textContent = k; let s = ''; for (let v = lo; v <= hi; v += 2) s += `<line x1="${X(v)}" x2="${X(v)}" y1="8" y2="${H - 30}" stroke="var(--grid)"/>` + txt(X(v), H - 12, '10' + (v < 0 ? '⁻' : '') + '⁰¹²³⁴⁵⁶⁷⁸⁹'[Math.abs(v)], 'text-anchor="middle"');
  PRIMES.slice(0, 10).forEach((p, i) => { const y = 24 + i * 28, l = Math.log10(Math.log(p)), q = Math.log10(p), o = l - k / 2 * q, a0 = l - k * Dd / 4 * q, b0 = l - k * (1 - Dd / 4) * q, a = cl(a0 + (b0 - a0) * e), b = cl(b0 + (a0 - b0) * e); s += txt(26, y + 4, p, 'text-anchor="end"') + `<line x1="${X(a)}" x2="${X(b)}" y1="${y}" y2="${y}" stroke="var(--muted)" stroke-opacity=".6"/><rect x="${X(o) - 5}" y="${y - 5}" width="10" height="10" transform="rotate(45 ${X(o)} ${y})" fill="var(--ink)"/><circle cx="${X(a)}" cy="${y}" r="5" fill="var(--s1)"/><circle cx="${X(b)}" cy="${y}" r="5" fill="var(--panel)" stroke="var(--s1)" stroke-width="2"/>`; }); svg('c-orb', W, H, 'the two copies of each prime about its orbit weight', s); }
$('orbd').addEventListener('input', drawOrb); $('orbm').addEventListener('input', drawOrb); $('orbflip').onclick = () => { cancelAnimationFrame(oraf); const a = orb > .5 ? 1 : 0, t0 = performance.now(), go = t => { const u = Math.min(1, (t - t0) / 1500); orb = a + (1 - 2 * a) * u; drawOrb(); if (u < 1) oraf = requestAnimationFrame(go); }; oraf = requestAnimationFrame(go); };
{ const NB = 15, ct = Array(NB).fill(0); PRIMES.forEach(p => ct[Math.min(NB - 1, Math.floor(angle(TB, 12, p) / Math.PI * NB))]++); const W = 460, H = 330, X = v => 24 + v * (W - 40) / Math.PI, Y = v => H - 30 - v * (H - 50) / .95; let s = ''; ct.forEach((k, i) => s += `<rect x="${X(i * Math.PI / NB) + 1}" y="${Y(k / PRIMES.length * NB / Math.PI)}" width="${(W - 40) / NB - 2}" height="${H - 30 - Y(k / PRIMES.length * NB / Math.PI)}" fill="var(--s2)" data-tip="${k} primes"/>`); const L = []; for (let j = 0; j <= 80; j++) L.push([Math.PI * j / 80, 2 / Math.PI * Math.sin(Math.PI * j / 80) ** 2]);
  s += `<path d="${line(L, X, Y)}" fill="none" stroke="var(--ink)" stroke-width="2" stroke-dasharray="6 4"/>` + txt(X(0), H - 12, '0') + txt(X(Math.PI / 2), H - 12, '90°', 'text-anchor="middle"') + txt(X(Math.PI), H - 12, '180°', 'text-anchor="end"'); svg('c-st', W, H, 'the angles of Δ', s); $('c-st').dataset.ok = TB[2] === -24n && TB[11] === 534612n && ct.reduce((a, b) => a + b) === PRIMES.length; }
{ const ell = (n, r) => { let s = 0; for (let k = 1; k < n; k++) s += Math.cosh((Math.PI - TAU * k / n) * r) / (2 * n * Math.sin(Math.PI * k / n)); return s / Math.cosh(Math.PI * r); }, lim = r => -(digammaRe(.5, r) + Math.log(TAU)) / Math.PI, W = 760, H = 260, X = r => 44 + r * (W - 110) / 3, Y = v => 14 + (.3 - v) * (H - 44) / 1.6, pts = f => { const o = []; for (let j = 0; j <= 120; j++) o.push([3 * j / 120, f(3 * j / 120)]); return o; }; let s = ''; [0, -.4, -.8, -1.2].forEach(v => s += `<line x1="44" x2="${W - 66}" y1="${Y(v)}" y2="${Y(v)}" stroke="var(--grid)"/>` + txt(38, Y(v) + 4, num(v, 1), 'text-anchor="end"'));
  const ns = [2, 3, 5, 7, 12, 30, 100]; ns.forEach((n, i) => { const L = pts(r => ell(n, r) - Math.log(n) / Math.PI); s += `<path d="${line(L, X, Y)}" fill="none" stroke="var(--s1)" stroke-width="1.8" stroke-opacity="${.35 + .65 * i / 6}"/>`; if (n < 13) s += txt(W - 60, Y(L[120][1]) + 4, 'n = ' + n); }); s += `<path d="${line(pts(lim), X, Y)}" fill="none" stroke="var(--ink)" stroke-width="2" stroke-dasharray="6 4"/>` + txt(W - 66, H - 6, 'r = 3', 'text-anchor="end"') + txt(44, H - 6, '0'); svg('c-ker', W, H, 'the elliptic kernels and their limit', s); $('c-ker').dataset.ok = Math.abs(ell(4000, 1) - Math.log(4000) / Math.PI - lim(1)) < 1e-3; }

drawFlip(); drawMir(); setM(MISS[5]); pick(); drawUni(); drawTri(); drawOrb();
const again = () => { drawNet(); drawTile(); }; matchMedia('(prefers-color-scheme: dark)').addEventListener('change', again);
})();
'''


def main():
    net = json.dumps(network(), ensure_ascii=False, separators=(',', ':'))
    N.build('flow', 'Flip, flow, triangles', CITED, BODY, SCRIPT.replace('__NET__', net),
            [('move', 'One move'), ('two', 'Two mirrors'), ('flow', 'What lasts'), ('three', 'Three mirrors'), ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
