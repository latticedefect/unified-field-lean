#!/usr/bin/env python3
"""scripts/thesis8view.py — write dag/viewer/thesis8.html: the thesis's chapter 8, the gauge group from the cell's geometry, section by section.

Tom 2026-12-30: "can you make a chapter 8 page in the viewr please make it really good". The Lean behind it is Vendor/Whole/Dec30/ThesisCh8 (joins
520–523): the E8 roots' one profile, the octavians' time axis, one Standard Model generation in each weight of the outside SU(3), and F4 with the
triality of so(8). Everything drawn is computed in the page: the 240 roots of E8 from the rule of RH.GluedGenus.e8RootsDbl, the Fano lines and the
octavians on them from the Lean files, the 48 roots of F4 from F4.lean's definitions. Counts that are not in Lean are marked as numbers.
The frame and the axiom check are scripts/notepage.py; the axioms come from dag/viewer/thesis8.axioms.out (copied from the build of
ThesisCh8/Axioms.lean). Run from the repo root with /usr/bin/python3."""
import cmath, json, math, re, sys
import notepage as N
from dec25view import need, src

W, D = N.W, 'Dec30/ThesisCh8/'
CITED = [
    (D + 'Roots', ['row_sum', 'fourth_moment', 'confinement_split', 'moments_along_a_root', 'eighth_differs', 'neutral_iff_orth']),
    (D + 'Octonion', ['oct_neg_one_mul', 'colour_complex_structure', 'colour_preserves_plane', 'colour_frame', 'fano_three_four', 'hurwitz_lines_meet_at_time',
                      'assoc_counts']),
    (D + 'Generations', ['mem_odd', 'mem_even', 'gen16_card', 'gen16_pm', 'gen16_roots', 'one_generation', 'charges', 'colour', 'gen10_card', 'gen10_roots',
                         'exotics', 'singlet_root', 'su2L_root']),
    (D + 'F4', ['cards', 'd4_eq', 'f4_root_system', 'two_lengths', 'short_triplet', 'f4_triality', 'omega_cube']),
    ('Vendor/Dec12/Designs', ['e8_inner_counts_vendored', 'e8_isDesignDelsarte_seven_vendored', 'e8_moment_eight_e1_vendored']),
]
OCT_DEF, OCT = 'Definitions/Def_RH_Lattice_Octavians.lean', 'Vendor/Nov01/Octavians.lean'


def fano():
    """The seven lines of the thesis's cross product and the unit octavians on each, read from the Lean; the drawing's embedding is checked."""
    lines = json.loads(re.search(r'def fanoLines : List \(List \(Fin 7\)\) :=\s*(\[\[.*?\]\])', src(OCT_DEF), re.S).group(1))
    count = [int(x) for x in re.search(r'Omega_quaternion_lines_vendored : fanoLines\.map .*? = \[([\d, ]+)\]', src(OCT)).group(1).split(',')]
    drawn = [{0, 5, 6}, {1, 4, 6}, {2, 3, 6}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}, {0, 1, 2}]   # three medians, three sides, the circle
    assert sorted(map(sorted, lines)) == sorted(map(sorted, drawn)) and len(count) == 7
    assert all((c == 24) == (6 in l) for l, c in zip(lines, count))
    return {'lines': lines, 'count': count}


def coxeter_plane():
    """A plane on which the Coxeter element of F4 turns by 30°: the real and imaginary parts of its eigenvector for e^{2πi/12}."""
    def refl(a):
        aa = sum(x * x for x in a)
        return [[(i == j) - 2 * a[i] * a[j] / aa for j in range(4)] for i in range(4)]
    mm = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    s = [refl([0, 1, -1, 0]), refl([0, 0, 1, -1]), refl([0, 0, 0, 1]), refl([.5, -.5, -.5, -.5])]
    c, lam = mm(mm(s[0], s[1]), mm(s[2], s[3])), cmath.exp(2j * math.pi / 12)
    A = [[complex(c[i][j]) - (lam if i == j else 0) for j in range(3)] for i in range(3)]
    b = [-(complex(c[i][3])) for i in range(3)]
    for k in range(3):
        p = max(range(k, 3), key=lambda i: abs(A[i][k]))
        A[k], A[p], b[k], b[p] = A[p], A[k], b[p], b[k]
        for i in range(k + 1, 3):
            f = A[i][k] / A[k][k]
            A[i] = [A[i][j] - f * A[k][j] for j in range(3)]
            b[i] -= f * b[k]
    x = [0j] * 3
    for i in (2, 1, 0):
        x[i] = (b[i] - sum(A[i][j] * x[j] for j in range(i + 1, 3))) / A[i][i]
    v = x + [1]
    unit = lambda u: [t / math.sqrt(sum(q * q for q in u)) for t in u]
    p1 = unit([z.real for z in v])
    d = sum(z.imag * q for z, q in zip(v, p1))
    p2 = unit([z.imag - d * q for z, q in zip(v, p1)])
    roots = [r for r in __import__('itertools').product([-2, -1, 0, 1, 2], repeat=4) if sum(t * t for t in r) in (4, 8)
             and (all(abs(t) == 1 for t in r) or all(t % 2 == 0 for t in r))]
    assert len(roots) == 48
    pr = [(sum(a * b for a, b in zip(p1, r)), sum(a * b for a, b in zip(p2, r))) for r in roots]
    rot = lambda q: (q[0] * math.cos(math.pi / 6) - q[1] * math.sin(math.pi / 6), q[0] * math.sin(math.pi / 6) + q[1] * math.cos(math.pi / 6))
    assert all(min(math.hypot(rot(q)[0] - u[0], rot(q)[1] - u[1]) for u in pr) < 1e-9 for q in pr), 'not a Coxeter plane'
    return [p1, p2]


BODY = N.STORY + r'''
<style>:root{--c1:#2a78d6;--c2:#e2711d;--c3:#2e9e6b;--c0:#8a8780;--mid:#f0efec} @media (prefers-color-scheme: dark){:root:not([data-theme="light"]){--c1:#3987e5;--c2:#ef8a3c;--c3:#3fae7c;--c0:#9a978f;--mid:#383835}} :root[data-theme="dark"]{--c1:#3987e5;--c2:#ef8a3c;--c3:#3fae7c;--c0:#9a978f;--mid:#383835}
.story sup,.story sub{line-height:0} table.whole td,table.whole th{text-align:left!important;font-family:inherit;vertical-align:top;line-height:1.5} table.whole td:first-child{white-space:nowrap} table.whole td:nth-child(2){min-width:180px}
@media (max-width:820px){table.whole td:nth-child(2){min-width:0;width:26%} table.whole td:first-child{white-space:normal;width:15%}} #whole+.card{margin:6px 0 26px}
.tag{display:inline-block;font-size:12px;font-weight:600;padding:1px 7px;border-radius:9px;margin-right:6px;white-space:nowrap} .t-p{background:color-mix(in srgb,var(--c3) 22%,transparent)} .t-c{background:color-mix(in srgb,var(--c2) 25%,transparent)} .t-n{background:color-mix(in srgb,var(--c1) 20%,transparent)} .t-r{background:var(--mid)} .t-o{border:1px solid var(--line)}
svg .mv{transition:transform .9s cubic-bezier(.45,.05,.3,1)} .big{font-size:22px;font-weight:600;font-variant-numeric:tabular-nums}</style>
<section class="story" id="ask">
  <h2>The question</h2>
  <p class="lede"><b>New to this chapter? Read its story first: <a href="chapter8.html">Why these forces?</a></b> This page is the chapter in full, section by section.</p>
  <p>The forces of the Standard Model come from three groups of symmetries: SU(3) for colour, SU(2) for the weak force, U(1) for hypercharge. Nobody knows why these three. Chapter 8 of the thesis says they come out of the geometry of one cell: colour is what is left of the octonions’ symmetry once one direction, the time axis [111], is held fixed; the particles are read off the 240 shortest vectors of the lattice E₈; and the matter sits in the group F₄.</p>
  <p>The chapter is careful. It marks what is a theorem, what is a computation and what is an identification, and it lists what is missing: which direction is time, an actual SU(2) for the weak force, a real F₄, and whether its order-three colour permutation is the triality of so(8).</p>
  <p>This page takes those gaps one by one, with the tree’s own Lean: the E₈ roots and their counts, the octonions of the thesis and the 240 octavians, and four new files. Three of the gaps close at the level of roots. One claim of the chapter has to be turned round. At the end there is <a href="#whole">a table with every section of the chapter</a> and where it stands.</p>
</section>

<section class="story" id="colour">
  <h2>Colour from the octonions</h2>
  <p>The octonions are numbers with one real and seven imaginary directions, e₁ to e₇. Their multiplication is recorded by the Fano plane: seven points and seven lines, three points on each line, and the three units on a line multiply as i, j and k do in the quaternions. The symmetries of the octonions form the group G₂, of dimension 14.</p>
  <p>Hold one unit e fixed. What is left of G₂ is SU(3), of dimension 8. The reason it is SU(3) is that left multiplication by e squares to −1: e(ex) = −x for every octonion x ({{colour_complex_structure}}). That makes the six directions at right angles to 1 and e into three complex planes ({{colour_preserves_plane}}), and SU(3) is what turns three complex planes while keeping the octonion product. The proof needs only that octonions are alternative, x(xy) = (xx)y, which the tree has.</p>
  <p>For e = e₇ the three planes are the three Fano lines through e₇: e₇ takes e₁ to −e₆, e₂ to e₅, and e₃ to e₄ ({{colour_frame}}). Each point of the Fano plane lies on three lines and misses four ({{fano_three_four}}). The chapter calls the three lines through e₇ the colour lines, and the four others the matter lines.</p>
</section>

<section class="story" id="time">
  <h2>The axis the lattice picks</h2>
  <p>Here is the chapter’s first gap. G₂ can carry any unit to any other, so holding one fixed selects nothing: every unit has its SU(3). The chapter says the choice of e₇ “must come from the additional cell/frame construction.”</p>
  <p>The tree already has that construction. Inside the octonions sit the integral octonions, the octavians, and their 240 units are the 240 roots of E₈. They are not symmetric under all of G₂. Count the units on each of the seven quaternion lines. Three lines carry 24, a whole Hurwitz group; the other four carry only the 8 units ±1, ±i, ±j, ±k (<span class="mono">Omega_quaternion_lines_vendored</span>, in the tree since November).</p>
  <p>The three lines with 24 are exactly the three lines through e₇, and e₇ is the only point that lies on all three ({{hurwitz_lines_meet_at_time}}). Click the points below. Only one has three thick lines.</p>
  <p>So the lattice picks the axis. The 24 Hurwitz units are also the symmetries of the supersingular elliptic curve in characteristic 2, the arithmetic object behind much of the thesis. The colour planes are where the octavians contain them; the matter lines are where they do not.</p>
  <p class="not"><b>Our way of speaking.</b> That the time axis is the point the octavians single out, and colour the three planes through it, is an identification. What is proved is the incidence: which lines carry 24 and where they meet.</p>
</section>
<div class="fig"><div class="controls"><span class="muted">a point of the Fano plane:</span> <span id="fpick"></span></div>
  <div class="two"><div class="chart"><h4>The seven quaternion lines</h4><div class="cap">Thick: a line carrying 24 unit octavians (a Hurwitz group). Thin: 8. Highlighted: the lines through the chosen point</div><div id="c-fano"></div></div>
  <div class="chart"><h4>What the chosen point sees</h4><div class="cap">The three lines through it, with the units the octavians carry on each</div><div id="c-fanokv" class="kv" style="margin-top:14px"></div><p class="cap2" id="fsay"></p></div></div></div>

<section class="story" id="profile">
  <h2>One profile, and 144</h2>
  <p>Chapter 8 reads a confinement cost off E₈. Take one root α and add (α·β)⁴ over all 240 roots β. The answer is 144. The two roots ±α give 2·2⁴ = 32, and the 112 roots at 60° and 120° give 1 each, so 144 = 32 + 112. The chapter calls the 112 the cost of confinement.</p>
  <p>The Lean shows first what this number is. From every root the other roots sit at the same inner products, 2, 1, 0, −1, −2, with 1, 56, 126, 56, 1 of them ({{e8_inner_counts_vendored}}). So anything built from inner products is the same for every root ({{row_sum}}), and the fourth moment is 144 from every root ({{fourth_moment}}, {{confinement_split}}). The chapter’s table of “interaction profiles”, every row of which sums to 144, and what it calls an equivalence principle, are this one fact.</p>
  <p>The content is in how the 144 splits by sector. Pick a root below. A root that colour does not see splits 72 + 72 between the neutral roots and the rest. A coloured matter root splits 32 + 112: the 32 come from the colour-neutral roots and the 112 from the coloured ones. The six colour roots see no neutral root at all. So the chapter’s sentence, that a quark sees 32 and a hadron 144, has a precise form: it says which sector a root is in.</p>
  <p class="not"><b>Numbers, not yet Lean.</b> The split by sector is counted in this page over all 240 roots. A first Lean version enumerated the roots in the kernel and needed 16 GB; it is to be redone on small sets.</p>
</section>
<div class="fig"><div class="controls"><span class="muted">a root:</span> <button class="btn sm" id="pk-n">neutral</button> <button class="btn sm" id="pk-m">matter</button> <button class="btn sm" id="pk-c">colour</button> <button class="btn sm" id="pk-a">any</button> <span class="mono" id="pkv"></span></div>
  <div class="two"><div class="chart"><h4>The other roots, by inner product</h4><div class="cap">The same five bars from every root</div><div id="c-prof"></div></div><div class="chart"><h4>Where the 144 comes from</h4><div class="cap">The fourth moment split between the colour-neutral roots and the rest</div><div id="c-split"></div></div></div></div>

<section class="story" id="centre">
  <h2>Colour’s centre</h2>
  <p>SU(3) has a centre: the three matrices 1, ω and ω² with ω³ = 1, which commute with everything. A quark feels them, a gluon does not; that is triality. G₂ has no centre at all (ym_gap’s <span class="mono">noCentreG2</span>). So, as the chapter’s addendum says, the centre appears only once the axis is chosen.</p>
  <p>E₈ shows the same thing, and the picture below shows it. Take six roots that form the hexagon of SU(3) and look at all 240 roots from the plane of that hexagon. The roots at right angles to it, 72 of them, land in the middle: they are the roots of E₆, the colour-neutral sector, and they are exactly the roots with x₀ = x₁ = x₂ ({{neutral_iff_orth}}). The hexagon itself is the 6 colour roots. The other 162 land on six points, 27 on each: the weights of a triplet and an anti-triplet. Colour them by triality: 0 on the 78 roots of the middle and the hexagon, 1 and 2 on the 81 + 81 outside.</p>
  <p>E₈ has no centre, but inside it SU(3) × E₆ meets the triplets with triality, and E₈ contains (SU(3) × E₆)/ℤ₃. The 27 on each point is one copy of E₆’s 27, the representation the chapter reads as one generation of matter.</p>
  <p class="not"><b>Numbers, not yet Lean.</b> 72 + 6 + 162, the 27 on each point and the triality classes are counted in the page.</p>
</section>
<div class="fig"><div class="two"><div class="chart"><h4>The 240 roots seen from the colour plane</h4><div class="cap">Size: how many roots land there. Grey: triality 0. Blue and orange: triality 1 and 2</div><div id="c-hex"></div></div>
  <div class="chart"><h4>The counts</h4><div class="cap">Made in this page from the rule of the Lean’s e8RootsDbl</div><div id="c-hexkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="round">
  <h2>Round to degree six</h2>
  <p>E₈’s roots point in every direction alike, up to a point. The sum of (α·u)ᵏ over the roots, for a direction u of length 1, is the same for every u when k is 2, 4 or 6: 60, 36 and 30. This is Bannai and Sloane’s theorem that the roots are a spherical 7-design, in the tree as Delsarte’s test ({{e8_isDesignDelsarte_seven_vendored}}). In degree eight it breaks: along a coordinate axis the sum is 57/2 ({{e8_moment_eight_e1_vendored}}), along a root it is 39 ({{moments_along_a_root}}, {{eighth_differs}}).</p>
  <p>Turn u from the axis to the root below. The three lower moments do not move. The eighth does. The chapter reads the 7 of the 7-design as its number 7. The defect in degree eight is, shell by shell, −3/2 times Ramanujan’s τ (<span class="mono">RH.E8Anisotropy</span>).</p>
</section>
<div class="fig"><div class="controls"><label for="th">angle from the axis e₀ towards the root e₀ + e₁: <b id="thv"></b></label> <input id="th" type="range" min="0" max="90" value="20" style="flex:1;min-width:180px"></div>
  <div class="two"><div class="chart"><h4>Moments as the direction turns</h4><div class="cap">Across: the angle. Up: the sum of (α·u)ᵏ over the 240 roots, over the round sphere’s value</div><div id="c-mom"></div></div><div class="chart"><h4>At this angle</h4><div class="cap">The four sums</div><div id="c-momkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="gen">
  <h2>One generation</h2>
  <p>The chapter takes the weak force from an involution of the network at 167, a ℤ₂, and hypercharge from the projection on [111], and says that a full treatment of SU(2) × U(1) is open. A ℤ₂ cannot be SU(2): the weak force needs an SU(2) that acts on doublets.</p>
  <p>The E₈ roots have one. In the tree’s coordinates put SU(2) on the root e₃ + e₄ ({{su2L_root}}), colour on the coordinates 5, 6 and 7, and hypercharge Y = T₃R + (B − L)/2, the usual combination inside SO(10). Then the 16 roots of one point of the triplet above are one generation of the Standard Model, with a right-handed neutrino ({{gen16_roots}}, {{one_generation}}). The quark doublet, three colours of it, has Y = 1/6; the up and down antiquarks have −2/3 and 1/3; the lepton doublet −1/2; the positron 1; the neutrino 0. Their charges are 2/3, −1/3, −2/3, 1/3, 0, −1, 1, 0 ({{charges}}). The twelve quarks are four colour triplets and the four leptons have no colour ({{colour}}). The other 11 of the 27 are two Higgs doublets, a heavy quark and its anti-quark, and one singlet ({{exotics}}, {{singlet_root}}).</p>
  <p>Switch the generation below. The outside SU(3) carries the 16 to its other two points, with the same charges.</p>
</section>
<div class="fig"><div class="controls"><span class="muted">generation:</span> <button class="btn sm" id="g0">first</button> <button class="btn sm" id="g1">second</button> <button class="btn sm" id="g2">third</button> <label><input type="checkbox" id="g10" checked> the 10 and the 1</label></div>
  <div class="two"><div class="chart"><h4>The 27 roots of one point, as particles</h4><div class="cap">Across: weak isospin T₃. Up: hypercharge Y. Dots: colours. Hollow: the 10 and the 1</div><div id="c-gen"></div></div><div class="chart"><h4>The roots behind them</h4><div class="cap">The eight coordinates, doubled, of each particle of the 16</div><div id="c-gentab" style="font-size:13px;margin-top:10px"></div></div></div></div>

<section class="story" id="hyper">
  <h2>Hypercharge is not [111]</h2>
  <p>Two of the chapter’s readings turn round here.</p>
  <p>The projection on [111] is a real charge, but it is not hypercharge. On the 27 of one point it is −1 on the 16, 2 on the 10 and −4 on the 1: the U(1) that E₆ has beside SO(10). Hypercharge lives inside SO(10), and with it the 16 has exactly the Standard Model’s charges.</p>
  <p>And the outside SU(3), the hexagon of the picture above, counts generations, not colours. With colour inside SO(10) the twelve coloured states of the 16 are the quarks, and the outside triplet labels three copies of the generation. That is how the chapter’s own table in §8.3.4 already reads the coloured spinors, three times 16 plus its mirror. §8.3.1 calls the same SU(3) colour. Both cannot hold, and the charges choose generations.</p>
  <p class="not"><b>What this does not decide.</b> The chapter’s colour in §8.1, SU(3) as the stabiliser of e₇, is a different SU(3), inside G₂. Whether it is the colour of coordinates 5 to 7 is not settled here.</p>
</section>

<section class="story" id="f4">
  <h2>F₄, and colour’s three</h2>
  <p>The chapter puts the matter in F₄ and its 26, but the tree had F₄ only as numbers. It has the 24 Hurwitz units. Take them, and the same units multiplied by 1 + i. Together they are 48 vectors in four dimensions, and they are the roots of F₄: every reflection in one of them carries the set into itself, with whole-number Cartan integers ({{f4_root_system}}). The 24 long roots are the units times 1 + i, the roots of D₄ ({{d4_eq}}); the 24 short ones are the Hurwitz units themselves ({{two_lengths}}).</p>
  <p>The 26 of F₄ has the 24 short roots as its weights, and zero twice. So the matter of §8.2.2 is, weight by weight, the Hurwitz group and two neutral states.</p>
  <p>The short roots fall into three sets of 8: the units ±1, ±i, ±j, ±k, and the half-integer units with an even and with an odd number of minus signs ({{short_triplet}}). For the D₄ = so(8) of the long roots these are its three eight-dimensional representations, the vector and the two spinors. Multiply everything on the left by the Hurwitz unit ω = (1 + i + j + k)/2. It keeps all lengths and angles, it keeps the long roots, and it carries the three 8s round in a cycle ({{f4_triality}}); three times is −1 ({{omega_cube}}). That is the triality of so(8), the outer symmetry that permutes its three 8s.</p>
  <p>The chapter asks whether its order-three colour permutation is this triality. At the level of roots the answer is that the triality is ω, an element of the Hurwitz group modulo its quaternion units, 2T/Q₈ = ℤ₃. The octavians carry 2T on the colour planes and only Q₈ on the matter lines. So the three exists exactly on the colour planes. Press the button.</p>
  <p class="not"><b>Our way of speaking.</b> That this ℤ₃ is the chapter’s colour permutation, and that F₄ is the matter, are the chapter’s identifications. What is proved is the root system and the cycle.</p>
</section>
<div class="fig"><div class="controls"><button class="btn sm" id="om">multiply by ω</button> <button class="btn sm" id="om0">back</button> <span class="muted" id="omv"></span></div>
  <div class="two"><div class="chart"><h4>The 48 roots of F₄</h4><div class="cap">On the plane where F₄’s Coxeter element turns by 30°. Grey: the long roots, D₄. Blue, orange, green: the three 8s of the short roots. The dots move with ω</div><div id="c-f4"></div></div>
  <div class="chart"><h4>Where each 8 goes</h4><div class="cap">After the presses so far</div><div id="c-f4kv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="whole">
  <h2>Every section of the chapter</h2>
  <p><span class="tag t-p">Proved</span> in Lean, on the standard axioms, for what the words in the row say. <span class="tag t-n">Numbers</span> counted exactly, not yet in Lean. <span class="tag t-c">Corrected</span> the chapter’s reading has to change. <span class="tag t-r">Reading</span> an identification. <span class="tag t-o">Not here</span> this page does not touch it.</p>
</section>
<div class="card" style="overflow-x:auto"><table class="n whole"><tr><th>Section</th><th>What it is about</th><th>Where it stands</th></tr>
<tr><td>8.0</td><td>Why SU(3) × SU(2) × U(1)</td><td><span class="tag t-r">Reading</span> The chapter’s question; its own marks of theorem, computation and identification are kept.</td></tr>
<tr><td>8.1.2–8.1.3</td><td>Colour as the stabiliser of an octonion unit; three complex planes</td><td><span class="tag t-p">Proved</span> e(ex) = −x for every unit, the planes it keeps and the frame at e₇ ({{colour_complex_structure}}, {{colour_frame}}). That the stabiliser is SU(3) is ym_gap’s <span class="mono">stab_ell</span>, at the level of the Lie algebra.</td></tr>
<tr><td>8.1.2</td><td>Which unit is time</td><td><span class="tag t-p">Proved</span> The octavians carry a Hurwitz group on exactly the three lines through e₇ ({{hurwitz_lines_meet_at_time}}). <span class="tag t-r">Reading</span> that e₇ is time.</td></tr>
<tr><td>8.1.4</td><td>Triality; the centre appears when the axis is pinned</td><td><span class="tag t-n">Numbers</span> triality 0 on 78 roots, 1 and 2 on 81 each, so E₈ ⊃ (SU(3) × E₆)/ℤ₃. G₂ has no centre: ym_gap’s <span class="mono">noCentreG2</span>.</td></tr>
<tr><td>8.1.4b</td><td>The trace channel and the photon</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>8.1.5</td><td>The FCC shell, 8 + 3 + 1</td><td><span class="tag t-o">Not here</span> The chapter’s own negative result stands: the shell is not the adjoint of SU(3).</td></tr>
<tr><td>8.1.6–8.1.7</td><td>Gell-Mann matrices, Casimirs, 2/3</td><td><span class="tag t-o">Not here</span> Integer facts of SU(3).</td></tr>
<tr><td>8.1.8</td><td>Amplitudes, the metric bundle, Pati–Salam</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>8.1.9</td><td>Confinement cost 144 = 32 + 112</td><td><span class="tag t-p">Proved</span> from every root ({{confinement_split}}). <span class="tag t-n">Numbers</span> for a coloured matter root the split is neutral 32 + coloured 112; neutral roots split 72 + 72.</td></tr>
<tr><td>8.1.10</td><td>Strong CP from inversion</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>8.2.1–8.2.2</td><td>F₄ × G₂ ⊂ E₈; F₄ is matter</td><td><span class="tag t-p">Proved</span> the F₄ root system from the Hurwitz units ({{f4_root_system}}). The branching rule 248 = (52, 1) + (1, 14) + (26, 7) as representations is still open.</td></tr>
<tr><td>8.2.3</td><td>The Borcherds obstruction is 14</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>8.2.4</td><td>The magic square; C₃ as the triality of so(8)</td><td><span class="tag t-p">Proved</span> at the level of roots: ω = (1 + i + j + k)/2 cycles the three 8s and keeps D₄ ({{f4_triality}}). <span class="tag t-r">Reading</span> that this is the colour permutation.</td></tr>
<tr><td>8.3.1</td><td>240 = 72 + 6 + 162</td><td><span class="tag t-n">Numbers</span> with 27 on each weight of the triplet. <span class="tag t-p">Proved</span> the neutral roots are those orthogonal to the colour hexagon ({{neutral_iff_orth}}). <span class="tag t-c">Corrected</span> the outside SU(3) counts generations.</td></tr>
<tr><td>8.3.2</td><td>27 = 11 + 16 at weight three</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>8.3.3</td><td>72/72 is not a duality</td><td><span class="tag t-n">Numbers</span> the swap sends 60 of the 72 out, as the chapter says.</td></tr>
<tr><td>8.3.4</td><td>SO(10), three generations, the colour embedding</td><td><span class="tag t-p">Proved</span> one Standard Model generation in each point of the outside triplet ({{one_generation}}, {{gen16_roots}}); this settles the chapter’s colour-embedding question.</td></tr>
<tr><td>8.3.5</td><td>Interaction tables; an equivalence principle</td><td><span class="tag t-p">Proved</span> one profile for every root ({{row_sum}}); “every row sums to 144” is that. <span class="tag t-n">Numbers</span> the uniform 72 is E₆’s own fourth moment.</td></tr>
<tr><td>8.3.6</td><td>Gram spectra of the sectors</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>8.3.7</td><td>Structure factor; the 7-design; the first anisotropy</td><td><span class="tag t-p">Proved</span> 60, 36, 30 in every root direction, and 39 against 57/2 in degree eight ({{moments_along_a_root}}, {{eighth_differs}}).</td></tr>
<tr><td>8.4</td><td>β₀ = 11</td><td><span class="tag t-o">Not here</span> An integer fact.</td></tr>
<tr><td>8.5.1</td><td>Fano = Kerr = colour</td><td><span class="tag t-p">Proved</span> three lines through every point, four missing it ({{fano_three_four}}). The Kerr side is not touched.</td></tr>
<tr><td>8.5.2</td><td>The partition b = 3 + 4</td><td><span class="tag t-p">Proved</span> the 3 are the Hurwitz lines, the 4 the Q₈ lines ({{hurwitz_lines_meet_at_time}}). <span class="tag t-r">Reading</span> gauge and matter.</td></tr>
<tr><td>8.5.3</td><td>168 non-associative triples</td><td><span class="tag t-p">Proved</span> 42 and 168 ({{assoc_counts}}).</td></tr>
<tr><td>8.5.3b</td><td>The Hamming code</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>8.5.4</td><td>SU(2)<sub>L</sub> and U(1)<sub>Y</sub></td><td><span class="tag t-p">Proved</span> SU(2) is the root e₃ + e₄ with doublets Q<sub>L</sub> and L, and the charges come out right ({{su2L_root}}, {{charges}}). <span class="tag t-c">Corrected</span> the [111] projection is E₆’s extra U(1), not hypercharge.</td></tr>
<tr><td>8.5.5</td><td>The Fano-prime Hecke comparison</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>8.6</td><td>The matter bridge to F₄(26)</td><td><span class="tag t-p">Proved</span> the F₄ the 26 belongs to; its weights are the Hurwitz units and zero twice. The map from the Hecke module is still open.</td></tr>
<tr><td>8.9</td><td>Open problems</td><td>SU(2) × U(1) and C₃ as triality close at the level of roots; F₄ is half way; strong CP and the branching rule are untouched.</td></tr>
</table></div>

<section class="story" id="open-s">
  <h2>What is proved, and what is our way of speaking</h2>
  <p class="not"><b>Proved in Lean.</b> One profile for every E₈ root and 144 = 32 + 112 from each; the moments 60, 36, 30, 39 along a root against 57/2 along an axis; the neutral roots as those orthogonal to the colour hexagon. e(ex) = −x for every octonion unit and the frame at e₇; the octavians’ Hurwitz lines meet only at e₇; 42 and 168 triples. One Standard Model generation with its charges in each point of the outside triplet, the 10 and the 1, and SU(2) as the root e₃ + e₄. The F₄ root system from the Hurwitz units, the three 8s, and ω cycling them.</p>
  <p class="not"><b>Counted in this page.</b> The 240 roots and their sectors, the splits of the 144, the 27 on each point, triality, the moments as the direction turns, the 48 roots of F₄ on their Coxeter plane.</p>
  <p class="not"><b>Our way of speaking.</b> That e₇ is time. That the Hurwitz planes are colour and the Q₈ lines matter. That ω is the chapter’s colour permutation and F₄ the matter.</p>
  <p class="not"><b>Not here.</b> Why these groups have the couplings they have; the masses; strong CP; the branching of E₈ under F₄ × G₂ as representations; the map from the Hecke module to F₄.</p>
  <details class="card"><summary>The theorems on this page</summary><p class="note">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer.</p><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + r'''
// chapter 8 on the E8 roots, the octavians and F4 (scripts/thesis8view.py)
const FANO = __FANO__, PF4 = __PF4__;
const mod = (a, n) => ((a % n) + n) % n, dot = (x, y) => x.reduce((s, t, i) => s + t * y[i], 0);

// ---------- the 240 roots, by the rule of RH.GluedGenus.e8RootsDbl: doubled coordinates all even or all odd, sum ≡ 0 mod 4, ∑ x² = 8 ----------
const E8 = (() => { const R = []; for (let n = 0; n < 6561; n++){ let m = n; const v = []; for (let i = 0; i < 8; i++){ v.push([-2, 0, 2][m % 3]); m = Math.floor(m / 3); } if (dot(v, v) === 8 && mod(v.reduce((a, b) => a + b), 4) === 0) R.push(v); }
  for (let n = 0; n < 256; n++){ const v = []; for (let i = 0; i < 8; i++) v.push(n >> i & 1 ? -1 : 1); if (mod(v.reduce((a, b) => a + b), 4) === 0) R.push(v); } return R; })();
const isNeu = x => x[0] === x[1] && x[1] === x[2], isCol = x => x.slice(3).every(t => t === 0) && x[0] + x[1] + x[2] === 0, sector = x => isNeu(x) ? 'neutral' : isCol(x) ? 'colour' : 'matter';
const A1 = [2, -2, 0, 0, 0, 0, 0, 0], A2 = [0, 2, -2, 0, 0, 0, 0, 0], tri = x => mod(dot(x, A1) / 4 + 2 * dot(x, A2) / 4, 3);

// ---------- the Fano plane ----------
const FP = (() => { const V = {5: [230, 40], 4: [40, 370], 3: [420, 370]}, mid = (a, b) => [(V[a][0] + V[b][0]) / 2, (V[a][1] + V[b][1]) / 2]; return {5: V[5], 4: V[4], 3: V[3], 0: mid(3, 4), 1: mid(3, 5), 2: mid(4, 5), 6: [230, (40 + 370 + 370) / 3]}; })();
let FSEL = 6;
function drawFano(){ const cx = FP[6][0], cy = FP[6][1], r = Math.hypot(FP[0][0] - cx, FP[0][1] - cy); let s = '';
  FANO.lines.forEach((l, k) => { const on = l.includes(FSEL), w = FANO.count[k] === 24 ? 5 : 1.8, col = on ? 'var(--c1)' : 'var(--c0)', op = on ? 1 : .55, tip = `data-tip="line {e${l.map(i => i + 1).join(', e')}}: ${FANO.count[k]} unit octavians"`;
    if (l.includes(0) && l.includes(1) && l.includes(2)) s += `<circle cx="${cx}" cy="${cy}" r="${r.toFixed(1)}" fill="none" stroke="${col}" stroke-width="${w}" stroke-opacity="${op}" ${tip}/>`;
    else { const P = l.map(i => FP[i]).sort((a, b) => a[0] - b[0] || a[1] - b[1]); s += `<line x1="${P[0][0]}" y1="${P[0][1]}" x2="${P[2][0]}" y2="${P[2][1]}" stroke="${col}" stroke-width="${w}" stroke-opacity="${op}" stroke-linecap="round" ${tip}/>`; } });
  for (let i = 0; i < 7; i++){ const [x, y] = FP[i], sel = i === FSEL; s += `<g style="cursor:pointer" data-p="${i}" data-tip="e${i + 1}"><circle cx="${x}" cy="${y}" r="${sel ? 15 : 12}" fill="${sel ? 'var(--c1)' : 'var(--panel)'}" stroke="var(--ink)" stroke-width="1.6"/>${txt(x, y + 4.5, 'e' + (i + 1), `text-anchor="middle" style="fill:${sel ? 'var(--panel)' : 'var(--ink)'};font-weight:600"`)}</g>`; }
  svg('c-fano', 460, 410, 'The Fano plane of the thesis cross product, with the unit octavians on each line', s);
  $('c-fano').querySelectorAll('[data-p]').forEach(g => g.onclick = () => { FSEL = +g.dataset.p; drawFano(); });
  const mine = FANO.lines.map((l, k) => [l, FANO.count[k]]).filter(([l]) => l.includes(FSEL)), thick = mine.filter(([, c]) => c === 24).length;
  kv('c-fanokv', mine.map(([l, c]) => [`{e${l.map(i => i + 1).join(', e')}}`, c === 24 ? '24: a Hurwitz group' : '8: ±1, ±i, ±j, ±k']).concat([['lines with 24 through it', `${thick} of 3`]]));
  $('fsay').textContent = thick === 3 ? 'e7 is the only point on all three Hurwitz lines: the axis the octavians pick.' : `e${FSEL + 1} lies on ${thick} Hurwitz line${thick === 1 ? '' : 's'}. Only e7 lies on all three.`;
  $('fpick').innerHTML = [0, 1, 2, 3, 4, 5, 6].map(i => `<button class="btn sm${i === FSEL ? ' on' : ''}" data-q="${i}">e${i + 1}</button>`).join(' ');
  $('fpick').querySelectorAll('[data-q]').forEach(b => b.onclick = () => { FSEL = +b.dataset.q; drawFano(); });
  $('c-fano').dataset.ok = FANO.lines.every((l, k) => (FANO.count[k] === 24) === l.includes(6)) && [0, 1, 2, 3, 4, 5].every(p => FANO.lines.filter((l, k) => FANO.count[k] === 24 && l.includes(p)).length < 3); }

// ---------- the profile of a root and the split of its 144 ----------
let PR = E8.find(isNeu);
const pick = f => { const c = E8.filter(f); PR = c[Math.floor(Math.random() * c.length)]; drawProf(); };
function drawProf(){ const x = PR, cnt = [2, 1, 0, -1, -2].map(v => E8.filter(y => dot(x, y) / 4 === v).length), W = 460, H = 300, mx = 130, bw = 62, X = i => 50 + i * 78, Y = c => H - 40 - c / mx * (H - 80);
  let s = `<g class="ax"><line x1="40" x2="${W - 10}" y1="${H - 40}" y2="${H - 40}"/></g>`;
  cnt.forEach((c, i) => { s += `<rect x="${X(i)}" y="${Y(c).toFixed(1)}" width="${bw}" height="${(H - 40 - Y(c)).toFixed(1)}" rx="3" fill="var(--c1)" fill-opacity="${i === 2 ? .45 : .85}" data-tip="${c} roots at inner product ${[2, 1, 0, -1, -2][i]}"/>` + txt(X(i) + bw / 2, Y(c) - 7, c, 'text-anchor="middle" style="fill:var(--ink);font-weight:600"') + txt(X(i) + bw / 2, H - 20, num([2, 1, 0, -1, -2][i]), 'text-anchor="middle"'); });
  s += txt(W / 2, H - 4, 'inner product α·β', 'text-anchor="middle"'); svg('c-prof', W, H, 'Inner products from one root', s);
  const f4 = (y) => (dot(x, y) / 4) ** 4, neu = E8.filter(isNeu).reduce((q, y) => q + f4(y), 0), all = E8.reduce((q, y) => q + f4(y), 0), rest = all - neu, H2 = 300, Wd = 400, sc = (Wd - 40) / 144;
  let q = `<rect x="20" y="70" width="${(neu * sc).toFixed(1)}" height="64" fill="var(--c0)" data-tip="from the colour-neutral roots: ${neu}"/><rect x="${(20 + neu * sc).toFixed(1)}" y="70" width="${(rest * sc).toFixed(1)}" height="64" fill="var(--c2)" data-tip="from the other roots: ${rest}"/>`;
  q += txt(20 + neu * sc / 2, 108, neu ? neu : '', 'text-anchor="middle" style="fill:var(--panel);font-weight:600;font-size:16px"') + txt(20 + neu * sc + rest * sc / 2, 108, rest, 'text-anchor="middle" style="fill:var(--panel);font-weight:600;font-size:16px"');
  q += txt(20, 56, `this root is ${sector(x)}; its fourth moment is ${all}`, 'style="fill:var(--ink);font-size:14px"') + txt(20, 160, 'grey: from the 72 neutral roots', '') + txt(20, 178, 'orange: from the other 168', '');
  [['neutral', '72 + 72'], ['matter', '32 + 112'], ['colour', '0 + 144']].forEach(([k, v], i) => { q += txt(20, 216 + 20 * i, `a ${k} root: ${v}`, `style="fill:${sector(x) === k ? 'var(--ink)' : 'var(--muted)'};font-weight:${sector(x) === k ? 600 : 400}"`); });
  svg('c-split', Wd, H2, 'The fourth moment of the chosen root, split by sector', q); $('pkv').textContent = '(' + x.map(t => num(t / 2)).join(', ') + ')';
  $('c-split').dataset.ok = all === 144 && cnt.join() === '1,56,126,56,1' && (sector(x) === 'neutral' ? neu === 72 : sector(x) === 'matter' ? neu === 32 : neu === 0); }
$('pk-n').onclick = () => pick(isNeu); $('pk-m').onclick = () => pick(x => sector(x) === 'matter'); $('pk-c').onclick = () => pick(isCol); $('pk-a').onclick = () => pick(() => true);

// ---------- the roots seen from the colour plane ----------
function drawHex(){ const P = new Map(); E8.forEach(x => { const u = (x[0] - x[1]) / Math.SQRT2, v = (x[0] + x[1] - 2 * x[2]) / Math.sqrt(6), k = u.toFixed(4) + ',' + v.toFixed(4); if (!P.has(k)) P.set(k, {u, v, n: 0, t: tri(x), s: sector(x)}); P.get(k).n++; });
  const W = 460, H = 420, sc = 62, cx = W / 2, cy = H / 2; let s = '';
  for (const p of P.values()) if (p.s === 'colour') s += `<line x1="${cx}" y1="${cy}" x2="${(cx + sc * p.u).toFixed(1)}" y2="${(cy - sc * p.v).toFixed(1)}" stroke="var(--c0)" stroke-opacity=".35" stroke-dasharray="3 4"/>`;
  for (const p of P.values()){ const r = 5 + 3.2 * Math.sqrt(p.n), col = p.t === 0 ? 'var(--c0)' : p.t === 1 ? 'var(--c1)' : 'var(--c2)'; s += `<circle cx="${(cx + sc * p.u).toFixed(1)}" cy="${(cy - sc * p.v).toFixed(1)}" r="${r.toFixed(1)}" fill="${col}" fill-opacity=".85" stroke="var(--panel)" stroke-width="1.5" data-tip="${p.n} root${p.n > 1 ? 's' : ''}, ${p.s}, triality ${p.t}"/>` + txt(cx + sc * p.u, cy - sc * p.v + 4.5, p.n > 1 ? p.n : '', 'text-anchor="middle" style="fill:var(--panel);font-weight:600"'); }
  svg('c-hex', W, H, 'The 240 roots of E8 projected on the plane of the colour hexagon', s);
  const n = f => E8.filter(f).length, t1 = n(x => sector(x) === 'matter' && tri(x) === 1), t2 = n(x => sector(x) === 'matter' && tri(x) === 2);
  kv('c-hexkv', [['roots', E8.length], ['neutral (middle), E₆', n(isNeu)], ['colour (hexagon)', n(isCol)], ['matter (six points)', n(x => sector(x) === 'matter')], ['on each matter point', [...P.values()].filter(p => p.s === 'matter').map(p => p.n).join(', ')], ['triality 1 · 2', `${t1} · ${t2}`], ['neutral split', `${n(x => isNeu(x) && x[0] === 0)} D₅ + ${n(x => isNeu(x) && x[0] !== 0)} spinors`]]);
  $('c-hex').dataset.ok = E8.length === 240 && n(isNeu) === 72 && n(isCol) === 6 && t1 === 81 && t2 === 81 && [...P.values()].filter(p => p.s === 'matter').every(p => p.n === 27); }

// ---------- moments as the direction turns ----------
const MOM = th => { const c = Math.cos(th), s = Math.sin(th); return [2, 4, 6, 8].map(k => E8.reduce((q, x) => q + ((x[0] * c + x[1] * s) / 2) ** k, 0)); };
const MCURVE = (() => { const out = []; for (let d = 0; d <= 90; d++) out.push([d, MOM(d * Math.PI / 180)]); return out; })();
const SPH = [60, 36, 30, 30];   // the round sphere's sums: 240 · (k − 1)!!/(8 · 10 ⋯ (6 + k)) · 2^{k/2}
function drawMom(){ const d = +$('th').value, W = 460, H = 300, X = a => 50 + a / 90 * (W - 70), Y = v => H - 34 - (v - .9) / .45 * (H - 60); $('thv').textContent = d + '°';
  let s = '<g class="ax">' + [.9, 1, 1.1, 1.2, 1.3].map(v => `<line x1="44" x2="${W - 16}" y1="${Y(v).toFixed(1)}" y2="${Y(v).toFixed(1)}"/>` + txt(36, Y(v) + 4, num(v), 'text-anchor="end"')).join('') + '</g>';
  [0, 1, 2, 3].forEach(k => { const col = k === 3 ? 'var(--c2)' : 'var(--c1)'; s += `<path d="${line(MCURVE.map(p => [p[0], p[1][k] / SPH[k]]), X, Y)}" fill="none" stroke="${col}" stroke-width="${k === 3 ? 2.6 : 2.2}"/>`; });
  s += txt(W - 16, Y(1) + 16, 'k = 2, 4, 6: exactly the sphere’s', 'text-anchor="end" style="fill:var(--c1)"') + txt(X(45) + 8, Y(1.3) + 4, 'k = 8', 'style="fill:var(--c2)"');
  s += `<line x1="${X(45)}" x2="${X(45)}" y1="16" y2="${H - 34}" stroke="var(--c0)" stroke-dasharray="3 4"/>` + txt(X(45), 14, 'the root e₀ + e₁', 'text-anchor="middle"') + txt(X(0) + 4, 14, 'the axis e₀', '');
  const m = MOM(d * Math.PI / 180); s += `<line x1="${X(d)}" x2="${X(d)}" y1="20" y2="${H - 34}" stroke="var(--ink)" stroke-opacity=".5"/>` + m.map((v, k) => `<circle cx="${X(d)}" cy="${Y(v / SPH[k]).toFixed(1)}" r="4.5" fill="${k === 3 ? 'var(--c2)' : 'var(--c1)'}"/>`).join('');
  [0, 30, 45, 60, 90].forEach(a => { s += txt(X(a), H - 14, a + '°', 'text-anchor="middle"'); }); svg('c-mom', W, H, 'The sums of (α·u)^k as u turns', s);
  kv('c-momkv', m.map((v, k) => [`k = ${2 * k + 2}`, num(v, 4)]));
  const at0 = MOM(0), at45 = MOM(Math.PI / 4); $('c-mom').dataset.ok = MCURVE.every(p => Math.abs(p[1][0] - 60) < 1e-9 && Math.abs(p[1][1] - 36) < 1e-9 && Math.abs(p[1][2] - 30) < 1e-9) && Math.abs(at0[3] - 28.5) < 1e-9 && Math.abs(at45[3] - 39) < 1e-9; }
$('th').addEventListener('input', drawMom);

// ---------- one generation: 4T3 = x3 + x4, 12Y = 3(x3 − x4) − 2(x5 + x6 + x7), as in Generations.lean ----------
const PERM = [[0, 1, 2], [1, 0, 2], [1, 2, 0]], NAME = {'2,2': 'u_L', '-2,2': 'd_L', '0,-8': 'u^c', '0,4': 'd^c', '2,-6': 'ν', '-2,-6': 'e', '0,12': 'e^c', '0,0': 'ν^c'};
let GEN = 0;
function genRoots(g){ const pm = p => { const o = [0, 0, 0]; PERM[g].forEach((j, i) => { o[j] = p[i]; }); return o; }, has = (pre, rest) => E8.filter(x => x[0] === pre[0] && x[1] === pre[1] && x[2] === pre[2] && rest(x));
  return {s16: has(pm([1, -1, -1]), x => x.slice(3).every(t => Math.abs(t) === 1)), s10: has(pm([2, 0, 0]), () => true), s1: has(pm([0, -2, -2]), () => true)}; }
const t3 = x => x[3] + x[4], hy = x => 3 * (x[3] - x[4]) - 2 * (x[5] + x[6] + x[7]);
function drawGen(){ const G = genRoots(GEN), W = 460, H = 380, X = t => 236 + t * 300, Y = y => 196 - y * 140, show = $('g10').checked; let s = '<g class="ax">' + [-1, -.5, 0, .5, 1].map(y => `<line x1="40" x2="${W - 20}" y1="${Y(y)}" y2="${Y(y)}"/>` + txt(34, Y(y) + 4, num(y), 'text-anchor="end"')).join('') + [-.5, 0, .5].map(t => txt(X(t), H - 8, 'T₃ = ' + num(t), 'text-anchor="middle"')).join('') + '</g>';
  const cells = new Map(), add = (x, kind) => { const k = t3(x) + ',' + hy(x) + ',' + kind; if (!cells.has(k)) cells.set(k, {t: t3(x) / 4, y: hy(x) / 12, kind, xs: []}); cells.get(k).xs.push(x); };
  G.s16.forEach(x => add(x, '16')); if (show){ G.s10.forEach(x => add(x, '10')); G.s1.forEach(x => add(x, '1')); }
  for (const c of cells.values()){ const off = c.kind === '16' ? -16 : 22, cx = X(c.t) + off, cy = Y(c.y), n = c.xs.length, Q = c.t + c.y, nm = c.kind === '16' ? NAME[(c.t * 4) + ',' + (c.y * 12)] : c.kind === '1' ? 'singlet' : Math.abs(c.t) > 0 ? (c.y > 0 ? 'H_u' : 'H_d') : (c.y > 0 ? 'D^c' : 'D');
    const tip = `data-tip="${nm}: T₃ = ${num(c.t)}, Y = ${num(c.y, 3)}, charge ${num(Q, 3)}${n === 3 ? ', three colours' : ''}"`;
    if (n === 3) [0, 1, 2].forEach(j => { const a = -Math.PI / 2 + j * 2 * Math.PI / 3; s += `<circle cx="${(cx + 9 * Math.cos(a)).toFixed(1)}" cy="${(cy + 9 * Math.sin(a)).toFixed(1)}" r="6.5" fill="${c.kind === '16' ? ['var(--c2)', 'var(--c3)', 'var(--c1)'][j] : 'none'}" stroke="${c.kind === '16' ? 'var(--panel)' : 'var(--c0)'}" stroke-width="1.6" ${tip}/>`; });
    else s += `<circle cx="${cx}" cy="${cy}" r="8" fill="${c.kind === '16' ? 'var(--ink)' : 'none'}" stroke="${c.kind === '16' ? 'var(--panel)' : 'var(--c0)'}" stroke-width="1.6" ${tip}/>`;
    const lab = nm.replace(/\^c$/, '<tspan font-size="9" dy="-5">c</tspan>').replace(/_(\w)$/, '<tspan font-size="9" dy="4">$1</tspan>');
    s += c.kind === '16' ? txt(cx - (n === 3 ? 19 : 13), cy + 4, lab, 'text-anchor="end" style="fill:var(--ink)"') : txt(cx + (n === 3 ? 19 : 13), cy + 4, lab, 'style="fill:var(--muted)"'); }
  svg('c-gen', W, H, 'One generation of the Standard Model read off 27 roots of E8', s);
  $('c-gentab').innerHTML = '<table class="n"><tr><th>particle</th><th>root (doubled)</th><th>T₃</th><th>Y</th><th>Q</th></tr>' + G.s16.slice().sort((a, b) => hy(b) - hy(a) || t3(b) - t3(a)).map(x => `<tr><td>${NAME[t3(x) + ',' + hy(x)].replace(/\^c$/, '<sup>c</sup>').replace(/_(\w)$/, '<sub>$1</sub>')}</td><td class="mono">${x.join(' ')}</td><td>${num(t3(x) / 4)}</td><td>${num(hy(x) / 12, 3)}</td><td>${num(t3(x) / 4 + hy(x) / 12, 3)}</td></tr>`).join('') + '</table>';
  [0, 1, 2].forEach(i => $('g' + i).classList.toggle('on', i === GEN));
  const want = {'2,2': 3, '-2,2': 3, '0,-8': 3, '0,4': 3, '2,-6': 1, '-2,-6': 1, '0,12': 1, '0,0': 1}, got = {}; G.s16.forEach(x => { const k = t3(x) + ',' + hy(x); got[k] = (got[k] || 0) + 1; });
  $('c-gen').dataset.ok = G.s16.length === 16 && G.s10.length === 10 && G.s1.length === 1 && Object.keys(want).every(k => got[k] === want[k]); }
[0, 1, 2].forEach(i => $('g' + i).onclick = () => { GEN = i; drawGen(); }); $('g10').addEventListener('change', drawGen);

// ---------- F4: the Hurwitz units and (1 + i) times them; ω = (1 + i + j + k)/2 on the left, dmul as in F4.lean ----------
const dmul = (x, y) => [(x[0] * y[0] - x[1] * y[1] - x[2] * y[2] - x[3] * y[3]) / 2, (x[0] * y[1] + x[1] * y[0] + x[2] * y[3] - x[3] * y[2]) / 2, (x[0] * y[2] - x[1] * y[3] + x[2] * y[0] + x[3] * y[1]) / 2, (x[0] * y[3] + x[1] * y[2] - x[2] * y[1] + x[3] * y[0]) / 2];
const F4R = (() => { const R = []; for (let n = 0; n < 625; n++){ let m = n; const v = []; for (let i = 0; i < 4; i++){ v.push(m % 5 - 2); m = Math.floor(m / 5); } const q = dot(v, v); if ((q === 4 || q === 8) && (v.every(t => Math.abs(t) === 1) || v.every(t => t % 2 === 0))) R.push(v); } return R; })();
const cls = v => dot(v, v) === 8 ? 'd4' : v.every(t => t % 2 === 0) ? 'v' : v.reduce((a, b) => a * b, 1) === 1 ? 's' : 'c', OMG = [1, 1, 1, 1], CCOL = {d4: 'var(--c0)', v: 'var(--c1)', s: 'var(--c2)', c: 'var(--c3)'}, CNAME = {v: '8ᵥ: ±1, ±i, ±j, ±k', s: '8ₛ: even minus signs', c: '8꜀: odd minus signs'};
let OM = 0;
function placeF4(){ const W = 460, H = 440, cx = W / 2, cy = H / 2, sc = 160; $('c-f4').querySelectorAll('g.mv').forEach((g, i) => { let w = F4R[i]; for (let k = 0; k < OM; k++) w = dmul(OMG, w); g.style.transform = `translate(${(cx + sc * dot(PF4[0], w) / 2).toFixed(1)}px,${(cy - sc * dot(PF4[1], w) / 2).toFixed(1)}px)`; }); }
function drawF4(){ const W = 460, H = 440, cx = W / 2, cy = H / 2, sc = 160, P = v => [cx + sc * dot(PF4[0], v) / 2, cy - sc * dot(PF4[1], v) / 2], key = v => v.join(); let s = '';
  [...new Set(F4R.map(v => Math.hypot(dot(PF4[0], v), dot(PF4[1], v)).toFixed(4)))].forEach(r => { s += `<circle cx="${cx}" cy="${cy}" r="${(sc * r / 2).toFixed(1)}" fill="none" stroke="var(--line)"/>`; });
  F4R.forEach(v => { let w = v; for (let i = 0; i < OM; i++) w = dmul(OMG, w); const [x, y] = P(w), c = cls(v), lab = c === 'd4' ? 'a long root (D₄)' : CNAME[c];
    s += `<g class="mv" style="transform:translate(${x.toFixed(1)}px,${y.toFixed(1)}px)"><circle r="${c === 'd4' ? 5 : 7.5}" fill="${CCOL[c]}" fill-opacity="${c === 'd4' ? .55 : .92}" stroke="var(--panel)" stroke-width="1.4" data-tip="(${v.map(t => num(t / 2)).join(', ')}) — ${lab}; after ${OM} press${OM === 1 ? '' : 'es'} at (${w.map(t => num(t / 2)).join(', ')})"/></g>`; });
  svg('c-f4', W, H, 'The 48 roots of F4 on a Coxeter plane, moved by left multiplication by omega', s);
  const S = new Set(F4R.map(key)), img = (c, k) => { const A = F4R.filter(v => cls(v) === c).map(v => { let w = v; for (let i = 0; i < k; i++) w = dmul(OMG, w); return cls(w); }); return [...new Set(A)].join(); };
  kv('c-f4kv', ['v', 's', 'c'].map(c => [CNAME[c].split(':')[0] + ' →', CNAME[img(c, OM)] ? CNAME[img(c, OM)].split(':')[0] : img(c, OM)]).concat([['long roots →', img('d4', OM) === 'd4' ? 'long roots' : img('d4', OM)], ['ω³', 'minus one']]));
  $('omv').textContent = OM ? `ω applied ${OM} time${OM === 1 ? '' : 's'}` : '';
  const cyc = img('v', 1) === 's' && img('s', 1) === 'c' && img('c', 1) === 'v' && img('d4', 1) === 'd4', root = F4R.every(a => F4R.every(b => { const k = 2 * dot(a, b) / dot(b, b); return Number.isInteger(k) && S.has(key(a.map((t, i) => t - k * b[i]))); }));
  $('c-f4').dataset.ok = F4R.length === 48 && cyc && root && F4R.every(v => key(dmul(OMG, dmul(OMG, dmul(OMG, v)))) === key(v.map(t => -t))); }
function stepF4(){ placeF4(); const img = (c, k) => [...new Set(F4R.filter(v => cls(v) === c).map(v => { let w = v; for (let i = 0; i < k; i++) w = dmul(OMG, w); return cls(w); }))].join();
  kv('c-f4kv', ['v', 's', 'c'].map(c => [CNAME[c].split(':')[0] + ' →', CNAME[img(c, OM)] ? CNAME[img(c, OM)].split(':')[0] : img(c, OM)]).concat([['long roots →', img('d4', OM) === 'd4' ? 'long roots' : img('d4', OM)], ['ω³', 'minus one']])); $('omv').textContent = OM ? `ω applied ${OM} time${OM === 1 ? '' : 's'}` : ''; }
$('om').onclick = () => { OM++; stepF4(); }; $('om0').onclick = () => { OM = 0; stepF4(); };

drawFano(); drawProf(); drawHex(); drawMom(); drawGen(); drawF4();
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { drawFano(); drawProf(); drawHex(); drawMom(); drawGen(); drawF4(); });
'''


def main():
    need(OCT_DEF, 'def mul (x y : Oct R) : Oct R')
    need('Definitions/Def_U64_Designs.lean', 'def InE8Dbl (x : Fin 8 → ℤ) : Prop := (∀ i, x i % 2 = x 0 % 2) ∧ (∑ i, x i) % 4 = 0',
         'InE8Dbl x ∧ ∑ i, x i ^ 2 = 8')
    need(W + D + 'Generations.lean', 'def t3 (y : Fin 5 → ℤ) : ℤ := y 0 + y 1', 'def hyp (y : Fin 5 → ℤ) : ℤ := 3 * (y 0 - y 1) - 2 * (y 2 + y 3 + y 4)')
    need(W + D + 'F4.lean', '(x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3) / 2', 'def omg : Fin 4 → ℤ := ![1, 1, 1, 1]')
    script = SCRIPT.replace('__FANO__', json.dumps(fano())).replace('__PF4__', json.dumps(coxeter_plane()))
    N.build('thesis8', 'The gauge group from the cell (thesis chapter 8)', CITED, BODY, script,
            [('colour', 'Colour'), ('time', 'The axis'), ('profile', 'One profile'), ('centre', 'The centre'), ('round', 'Round to six'), ('gen', 'One generation'),
             ('hyper', 'Hypercharge'), ('f4', 'F₄ and triality'), ('whole', 'Every section'), ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
