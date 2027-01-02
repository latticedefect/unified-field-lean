#!/usr/bin/env python3
"""scripts/unfoldbenchview.py — write dag/viewer/unfoldbench.html, the workbench of dag/viewer/unfold.html (until 30 December 2026 it was that page; the story is now
scripts/unfoldview.py, and every instrument is kept here as it was): the derived pieces only (Tom 2026-11-18: "I just don't think its done geometrically
and mathetmically I think you're just showing me what you think I want to see", "Yes, derived only", "no the swap is part of the motiion of
th ejittbug", "and e8 the roots should follow it", "and the swp of the roots of the e series", "no it goes by [sevens] if you look at the e8
diagrams and sheet swaps", "and where is my torus").

Each panel is one construction computed in the browser from its definition. Where a picture needs a choice (a projection, an embedding),
the panel says which.
  0. The doubling (Tom 2026-11-19: "do you not see the other e8 pages its doubling", "doing the wick swap and doubling everytime", "HOW THE FUCK
     IS D - 0 dimenison zero not a pixel"; 2026-12-27, chosen over the version that turned E₈ at every D): a point at 0, then 1, 2, 4, 8, 16, 32, each
     shape only in its own dimension. L₂ₙ = {(u, w) : u, w ∈ Lₙ, u − w ∈ J Lₙ} with J² = 2: the flipped shape stays, a copy swings a quarter turn
     into the new directions, the unflipped one opens out to 45°. 2, 4, 24, 240, 4320, 146880 shortest vectors, each tested on the page against the
     tree's own lattices (RH.CodeDescent.lam, RH.PlaneJoins.bw16, RH.BW32Clifford.bwD); the step is RH.DoublingLadder.doubling_ladder. The film's words (explainer II.2, V.5) are used for the step.
  1. The jitterbug's full turn: x = cos t + sin t/√3, y = 2 sin t/√3 runs once round x² − xy + y² = 1 (the Eisenstein norm). The motion is
     rigid at every t, passes the 6 units (cuboctahedron, octahedron), and crosses between the two roots y± of y² − xy + (x² − 1) = 0 where
     they meet (t = 30°, 210°). The swap (x, y) ↦ (x, x − y) is t ↦ 60° − t.
  2. The swap of roots in three quadratics: the jitterbug's (y), the E-series fold rung's (r² − (D/2) r + (D − 1)/4, roots ½ and
     (D − 1)/2, RH.FoldOrbits.rungRefl_axes, rungM_eq_eisL), and E₈'s golden one (λ² + λ − 1, roots 1/φ, −φ, swapped by sigma).
  3. E₈: the Coxeter element W, its exponents in the two golden sheets (parExp, perpExp; ×7 swaps them, RH.SheetSwap.seven_swaps_exps),
     the ring pictures in the planes of exponents 1 and 7, W stepping the roots (12° and 84°), and each W-orbit as a (1, 7) curve on a torus.
     Then E₈ seen from some of its dimensions (Tom 2026-12-29: "see if relativistic dimensios make sense.. the projection is he relative difference in
     the dimensions", "Yes, prove them", "Yes, draw it"): each root as a length kept and a length hidden, its velocity, the mean and the spread
     (RH.DimensionVelocity, Vendor/Whole/Dec29/DimensionVelocity/), computed in scripts/dimvel.js from the definitions.
     From E₈ to E₁₀ (Tom 2026-12-29: "Mahler measure / Lehmer's 1933 question, smallest Salem number; start from TriangleStar's E10 Coxeter
     element"): the roots of the Coxeter polynomials Eₙ against the unit circle and their Mahler measures (RH.LehmerMahler,
     Vendor/Whole/Dec29/LehmerMahler/), computed in scripts/salem.js from (x − 1)Eₙ = x^(n−2)(x³ − x − 1) + x³ + x² − 1.
  4. The spheres S¹, S², S³, S⁷ with their kissing points and Hopf fibres.
  5. The Cayley–Dickson units of C, H, O.
  6. The record's Ricci flow on a Brandt level (Definitions/Def_RH_Tower_FillM8.lean through scripts/cuspview.py).
  7. Drums and walls (Tom 2026-12-29: "or windows drums walls to transmit", "Prove the 36"): the 144 pair patterns of the cuboctahedron's twelve contacts
     in ten kinds, the 36 pinned at the walls, the 7 standing waves among them (RH.DrumWalls, Vendor/Whole/Dec29/DrumWalls/DrumWalls.lean), computed in
     scripts/drumwalls.js from the definitions.
Statuses on the Lean card come from dag/routes.jsonl (sealed) and dag/intake_graph.jsonl (intake). Standard library only."""
import json, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import receiptlib as RL  # noqa: E402

P = RL.P
D_MOTION = 'intake/raw/plans_2026-11-18/d_motion'
RICCI = f'{D_MOTION}/scratch/ricci_levels.json'
NAMES = ['Thermo47.eunits_card', 'Thermo47.D3_min_eq_cuboct', 'Thermo47.octahedron_card', 'RH.FoldOrbits.rungRefl_axes',
         'RH.FoldOrbits.threeAxes_merge_iff', 'RH.EisensteinPoint.rungM_eq_eisL', 'RH.KerrComplexTime.foldKerr_horizons',
         'RH.SheetSwap.exps_disjoint', 'RH.SheetSwap.exps_are_units', 'RH.SheetSwap.seven_swaps_exps', 'RH.SheetSwap.sheets_goldE8',
         'RH.Connect.E8Fold.golden_split', 'RH.Connect.E8Fold.two_shells', 'RH.Connect.E8Fold.c5_roots_orbits', 'RH.Connect.E8Fold.c6_roots_orbits',
         'RH.Connect.E8Fold.c10_roots_orbits', 'RH.Connect.E8Fold.c15_roots_orbits', 'RH.HopfE8.e8_roots_eq', 'RH.HopfE8.fibres_spec',
         'RH.Connect.Octavians.product_on_lines', 'RH.Thesis.RicciBrandt167.ricci_flow_gap_167',
         'RH.PlaneJoins.coxSub_orderOf', 'RH.PlaneJoins.coxAff_infinite_order', 'RH.PlaneJoins.coxStar_charpoly', 'RH.LehmerMahler.lehmer_factor',
         'RH.LehmerMahler.mahler_lehmer', 'RH.LehmerMahler.lehmerNumber_bounds', 'RH.LehmerMahler.lehmer_roots', 'RH.LehmerMahler.coxStar_mahler',
         'RH.LehmerMahler.En_lehmer', 'RH.LehmerMahler.lehmer_sharp', 'RH.DimensionVelocity.mean_eight_le', 'RH.DimensionVelocity.e8Shell_isDesign_eleven_iff',
         'RH.DimensionVelocity.lehmerTau_iff_no_design']


def main():
    cwd = os.getcwd()
    os.chdir(RL.ROOT)
    import cuspview  # noqa: E402
    L, bad, _ = cuspview.levels()
    os.chdir(cwd)
    R = {r['q']: r for r in json.load(open(P(*RICCI.split('/')), encoding='utf-8'))['levels']}
    blob = {'levels': [{'q': l['q'], 'n': l['n'], 'B': l['B'], 'm': l['m'], 'lam1': R[l['q']]['lam1'] if l['q'] in R else None} for l in L]}
    card = '<div class="card leancard">' + ''.join(f'<div class="ctx">{RL.stmt(n)}</div>' for n in NAMES) + '</div>'
    body = f'''
<style>
.cv3{{display:block;width:100%;height:auto;background:var(--panel);border:1px solid var(--line);border-radius:10px;cursor:grab;touch-action:none}}
.kv{{display:grid;grid-template-columns:auto 1fr;gap:2px 12px;font-size:13px}}
.kv span{{color:var(--muted)}}
.kv b{{font-family:var(--mono);font-weight:600}}
.leancard .ctx{{margin:5px 0}}
table.cd{{border-collapse:collapse;font:12px var(--mono);margin:6px 0}}
table.cd td,table.cd th{{border:1px solid var(--line);padding:2px 6px;text-align:center}}
table.cd th{{color:var(--muted);font-weight:600}}
.grid3q{{display:grid;grid-template-columns:repeat(auto-fit,minmax(260px,1fr));gap:12px}}
.onegrid{{display:grid;grid-template-columns:2fr 1fr;gap:12px;align-items:start}}
.ostrip{{display:grid;grid-template-columns:repeat(7,1fr);gap:8px;margin:10px 0}}
.ostrip button{{display:flex;flex-direction:column;align-items:center;gap:1px;padding:6px 4px;min-width:0}}
.ostrip canvas{{width:100%;max-width:92px;height:auto}}
.ostrip span{{font-size:12px;opacity:.75}}
@media (max-width:620px){{.ostrip{{grid-template-columns:repeat(4,1fr)}}}}
@media (max-width:820px){{.onegrid{{grid-template-columns:1fr}}}}
#dv-s{{--dvk:#2a5bd7;--dvh:#c2410c}}
@media (prefers-color-scheme:dark){{:root:not([data-theme="light"]) #dv-s{{--dvk:#5f8df5;--dvh:#e8743f}}}}
:root[data-theme="dark"] #dv-s{{--dvk:#5f8df5;--dvh:#e8743f}}
#dv-s .btns{{display:flex;flex-wrap:wrap;gap:6px}}
#dv-s .legend i{{border-radius:50%}}
#dv-s .kv b{{overflow-wrap:anywhere}}
#lehmer-s .kv b{{overflow-wrap:anywhere}}
.not{{border-left:3px solid var(--open);padding:2px 0 2px 12px;max-width:900px;margin:10px 0}}
</style>
<section id="intro-s">
  <h2>Only what is derived</h2>
  <p class="lede">The first section builds the shapes by doubling, from a point to dimension 32. The panels after it are the pieces, each computed
  here from its definition. Where a picture needs a choice (a projection to the screen, or how a torus sits in space) the panel says which.
  Links are made only where they are equalities. The jitterbug's two roots at the icosahedron are E₈'s golden pair. Its swap from icosahedron
  to great icosahedron is E₈'s sheet swap on a vertex figure. Both are σ: √5 ↦ −√5. The earlier staged animation, and the readings it
  carried, are listed in
  <span class="mono">{D_MOTION}/NOTES.md</span>.</p>
</section>
<section id="one-s">
  <h2>The doubling: from a point to dimension 32</h2>
  <p class="lede">Start with a point. Each step adds one bit and doubles the dimension: 1, 2, 4, 8, 16, 32. Every shape is drawn only in its own
  dimension, as the shortest arrows of its lattice. One move makes each shape from the one before, a flip and then a quarter turn.</p>
  <p class="lede"><b>The flip.</b> J takes a pair of coordinates (a, b) to (a + b, a − b): copy across, and change one sign. Done twice it only
  doubles, J² = 2, so it is a reflection grown by √2, and the shape goes back and forth between two positions.
  <b>The quarter turn.</b> The <span style="color:#3b6fe0">flipped shape stays</span> in the old directions, and a
  <span style="color:#f58231">copy of it swings</span> a quarter turn into the new ones. Halfway between, at 45°, the
  <span style="color:#2f9e44">unflipped shape opens out</span>: each old arrow u meets the 2n arrows w that differ from it by the flipped lattice.
  Nothing else is as short. From dimension 2 on, k arrows in dimension n become k + k + 2n·k in dimension 2n.</p>
  <div class="controls"><div class="ctl"><label for="oD">dimension <b id="oDv"></b></label><input id="oD" type="range" min="0" max="6" step="0.002" value="4"></div>
    <button class="btn" id="oprev" type="button">◀ step</button><button class="btn" id="oplay" type="button">Play 0 → 32</button><button class="btn" id="onext" type="button">step ▶</button></div>
  <div class="ostrip" id="ostrip"></div>
  <div class="onegrid"><div class="chart"><canvas class="cv3" id="o8"></canvas></div><div class="card" id="ofacts"></div></div>
  <p class="lede" style="font-size:13px">The film tells the same step in <a href="film.html#2-2">A code is a stencil</a> and comes back down it, 240, 24, 4, 2, in
  <a href="film.html#5-5">Codes inside E eight</a>. In symbols L₂ₙ = {{(u, w) : u, w ∈ Lₙ, u − w ∈ J Lₙ}}, the Barnes–Wall construction. That
  each step gives the tree's next lattice, from ℤ² to dimension 32, is one theorem in Lean (<a href="../../Vendor/Whole/Dec27/DoublingLadder/Ladder.lean">doubling_ladder</a>), with
  the flip, the counts, the list of the shortest arrows (<a href="../../Vendor/Whole/Dec27/DoublingLadder/Shells.lean">dbl_shell</a>) and each arrow's 2n partners, a full frame at right
  angles. This page makes the same arrows and tests every one against the tree's definitions. No theorem links J to the flip of the hole's
  horizons. 24 is not a doubling, so the Leech lattice is not on this
  ladder. Choices in the picture: the plane it is seen in (24-fold from dimension 8 on; drag for a third direction), the size on screen, and the path between
  two dimensions, which is a true rotation of the larger space but only its two ends are lattices.</p>
</section>
<section id="jit-s">
  <h2>1. The jitterbug's full turn, and its two roots</h2>
  <p class="lede">Twelve points (0, ±x, ±y) and their cyclic shifts. The 8 triangles (0, e₂x, e₃y), (e₁y, 0, e₃x), (e₁x, e₂y, 0) have sides
  √(2(x² − xy + y²)), rigid with sides √2 exactly on the curve x² − xy + y² = 1 (the Eisenstein norm, RH.Lattice.ThermoPacking.enorm).
  With x = cos t + sin t/√3, y = 2 sin t/√3 the curve is run once round, so the motion is rigid for every t. It passes the 6 integer points
  (Thermo47.eunits_card): the cuboctahedron at t = 60° and 240° (D₃'s minimal vectors) and the octahedron at 0°, 120°, 180°, 300° (Z³'s first
  shell). Fuller's jitterbug is the arc from 60° to 120°. Over each x the curve gives the two roots y± of y² − xy + (x² − 1) = 0. The motion
  crosses from one root to the other where they meet, at t = 30° and 210° (4 − 3x² = 0). The swap (x, y) ↦ (x, x − y) exchanges the roots;
  on the turn it is t ↦ 60° − t. With tetrahedral symmetry the whole jitterbug comes from the corner P of one triangle, and it is rigid with every
  joint shut exactly when P lies on both cylinders of radius √(2/3) around (1, 1, 1) and (1, −1, −1). They meet in two ellipses: the twist
  above, and P = (cos u, sin u/√3, −sin u/√3), which passes the doubled tetrahedron (u = 60°) and four doubled faces of the octahedron
  (u = 0°). The two ellipses meet where every triangle passes through the centre (twist 150° and 330°). Choose the other ellipse there to
  go on to the tetrahedron. No other tetrahedrally symmetric rigid motion exists, so nothing symmetric goes below the tetrahedron.</p>
  <div class="grid2"><div class="chart"><canvas class="cv3" id="j3"></canvas>
      <div class="controls" style="margin:8px 0 0"><div class="ctl"><label for="jt">t = <b id="jtv"></b></label><input id="jt" type="range" min="0" max="360" step="0.05" value="60"></div>
        <div class="ctl"><label for="jbr">ellipse</label><select id="jbr" class="btn"><option value="twist">the twist, x² − xy + y² = 1</option><option value="tet">the tetrahedral one, p² + 3s² = 1</option></select></div>
        <button class="btn" id="jplay" type="button">Turn</button><button class="btn" id="jsw" type="button">Show the swap partner</button></div>
      <div class="controls" id="jstops" style="margin:4px 0 0"></div></div>
    <div class="chart"><h4>The curve and its two roots</h4><div id="jcurve"></div><div class="card" id="jfacts" style="margin:8px 0 0"></div></div></div>
</section>
<section id="quad-s">
  <h2>2. The swap of the roots, three times</h2>
  <p class="lede">Three quadratics, each with two roots whose sum is fixed, so each root goes to the other by the same reflection. The
  jitterbug's at the current x of panel 1. The fold rung's, whose roots are the two axes ½ and (D − 1)/2 of the Eisenstein L-function of
  the E-series (RH.EisensteinPoint.rungM_eq_eisL; RH.FoldOrbits.rungRefl_axes; they meet only at D = 2, threeAxes_merge_iff; they are the
  Kerr horizons r₋ and r₊, foldKerr_horizons). And E₈'s golden one, whose roots are the eigenvalues of the two sheets (panel 3).</p>
  <div class="controls"><div class="ctl"><label for="qd">D = <b id="qdv"></b></label><input id="qd" type="range" min="1" max="36" step="0.01" value="8"></div></div>
  <div class="grid3q" id="quads"></div>
</section>
<section id="e8-s">
  <h2>3. E₈: the two sheets, the swap by sevens, and the torus</h2>
  <p class="lede">W is a Coxeter element of the 240 roots (the product of the 8 simple reflections for a generic direction). It has order 30,
  and its eigenvalues are e^(2πik/30) for the exponents k = 1, 7, 11, 13, 17, 19, 23, 29. G = W⁶ + W²⁴ has eigenvalues 1/φ and −φ (golden_split).
  The exponents with G = 1/φ are parExp = {{1, 11, 19, 29}} and those with −φ are perpExp = {{7, 13, 17, 23}} (exps_disjoint, exps_are_units).
  Multiplication by 7 mod 30 sends each set onto the other (seven_swaps_exps): the sheet swap goes by sevens. On the plane of exponent 1
  (the Coxeter plane) W turns by 12°; on the plane of exponent 7 it turns by 84°. Each root's W-orbit, read in both planes at once, lies on
  a torus and winds (1, 7).</p>
  <div class="controls"><div class="ctl"><label for="wk">steps of W: k = <b id="wkv"></b></label><input id="wk" type="range" min="0" max="30" step="0.01" value="0"></div>
    <button class="btn" id="wfollow" type="button">Follow the jitterbug's turn</button>
    <div class="ctl"><label for="wring">orbit on the torus</label><select id="wring" class="btn"><option value="all">all 8 rings</option></select></div></div>
  <div class="grid2"><div class="chart"><h4>Plane of exponent 1 (sheet 1/φ)</h4><div id="e8u"></div></div><div class="chart"><h4>Plane of exponent 7 (sheet −φ)</h4><div id="e8w"></div></div></div>
  <div class="grid2"><div class="chart"><h4>The torus: angle in plane 1 around, angle in plane 7 through</h4><canvas class="cv3" id="tor"></canvas></div><div class="card" id="e8facts"></div></div>
</section>
<section id="lehmer-s">
  <h2>From E₈ to E₁₀: the turn becomes a stretch</h2>
  <p class="lede">The E-series diagram has arms of 1, 2 and n − 4 nodes. Multiply its n reflections and you get its Coxeter element; call its characteristic polynomial
  Eₙ. Then (x − 1)Eₙ(x) = x<sup>n−2</sup>(x³ − x − 1) + x³ + x² − 1 for every n (<a href="../../Vendor/Whole/Dec29/LehmerMahler/Family.lean">En_mul</a>). Up to E₈ every root is a root of unity and the element turns:
  for E₈ it is the W of order 30 above, and E₈(x) is the cyclotomic Φ₃₀ (En_two, coxSub_orderOf). E₉ is the affine diagram. Its roots are still on the circle, with 1 counted
  twice, but the element no longer turns. It shears, and has infinite order (coxAff_infinite_order). E₁₀ is the star T(2, 3, 7), the first whose form is Lorentzian
  (star_lorentzian). Its Coxeter element has Lehmer's polynomial as characteristic polynomial (coxStar_charpoly, in <a href="../../Vendor/Whole/Dec24/PlaneJoins/TriangleStar.lean">TriangleStar</a>).
  Eight of its roots are on the circle and two are off it, λ and 1/λ (<a href="../../Vendor/Whole/Dec29/LehmerMahler/Salem.lean">lehmer_roots</a>): it stretches one direction by λ and shrinks another by as much.</p>
  <p class="lede">The Mahler measure of a polynomial is the product of max(1, |x|) over its roots: how much it stretches in all. It is 1 exactly for products of cyclotomic
  polynomials (Kronecker). Lehmer's polynomial splits into five quadratics x² − yx + 1, one for each root y of y⁵ + y⁴ − 5y³ − 5y² + 4y + 3, and only one of those
  roots is outside (−2, 2) (lehmer_factor). So M(E₁₀) = λ with 1.17628 &lt; λ &lt; 1.17629 (mahler_lehmer, lehmerNumber_bounds, coxStar_mahler), and λ is also the spectral radius of the
  Coxeter element. Along the family, no Eₙ from E₁₀ on has a smaller measure (<a href="../../Vendor/Whole/Dec29/LehmerMahler/Family.lean">En_lehmer</a>), because each has a real root between λ and 2.</p>
  <p class="not"><b>Lehmer's question is not answered here.</b> In 1933 Lehmer asked whether any integer polynomial has Mahler measure strictly between 1 and λ. That is the named
  statement LehmerConjecture, and it is not proved. What is proved: λ is attained, by E₁₀; the Eₙ family respects the bound; and no bound for all polynomials can exceed λ (lehmer_sharp).
  McMullen (2002) proved that λ is the least spectral radius above 1 of a Coxeter element in any Coxeter group. That theorem is not in the tree.</p>
  <div class="controls"><div class="ctl"><label for="lmn">the diagram Eₙ: n = <b id="lmnv"></b></label><input id="lmn" type="range" min="3" max="30" step="1" value="10"></div>
    <div class="btns" style="display:flex;flex-wrap:wrap;gap:6px"><button class="btn" data-lm="8" type="button">E₈: turns</button><button class="btn" data-lm="9" type="button">E₉: shears</button><button class="btn" data-lm="10" type="button">E₁₀: stretches</button></div></div>
  <div class="grid2"><div class="chart"><h4>The roots of Eₙ and the unit circle</h4><div class="note" id="lmrcap" style="margin:2px 0 6px"></div><div id="lmroots"></div>
      <div class="legend"><span><i style="background:var(--accent)"></i>on the circle</span><span><i style="background:var(--open)"></i>off it: λₙ and 1/λₙ</span></div></div>
    <div class="chart"><h4>The Mahler measure along the family</h4><div class="note" style="margin:2px 0 6px">1 up to E₉; λ at E₁₀; then rising. Every value computed here; only E₁₀ and the bound by λ are proved</div><div id="lmmeas"></div>
      <div class="card" id="lmfacts" style="margin:10px 0 0"></div></div></div>
  <p class="note">The roots are found in your browser from the coefficients, so for n ≠ 10 the picture is a computation, not a theorem. The measures rise towards
  the real root of x³ = x + 1, 1.3247…, where (x − 1)Eₙ(x)/x<sup>n−2</sup> tends for |x| &gt; 1; that limit is not proved here.</p>
</section>
<section id="dv-s">
  <h2>E₈ seen from some of its dimensions</h2>
  <p class="lede">Look at the 240 roots along some of their eight dimensions and lose the others. Every root keeps part of its length and hides the rest.
  Call (kept − hidden) / whole, in length², its <b>velocity</b>: +1 when nothing is hidden, −1 when nothing is kept.</p>
  <p class="lede">The mean velocity is the relative difference of the dimensions, (A − B)/(A + B) for A kept and B hidden
  (<a href="../../Vendor/Whole/Dec29/DimensionVelocity/Spread.lean">mean_velocity</a>), and the variance is (1 − v²)·2/(n + 2) (spread). Turn the view: the roots move, and the mean and the
  spread stay where they are. With four dimensions kept, the typical speed is 1/√5 from every side, and its rapidity is log φ
  (<a href="../../Vendor/Whole/Dec29/DimensionVelocity/Shells.lean">e8_half</a>). In the golden fold every root has exactly that speed (golden_velocity). In the triality projection none has:
  24 are at ±1 and 216 at ±⅓ (triality_velocity, triality_counts). Six signed colours against two signed times give ½, the same as three
  dimensions against one (colour_time).</p>
  <div class="controls"><div class="ctl"><label for="dvset">vectors</label><select id="dvset" class="btn"><option value="e8" selected>240 roots of E₈, n = 8</option><option value="hur">24 Hurwitz units, n = 4</option><option value="hex">hexagon, n = 2</option><option value="cub">±eᵢ of ℤ⁴, where it fails</option></select></div>
    <div class="ctl"><label for="dvk">dimensions kept: <b id="dvkv"></b></label><input id="dvk" type="range" min="1" max="7" step="1" value="4"></div></div>
  <div class="controls btns"><button class="btn" data-dv="golden" type="button">Golden fold</button><button class="btn" data-dv="tri" type="button">Triality</button><button class="btn" data-dv="col" type="button">Six colours</button><button class="btn" data-dv="axes" type="button">Coordinate axes</button><button class="btn" data-dv="rnd" type="button">A view at random</button><button class="btn" id="dvplay" type="button">Keep turning</button></div>
  <div class="grid2"><div class="chart"><h4>What each one keeps, and what it hides</h4><div id="dvarc"></div>
      <div class="legend"><span><i style="background:var(--dvk)"></i>mostly kept</span><span><i style="background:var(--dvh)"></i>mostly hidden</span><span><i style="background:var(--muted)"></i>half and half</span></div></div>
    <div class="chart"><h4>How many at each velocity</h4><div id="dvhist"></div></div></div>
  <div class="card" id="dvfacts"></div>
  <details class="wr"><summary>The velocities as a table</summary><div class="tbl"><table id="dvtab"></table></div></details>
  <div id="dvshellbox">
  <h3 style="font-size:16px;margin:22px 0 4px">Shell by shell: the first number a view can change is Ramanujan's τ</h3>
  <p class="lede">The mean and the spread are fixed by the dimensions. The fourth power of the velocity is the first statistic a view can change. On
  the shell of E₈ of norm 2n its mean differs from the round value by τ(n)/(n⁴σ₃(n)) times the difference on the roots, for every view at once
  (<a href="../../Vendor/Whole/Dec29/DimensionVelocity/Ramanujan.lean">mean_departure</a>): −1/6 on the second shell and 1/9 on the third (ratio_two_three). τ(n) is Ramanujan's, the coefficients of
  Δ; σ₃(n) counts the shell, 240σ₃(n) vectors. The ratio is multiplicative (ratio_mul) and tends to zero (ratio_tendsto, from Hecke's bound), so the far shells
  look round from every side. At a prime p it is the decay per step of a Hecke step of degree p³ + 1, Δ's eigenvalue, divided by p⁴, over E₄'s. Ramanujan's conjecture
  for τ says exactly that every view of the shell p is round to within that step's time dilation (ramanujan_iff_view). Deligne proved the conjecture, and
  the bound is now proved here at every prime, in two halves that wait only on one Lean environment: <a href="tau.html">the τ page</a>. Turn the view: the bars move, and their ratios do not.</p>
  <p class="lede">The sixth power is the next freedom, and it has two parts. On the shell of norm 2n its mean differs from round by
  τ(n)/(n⁴σ₃(n)) · X + a(n)/(n⁶σ₃(n)) · Y, two numbers per view (<a href="../../Vendor/Whole/Dec29/DimensionVelocity/Sixth.lean">mean_six</a>). a(n) are the
  coefficients of ΔE₄, the one cusp form of weight 16: 1, 216, −3348 (aQ_values), and a(n) = Σ τ(i)·|S_(n−i)|, Ramanujan's τ against E₈'s own shell counts, ΔE₄ =
  Δ·θ_E₈ (aQ_conv). Behind it, every sum of degree 12 over every shell is round plus n²τ(n) plus a(n) (classVal12_closedC). Below the chart the page fits X and Y
  on the first two shells and predicts the third.</p>
  <p class="lede">Every one of these departures is small, and how small is Deligne's bound. Δ, ΔE₄, ΔE₆ and ΔE₈ each span their weight, so each is a Hecke eigenform, and on the
  shell of norm 2n the departure of the fourth, sixth and eighth powers is at most d(n)/n<sup>3/2</sup> times a constant of the view, d(n) the number of divisors of n
  (<a href="../../Vendor/Whole/Dec29/DimensionVelocity/DeligneMoments.lean">mean_departure_le</a>, mean_six_le, mean_eight_le). And the first freedom decides the next three: the shell is a
  spherical 8-design exactly when τ(n) = 0, and then it is an 11-design (<a href="../../Vendor/Whole/Dec29/DimensionVelocity/LehmerDesigns.lean">e8Shell_isDesign_eleven_iff</a>). Lehmer's τ conjecture,
  τ(p) ≠ 0 at every prime, says that no prime shell of E₈ is a spherical 8-design (lehmerTau_iff_no_design). It is not proved, and it holds at every prime below 3.96 × 10¹⁴.
  It is a different question from Lehmer's question on the Mahler measure above.</p>
  <div class="chart" style="max-width:640px"><div id="dvshell"></div><p class="note" id="dvshellnote"></p>
    <div class="legend"><span><i style="background:var(--dvk)"></i>above round</span><span><i style="background:var(--dvh)"></i>below round</span><span><i class="ln" style="color:var(--ink)"></i>τ(n)/(n⁴σ₃(n)) × the roots' bar</span></div></div>
  </div>
  <h3 style="font-size:16px;margin:22px 0 4px">Half kept: a unit only in dimensions 2, 4 and 8</h3>
  <p class="lede">With half of n dimensions kept the typical speed is √(2/(n + 2)). Its Doppler factor (1 + v)/(1 − v) and the inverse of that factor add up to
  2 + 8/n (<a href="../../Vendor/Whole/Dec29/DimensionVelocity/Rungs.lean">doppler_add_inv</a>). For even n that is a whole number only at 2, 4 and 8, and there the factor is a unit: (1 + √2)²,
  2 + √3 and φ² (typical_unit). On the doubling ladder above, the units stop at E₈ (ladder_unit).</p>
  <div class="chart" style="max-width:640px"><div id="dvunit"></div></div>
  <p class="note">This velocity is between dimensions. It is not a motion in space-time, and a boost does not change how many dimensions there are. The spread needs vectors that
  are spread like a sphere up to fourth powers, as the roots, the 24 units and the hexagon are; choose ±eᵢ to see it fail (cubic_velocity). Why the three
  numbers are also those of ℤ², D₄ and E₈ is not proved: the theorem says only that 8/n is whole. The eighth power of the velocity has four parts, τ, ΔE₄, ΔE₆ and ΔE₈ (<a href="../../Vendor/Whole/Dec29/DimensionVelocity/Eighth.lean">velocity_eight</a>); that is proved, and not drawn here.</p>
</section>
<section id="sph-s">
  <h2>4. The spheres and their kissing points</h2>
  <p class="lede">The most points one radius apart on each unit sphere, and the Hopf fibrations they carry. S¹: the 6 Eisenstein units.
  S²: the 12 cuboctahedron vertices. S³: the 24 Hurwitz units, a group. S⁷: the 240 roots of E₈ as pairs of Hurwitz quaternions (a, b) of
  total norm 2 (intake HopfE8.e8_roots_eq). Hopf maps: z ↦ z², q ↦ q i q̄, (a, b) ↦ (N(a) − N(b), 2ab̄) (HopfE8.fibres_spec).</p>
  <div class="controls"><div class="ctl"><label for="ssel">sphere</label><select id="ssel" class="btn"><option value="1">S¹</option><option value="2">S²</option><option value="3" selected>S³</option><option value="7">S⁷</option></select></div>
    <button class="btn on" id="sfib" type="button">Hopf fibres</button></div>
  <div class="grid2"><div class="chart"><canvas class="cv3" id="s3d"></canvas></div><div class="card" id="sfacts"></div></div>
</section>
<section id="cd-s">
  <h2>5. The units of C, H and O</h2>
  <p class="lede">Doubling, (a, b)(c, d) = (ac − d̄b, da + bc̄), builds C, H, O from the reals. With basis e_a for a in F₂^m, the product of two
  basis units is ± the unit at a ⊕ b. So the imaginary units are the nonzero vectors of F₂^m: 1 for C, 3 for H, 7 for O. In O the units on a
  line {{a, b, a ⊕ b}} span, with 1, a copy of H (RH.Connect.Octavians.product_on_lines).</p>
  <div class="controls"><div class="ctl"><label for="cdm">algebra</label><select id="cdm" class="btn"><option value="1">C</option><option value="2">H</option><option value="3" selected>O</option></select></div></div>
  <div class="grid2"><div class="chart"><div id="cdtab"></div></div><div class="chart"><h4>The lines {{a, b, a ⊕ b}}</h4><div id="fano"></div><div class="card" id="cdfacts" style="margin:8px 0 0"></div></div></div>
</section>
<section id="flow-s">
  <h2>6. The Ricci flow on a Brandt level</h2>
  <p class="lede">The record's flow is x ↦ x − dt·H x with H = (3I − B)D: B is T₂ on the level's supersingular classes and D = diag(w) holds
  the Eichler weights (RH.Thesis.RicciClip). It fixes the photon 1/w and shrinks every other direction. Lean proves the rate 3 − 2√2 at level
  167 (ricci_flow_gap_167). Here H is built from the level's Lean data, its eigenvalues are computed (Jacobi), and the flow is run from a
  fixed start; the distance to the photon line is drawn against the bound (1 − dt(3 − 2√2))^N |x|.</p>
  <div class="controls"><div class="ctl"><label for="flev">level q</label><select id="flev" class="btn"></select></div></div>
  <div class="grid2"><div class="chart"><h4>The spectrum of H</h4><div id="fspec"></div></div><div class="chart"><h4>Distance to the photon line</h4><div id="fdist"></div></div></div>
  <div class="card" id="ffacts"></div>
</section>
<section id="dw-s">
  <h2>7. Drums and walls: 144 pairs, 36 pinned, 7 standing</h2>
  <p class="lede"><b>In the derivation of α.</b> The count 144 − 7 = 137 and the standing waves at the walls are steps of 1/α = 137.0359991494… (<a href="../../Vendor/Whole/Jan01/OneLagrangian/Between.lean">light_between</a>, <a href="runaway.html">chapter 6</a>). Before that, Tom, 29 December 2026: &quot;I don't know i don't think we know what the fuck we are doing here and all the alpah work should be marked speculative explortoryr&quot;. Every theorem named in this panel is proved
  in Lean, as mathematics about the cube's turns, the close packing and the level-167 network. What it is taken to mean for a force is
  a guess, not a result.</p>
  <p class="lede">At the cuboctahedron, the jitterbug's resting cell, a ripple comes in at one of the twelve contacts and goes out at one: 12 × 12 = 144 ways, the
  same 144 that Frobenius at 11 counts in the icosians (<a href="../../Vendor/Whole/Dec29/DrumWalls/DrumWalls.lean">frobenius_pairs</a>). Going back out where it came in
  is bouncing off the wall; going out at the opposite contact is going straight through. A pattern is <b>pinned</b> when it is zero on both.
  The cube's 48 moves sort the patterns into ten kinds, with dimensions 5, 3, 2, 2, 16, 8, 27, 21, 30, 30 (<a href="../../Vendor/Whole/Dec29/DrumWalls/DrumWalls.lean">finrank_kinds</a>),
  and every pattern is the sum of its ten parts (parts_sum). Five kinds are pinned in every one of their patterns (pinned_kinds): 3 + 2 + 2 + 8 + 21 = 36
  dimensions (thirty_six). Each of the other five has patterns that reach the wall (reach_kinds).</p>
  <p class="lede">Being pinned does not single out seven. What does is a whole kind that is pinned <b>and one-fold</b>: a one-fold kind is exactly the patterns that every move sends to
  themselves or to minus themselves (standing_iff), and the three signed ones are 3 + 2 + 2 = 7 of the 36 (seven_standing), the seven of
  <span class="mono">ringing_seven</span>. The other 29 pinned dimensions are carried into each other by the moves; they keep the nodes at the walls and not their other nodes: none of them is a standing wave of any sign (not_standing); the
  five standing dimensions without a sign belong to a kind that reaches the wall. Pattern by pattern the count is ten: three of those five are zero at both walls too.
  Proved in Lean, 132 theorems with the next three paragraphs', standard axioms, and 10 for the light and mass split below. Below, everything is computed in your browser from the same definitions: the moves, the characters, the dimensions by
  the trace, the walls by the sums of the characters of the moves from one contact to another.</p>
  <p class="lede"><b>Why nodes block, and what they do not explain.</b> The coupling is the exchange with the neighbours (Tom's rule of 13 December,
  <span class="mono">RH.ExchangeCoupling</span>), and a cell exchanges through its twelve contacts, its windows. Take any rule that reads off a pattern what each window
  hands on, linear and the same at every window up to the cube's moves. Every such rule reads zero on every pinned pattern
  (<a href="../../Vendor/Whole/Dec29/DrumWalls/NodesBlock.lean">nodes_block</a>), so a standing wave pinned at the walls carries no share of the coupling (standing_blocked).
  But neither do the 29 pinned dimensions that are not standing waves: by nodes, 36 dimensions carry no share and 108 do (nodes_count), not 137. The seven of 144 − 7
  is not the nodes' seven. The patterns that every turn of the cube leaves in place, the turns the two shears make, are 5 + 2 = 7: the five with no sign and the two
  handed ones (turns_fix_seven, turns_fix_dim). If light is the turning, those are the seven that take no part in it, and the five without a sign belong to a kind that reaches the walls (turns_fix_reach); two of its five dimensions do.
  That is the seven of the note of 12 September 2026, not the seven of <span class="mono">ringing_seven</span>.</p>
  <p class="lede"><b>The billiard's shears turn the cell, and the geometry changes.</b> Read modulo 4, a matrix of determinant one permutes the six points of the line
  over ℤ/4, and those are the cube's six faces, so every matrix of the billiard turns the cube, products to products (<a href="../../Vendor/Whole/Dec29/DrumWalls/ShearTurns.lean">turnOf_mul</a>),
  and every one of the 24 turns is a product of the two shears (onto_turns). The shear (1 1; 0 1) is the quarter turn about x, (1 0; 1 1) the quarter turn about y
  (shears_turn). Each shear carries the jitterbug's cell at the stage t onto the cell at the stage 1/t, t times larger, contact to contact (shear_flips): the icosahedron
  at φ to the icosahedron at 1/φ. A cycle of the billiard comes back to its own stage when its linking number with the trefoil is even, and goes to 1/t when it is odd
  (cycle_parity, cycle_stage). Only the cuboctahedron, t = 1, is its own reciprocal: there the shears are the cube's 24 turns, the patterns both leave in place are
  the seven of the paragraph above (shears_fix_seven, shears_fix_dim), and every cycle leaves them in place (cycle_fixes).</p>
  <p class="lede"><b>Up the shells.</b> The shears turn the whole close packing and keep every cuboctahedron, so every shell (<a href="../../Vendor/Whole/Dec29/DrumWalls/ShellShears.lean">shell_move</a>, for the shells 0 to 3):
  the shells of 12, 42 and 92 sites, and the 13, 55 and 147 sites within one, two and three steps (shells_count, the tree's origin_shells). On the shells they leave 1, 3 and
  5 patterns in place, and on their pairs 7, 76 and 355 (shells_fixed); on the sites within one, two and three steps 2, 5 and 10 (balls_fixed). So they move
  147 − 10 = 137 patterns on the 147 sites, and 144 − 7 = 137 on the 144 pairs of contacts, and these are the same motion: for every turn of the cube the sites it keeps
  among the 147 are the pairs of contacts it keeps, plus three (nodes_are_pairs), so the five kinds of the turns have 10, 5, 24, 51, 57 dimensions on the sites and
  7, 5, 24, 51, 57 on the pairs (same_kinds, moved_137). That is the origin document's 147 nodes, 10 forbidden and 137 windows, with 147 = 144 + 3 and 10 = 7 + 3, out of
  the shears; the three extra are three still patterns, and the split of the 10 is 1 + 1 + 3 + 5 by shell, not the document's 7 blocked and 3 colour modes. It needs the
  turns alone: the move through the centre keeps one site and no pair. Further out nothing is 137.</p>
  <div class="chart" style="max-width:640px"><h4>Up the shells: computed here from the cuboctahedra and the 24 turns</h4><div id="dwshells"></div></div>
  <p class="lede"><b>Light and mass in the 0.036.</b> The tree's equation at level 167, 1/α = 137 + 1/240 + Σ λ/(β − λ) over the fifteen values of B₂(167), splits by
  value. Exactly one value is the photon's, 3 (<a href="../../Vendor/Whole/Dec29/LightMass/LightMass.lean">photon_unique</a>, from the uniqueness of the vacuum at 167); the other
  fourteen are the mass modes, each under Ramanujan's bound 2√2, with 1, 41, 7, 197 closed walks of one to four steps (mass_modes, mass_traces). So
  1/α = 137 + 3/(β − 3) + (the mass modes' term) + 1/240 (split, coupling_split), and at the coupling the photon hands on 0.0223820, the mass modes 0.009483 to 0.009484,
  the vacuum 0.0041667 (shares). It misses the measured value: to meet it with the photon's share and the 1/240 kept, the mass modes' share would have to be 3.35·10⁻⁵
  smaller, switched on 99.64 % to 99.66 % of the time (measured_needs). That factor would be a duty cycle on matter; nothing here derives it.</p>
  <div class="chart" style="max-width:640px"><h4>Light and mass: computed here from B₂(167) itself</h4><div id="dwlight"></div></div>
  <div class="controls"><div class="ctl"><label for="dwk">kind</label><select id="dwk" class="btn"></select></div>
    <div class="ctl"><label for="dwb">ripple out at</label><select id="dwb" class="btn"></select></div></div>
  <div class="grid2"><div class="chart"><h4>The pattern of that kind made from one ripple, read from the contact it came in at</h4><div id="dwpic"></div></div>
    <div class="chart"><div class="card" id="dwfacts"></div><h4 style="margin-top:10px">The ten kinds</h4><div id="dwtab"></div></div></div>
  <div class="chart" style="max-width:420px"><h4>144 squares, one for each dimension: <span style="color:var(--open)">pinned and standing</span>,
    <span style="color:var(--live)">pinned, carried by the moves</span>, <span style="color:var(--accent)">standing, in the kind that reaches the wall</span>, the rest grey</h4><div id="dwgrid"></div></div>
</section>
<section id="lean-s">
  <h2>The record</h2>
  <p class="lede">The statements the panels stand on.</p>
  {card}
</section>
'''
    footer = ('Generated by <span class="mono">scripts/unfoldbenchview.py</span> with <span class="mono">scripts/unfoldbenchview.js</span>, <span class="mono">scripts/dimvel.js</span>, <span class="mono">scripts/salem.js</span> and <span class="mono">scripts/drumwalls.js</span>. Brandt levels: '
              '<span class="mono">Definitions/Def_RH_Tower_FillM8.lean</span> through <span class="mono">scripts/cuspview.py</span>. Everything else is computed '
              'in the browser from its definition. Statuses: <span class="mono">dag/routes.jsonl</span> and <span class="mono">dag/intake_graph.jsonl</span>.')
    out = RL.page('unfoldbench.html', 'The workbench of E₈', [('one-s', 'The doubling'), ('jit-s', 'Jitterbug'), ('quad-s', 'Swaps'), ('e8-s', 'E₈ and torus'), ('lehmer-s', 'E₈ to E₁₀'), ('dv-s', 'E₈ from some dimensions'),
                                                                             ('sph-s', 'Spheres'), ('cd-s', 'C H O'), ('flow-s', 'Flow'), ('dw-s', 'Drums (exploratory)'), ('lean-s', 'Record')],
                  body, footer, blob, '\n'.join(open(P('scripts', j), encoding='utf-8').read() for j in ('unfoldbenchview.js', 'dimvel.js', 'salem.js', 'drumwalls.js')))
    with open(P('dag', 'viewer', 'unfoldbench.html'), 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'unfoldbench.html: {len(blob["levels"])} Brandt levels (rejected {len(bad)}), {len(NAMES)} statements; {len(out) // 1024} KB')


if __name__ == '__main__':
    main()
    import viewer_nav  # the one Pages menu, on this page as on the others
    viewer_nav.main()
