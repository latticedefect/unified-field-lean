#!/usr/bin/env python3
"""scripts/fluxview.py — write dag/viewer/flux.html: what a flux through a ring of the gravity lattice costs, and the golden ladder as its windings.

Tom 2026-12-30: "do you have ea viewer for this a page". The Lean behind it is Vendor/Whole/Dec30/ShannonGravity (joins 559, 563, 568, 571, 576):
- RingFlux: flux_cost, twist_unwinds, flip_cost, half_loop_cost, every_rung, floor_or_unit, half_is_unit;
- RingQuantum: the quantum ring with a flux, quantum_floor, quantum_cost, quantum_gap, quantum_unit;
- RingAllFluxes: the ring over all fluxes, half_mirrors, nothing_kept, collapse, wave_keeps_flux, turns_rare, chain_ratio;
- RingNeighbours: each spring at the nearest image of its neighbour, nearest_is_flat, no_barrier, no_trap, near_gap;
- RingHold: the hand and the names of the three axes hold the turns together, neither alone; turns_fit;
- LatticeStiffness, StiffnessFlux: one point moved, the flux of the twist, the spin;
- StateCount, ShannonGravity, StiffLattice: the count of states and the bounded gap, cited where the page places the result.

The page computes in the browser: the ring relaxing with its flux (each point to the middle of its neighbours, which lowers the energy), the floors of all fluxes by trace,
and the rungs. The frame and the axiom check are scripts/notepage.py; the axioms come from dag/viewer/flux.axioms.out (`--axioms`). Run from the repo root with /usr/bin/python3."""
import notepage as N

SG = 'Dec30/ShannonGravity/'
RF = SG + 'RingFlux'
CITED = [
    (RF, ['flux_cost', 'cost_ge', 'exists_geodesic', 'twist_cost', 'twist_cost_le', 'twist_unwinds', 'flip_cost', 'flip_cost_golden', 'golden_loop_cost', 'half_smul', 'half_sq', 'chi_half', 'half_moves',
          'half_moves_top', 'half_loop_cost', 'every_rung', 'rung_107', 'cosh_keep', 'cosh_turn', 'floor_or_unit', 'cost_or_unit', 'half_is_unit']),
    (SG + 'RingQuantum', ['ham_isSelfAdjoint', 'ringH_isSelfAdjoint', 'ringH_core', 'energy_ge', 'ground_over', 'quantum_floor', 'ringH_floor', 'quantum_cost', 'quantum_rung', 'quantum_gap', 'quantum_unit']),
    (SG + 'RingAllFluxes', ['half_mirrors', 'turnAt_smul', 'wave_keeps_flux', 'ringT_isSelfAdjoint', 'ringT_core', 'hop_out', 'nothing_kept', 'mirror_reverses', 'one_mirror', 'change_free', 'collapse', 'turn_down', 'flat_end', 'chain_ratio', 'turns_bound', 'groundT_le', 'groundT_over', 'turns_rare']),
    (SG + 'RingNeighbours', ['orb_isLeast', 'nearest_is_flat', 'off_walls_flat', 'wound_loses', 'slide_lt', 'no_barrier', 'no_trap', 'nearH_isSelfAdjoint', 'nearE_le', 'nearE_over', 'near_gap']),
    (SG + 'RingHold', ['names_mir_zero', 'half_line', 'hand_fails', 'names_fail', 'both_free', 'both_move', 'turns_held', 'turns_fit', 'fit_107']),
    ('Dec24/GravityLaw/RelabelDistance', ['dist_swap_lt_iff', 'coupling_fold']),
    (SG + 'StiffnessFlux', ['twist_flux', 'flux_conserved', 'horizon_flux', 'stiffness_from_flux']),
    (SG + 'LatticeStiffness', ['shear_stiffness', 'proper_shear']),
    (SG + 'StiffLattice', ['gap_bounded']),
    (SG + 'StateCount', ['cardy_count', 'area_eq_levels']),
    (SG + 'ShannonGravity', ['area_ne_log']),
    ('Dec24/GravityLaw/UnfoldedLattice', ['exists_unfold', 'couplingLink_gauge']),
]

BODY = N.STORY + r'''
<style>table.whole td,table.whole th{text-align:left!important;font-family:inherit;vertical-align:top;line-height:1.5} table.whole td:first-child{min-width:210px}
.tag{display:inline-block;font-size:12px;font-weight:600;padding:1px 7px;border-radius:9px;margin-right:6px;white-space:nowrap} .t-p{background:color-mix(in srgb,#2e9e6b 22%,transparent)} .t-o{border:1px solid var(--line)}
.big{font-size:21px;text-align:center;margin:18px 0;font-family:var(--mono)} .big sup{line-height:0}
#c-ring svg{max-width:560px;margin:0 auto} .meter{height:12px;border-radius:6px;background:var(--line);position:relative;margin:12px 0 4px;overflow:hidden} .meter i{position:absolute;left:0;top:0;bottom:0;background:var(--s1)}</style>
<section class="story" id="ask">
  <h2>The question</h2>
  <p>Take a ring of points of space, each with its own shape, tied to its neighbours by springs. Go once around the ring. You may come back to the shape you left, or to that shape moved: sheared, flipped, turned over. What it is moved by is the <b>flux</b> through the ring.</p>
  <p>If nothing has moved, the ring can be laid flat and costs nothing. How much does it cost if something has?</p>
  <p class="big">d(p, g·p)² / N</p>
  <p>That is the whole law. N is the number of springs, p the shape where the ring is held, and d(p, g·p) how far the flux g moves that shape. It is exact at every size of flux ({{flux_cost}}).</p>
  <p>Three things follow:</p>
  <ul>
    <li>A plain twist can be let go of. The ring changes shape until the twist costs as little as you like.</li>
    <li>Some fluxes cannot be let go of. The cheapest of them costs (2 log φ)²/N, and nothing lies between that and zero.</li>
    <li>That cheapest one is the <b>half loop</b>. Wound r times it costs what the area ratio of the golden black hole of rung r says. The golden ladder counts its turns.</li>
  </ul>
  <p class="not"><b>What this is not.</b> The flux is put through the ring by hand. Nothing here says why a hole should carry one, and nothing picks out one rung. If the marks that hold the turns have to match all the way round, 107 is <a href="#hold">ruled out</a>.</p>
</section>

<section class="story" id="ring">
  <h2>Load the ring and let it go</h2>
  <p>The disc is the space of shapes. Its thin lines are the walls of the table of shapes: every small triangle is the same shape up to relabelling. The dots are the points of the ring, cut open at one place and laid out, so the last open dot is the first one moved by the flux.</p>
  <p>Pick a flux and press <b>Shake</b>. The ring settles by moving each point to the middle of its two neighbours.</p>
</section>
<div class="fig"><div class="controls"><span class="muted">the flux:</span> <span id="fpick"></span> <label class="muted">springs N <input type="range" id="nsl" min="3" max="20" value="8"> <b id="nval">8</b></label> <button class="btn sm" id="shake">Shake</button> <button class="btn sm" id="free">Let the neighbours decide</button></div>
  <div class="two"><div class="chart"><h4>The ring in the space of shapes</h4><div class="cap">The disc is the half-plane with ½ + i√5/2 at its centre and the cusp at the top. Heavy line: the golden line. Faint dots: the ring going around again</div><div id="c-ring"></div></div>
  <div class="chart"><h4 id="ringhead">What it costs</h4><div class="cap">Computed in the page as the ring settles</div><div id="c-ringkv" class="kv" style="margin-top:14px"></div><div class="meter"><i id="mbar"></i></div><div class="cap" id="mcap"></div><div id="c-trace" style="margin-top:12px"></div><p id="ringsay" style="font-size:14.5px;margin:10px 0 0"></p></div></div></div>

<section class="story">
  <p>With a twist the ring drifts up to the cusp, where a whole turn of twist moves the shape by almost nothing ({{twist_cost}}, {{twist_unwinds}}). With the half loop it comes down onto the golden line and stops. It can slide along that line for ever, and no shape of the ring does better ({{half_loop_cost}}).</p>
  <p>All that is with the links held. Press <b>Let the neighbours decide</b> and each spring takes hold of the nearest image of its neighbour instead. The turns are gone at once, and the ring falls to nothing. <a href="#neighbours">Why</a>.</p>
</section>

<section class="story" id="unit">
  <h2>The half loop is the unit</h2>
  <p>The half loop is the matrix (1, 1; 1, 0). It exchanges the two cycles of the torus and then twists once: z ↦ 1 + 1/z̄ ({{half_smul}}). Each turn of it has the sign −1, so the table comes back turned over ({{chi_half}}).</p>
  <p>Every flux is a matrix of whole numbers, so its trace t is a whole number, and the trace sets the least distance d the flux moves any shape:</p>
  <ul>
    <li>if it turns the table over, cosh d ≥ 1 + t²/2 ({{cosh_turn}});</li>
    <li>if it keeps its side, cosh d ≥ 1 + (t² − 4)/2 ({{cosh_keep}}).</li>
  </ul>
  <p>The least whole number that is not zero is 1. For a flux that turns the table over it gives cosh d = 3/2, which is d = 2 log φ. That is where the golden ratio comes from here: x − 1/x = 1 is its equation. All the fluxes with smaller traces can be let go of ({{floor_or_unit}}, {{cost_or_unit}}). So the least positive floor of any flux is the half loop's ({{half_is_unit}}).</p>
</section>
<div class="fig"><div class="chart"><h4>The least distance of every flux, by its trace</h4><div class="cap">Across: the least distance d a flux moves a shape. Upper row: fluxes that turn the table over; lower row: fluxes that keep its side. Filled: the turns of the half loop, r = 1, 2, 3, …</div><div id="c-gap"></div></div>
  <div class="cap2" id="gapsay"></div></div>

<section class="story" id="ladder">
  <h2>The golden ladder is a winding</h2>
  <p>A spinning black hole has two horizons, and the flip z ↦ −1/z exchanges them. Put the flip through the ring as a flux and hold one point at the outer horizon: it costs (log(A₊/A₋))²/N, the logarithm of the ratio of the two areas, squared ({{flip_cost}}).</p>
  <p>At the golden hole of rung r that logarithm is 2r log φ ({{flip_cost_golden}}). The half loop wound r times costs the same, at the least over every shape of the ring ({{every_rung}}). So the rung number is a number of turns.</p>
</section>
<div class="fig"><div class="controls"><label class="muted">the rung r <input type="range" id="rsl" min="1" max="120" value="6" style="width:260px"> <b id="rval">6</b></label> <span id="rpick"></span></div>
  <div class="two"><div class="chart"><h4>The two horizons, r turns apart</h4><div class="cap">Across: log of the height in the half-plane. The inner horizon is at −r log φ and the outer at +r log φ; each wave between them is one turn of the half loop</div><div id="c-lad"></div></div>
  <div class="chart"><h4>The cost of r turns</h4><div class="cap">Energy times N, (2r log φ)²: the square of the number of turns</div><div id="c-par"></div><div id="c-ladkv" class="kv" style="margin-top:10px"></div></div></div></div>
<section class="story">
  <p>At rung 107 the logarithm is 214 log φ ({{rung_107}}). The 214 is twice the number of turns, because each turn moves the shape by 2 log φ. It is one value of r among all of them.</p>
</section>

<section class="story" id="quantum">
  <h2>The quantum ring</h2>
  <p>So far only the springs had energy. Now let the points move as quantum particles in the space of shapes. The Hamiltonian is the kinetic energy of every point plus ε times the energy of the springs with their links ({{ringH_core}}), and it is self-adjoint, so the ring has a quantum theory ({{ringH_isSelfAdjoint}}).</p>
  <p>With r turns of the half loop the lowest energy is at least</p>
  <p class="big">N/4 + ε (2r log φ)² / N</p>
  <p>The first part is the least a point can have from moving in this space, ¼ each. The second is the floor of the springs ({{quantum_floor}}, {{energy_ge}}). It is the right rate: divided by ε, the lowest energy tends to (2r log φ)²/N as the springs get stiff ({{quantum_cost}}), which is the hole's area ratio again ({{quantum_rung}}).</p>
  <p>So rings with different numbers of turns move apart in energy without bound as the springs stiffen ({{quantum_gap}}). In the ring without a flux, with its points kept in the table, the first gap stays bounded however stiff the springs ({{gap_bounded}}). For any flux at all there are again two cases: its energy over ε goes to zero, or it is at least the half loop's floor ({{quantum_unit}}).</p>
</section>
<div class="fig"><div class="two"><div class="chart"><h4>The lowest quantum energy over the strength of the springs</h4><div class="cap">A ring of one point, solved in the page. Across: ε, from 1 to 100,000, on a log scale. Dashed: the floors (2r log φ)²</div><div id="c-q"></div></div>
  <div class="chart"><h4>At the stiffest springs drawn</h4><div class="cap">Computed in the page</div><div id="c-qkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="change">
  <h2>Turns appear and vanish</h2>
  <p>Can a ring lose a turn? The table of shapes has three walls, and each is a mirror. One turn of the half loop is each of the three mirrors exactly once ({{half_mirrors}}). So a single turn can come off in three steps ({{turn_down}}). That is the slow way.</p>
  <p><b>One mirror takes them all.</b> The golden line meets the wall x = ½ head-on. That mirror runs the winding backwards: a turn, the mirror and a turn make the mirror alone ({{mirror_reverses}}). So put it into the link of a ring with r turns, any r, and what is left is a flux that some shape brings to zero ({{one_mirror}}). A ring at its cheapest can have its first point on that very wall, and there the springs do not feel the mirror at all ({{change_free}}). The whole chain goes from r turns to flat in one change ({{collapse}}).</p>
  <p>A gravitational wave does not do it. The shapes of a ring that ripple are a gravitational wave, squeeze and twist being its two polarisations. A wave moves them continuously and a flux can only jump, so the wave carries the turns along and leaves their number alone ({{wave_keeps_flux}}).</p>
  <p>So the change is put in as a term of its own: at a price κ the link may gain or lose a mirror, the one at the place where its point sits. All the fluxes then make one quantum system with one Hamiltonian ({{ringT_core}}, {{ringT_isSelfAdjoint}}). In it nothing keeps a turn: from any set of fluxes the change leads out, unless it is all of them ({{hop_out}}, {{nothing_kept}}).</p>
  <p>What turns do have is a cost. In a state of energy E the probability of a flux that moves every shape by d is at most (E − N/4)·N/(ε d²) ({{turns_bound}}). So with stiff springs turns are rare in the low states ({{turns_rare}}).</p>
  <p>So the chain has two ends and one step between them. At r turns the outer area is φ<sup>2r</sup> times the inner ({{chain_ratio}}): φ<sup>214</sup> at 107 turns, and 1 at the foot, where the hole is at full spin and its two horizons are one ({{flat_end}}).</p>
  <p class="not"><b>By hand.</b> The price κ of a change is put in, not derived. The collapse says that the change is allowed, costs the springs nothing and leaves a least energy of zero; it does not follow the ring in time. No theorem says that a hole in nature sits at 107 turns or comes down to the foot.</p>
</section>
<div class="fig"><div class="controls"><label class="muted">turns r <input type="range" id="csl" min="1" max="107" value="8" style="width:220px"> <b id="cval">8</b></label> <span id="cpick"></span></div>
  <div class="two"><div class="chart"><h4>What one mirror leaves</h4><div class="cap">Across: the turns before. Up: the least distance the flux moves a shape, counted in turns. Gold: before. Orange: after the mirror x = ½. Hollow: after one of the other two</div><div id="c-ch"></div></div>
  <div class="chart"><h4>Before and after</h4><div class="cap">Computed in the page with whole-number matrices</div><div id="c-chkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="neighbours">
  <h2>The neighbours flip the mirror</h2>
  <p>What could flip a mirror without a price put in by hand? The point next door. When a wall lies between a point and its neighbour, the mirror image of the neighbour is nearer than the neighbour itself, and only then ({{dist_swap_lt_iff}}). So let every spring take hold of the nearest image. Its energy is then the least over all links ({{orb_isLeast}}), and there is no κ.</p>
  <p>Then there are no turns. For every ring there are nearest links whose flux is 1 ({{nearest_is_flat}}), and if no point is on a wall, all nearest links are like that ({{off_walls_flat}}). A ring that holds any other flux has a spring with a nearer image to take ({{wound_loses}}).</p>
  <p>Nothing stops it on the way down. From every ring a path leads to energy zero along which the energy only falls ({{no_barrier}}), and there is no place to get stuck: the only rings that no small motion can lower are those of energy zero ({{no_trap}}). As a quantum ring it has a Hamiltonian of its own ({{nearH_isSelfAdjoint}}), and holding even one turn costs more than letting the neighbours decide, without bound as the springs stiffen ({{near_gap}}).</p>
  <p>So a turn is in the links, not in the shapes. The tree's own lattice, with every point kept in the table, is of this kind ({{coupling_fold}}): it never had turns. For turns to last, something has to hold the links. Only then can a hole's area ratio φ<sup>2r</sup> be read as a number of turns.</p>
</section>

<section class="story" id="hold">
  <h2>What holds the turns</h2>
  <p>If the shapes were all a point had, no turn would last. So give each point marks, and let a spring take only the images of its neighbour that respect them. Two marks are already in the tree's gravity: the <b>hand</b> of the torus, which every mirror reverses, and the <b>names of the three axes</b>, which Einstein's own walls keep and the other mirrors exchange.</p>
  <p>A ring at its cheapest sits on the golden line. The marks hold it if no change they allow is free there. The picture shows, at each place on that line, the least any allowed change moves the shape. Where a curve touches zero, a change is free and the turns are lost.</p>
</section>
<div class="fig"><div class="controls"><span class="muted">each point carries:</span> <span id="hpick"></span></div>
  <div class="two"><div class="chart"><h4>The least move of an allowed change, along the golden line</h4><div class="cap">Across: two turns of the golden line. Dashed: arcosh(13/5) = 1.609, the least with both marks</div><div id="c-hold"></div></div>
  <div class="chart"><h4>Does it hold?</h4><div class="cap">Computed in the page from the matrices with entries up to 6</div><div id="c-holdkv" class="kv" style="margin-top:14px"></div></div></div></div>
<section class="story">
  <p><b>The hand alone fails.</b> The golden line runs through the corner i, the square torus. A quarter turn of the torus is free there. It keeps the hand, and it undoes all the turns ({{hand_fails}}). <b>The names alone fail.</b> At the same corner a wall that keeps the names is free ({{names_fail}}).</p>
  <p><b>Together they hold.</b> The quarter turn exchanges two axes and the wall reverses the hand, so a point that knows both can use neither. A change that respects both marks is free nowhere at all ({{both_free}}), and on the golden line it moves every shape by at least 1.609 ({{both_move}}). With two springs or more to a turn the golden ring is then a true resting place, at the full cost of its turns, though every spring is still free to take the nearest image the marks allow ({{turns_held}}).</p>
  <p class="not"><b>And 107 does not fit.</b> One turn reverses the hand and moves the three axes round by one. If the marks have to match all the way round the ring, the number of turns must be a multiple of 6 ({{turns_fit}}). A ring with 107 turns comes back with its hand reversed ({{fit_107}}). The nearest that fit are 102 and 108. That a point of space carries these marks is an assumption, not a theorem.</p>
</section>

<section class="story" id="spin">
  <h2>The spin is a flux too</h2>
  <p>The twist also has a current. At each point of space it is the stiffness of the spring times the rate of the twist ({{twist_flux}}), and Einstein's equation for the twist says that this current is conserved ({{flux_conserved}}). Its total through the horizon of a rotating hole is 8J, eight times the spin ({{horizon_flux}}).</p>
  <p>The stiffness against a twist at the height y is 1/y² for each spring ({{shear_stiffness}}). Read at the outer horizon's point, against the stiffness to a stretch, it is (πΦ/A₊)²: the flux per area, squared ({{stiffness_from_flux}}). The ratio comes from counting whole twists; in proper length the lattice is equally stiff both ways ({{proper_shear}}).</p>
</section>

<section class="story" id="lean">
  <h2>The statement in Lean</h2>
  <p>The flux is the product of the links around the ring. The links are the tree's own (<span class="mono">UnfoldedLattice.couplingLink</span>): links whose product is 1 come from a ring that can be laid flat ({{exists_unfold}}), and relabelling the points does not change the energy ({{couplingLink_gauge}}).</p>
</section>
<div class="card"><pre class="lean">__COUPLING__</pre><pre class="lean">__FLUX__</pre><pre class="lean">__ENERGIES__</pre><pre class="lean">__COST__</pre><pre class="lean">__HALF__</pre><pre class="lean">__RUNG__</pre><pre class="lean">__UNIT__</pre></div>
<section class="story">
  <p>The proof of the law is short. Laid out, the ring is a path of N steps from p to g·p, so its steps add up to at least d(p, g·p), and the sum of their squares is least when they are equal ({{cost_ge}}). Any two shapes are joined by a shortest path, which can be cut into N equal steps ({{exists_geodesic}}). For the ladder, twice r half loops are r golden loops ({{half_sq}}), and the triangle inequality halves the bound ({{half_moves}}); the shape ½ + i√5/2 reaches it ({{half_moves_top}}).</p>
</section>

<section class="story" id="opens">
  <h2>What it opens, and what it does not</h2>
  <p>It is true, and it does not unlock everything. This is where each piece stands. <span class="tag t-p">Proved</span> in Lean on the standard axioms. <span class="tag t-o">Open</span> not done.</p>
</section>
<div class="card" style="overflow-x:auto"><table class="n whole"><tr><th>Claim</th><th>Where it stands</th></tr>
<tr><td>What a flux costs the ring</td><td><span class="tag t-p">Proved</span> {{flux_cost}}</td></tr>
<tr><td>A twist can be let go of</td><td><span class="tag t-p">Proved</span> {{twist_unwinds}}</td></tr>
<tr><td>The half loop is the unit</td><td><span class="tag t-p">Proved</span> {{half_is_unit}}. That the shortest closed line of this surface has trace 1 was known; new is that it is the least cost of a flux in the lattice</td></tr>
<tr><td>Rung r is r turns</td><td><span class="tag t-p">Proved</span> {{every_rung}}</td></tr>
<tr><td>The flux of the twist through the horizon is the spin</td><td><span class="tag t-p">Proved</span> {{horizon_flux}}</td></tr>
<tr><td>A quarter of the area as a count of states</td><td><span class="tag t-p">Proved</span> in the limit of a large hole, for one free field at the hole's two levels ({{cardy_count}}, {{area_eq_levels}}). It is never the logarithm of a whole number, for algebraic parameters and with the named transcendence statement ({{area_ne_log}})</td></tr>
<tr><td>The quantum ring with a flux</td><td><span class="tag t-p">Proved</span> a self-adjoint Hamiltonian ({{ringH_isSelfAdjoint}}), its floor ({{ringH_floor}}), the rate ({{quantum_cost}}), and the gap between numbers of turns ({{quantum_gap}})</td></tr>
<tr><td>A ring that can change its flux</td><td><span class="tag t-p">Proved</span> one self-adjoint Hamiltonian for all the fluxes ({{ringT_isSelfAdjoint}}), in which no set of fluxes is kept ({{nothing_kept}}) and turns are rare at stiff springs ({{turns_rare}}). The term that changes the flux is put in by hand</td></tr>
<tr><td>What flips the mirror</td><td><span class="tag t-p">Proved</span> the neighbour can, with no term put in: springs at the nearest images leave no flux ({{nearest_is_flat}}), no barrier ({{no_barrier}}) and no trap ({{no_trap}}). A smooth wave with the links held cannot ({{wave_keeps_flux}})</td></tr>
<tr><td>What could hold the links</td><td><span class="tag t-p">Proved</span> the hand and the names of the three axes, together ({{turns_held}}); neither alone ({{hand_fails}}, {{names_fail}})</td></tr>
<tr><td>Whether points of space carry those marks</td><td><span class="tag t-o">Open</span> assumed here. How high the barrier is, far from the golden line, is not computed</td></tr>
<tr><td>107 turns with the marks matching all the way round</td><td><span class="tag t-p">Proved</span> impossible: only multiples of 6 match ({{turns_fit}}, {{fit_107}})</td></tr>
<tr><td>Rings that differ by a relabelling counted once</td><td><span class="tag t-o">Open</span> the relabellings are symmetries here and are not divided out</td></tr>
<tr><td>Why a hole should carry the flux</td><td><span class="tag t-o">Open</span> the two energies are equal; no theorem says that a hole is such a ring</td></tr>
<tr><td>Why one rung and not another</td><td><span class="tag t-o">Open</span> every r ≥ 1 is allowed. No constant of nature is derived here</td></tr>
<tr><td>The continuum of points, and Root II</td><td><span class="tag t-o">Open</span> not touched by this page; see <a href="roots.html">Quantum gravity: Root I and Root II</a></td></tr>
<tr><td>The Yang–Mills gap at weak coupling</td><td><span class="tag t-o">Open</span> not touched by this page: that lattice has other links; see <a href="yangmills.html">The Yang–Mills gap</a></td></tr>
</table></div>

<section class="story" id="open-s"><h2>What is proved</h2><p>Every theorem named on this page, in the words of its Lean file. The Lean has been built and its axioms checked; it has not had a second reader.</p></section>
<div class="card" style="overflow-x:auto"><table class="thm">__ROWS__</table></div>
'''

SCRIPT = N.STORY_JS + r'''
// the ring with a flux, the floors by trace, the ladder (scripts/fluxview.py)
const PHI = (1 + Math.sqrt(5)) / 2, LP = Math.log(PHI), U = 2 * LP;
// complex numbers as [x, y]
const cx = {add: (a, b) => [a[0] + b[0], a[1] + b[1]], sub: (a, b) => [a[0] - b[0], a[1] - b[1]], mul: (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], conj: a => [a[0], -a[1]], abs: a => Math.hypot(a[0], a[1]),
  div: (a, b) => { const n = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / n, (a[1] * b[0] - a[0] * b[1]) / n]; }, sc: (a, s) => [a[0] * s, a[1] * s]};
const TOP = [.5, Math.sqrt(5) / 2], I = [0, 1], ONE = [1, 0];
const toD = z => cx.mul(I, cx.div(cx.sub(z, TOP), cx.sub(z, cx.conj(TOP)))), toH = w => { const u = cx.div(w, I); return cx.div(cx.sub(TOP, cx.mul(cx.conj(TOP), u)), cx.sub(ONE, u)); };
const dH = (z, w) => 2 * Math.asinh(cx.abs(cx.sub(z, w)) / (2 * Math.sqrt(z[1] * w[1])));
// the point a share t of the way from p to q, in the disc
const move = (w, a) => cx.div(cx.sub(w, a), cx.sub(ONE, cx.mul(cx.conj(a), w))), back = (w, a) => cx.div(cx.add(w, a), cx.add(ONE, cx.mul(cx.conj(a), w)));
const along = (p, q, t) => { const m = move(q, p), r = cx.abs(m); if (r < 1e-14) return p; return back(cx.sc(m, Math.tanh(t * Math.atanh(Math.min(r, 1 - 1e-15))) / r), p); };
// the half loop z ↦ 1 + 1/z̄ and its inverse
const half = z => cx.add(ONE, cx.div(ONE, cx.conj(z))), halfInv = z => cx.div(ONE, cx.conj(cx.sub(z, ONE)));
const rep = (f, r) => z => { for (let i = 0; i < r; i++) z = f(z); return z; };
const FLUX = {none: {lab: 'none', g: z => z, inv: z => z, floor: 0}, twist: {lab: 'one twist', g: z => [z[0] + 1, z[1]], inv: z => [z[0] - 1, z[1]], floor: 0}};
[1, 2, 3].forEach(r => FLUX['h' + r] = {lab: r === 1 ? 'one half loop' : r + ' half loops', g: rep(half, r), inv: rep(halfInv, r), floor: (r * U) ** 2, r});
let FREE = '', FL = 'h1', NN = 8, Y = [], HIST = [], RUN = 0, SEED = 7;
const rnd = () => (SEED = (SEED * 16807) % 2147483647) / 2147483647;
const energy = () => { let E = 0; for (let i = 0; i < NN; i++) E += dH(Y[i], i + 1 < NN ? Y[i + 1] : FLUX[FL].g(Y[0])) ** 2; return E; };
// a shape brought into the closed table by the three mirrors
const fold = z => { for (let k = 0; k < 600; k++){ if (z[0] < -1e-12) z = [-z[0], z[1]]; else if (z[0] > .5 + 1e-12) z = [1 - z[0], z[1]]; else if (z[0] * z[0] + z[1] * z[1] < 1 - 1e-12){ const m = z[0] * z[0] + z[1] * z[1]; z = [z[0] / m, z[1] / m]; } else break; } return z; };
// every spring takes the nearest image of its neighbour: in the table that is the neighbour itself, and no flux is left
function free(){ if (FL === 'none') return; FREE = FLUX[FL].lab; Y = Y.map(fold); FL = 'none'; HIST.push(energy()); pickFlux(); run(); }
function shake(){ FREE = ''; const f = FLUX[FL], p = [.5 + .5 * (rnd() - .5), .8 + .5 * rnd()], a = toD(p), b = toD(f.g(p)); Y = [];
  for (let i = 0; i < NN; i++){ const z = toH(along(a, b, i / NN)); Y.push([z[0] + .9 * (rnd() - .5) * z[1], z[1] * Math.exp(1.1 * (rnd() - .5))]); }
  HIST = [energy()]; }
// one round: every point goes to the middle of its neighbours; that point is where the sum of its two squared distances is least
function settle(){ const f = FLUX[FL]; for (let i = 0; i < NN; i++){ const a = i ? Y[i - 1] : f.inv(Y[NN - 1]), b = i + 1 < NN ? Y[i + 1] : f.g(Y[0]); Y[i] = toH(along(toD(a), toD(b), .5)); } }

// the walls of the table of shapes: the three walls x = 0, x = ½, |z| = 1 and their images, by their two ends on the edge (fractions n/d, ∞ = 1/0)
const WALLS = (() => { const norm = ([n, d]) => d < 0 || (d === 0 && n < 0) ? [-n, -d] : [n, d], refl = [([n, d]) => [-n, d], ([n, d]) => [d - n, d], ([n, d]) => [d, n]], edge = ([n, d]) => d === 0 ? [0, 1] : toD([n / d, 0]);
  const key = L => L.map(p => p.join('/')).sort().join('|'), seen = new Map(); let q = [[[0, 1], [1, 0]], [[1, 2], [1, 0]], [[-1, 1], [1, 1]]]; q.forEach(L => seen.set(key(L), L));
  while (q.length){ const nx = []; for (const L of q) for (const f of refl){ const M = L.map(p => norm(f(p))), k = key(M); if (seen.has(k)) continue; if (cx.abs(cx.sub(edge(M[0]), edge(M[1]))) < .05) continue; seen.set(k, M); nx.push(M); } q = nx; }
  return [...seen.values()].map(L => L.map(edge)); })();
const RD = 236, CX = 260, CY = 260, PX = w => [CX + RD * w[0], CY - RD * w[1]], f1 = v => v.toFixed(1);
function arc(a, b){ const A = PX(a), B = PX(b), dot = a[0] * b[0] + a[1] * b[1], cr = a[0] * b[1] - a[1] * b[0]; if (dot < -.99999) return `M${f1(A[0])},${f1(A[1])}L${f1(B[0])},${f1(B[1])}`; const r = RD * Math.tan(Math.acos(Math.max(-1, Math.min(1, dot))) / 2); return `M${f1(A[0])},${f1(A[1])}A${f1(r)},${f1(r)} 0 0 ${cr > 0 ? 1 : 0} ${f1(B[0])},${f1(B[1])}`; }
const TILES = `<circle cx="${CX}" cy="${CY}" r="${RD}" fill="var(--bg)" stroke="var(--muted)" stroke-width="1.2"/><path d="${WALLS.map(([a, b]) => arc(a, b)).join('')}" fill="none" stroke="var(--line)" stroke-width="1"/>`;
const seg = (z, w) => { const a = toD(z), b = toD(w); let s = ''; for (let k = 0; k <= 8; k++){ const p = PX(along(a, b, k / 8)); s += (k ? 'L' : 'M') + f1(p[0]) + ',' + f1(p[1]); } return s; };
function drawRing(){ const f = FLUX[FL], P = Y.concat([f.g(Y[0])]); let s = TILES;
  if (f.r) s += `<path d="M${CX - RD},${CY}L${CX + RD},${CY}" stroke="#d9a21b" stroke-width="3" stroke-opacity=".55"/>`;
  if (FL !== 'none') [f.g, f.inv].forEach(m => { const Q = P.map(m); s += `<path d="${Q.slice(1).map((q, i) => seg(Q[i], q)).join('')}" fill="none" stroke="var(--s1)" stroke-opacity=".3" stroke-width="1.6"/>` + Q.map(q => { const p = PX(toD(q)); return `<circle cx="${f1(p[0])}" cy="${f1(p[1])}" r="2.6" fill="var(--s1)" fill-opacity=".35"/>`; }).join(''); });
  s += `<path d="${P.slice(1).map((q, i) => seg(P[i], q)).join('')}" fill="none" stroke="var(--s1)" stroke-width="2.6"/>`;
  P.forEach((q, i) => { const p = PX(toD(q)), last = i === NN; s += `<circle cx="${f1(p[0])}" cy="${f1(p[1])}" r="${i === 0 || last ? 6.5 : 4.5}" fill="${last ? 'var(--panel)' : i === 0 ? 'var(--s2)' : 'var(--s1)'}" stroke="${last ? 'var(--s2)' : 'var(--panel)'}" stroke-width="${last ? 2.6 : 1.4}"/>`; });
  s += txt(CX, 16, 'the cusp', 'text-anchor="middle"'); svg('c-ring', 520, 510, 'The ring of points laid out in the disc of shapes', s);
  const E = energy(), fl = f.floor / NN; const rows = [['flux', FREE ? 'none: the neighbours decide' : f.lab], ['energy now', num(E, 5)], ['the floor', fl ? num(fl, 5) : '0, not reached by a twist'], ['how far around moves you, d(p, g·p)', num(dH(Y[0], f.g(Y[0])), 4)], ['height of the first point', num(Y[0][1], 3)]];
  if (FL === 'none') rows[2][1] = '0'; if (f.r) rows.splice(3, 0, ['the floor as a formula', `(${2 * f.r} log φ)²/${NN}`]); kv('c-ringkv', rows);
  const top = HIST[0]; $('mbar').style.width = Math.min(100, 100 * E / top) + '%'; $('mcap').textContent = `energy, as a share of where it started${fl ? `; the floor is at ${num(100 * fl / top, 1)}%` : ''}`;
  const W = 400, H = 120, m = Math.max(...HIST), sx = i => 6 + (W - 12) * i / Math.max(60, HIST.length - 1), sy = e => H - 16 - (H - 30) * e / m;
  svg('c-trace', W, H, 'The energy as the ring settles', `<path d="${line(HIST.map((e, i) => [i, e]), sx, sy)}" fill="none" stroke="var(--s1)" stroke-width="2"/>` + `<line x1="6" x2="${W - 6}" y1="${sy(fl)}" y2="${sy(fl)}" stroke="var(--s2)" stroke-dasharray="5 4"/>` + txt(W - 8, sy(fl) - 5, fl ? 'floor' : 'zero', 'text-anchor="end"') + txt(8, 12, 'energy'));
  $('ringsay').innerHTML = FREE ? `It held ${FREE}. Each spring took the nearest image of its neighbour, the points are drawn in the one table, and no turn is left. Nothing holds the ring, and it falls to nothing.` : FL === 'none' ? 'Nothing to hold on to: the points fall together and the energy goes to zero.' : FL === 'twist' ? 'The ring climbs toward the cusp and the twist costs less and less. There is no floor above zero.' : `The ring comes down onto the golden line and stops at the floor. ${f.r % 2 ? 'It comes back turned over.' : 'It comes back the right way up.'}`; }
function run(){ cancelAnimationFrame(RUN); const still = matchMedia('(prefers-reduced-motion: reduce)').matches; let k = 0; const step = () => { for (let j = 0; j < (still ? 400 : FL === 'twist' ? 3 : 1); j++) settle(); HIST.push(energy()); if (HIST.length > 420) HIST.splice(1, 1); drawRing(); if (!still && ++k < 420) RUN = requestAnimationFrame(step); }; RUN = requestAnimationFrame(step); }
function pickFlux(){ $('fpick').innerHTML = Object.entries(FLUX).map(([k, f]) => `<button class="btn sm${k === FL ? ' on' : ''}" data-f="${k}">${f.lab}</button>`).join(' '); $('fpick').querySelectorAll('[data-f]').forEach(b => b.onclick = () => { FL = b.dataset.f; pickFlux(); shake(); run(); }); }
$('nsl').oninput = e => { NN = +e.target.value; $('nval').textContent = NN; shake(); run(); }; $('shake').onclick = () => { shake(); run(); }; $('free').onclick = free;

// ---------- the floors by trace ----------
const floorOf = (t, over) => over ? 2 * Math.asinh(t / 2) : t >= 3 ? 2 * Math.acosh(t / 2) : 0;
function drawGap(){ const W = 900, H = 210, dm = 6.1, sx = d => 46 + (W - 70) * d / dm, y1 = 74, y2 = 138; let s = `<rect x="${sx(0)}" y="40" width="${sx(U) - sx(0)}" height="128" fill="var(--s2)" fill-opacity=".13"/>` + txt((sx(0) + sx(U)) / 2, 34, 'nothing here', 'text-anchor="middle"');
  s += `<line x1="${sx(0)}" x2="${W - 24}" y1="${y1}" y2="${y1}" stroke="var(--line)"/><line x1="${sx(0)}" x2="${W - 24}" y1="${y2}" y2="${y2}" stroke="var(--line)"/>`;
  const gold = new Map(); for (let r = 1; 2 * r * LP < dm; r++) gold.set(`${r % 2}:${(2 * r * LP).toFixed(6)}`, r);
  [[true, y1], [false, y2]].forEach(([over, y]) => { for (let t = over ? 1 : 3; floorOf(t, over) < dm; t++){ const d = floorOf(t, over), r = gold.get(`${over ? 1 : 0}:${d.toFixed(6)}`); if (d > 4.9 && !r) { s += `<circle cx="${sx(d)}" cy="${y}" r="2.4" fill="none" stroke="var(--muted)"/>`; continue; } s += `<circle cx="${sx(d)}" cy="${y}" r="${r ? 7 : 4.5}" fill="${r ? '#d9a21b' : 'var(--panel)'}" stroke="${r ? '#d9a21b' : 'var(--muted)'}" stroke-width="1.6"><title>trace ${t}, d = ${num(d, 4)}</title></circle>`; if (r) s += txt(sx(d) + (r === 1 ? 8 : 0), y + (over ? -14 : 24), `r = ${r}`, (r === 1 ? 'text-anchor="start"' : 'text-anchor="middle"') + ' style="fill:var(--ink);font-weight:600"'); else if (d < 3.3) s += txt(sx(d), y + (over ? -10 : 18), `t = ${t}`, 'text-anchor="middle" style="font-size:11px"'); }
    s += `<circle cx="${sx(0)}" cy="${y}" r="6" fill="var(--panel)" stroke="var(--ink)" stroke-width="1.6"/>` + txt(sx(0) + 12, y - 8, over ? 'mirrors: t = 0' : 'turns and twists: t ≤ 2', 'style="font-size:11px"'); });
  for (let d = 0; d <= 6; d++) s += `<line x1="${sx(d)}" x2="${sx(d)}" y1="172" y2="177" stroke="var(--muted)"/>` + txt(sx(d), 191, d, 'text-anchor="middle"'); s += txt(sx(U), 206, '2 log φ = ' + num(U, 4), 'text-anchor="middle" style="fill:var(--ink);font-weight:600"') + `<line x1="${sx(U)}" x2="${sx(U)}" y1="40" y2="195" stroke="var(--s2)" stroke-dasharray="4 4"/>`;
  svg('c-gap', W, H, 'The least distance of every flux by its trace', s);
  // the same from the matrices themselves: all with entries up to 6, each one's least distance found from its fixed line or mirror
  let least = Infinity, count = 0, tied = 0; const R = 6; for (let a = -R; a <= R; a++) for (let b = -R; b <= R; b++) for (let c = -R; c <= R; c++) for (let d = -R; d <= R; d++){ const D = a * d - b * c; if (D !== 1 && D !== -1) continue; count++; const f = floorOf(Math.abs(a + d), D < 0); if (f > 1e-9){ if (f < least - 1e-9){ least = f; tied = 1; } else if (Math.abs(f - least) < 1e-9) tied++; } }
  $('gapsay').textContent = `Counted in the page: of the ${count.toLocaleString('en')} matrices with entries up to 6 and determinant ±1, the least floor that is not zero is ${num(least, 6)}, and ${tied} of them share it. 2 log φ is ${num(U, 6)}. The theorem is for all matrices.`; $('c-gap').dataset.ok = Math.abs(least - U) < 1e-9; }

// ---------- the ladder ----------
let RR = 6; const sup = n => String(n).replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
function drawLad(){ const W = 460, H = 210, half1 = RR * LP, mx = Math.max(6, RR) * LP * 1.18, sx = v => W / 2 + (W / 2 - 20) * v / mx, y = 105, amp = Math.min(34, 260 / RR + 7), n = Math.max(240, RR * 14); const pts = []; for (let i = 0; i <= n; i++){ const v = -half1 + 2 * half1 * i / n; pts.push([v, Math.sin(2 * Math.PI * RR * i / n)]); }
  let s = `<line x1="14" x2="${W - 14}" y1="${y}" y2="${y}" stroke="var(--line)"/><path d="${line(pts, sx, u => y - amp * u)}" fill="none" stroke="#d9a21b" stroke-width="${RR > 50 ? 1.1 : 2}"/>`;
  s += `<line x1="${sx(0)}" x2="${sx(0)}" y1="${y - 52}" y2="${y + 52}" stroke="var(--muted)" stroke-dasharray="3 4"/>` + txt(sx(0), y + 68, 'full spin: the two meet', 'text-anchor="middle"');
  [[-half1, 'inner', 'var(--s2)', 'φ⁻' + sup(RR)], [half1, 'outer', 'var(--s1)', 'φ' + sup(RR)]].forEach(([v, t, c, h]) => { s += `<line x1="${sx(v)}" x2="${sx(v)}" y1="${y - 46}" y2="${y + 46}" stroke="${c}" stroke-width="4" stroke-linecap="round"/>` + txt(sx(v), y - 56, t, 'text-anchor="middle" style="fill:var(--ink);font-weight:600"') + txt(sx(v) + (RR < 3 ? (v < 0 ? 12 : -12) : 0), y + 90, `height ${h}`, `text-anchor="${RR < 3 ? (v < 0 ? 'end' : 'start') : 'middle'}"`); });
  svg('c-lad', W, H, 'The two horizons of the golden hole with r turns between them', s);
  const W2 = 460, H2 = 190, rm = Math.max(12, RR * 1.15), em = (rm * U) ** 2, px = r => 44 + (W2 - 60) * r / rm, py = e => H2 - 26 - (H2 - 44) * e / em, c = []; for (let i = 0; i <= 80; i++) c.push([rm * i / 80, (rm * i / 80 * U) ** 2]);
  let q = `<path d="${line(c, px, py)}" fill="none" stroke="var(--line)" stroke-width="2"/><line x1="44" x2="${W2 - 14}" y1="${H2 - 26}" y2="${H2 - 26}" stroke="var(--muted)"/>`; for (let r = 1; r <= rm; r++) q += `<circle cx="${f1(px(r))}" cy="${f1(py((r * U) ** 2))}" r="${rm > 40 ? 1.7 : 3}" fill="#d9a21b"/>`;
  q += `<circle cx="${f1(px(RR))}" cy="${f1(py((RR * U) ** 2))}" r="7" fill="var(--s1)" stroke="var(--panel)" stroke-width="2"/>` + txt(px(RR), H2 - 9, `r = ${RR}`, 'text-anchor="middle" style="fill:var(--ink);font-weight:600"') + txt(8, 14, 'energy × N'); svg('c-par', W2, H2, 'The cost of r turns', q);
  const L10 = 2 * RR * LP / Math.LN10;
  kv('c-ladkv', [['turns of the half loop', RR], ['A₊/A₋ = φ' + sup(2 * RR), L10 < 6 ? num(Math.exp(2 * RR * LP), 2) : `about ${num(10 ** (L10 % 1), 2)} × 10${sup(Math.floor(L10))}`], [`log(A₊/A₋) = ${2 * RR} log φ`, num(2 * RR * LP, 5)], ['energy × N', num((RR * U) ** 2, 3)], ['the table comes back', RR % 2 ? 'turned over' : 'the right way up']]);
  $('rval').textContent = RR; $('rsl').value = RR; $('rpick').innerHTML = [1, 2, 3, 107].map(r => `<button class="btn sm${r === RR ? ' on' : ''}" data-r="${r}">${r}</button>`).join(' '); $('rpick').querySelectorAll('[data-r]').forEach(b => b.onclick = () => { RR = +b.dataset.r; drawLad(); }); }
$('rsl').oninput = e => { RR = +e.target.value; drawLad(); };

// ---------- the quantum ring of one point: −u″ + (¼ + ¼/cosh²ρ + ε d(ρ)²) u, ρ the distance from the golden line; the lowest value by bisection on Sturm's count ----------
const dRho = (r, x) => { const L = r * U, c = Math.cosh(x) ** 2, s = Math.sinh(x) ** 2; return Math.acosh(c * Math.cosh(L) + (r % 2 ? s : -s)); };
function lowest(r, eps, n = 700){ const R = Math.min(9, 6 / eps ** .25 + 1), h = 2 * R / (n + 1), V = []; for (let i = 1; i <= n; i++){ const x = -R + i * h; V.push(.25 + .25 / Math.cosh(x) ** 2 + eps * dRho(r, x) ** 2 + 2 / h ** 2); }
  const under = E => { let q = V[0] - E; if (q < 0) return true; for (let i = 1; i < n; i++){ q = V[i] - E - 1 / h ** 4 / (q || 1e-300); if (q < 0) return true; } return false; };
  let lo = eps * (r * U) ** 2, hi = lo + 20 + 12 * Math.sqrt(eps); for (let k = 0; k < 48; k++){ const m = (lo + hi) / 2; if (under(m)) hi = m; else lo = m; } return hi; }
function drawQ(){ const W = 520, H = 300, P = [0, 1, 2, 3, 4, 5].flatMap(k => k < 5 ? [k, k + .5] : [k]), C = ['var(--s1)', 'var(--s2)', '#d9a21b'], top = 13, sx = k => 50 + (W - 70) * k / 5, sy = e => H - 34 - (H - 56) * e / top; let s = '', rows = [], ok = true;
  for (let e = 0; e <= 12; e += 4) s += `<line x1="50" x2="${W - 20}" y1="${sy(e)}" y2="${sy(e)}" stroke="var(--line)"/>` + txt(42, sy(e) + 4, e, 'text-anchor="end"'); for (let k = 0; k <= 5; k++) s += txt(sx(k), H - 14, k ? '10' + sup(k) : '1', 'text-anchor="middle"');
  [1, 2, 3].forEach((r, j) => { const fl = (r * U) ** 2, E = P.map(k => [k, lowest(r, 10 ** k) / 10 ** k]), last = E[E.length - 1][1]; s += `<line x1="50" x2="${W - 20}" y1="${sy(fl)}" y2="${sy(fl)}" stroke="${C[j]}" stroke-dasharray="5 4"/><path d="${line(E.filter(p => p[1] < top), sx, sy)}" fill="none" stroke="${C[j]}" stroke-width="2.4"/>` + txt(W - 22, sy(fl) + 16, `${r} turn${r > 1 ? 's' : ''}`, 'text-anchor="end" style="fill:var(--ink)"');
    rows.push([`${r} turn${r > 1 ? 's' : ''}: energy ÷ ε`, `${num(last, 4)}, floor ${num(fl, 4)}`]); ok = ok && E.every(p => p[1] * 10 ** p[0] >= .25 + 10 ** p[0] * fl - 1e-3) && last - fl < .02; });
  rows.push(['2 turns above 1 turn, at ε = 100,000', num(lowest(2, 1e5) - lowest(1, 1e5), 0)], ['the same at ε = 1', num(lowest(2, 1) - lowest(1, 1), 2)]); svg('c-q', W, H, 'The lowest energy over the spring strength for one, two and three turns', s + txt(50, 12, 'lowest energy ÷ ε')); kv('c-qkv', rows); $('c-q').dataset.ok = ok; }

// ---------- one mirror into the link of r turns: whole-number matrices, the least distance from the trace ----------
const mm = (A, B) => [A[0] * B[0] + A[1] * B[2], A[0] * B[1] + A[1] * B[3], A[2] * B[0] + A[3] * B[2], A[2] * B[1] + A[3] * B[3]], HALF = [1n, 1n, 1n, 0n], MIR = [['x = ½', [-1n, 1n, 0n, 1n]], ['x = 0', [-1n, 0n, 0n, 1n]], ['|z| = 1', [0n, 1n, 1n, 0n]]];
const least = A => { const d = A[0] * A[3] - A[1] * A[2], t = Number(A[0] + A[3] < 0n ? -(A[0] + A[3]) : A[0] + A[3]); return (d < 0n ? 2 * Math.asinh(t / 2) : t > 2 ? 2 * Math.acosh(t / 2) : 0) / U; };
const TURNS = (() => { let A = [1n, 0n, 0n, 1n]; const out = []; for (let r = 0; r <= 107; r++){ out.push({b: least(A), a: MIR.map(m => least(mm(m[1], A)))}); A = mm(HALF, A); } return out; })();
let CR = 8, CM = 0;
function drawCh(){ const R = Math.max(8, CR), W = 520, H = 300, sx = r => 46 + (W - 66) * r / R, sy = e => H - 34 - (H - 56) * e / R, big = R > 30; let s = `<line x1="46" x2="${W - 20}" y1="${sy(0)}" y2="${sy(0)}" stroke="var(--muted)"/>`;
  for (let r = 1; r <= R; r++){ const T = TURNS[r]; [1, 2].forEach(m => { s += `<circle cx="${f1(sx(r))}" cy="${f1(sy(T.a[m]))}" r="${big ? 1.3 : 3}" fill="none" stroke="var(--muted)"/>`; }); s += `<circle cx="${f1(sx(r))}" cy="${f1(sy(T.b))}" r="${big ? 2 : 5}" fill="#d9a21b"/><circle cx="${f1(sx(r))}" cy="${f1(sy(T.a[0]))}" r="${big ? 2 : 5}" fill="var(--s2)"/>`; }
  const b = TURNS[CR].b, a = TURNS[CR].a[CM]; s += `<line x1="${sx(CR)}" x2="${sx(CR)}" y1="${sy(b) + 7}" y2="${sy(a) - 7}" stroke="var(--s2)" stroke-width="2.4" stroke-dasharray="${CM ? '3 4' : ''}"/><circle cx="${sx(CR)}" cy="${sy(b)}" r="7.5" fill="#d9a21b" stroke="var(--ink)" stroke-width="1.6"/><circle cx="${sx(CR)}" cy="${sy(a)}" r="7.5" fill="${CM ? 'var(--panel)' : 'var(--s2)'}" stroke="var(--ink)" stroke-width="1.6"/>`;
  s += txt(46, H - 12, '0') + txt(W - 20, H - 12, `${R} turns`, 'text-anchor="end"') + txt(46, 12, 'least distance, in turns') + txt(38, sy(0) + 4, 'flat', 'text-anchor="end"'); svg('c-ch', W, H, 'The least distance of the flux before and after one mirror', s);
  kv('c-chkv', [['turns before', CR], ['A₊/A₋ at that rung', `φ${sup(2 * CR)}`], ['the mirror', MIR[CM][0]], ['least distance after, in turns', a < 1e-9 ? '0: flat' : num(a, 3)], ['turns gone', a < 1e-9 ? `all ${CR}` : num(b - a, 3)]]);
  $('cval').textContent = CR; $('cpick').innerHTML = MIR.map((m, i) => `<button class="btn sm${i === CM ? ' on' : ''}" data-m="${i}">mirror ${m[0]}</button>`).join(' '); $('cpick').querySelectorAll('[data-m]').forEach(e => e.onclick = () => { CM = +e.dataset.m; drawCh(); });
  $('c-ch').dataset.ok = TURNS.every((T, r) => Math.abs(T.b - r) < 1e-6 * (1 + r) && T.a[0] === 0); }
$('csl').oninput = e => { CR = +e.target.value; drawCh(); };

// ---------- what holds the turns: the least move of the changes each set of marks allows, along the golden line ----------
const GM = (() => { const R = 6, out = []; for (let a = 0; a <= R; a++) for (let b = -R; b <= R; b++) for (let c = -R; c <= R; c++) for (let d = -R; d <= R; d++){ const D = a * d - b * c; if ((D !== 1 && D !== -1) || (a === 0 && b < 0) || (b === 0 && c === 0 && Math.abs(a) === 1 && a === d)) continue; out.push([a, b, c, d, D]); } return out; })();
const even = m => m[1] % 2 === 0 && m[2] % 2 === 0, HM = {none: ['its shape only', () => true], hand: ['its hand', m => m[4] === 1], names: ['the names of the axes', even], both: ['the hand and the names', m => m[4] === 1 && even(m)]};
const act = (m, z) => { if (m[4] < 0) z = [z[0], -z[1]]; return cx.div([m[0] * z[0] + m[1], m[0] * z[1]], [m[2] * z[0] + m[3], m[2] * z[1]]); }, gline = s => [.5 + Math.sqrt(5) / 2 * Math.tanh(s), Math.sqrt(5) / 2 / Math.cosh(s)];
const HC = Object.fromEntries(Object.entries(HM).map(([k, [, ok]]) => { const L = GM.filter(ok), P = []; for (let i = 0; i <= 120; i++){ const u = i / 60 - 1, w = gline(u * U); P.push([u, Math.min(...L.map(m => dH(w, act(m, w))))]); } return [k, P]; }));
let HK = 'both';
function drawHold(){ const W = 520, H = 280, sx = u => 46 + (W - 66) * (u + 1) / 2, sy = e => H - 40 - (H - 66) * e / 2.2, lo = Math.acosh(13 / 5); let s = `<line x1="46" x2="${W - 20}" y1="${sy(0)}" y2="${sy(0)}" stroke="var(--muted)"/><line x1="46" x2="${W - 20}" y1="${sy(lo)}" y2="${sy(lo)}" stroke="#d9a21b" stroke-dasharray="5 4"/>`;
  Object.entries(HC).forEach(([k, P]) => { if (k !== HK) s += `<path d="${line(P, sx, sy)}" fill="none" stroke="var(--line)" stroke-width="1.6"/>`; }); const P = HC[HK]; s += `<path d="${line(P, sx, sy)}" fill="none" stroke="${HK === 'both' ? '#d9a21b' : 'var(--s1)'}" stroke-width="2.8"/>`;
  P.forEach(p => { if (p[1] < 1e-9) s += `<circle cx="${f1(sx(p[0]))}" cy="${f1(sy(0))}" r="6" fill="var(--s2)"/>`; }); [-1, -.5, 0, .5, 1].forEach(u => { s += txt(sx(u), H - 20, u === 0 ? 'top' : Math.abs(u) === .5 ? 'corner' : 'one turn', 'text-anchor="middle"'); }); s += txt(38, sy(0) + 4, 'free', 'text-anchor="end"') + txt(46, 14, 'least move'); svg('c-hold', W, H, 'The least move of an allowed change along the golden line', s);
  const m = Math.min(...P.map(p => p[1])), hold = m > 1e-9; kv('c-holdkv', [['each point carries', HM[HK][0]], ['least move of an allowed change', num(m, 4)], ['free places in two turns', P.filter(p => p[1] < 1e-9).length], ['the turns are', hold ? 'held' : 'lost'], ['turns that match all the way round', HK === 'none' ? 'any' : HK === 'hand' ? 'multiples of 2' : HK === 'names' ? 'multiples of 3' : 'multiples of 6: … 102, 108 …']]);
  $('hpick').innerHTML = Object.entries(HM).map(([k, [t]]) => `<button class="btn sm${k === HK ? ' on' : ''}" data-h="${k}">${t}</button>`).join(' '); $('hpick').querySelectorAll('[data-h]').forEach(b => b.onclick = () => { HK = b.dataset.h; drawHold(); });
  const mn = k => Math.min(...HC[k].map(p => p[1])); $('c-hold').dataset.ok = mn('none') < 1e-9 && mn('hand') < 1e-9 && mn('names') < 1e-9 && Math.abs(mn('both') - lo) < 1e-9; }

pickFlux(); drawGap(); drawLad(); drawQ(); drawCh(); drawHold(); shake(); run();
// the page's own check: the settled ring sits on the floor for one, two and three half loops, and the twist goes below any of them
(() => { const keep = [FL, NN, Y, HIST, SEED]; let ok = true; for (const k of ['h1', 'h2', 'h3']){ FL = k; NN = 6; SEED = 11; shake(); for (let i = 0; i < 900; i++) settle(); ok = ok && Math.abs(energy() * NN - FLUX[k].floor) < 1e-6; const held = energy(); Y = Y.map(fold); FL = 'none'; ok = ok && energy() <= held + 1e-9; for (let i = 0; i < 900; i++) settle(); ok = ok && energy() < 1e-9; } FL = 'twist'; shake(); for (let i = 0; i < 4000; i++) settle(); ok = ok && energy() < .02; [FL, NN, Y, HIST, SEED] = keep; $('c-ring').dataset.ok = ok; })();
'''


def main():
    U, F = N.path_of('Dec24/GravityLaw/UnfoldedLattice'), N.path_of(RF)
    code = {'__COUPLING__': N.block(U, 'def couplingLink'), '__FLUX__': N.block(F, 'def flux'), '__ENERGIES__': N.block(F, 'def energies'), '__COST__': N.statement(F, 'theorem flux_cost'),
            '__HALF__': N.block(F, 'def half'), '__RUNG__': N.statement(F, 'theorem every_rung'), '__UNIT__': N.statement(F, 'theorem half_is_unit')}
    N.build('flux', 'The flux and the golden ladder', CITED, BODY, SCRIPT,
            [('ring', 'The ring'), ('unit', 'The unit'), ('ladder', 'The ladder'), ('quantum', 'The quantum ring'), ('change', 'Turns come and go'), ('neighbours', 'The neighbours'), ('hold', 'What holds them'), ('spin', 'The spin'), ('lean', 'In Lean'), ('opens', 'What it opens'), ('open-s', 'What is proved')], code)


if __name__ == '__main__':
    main()
