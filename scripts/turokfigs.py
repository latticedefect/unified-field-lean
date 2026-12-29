"""scripts/turokfigs.py — the pictures of dag/viewer/turok.html that show Boyle and Turok's universe itself (built by scripts/turokview.py).

Tom 2026-12-28, on the page as it stood: "there is no visuals explaining". Every curve is computed in the page from the equation or the formula of a theorem
named beside it. The universe is a'² = (λa⁴ − 3κa² + r)/3 (`constraint_iff_turning`) with a(0) = 0, a'(0) = √(r/3) (`exists_two_sheeted`), stepped with Runge–Kutta
and drawn again from its theta functions; the two are compared in the page (data-v of #unif). Units: λ = r = 1, which rescaling a and η allows."""

UNI = r'''<section id="uni-s">
  <h2>The universe, in pictures</h2>
  <p class="lede">Two numbers can be scaled away by choosing units, so with λ = r = 1 one number is left, the curvature 3κ. Move it and watch what the universe does.</p>

  <div class="fig" id="mirror-f">
    <h3>1. The bang is a mirror</h3>
    <p class="lede say">Each circle is all of space at one moment, and its radius is the scale factor a. Read upward from the narrow point: space starts at size zero, the bang, and grows. Below the point is the mirror
    image, the same history run the other way. Nothing breaks at the point: a does not bounce, it passes straight through zero and comes out negative, and because the geometry depends only on a², both halves are
    the same universe.</p>
    <div class="btns" id="upre"></div>
    <div class="controls"><div class="ctl"><label for="uk">curvature 3κ = <b id="ukv"></b></label><input id="uk" type="range" min="-3" max="3" step="0.02" value="0.6"></div>
      <div class="ctl"><label for="ut">time since the bang = <b id="utv"></b></label><input id="ut" type="range" min="0" max="1" step="any" value="0.62"></div><button type="button" class="btn" id="utb">run time</button></div>
    <div class="wide"><div class="chart"><h4>Space and its mirror image</h4><div class="cap">Time runs up. Orange: our side of the bang; blue: the mirror side. Grey lines: galaxies standing still in expanding space. Follow the green one: it goes through the bang and comes out on the opposite side, half a turn round</div><div id="uf" class="pic"></div></div>
      <div><div class="chart"><h4>The scale factor passes through zero</h4><div class="cap">a against conformal time η, before and after the bang</div><div id="ua"></div></div>
      <div class="chart" style="margin-top:14px"><h4>Why it does what it does: a ball rolling over a hill</h4><div class="cap">Curve: the hill κa² − λa⁴/3. Dashed: the ball's energy r/3, set by the radiation. The gap between them is (speed of a)²</div><div id="uh"></div></div>
      <div class="chart" style="margin-top:14px"><h4>The twist: half a turn, seen from above</h4><div class="cap">Looking down the time axis at the green galaxy: blue before the bang, orange after</div><div id="tw1" class="pic"></div></div></div></div>
    <div class="card" id="unif"></div>
    <p class="src">In Lean: Einstein's equations with radiation are the ball's energy law a′² = (λa⁴ − 3κa² + r)/3 ({{einstein_iff_turning}}); a solution through the bang, odd in time, exists ({{exists_two_sheeted}}); for an odd a,
    running time backwards is a symmetry of the metric ({{pullback_reversal_of_odd}}); for κ &gt; 0 the ball clears the hill exactly when (3κ)² &lt; 4λr ({{close_to_flat_universe_iff}}), stands still on top exactly at (3κ)² = 4λr
    ({{static_universe_iff}}), and otherwise one universe recollapses while another bounces ({{far_from_flat_universe_iff}}). The curves are computed in this page from that equation.</p>
  </div>

  <div class="fig" id="torus-f">
    <h3>2. Time is a torus</h3>
    <p class="lede say">Now let time be a complex number. The scale factor becomes a pattern that repeats in two directions: along ordinary time, and along imaginary time, where the curvature acts with the opposite sign. One
    tile of the pattern holds everything, and a tile whose opposite edges are glued is a torus. Our whole history, from the bang to infinite size (or to the crunch), is half of one loop around it; the mirror history is
    the other half.</p>
    <div class="controls"><div class="ctl"><label for="uk2">curvature 3κ = <b id="uk2v"></b></label><input id="uk2" type="range" min="-3" max="3" step="0.02" value="0.6"></div></div>
    <div class="two"><div class="chart"><h4>The scale factor over complex time</h4><div class="cap">Orange where the real part of a is positive, blue where negative, stronger as |a| grows. Dots: bangs, a = 0. Rings: a infinite. Dashed box: one tile</div><div id="um" class="pic"></div></div>
      <div class="chart"><h4>The tile, glued</h4><div class="cap">The loop along the top is ordinary time. Front: our history. Back: the mirror's. A picture of the gluing, not to scale</div><canvas id="u3" style="display:block;width:100%" role="img" aria-label="the time torus"></canvas></div></div>
    <div class="card" id="umf"></div>
    <p class="src">In Lean: the scale factor over complex time exists ({{exists_complexUniverse}}) and its periods are a lattice, so time is a torus ({{exists_periodPair}}); along ordinary time it is Einstein's universe on both sides
    of the bang ({{isUniverse_near_bang}}); dividing the torus by a ↦ −a (the arrow: our side to the mirror side) gives a torus 2-isogenous to it ({{sheet_quotient_isogenous}}); at 3κ = 0 it is the square torus, with a
    quarter-turn symmetry that exchanges ordinary and imaginary time ({{turok_zero_iso}}). The gravitational entropy of Turok and Boyle is the action around these loops: picture 4. The lengths of the
    loops are: each is twice a conformal length ({{period_iff}}, {{real_period_iff}}), and each is a Gauss mean, √3π/M(2(λr)<sup>1/4</sup>, √(2√(λr) − 3κ)) for a universe that never turns ({{conformalLength_eq_mean}}), which is the time
    from the bang to infinite size ({{conformalLength_eq_integral}}), and √3π/M(√(3κ + 2√(λr)), √(3κ − 2√(λr))) from bang to crunch for one that recollapses ({{conformalLength_eq_mean_of_gt}}).</p>
  </div>

  <div class="fig" id="twist-f">
    <h3>3. Where the twist is</h3>
    <p class="lede say">The bang turns the universe half way round. A galaxy that was on one side before comes out on the opposite side, because a distance a in one direction, with a negative, is a distance |a| in the other direction. No one
    inside could feel it, since lengths depend only on a². On the torus it is the arrow a ↦ −a of picture 2, and for a universe close to flat, |3κ| &lt; 2, that arrow is slanted: half a loop along time and half a loop along imaginary time, both at
    once. Now say that the mirror side <i>is</i> our side. The torus is then glued to itself along the arrow, with half a twist in it, and time has to go round twice to close. For a closed universe this is the same as
    never turning back: the twist is there exactly when the universe grows for ever.</p>
    <div class="two"><div class="chart"><h4>The two sheets made one</h4><div class="cap" id="twc"></div><canvas id="tw2" style="display:block;width:100%" role="img" aria-label="the torus glued with a half twist"></canvas></div>
      <div class="card" id="tw3" style="margin:0"></div></div>
    <p class="src">In Lean: a ↦ −a, 1/a and −1/a are the three points of order two of the universe's curve and, on the scale factor, half-turns about three perpendicular axes ({{aeon_swaps_are_half_turns}}). As a matrix each half-turn done
    twice is −1, not 1, the rule of a spinning electron ({{quaternion_relations}}), and a ↦ −a is a boost by the imaginary amount iπ ({{sheetM_eq_boost}}). It keeps the direction of time ({{move_sheetM}}), so it is the turn and not the
    whole of their mirror, which also reverses time and exchanges left and right. <b>The twist is a theorem:</b> the glued torus is twisted exactly for (3κ)² &lt; 4λr ({{twisted_iff}}), the swap is then half a loop along each of
    the two times at once ({{half_loops}}), and for positive λ, κ and r that is exactly when no solution of Einstein's equations turns ({{twisted_iff_never_turns}}). Ordinary time alone performs the swap exactly for 3κ &gt; 2√(λr), the
    universe that recollapses ({{swap_real_iff}}).</p>
  </div>
  <div class="fig" id="ent-f">
    <h3>4. The entropy of a universe</h3>
    <p class="lede say">Hawking found that a black hole's entropy can be read from its history in imaginary time, which closes into a loop. Turok and Boyle do the same for a whole universe: go once round the loop of imaginary time and add
    up the action. The number you get is the universe's gravitational entropy. Going round the other way changes its sign, and they take the positive one. For a given dark energy, the size of a closed universe's entropy depends on one number, the curvature on the slider. A universe balanced on the edge, Einstein's static one, has none. The
    flatter space is, the more it has, without limit. So if universes are weighed by their entropy, flat ones win.</p>
    <div class="controls"><div class="ctl"><label for="ek">curvature 3κ/√(λr) = <b id="ekv"></b></label><input id="ek" type="range" min="-1.9" max="6" step="0.02" value="0.6"></div>
      <div class="ctl"><label for="ea">round the loop = <b id="eav"></b></label><input id="ea" type="range" min="0" max="1" step="any" value="0.09"></div><button type="button" class="btn" id="eab">go round</button></div>
    <div class="two"><div class="chart"><h4>One trip round the loop of imaginary time</h4><div class="cap" id="elc"></div><div id="el" class="pic"></div></div>
      <div class="chart"><h4>Entropy against curvature</h4><div class="cap">Closed universes, in units of de Sitter's entropy, both axes on log scales. Dashed: de Sitter. Everything above it lies left of 2, where the universe never turns back</div><div id="es"></div></div></div>
    <div class="card" id="ef"></div>
    <p class="src">In Lean: along any loop of imaginary time that avoids the points where a is infinite, their exponent iS/ħ is the same real number ({{exponent_eq}}), and every universe has such a loop ({{exists_loop}}). It is zero for the static
    universe ({{entropy_static}}), has their constant 8K(½)/√3 for a flat one, with no approximation ({{entropy_flat}}), tends to de Sitter's entropy as the radiation goes to zero ({{tendsto_deSitter}}), and grows without bound as a closed
    universe becomes flat ({{tendsto_flat}}, {{entropy_strictAnti}}). <b>First law:</b> counted with its sign, it changes with the radiation's energy at a rate equal to the length of the loop ({{first_law}}). Gravity's own energy is minus the radiation's, since the total is zero, so in gravity's energy
    the temperature is negative for a universe that never turns ({{temperature_neg}}) and positive for one that recollapses ({{temperature_pos}}), the signs Boyle and Turok found with the loop measured in ordinary time. <b>And</b> a closed universe with more
    entropy than de Sitter space never turns back ({{never_turns_of_deSitter_lt}}). <b>Not in Lean:</b> that this number counts states, which is Turok and Boyle's reading; the entropy of the radiation itself; and open universes with
    3κ &lt; −2√(λr).</p>
  </div>
</section>
'''

REC = r'''
  <div class="fig" id="free-f">
    <h3>5. Two kinds of bang</h3>
    <p class="lede say">Hartnoll's universe and Turok's start in different ways. In Turok's, all three directions of space open together from a point. In an epoch of Hartnoll's billiard, one direction is stretched without limit
    as you go back to the bang while the other two close, and the bang is a line rather than a point. Turok's free-boundary condition separates them: a certain rate, one for each direction, has to die away at the bang.</p>
    <div class="controls"><div class="ctl"><label for="fu">the billiard's epoch u = <b id="fuv"></b></label><input id="fu" type="range" min="1" max="5" step="0.05" value="2"></div></div>
    <div class="two"><div class="chart"><h4>Turok's bang: radiation, every side ∝ √t</h4><div class="cap">The same cube of space, going back toward the bang</div><div class="strip pic" id="fr"></div></div>
      <div class="chart"><h4>The billiard's bang: sides ∝ t<sup>p₁</sup>, t<sup>p₂</sup>, t<sup>p₃</sup></h4><div class="cap" id="fkc"></div><div class="strip pic" id="fk"></div></div></div>
    <div class="wide"><div class="chart"><h4>The rate that has to vanish at the bang</h4><div class="cap">K<sub>i</sub>μ = p<sub>i</sub> t<sup>p₁+p₂+p₃−1</sup> for each direction i; the bang is to the left</div><div id="fq"></div>
      <div class="key"><span><i class="sw" style="background:var(--ink)"></i>radiation, all three directions</span><span><i class="sw" style="background:var(--s1)"></i>billiard, side 1</span><span><i class="sw" style="background:var(--s2)"></i>side 2</span><span><i class="sw" style="background:var(--s3)"></i>side 3</span></div></div>
      <div class="card" id="ff"></div></div>
    <p class="src">In Lean: the rate is pᵢ t<sup>∑p−1</sup> ({{kasner_freeQuantity}}); it vanishes at the bang exactly when p = 0 or ∑p &gt; 1 ({{kasner_free_iff}}); radiation passes ({{radiation_free_metric}}); every epoch of the billiard has
    ∑p = 1 and fails ({{epoch_not_free}}).</p>
  </div>

  <div class="fig" id="hole-f">
    <h3>6. The black mirror</h3>
    <p class="lede say">Turok's black hole has no inside. Walk toward the horizon and space narrows to a throat; walk on and it opens again into a copy of the outside. The rate at which a clock there ticks, seen from far away, falls to
    zero at the throat and comes out with the opposite sign, just as the scale factor does at the bang.</p>
    <div class="controls"><div class="ctl"><label for="hs">distance from the throat σ = <b id="hsv"></b></label><input id="hs" type="range" min="0" max="7" step="any" value="4"></div><button type="button" class="btn" id="hsb">walk away</button></div>
    <div class="two"><div class="chart"><h4>Two outsides joined at the horizon</h4><div class="cap">Each circle is a sphere around the hole, radius r(σ) = 2m(1 + (σ/4m)²); the throat is the horizon, r = 2m</div><div id="hf" class="pic"></div></div>
      <div><div class="chart"><h4>The clock rate passes through zero</h4><div class="cap">N = √(2m/r) · σ/4m, whose square is 1 − 2m/r</div><div id="hn"></div></div><div class="card" id="hff" style="margin-top:14px"></div></div></div>
    <p class="src">In Lean: 1 − 2m/r = (2m/r)(σ/4m)² and r(−σ) = r(σ) ({{mirror_coordinate}}). That nature's black holes are mirrors is Tzanavaris, Boyle and Turok's proposal, not a theorem; the tree also builds the ordinary
    hole, inside included ({{kerr_whole_isVacuum}}).</p>
  </div>

  <div class="fig" id="ray-f">
    <h3>7. Why 36 extra fields</h3>
    <p class="lede say">Every quantum field shakes even in empty space, and the shaking feeds back on gravity in three sums. Matter particles pull the first sum down, light and the other forces push it up, and with the known particles alone
    none of the three is zero. Turok's extra scalars are what is needed to cancel all three at once, and with 12 force fields the count is forced: 48 matter fields, three generations of 16, and 36 scalars.</p>
    <div class="controls"><div class="ctl"><label for="rh">matter fields n½ = <b id="rhv"></b></label><input id="rh" type="range" min="0" max="96" step="1" value="48"></div>
      <div class="ctl"><label for="rs">extra scalars n₀′ = <b id="rsv"></b></label><input id="rs" type="range" min="0" max="72" step="1" value="0"></div>
      <div class="ctl"><label for="r0">ordinary scalars n₀ = <b id="r0v"></b></label><input id="r0" type="range" min="0" max="8" step="1" value="0"></div><button type="button" class="btn" id="rsb">bring in the 36</button></div>
    <div class="wide"><div class="chart"><h4>The three sums, piece by piece</h4><div class="cap">Above the line: what pushes up; below: what pulls down. The narrow bar beside each stack is the total</div><div id="ry" class="pic"></div>
      <div class="key"><span><i class="sw" style="background:var(--s1)"></i>12 force fields</span><span><i class="sw" style="background:var(--s2)"></i>matter</span><span><i class="sw" style="background:var(--s3)"></i>extra scalars</span><span><i class="sw" style="background:var(--muted)"></i>ordinary scalars</span></div></div><div class="card" id="ryf"></div></div>
    <p class="src">In Lean: the three sums vanish together exactly when n½ = 4n₁, n₀′ = 3n₁ and n₀ = 0 ({{btv_fixed_ray}}), and (12, 48, 0, 36) is that point ({{btv_standard_model}}). The weights in the sums are the paper's calculation and are
    inputs to the Lean.</p>
  </div>

  <div class="fig" id="ghost-f">
    <h3>8. What a ghost is for</h3>
    <p class="lede say">Add a second, faster term to gravity's equation and the force carrier splits in two: the graviton, and a heavy partner that enters with a minus sign, the ghost. At long distance only the graviton is felt. At short
    distance the two nearly cancel, and what is left falls so fast that the infinities of quantum gravity are tamed. The minus sign is the price, and Turok's hidden parity is his way of paying it.</p>
    <div class="controls"><div class="ctl"><label for="gm">ghost mass M = <b id="gmv"></b></label><input id="gm" type="range" min="0" max="1.5" step="any" value="0.6"></div></div>
    <div class="wide"><div class="chart"><h4>Graviton minus ghost</h4><div class="cap">Strength of each term against momentum k, both on log scales; long distance is to the left</div><div id="gp"></div>
      <div class="key"><span><i class="sw" style="background:var(--s1)"></i>graviton, 1/k²</span><span><i class="sw" style="background:var(--s2)"></i>ghost, 1/(k² + M²), subtracted</span><span><i class="sw" style="background:var(--ink)"></i>what is left</span></div></div><div class="card" id="gpf"></div></div>
    <p class="src">In Lean: 1/(k²(k² + M²)) = (1/M²)(1/k² − 1/(k² + M²)) ({{ghost_pole}}). The parity and the Born rule that go with the minus sign are picture 9.</p>
  </div>
  <div class="fig" id="field-f">
    <h3>9. Turok's field in one plane: φ⁴, Ward identity, Krein index, Born rule</h3>
    <p class="lede say">Behind the ghost there is an ordinary field with two components, Ω and Υ (upsilon), and a φ⁴ interaction, ½λ²Ω²Υ². Everything Turok uses can be read off the plane of those two components. Its upright direction, T, is a normal
    particle. Its sideways direction, X, is the ghost: moving that way counts as negative.</p>
    <div class="controls"><div class="ctl"><label for="fs">shift the field: φ ↦ φ + c, c = <b id="fsv"></b></label><input id="fs" type="range" min="-1.2" max="1.2" step="any" value="0.45"></div>
      <div class="ctl"><label for="fb">bending of the field □Ω = <b id="fbv"></b></label><input id="fb" type="range" min="-2" max="2" step="any" value="1.2"></div>
      <div class="ctl"><label for="fn">number of modes = <b id="fnv"></b></label><input id="fn" type="range" min="1" max="16" step="1" value="6"></div><button type="button" class="btn" id="fsb">shift it</button></div>
    <div class="two"><div class="chart"><h4>The plane of the field</h4><div class="cap">Orange: positive norm, a particle. Blue: negative norm, a ghost. The two diagonals are Ω = 0 and Υ = 0, where the norm is zero. Dot: the field; ring: its image under ghost parity, Ω ↔ Υ</div><div id="fp" class="pic"></div></div>
      <div class="chart"><h4>Born rule: the chances add to one, but one can be negative</h4><div class="cap">A particle goes through a process that mixes it with its ghost by the amount c. Bars: chance of finding the particle, chance of finding the ghost, and their sum</div><div id="fr2" class="pic"></div>
        <p class="note" id="frn"></p></div></div>
    <div class="three"><div class="chart"><h4>φ⁴ becomes Turok's square</h4><div class="cap">The φ⁴ density as Υ varies, at λ = Ω = 1. Υ settles at the lowest point, and what is left there is −½(□Ω/λΩ)², his perfect square</div><div id="fq4"></div></div>
      <div class="chart"><h4>Ward identity: one φ⁴ term survives</h4><div class="cap">How much each quartic term grows or shrinks when the field is shifted, in powers of e</div><div id="fw4" class="pic"></div></div>
      <div class="chart"><h4>Krein index: one ghost for each mode</h4><div class="cap">Each mode of the field has one positive direction and one negative</div><div id="fk4" class="pic"></div></div></div>
    <div class="card" id="ffc"></div>
    <p class="src">In Lean, on the paper's own objects. <b>φ⁴:</b> integrating out Υ turns the φ⁴ field into −½(□φ + λ(∂φ)²)² ({{phi4_is_square}}, {{complete_square}}); in T and X it is the O(1, 1) model (T² − X²)² at coupling
    g = −3λ² ({{phi4_coupling}}). <b>Ward identity:</b> the shift is the boost Ω ↦ e<sup>s</sup>Ω, Υ ↦ e<sup>−s</sup>Υ ({{shift_is_boost}}) with a conserved current ({{current_conserved}}); it allows only Ω²Υ² among the quartic terms
    ({{ward_quartic}}), so any correction it allows gives a perfect square again, with λ moved ({{ward_protects_square}}). <b>Krein index:</b> n modes have index n ({{krein_index}}). <b>Born rule:</b> Prob(A) = tr(A†A) adds up to one
    ({{born_total}}), can be negative ({{born_negative}}), and is positive for a ghost-even process ({{born_ghost_even}}) and under weak ghost symmetry, A = B + C with C null and orthogonal to B ({{born_weak}}); with two normal directions that split exists whenever the norm is not negative (<span class="mono">weakGhost_iff</span>). <b>Not in Lean:</b> the path
    integral, the running of λ, and that the processes of the real theory satisfy weak ghost symmetry, which the paper shows without loops. These four are read from the tree's notes on the ghost-parity paper, whose text is not on disk, and from the
    four-derivative paper, which was read whole.</p>
  </div>
'''

JS = r'''
// ==== the universe in pictures (scripts/turokfigs.py). Units λ = r = 1; k3 = 3κ
const G0 = Math.sqrt(1 / 3), agm = (a, b) => { for (let i = 0; i < 60; i++){ const c = (a + b) / 2; b = Math.sqrt(a * b); a = c; } return a; };
// real time: how the solution from the bang ends. pole: a reaches infinity at P/2; turn: a turns at P/4 and is back at zero at P/2; still: 3κ = 2, a → 1
function clockOf(k3){ const d = k3 * k3 - 4; if (Math.abs(d) < 1e-9) return k3 > 0 ? {kind: 'still'} : {kind: 'pole', P: Math.PI / G0, single: true};
  if (d < 0) return {kind: 'pole', P: Math.PI / (G0 * agm(Math.sqrt((1 - k3 / 2) / 2), 1))};
  const s = Math.sqrt(d), A1 = (k3 + s) / 2, A2 = 1 / A1; if (k3 < 0) return {kind: 'pole', P: Math.PI / (G0 * agm(Math.sqrt(-A1), Math.sqrt(-A2)))};
  return {kind: 'turn', P: 2 * Math.PI / (G0 * agm(Math.sqrt(A1), Math.sqrt(A1 - A2))), max: Math.sqrt(A2), other: Math.sqrt(A1)}; }
// the solution by Runge–Kutta from a(0) = 0, a'(0) = √(1/3), a'' = a(2a² − 3κ)/3, until a > cap or η = end
function solveA(k3, end, cap){ const n = 4000, h = end / n, F = a => a * (2 * a * a - k3) / 3, T = [[0, 0, G0]]; let a = 0, v = G0;
  for (let i = 1; i <= n; i++){ const k1 = v, l1 = F(a), k2 = v + h / 2 * l1, l2 = F(a + h / 2 * k1), k3_ = v + h / 2 * l2, l3 = F(a + h / 2 * k2), k4 = v + h * l3, l4 = F(a + h * k3_);
    a += h / 6 * (k1 + 2 * k2 + 2 * k3_ + k4); v += h / 6 * (l1 + 2 * l2 + 2 * l3 + l4); T.push([i * h, a, v]); if (Math.abs(a) > cap) break; } return T; }
// the same function on complex time as a quotient of theta functions on the rectangle P × iQ
function thetaA(k3){ const R = clockOf(k3), I = clockOf(-k3); if (R.kind === 'still' || I.kind === 'still' || R.single || I.single) return null; const P = R.P, Q = I.P, rho = Q / P;
  const zeros = R.kind === 'turn' ? [P / 2, 0] : I.kind === 'turn' ? [0, Q / 2] : [P / 2, Q / 2], poles = R.kind === 'turn' ? [[0, Q / 2], [P / 2, -Q / 2]] : I.kind === 'turn' ? [[P / 2, 0], [-P / 2, Q / 2]] : [[P / 2, 0], [0, Q / 2]];
  const w = Array.from({length: 14}, (_, n) => (n % 2 ? -2 : 2) * Math.exp(-Math.PI * rho * (n + 0.5) ** 2));
  const th = (x, y) => { const u = Math.PI * x / P, v = Math.PI * y / P; let a = 0, b = 0; for (let n = 0; n < 14; n++){ const m = 2 * n + 1; a += w[n] * Math.sin(m * u) * Math.cosh(m * v); b += w[n] * Math.cos(m * u) * Math.sinh(m * v); } return [a, b]; };
  let d0 = 0; w.forEach((c, n) => { d0 += c * (2 * n + 1) * Math.PI / P; });
  const mul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], div = (a, b) => { const d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; };
  const raw = (x, y) => div(mul(th(x, y), th(x - zeros[0], y - zeros[1])), mul(th(x - poles[0][0], y - poles[0][1]), th(x - poles[1][0], y - poles[1][1])));
  const s = div(mul([d0, 0], th(-zeros[0], -zeros[1])), mul(th(-poles[0][0], -poles[0][1]), th(-poles[1][0], -poles[1][1]))), C = div([G0, 0], s);
  return {P, Q, R, I, zeros, poles, f: (x, y) => mul(C, raw(x, y))}; }
// the theorem's value of a loop, conformalLength_eq_mean(_of_gt) at λ = r = 1
const loopOf = k3 => 2 * Math.sqrt(3) * Math.PI / (k3 < 2 ? agm(2, Math.sqrt(2 - k3)) : agm(Math.sqrt(k3 + 2), Math.sqrt(k3 - 2)));
let UNIV = null;
function setUniverse(k3){ const R = clockOf(k3), end = R.kind === 'still' ? 7 : R.kind === 'turn' ? R.P / 2 : R.P / 2 * 0.9995, T = solveA(k3, end, 2.4), show = T[T.length - 1][0], n = T.length - 1;
  const at = t => { const s = t < 0 ? -1 : 1, x = Math.min(n, Math.abs(t) / show * n), i = Math.min(n - 1, Math.floor(x)), f = x - i; return [s * (T[i][1] + f * (T[i + 1][1] - T[i][1])), T[i][2] + f * (T[i + 1][2] - T[i][2])]; };
  const err = Math.max(...T.map(([, a, v]) => Math.abs(v * v - (a ** 4 - k3 * a * a + 1) / 3) / (1 + a ** 4))), Th = thetaA(k3);
  const cmp = Th ? Math.max(...T.filter((_, i) => i % 200 === 0).map(([t, a]) => Math.abs(Th.f(t, 0)[0] - a) / (1 + a * a))) : 0;
  UNIV = {k3, R, T, show, at, err, cmp, Th, amax: Math.max(...T.map(p => p[1]))}; }
function drawUniverse(){ const {k3, R, show, at, amax, T} = UNIV, tn = +$('ut').value * show, [a, v] = at(tn), us = 'var(--s2)', them = 'var(--s1)'; $('ukv').textContent = k3.toFixed(2); $('utv').textContent = tn.toFixed(2);
  const W = 520, H = 580, sx = Math.min(215 / amax, 240), q = R.kind === 'turn' ? [0.12, 0.25, 0.5, 0.75, 0.88] : [0.2, 0.4, 0.6, 0.8, 1];
  const F = funnel({t0: -show, t1: show, f: t => at(t)[0], W, H, sx, top: 80, bottom: 80, lines: 14, mark: GAL, col: t => t > 0 ? us : them, rings: [...q.flatMap(x => [{t: x * show, c: us, o: .55}, {t: -x * show, c: them, o: .55}]), {t: tn, c: us, w: 2.5, fill: true}, {t: -tn, c: them, w: 2.5, fill: true}]});
  const y0 = F.Y(0), yn = F.Y(tn), ym = F.Y(-tn), top = R.kind === 'turn' ? 'the crunch: size zero again' : R.kind === 'still' ? 'it creeps toward a fixed size and never arrives' : 'on to infinite size', near = Math.abs(yn - y0) < 26, g1 = F.at(tn, GAL), g0 = F.at(-tn, GAL), rx = Math.abs(a) * sx;
  const lab = (x, y, s, anc, c = '') => `<text x="${x.toFixed(0)}" y="${y.toFixed(0)}" text-anchor="${anc}" ${c}>${s}</text>`;
  $('uf').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="space and its mirror image on the two sides of the bang">${F.svg}<circle cx="${F.cx}" cy="${y0}" r="4" fill="var(--ink)"/><circle cx="${g1[0]}" cy="${g1[1]}" r="6.5" fill="var(--s3)" stroke="var(--panel)" stroke-width="1.5"/><circle cx="${g0[0]}" cy="${g0[1]}" r="6.5" fill="var(--s3)" stroke="var(--panel)" stroke-width="1.5"/>${lab(F.cx + 14, y0 + 4, 'the bang, a = 0', 'start', 'class="ink"')}
    ${near ? '' : lab(8, yn + 4, 'now', 'start', 'class="ink"') + `<line x1="34" y1="${yn}" x2="${F.cx - rx - 4}" y2="${yn}" stroke="var(--muted)" stroke-dasharray="2 4"/>` + lab(8, ym + 4, 'its mirror image', 'start', 'class="ink"') + (F.cx - rx - 4 > 100 ? `<line x1="98" y1="${ym}" x2="${F.cx - rx - 4}" y2="${ym}" stroke="var(--muted)" stroke-dasharray="2 4"/>` : '')}
    ${lab(F.cx, 16, top, 'middle')}${lab(F.cx, H - 8, 'the same, mirrored', 'middle')}<path d="M${W - 14},${y0 - 40}v-90" stroke="var(--muted)" stroke-width="1.4"/><path d="M${W - 19},${y0 - 123}l5,-9l5,9z" fill="var(--muted)"/><text transform="translate(${W - 22},${y0 - 60}) rotate(-90)" font-size="12">time</text></svg>`;
  const ym2 = Math.min(2.4, amax * 1.12), P = T.filter((_, i) => i % 20 === 0 || i === T.length - 1);
  plot($('ua'), {w: 480, h: 230, x: {min: -show * 1.02, max: show * 1.02, label: 'conformal time η'}, y: {min: -ym2, max: ym2, label: 'a'}, aria: 'the scale factor through the bang',
    series: [{pts: [[0, -ym2], [0, ym2]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: [[-show, 0], [show, 0]], line: true, r: 0, color: 'var(--muted)'}, {pts: P.map(p => [p[0], p[1]]), line: true, r: 0, color: us}, {pts: P.map(p => [-p[0], -p[1]]), line: true, r: 0, color: them}, {pts: [[tn, a, 'now']], r: 5.5, color: us}, {pts: [[-tn, -a, 'its mirror image']], r: 5.5, color: them}]});
  const V = x => (k3 * x * x - x ** 4) / 3, X = Math.max(1.75, R.other ? R.other * 1.12 : 0), top2 = Math.max(1 / 3, k3 > 0 ? k3 * k3 / 12 : 0), lo = k3 < 0 ? -1.4 : -0.55, xs = Array.from({length: 161}, (_, i) => -X + 2 * X * i / 160), hy = top2 + 0.2, inn = Math.abs(a) <= X && V(a) > lo;
  plot($('uh'), {w: 480, h: 240, x: {min: -X, max: X, label: 'a'}, y: {min: lo, max: hy, label: 'height'}, aria: 'the hill and the energy of the ball',
    series: [{pts: [[-X, 1 / 3], [X, 1 / 3]], line: true, r: 0, dash: true, color: 'var(--ink)'}, {pts: xs.map(x => [x, V(x)]), line: true, r: 0, color: 'var(--muted)'}, ...(inn ? [{pts: [[a, V(a)], [a, 1 / 3]], line: true, r: 0, color: us}, {pts: [[-a, V(a)], [-a, 1 / 3]], line: true, r: 0, color: them}, {pts: [[a, V(a), 'our side']], r: 6.5, color: us}, {pts: [[-a, V(a), 'the mirror side']], r: 6.5, color: them}] : (() => { const e = xs.filter(x => V(x) >= lo).pop(); return [{pts: [[e, lo, 'rolled off the picture']], r: 6.5, open: true, color: us}, {pts: [[-e, lo, 'rolled off the picture']], r: 6.5, open: true, color: them}]; })())]});
  const fate = R.kind === 'still' ? ['3κ = 2: exactly balanced on the edge', "the ball climbs toward the top of the hill and never gets there; sitting on top is Einstein's static universe, a = 1"]
    : R.kind === 'turn' ? ['3κ > 2: far from flat, it recollapses', `the energy is below the hilltop, so the ball rolls back at a = ${R.max.toFixed(3)}. With the same numbers another universe comes in from infinite size and bounces at a = ${R.other.toFixed(3)}`]
    : k3 > 0 ? ['0 < 3κ < 2: close to flat, it never turns', 'the energy is above the hilltop: the ball slows near the top, clears it and rolls on for ever' + (k3 > 1.7 ? '; this close to 2 it nearly stalls there' : '')] : k3 === 0 ? ['3κ = 0: flat space', 'no hill in the way: it grows for ever'] : ['3κ < 0: open, saddle-shaped space', 'the ground falls away on both sides: it grows for ever'];
  $('unif').dataset.v = [UNIV.err, UNIV.cmp].map(x => x.toExponential(1)).join(); $('unif').innerHTML = `<div class="kv"><span>what happens</span><b>${fate[0]}</b><span>why</span><b style="font-weight:400">${fate[1]}</b><span>${R.kind === 'turn' ? 'the crunch' : 'infinite size'}</span><b>${R.kind === 'still' ? 'never' : `at η = ${(R.P / 2).toFixed(4)}` + (R.kind === 'pole' ? ', a finite conformal time' : '')}</b>
    <span>check</span><b style="font-weight:400">the energy law holds along the curve within ${ten(UNIV.err)}${UNIV.Th ? `, and the curve agrees with its theta-function formula within ${ten(UNIV.cmp)}` : ''}</b></div>`; }
const shade = (a, p) => { const m = Math.hypot(a[0], a[1]), t = isFinite(m) ? a[0] / (0.55 + m) : 0; return mixc(p.mid, t >= 0 ? p.us : p.them, Math.min(1, Math.abs(t) * 1.05)); };
let TOR = null;
function drawTorusMap(){ const Th = UNIV.Th; $('uk2v').textContent = UNIV.k3.toFixed(2); TOR = null; const cv = $('u3');
  if (!Th){ $('um').innerHTML = '<p class="note">At 3κ = ±2 one loop of the torus becomes infinitely long: two roots meet and the torus pinches. Move the slider off the edge.</p>'; cv.width = 10; cv.height = 6; $('umf').innerHTML = '<div class="kv"><span>the torus</span><b>pinched</b></div>'; drawTwist(); return; }
  const {P, Q, f} = Th, p = pal(), M = 470, k = Math.min(M / (2 * P), 420 / (2 * Q)), w = 2 * P * k, h = 2 * Q * k, x0 = -0.75 * P, y1 = 1.25 * Q, nx = Math.max(40, Math.round(w / 2.6)), ny = Math.max(40, Math.round(h / 2.6)), c = document.createElement('canvas'); c.width = nx; c.height = ny; const g = c.getContext('2d'), im = g.createImageData(nx, ny);
  for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++){ const rgb = shade(f(x0 + 2 * P * (i + 0.5) / nx, y1 - 2 * Q * (j + 0.5) / ny), p), n = 4 * (j * nx + i); im.data[n] = rgb[0]; im.data[n + 1] = rgb[1]; im.data[n + 2] = rgb[2]; im.data[n + 3] = 255; } g.putImageData(im, 0, 0);
  const X = x => (x - x0) * k, Y = y => (y1 - y) * k, L = (M - w) / 2, mk = []; let s = '';
  for (let a = -2; a <= 2; a++) for (let b = -2; b <= 2; b++){ for (const z of [[0, 0], Th.zeros]) mk.push([z[0] + a * P, z[1] + b * Q, 0]); for (const z of Th.poles) mk.push([z[0] + a * P, z[1] + b * Q, 1]); }
  const seen = new Set(); mk.forEach(([x, y, t]) => { const px = X(x), py = Y(y), id = px.toFixed(0) + ',' + py.toFixed(0); if (px < -1 || px > w + 1 || py < -1 || py > h + 1 || seen.has(id)) return; seen.add(id); s += t ? `<circle cx="${px}" cy="${py}" r="5" fill="var(--panel)" stroke="var(--ink)" stroke-width="1.8"/>` : `<circle cx="${px}" cy="${py}" r="4.6" fill="var(--ink)" stroke="var(--panel)" stroke-width="1.2"/>`; });
  const halo = 'paint-order="stroke" stroke="var(--panel)" stroke-width="3.5" stroke-linejoin="round"', T = (x, y, t, a = 'start') => `<text class="ink" x="${x}" y="${y}" text-anchor="${a}" ${halo}>${t}</text>`, end = Th.R.kind === 'turn' ? 'crunch' : 'infinite size';
  const ln = (x1, y1_, x2, y2, c, w_, d = '') => `<line x1="${X(x1)}" y1="${Y(y1_)}" x2="${X(x2)}" y2="${Y(y2)}" stroke="${c}" stroke-width="${w_}" ${d}/>`, ax = X(Th.zeros[0]), ay = Y(Th.zeros[1]), len = Math.hypot(ax - X(0), ay - Y(0)), ux = (ax - X(0)) / len, uy = (ay - Y(0)) / len, tx = ax - ux * 9, ty = ay - uy * 9;
  $('um').innerHTML = `<svg viewBox="0 0 ${M} ${(h + 4).toFixed(0)}" role="img" aria-label="the scale factor over complex time"><g transform="translate(${L},2)"><image href="${c.toDataURL()}" width="${w}" height="${h}" preserveAspectRatio="none"/><rect x="${X(-0.25 * P)}" y="${Y(0.75 * Q)}" width="${P * k}" height="${Q * k}" fill="none" stroke="var(--ink)" stroke-width="1.6" stroke-dasharray="6 4"/>
    ${ln(x0, 0, x0 + 2 * P, 0, 'var(--ink)', .7)}${ln(0, y1 - 2 * Q, 0, y1, 'var(--ink)', .7)}${ln(0, 0, P / 2, 0, 'var(--ink)', 3.4)}<line x1="${X(0) + ux * 8}" y1="${Y(0) + uy * 8}" x2="${tx}" y2="${ty}" stroke="var(--ink)" stroke-width="1.5"/><path d="M${tx - ux * 9 - uy * 4.5},${ty - uy * 9 + ux * 4.5}L${tx},${ty}L${tx - ux * 9 + uy * 4.5},${ty - uy * 9 - ux * 4.5}Z" fill="var(--ink)"/>${s}
    ${T(X(0) - 8, Y(0) + 17, 'bang', 'end')}${T(X(P / 4), Y(0) + 17, 'our history', 'middle')}${T(X(P / 2) + 8, Y(0) + 17, end)}${T(X(0) - 7, 14, 'imaginary time ↑', 'end')}${T(w - 4, Y(0) - 8, 'time →', 'end')}${T(ax + 9, ay - 8, 'a ↦ −a')}</g></svg>`;
  const sq = Math.abs(P - Q) < 1e-9; $('umf').dataset.v = [P, Q].map(v => v.toFixed(5)).join(); const per = Math.max(...[[.13, .21], [.31, -.17], [-.22, .4]].map(([a, b]) => { const u = f(a * P, b * Q), v = f((a + 1) * P, (b + 1) * Q), n = f(a * P + Th.zeros[0], b * Q + Th.zeros[1]); return Math.max(Math.hypot(u[0] - v[0], u[1] - v[1]), Math.hypot(u[0] + n[0], u[1] + n[1])); }));
  $('umf').innerHTML = `<div class="kv"><span>loop in ordinary time</span><b>${P.toFixed(4)}, twice the universe’s conformal length</b><span>loop in imaginary time</span><b>${Q.toFixed(4)}${sq ? ', equal: the square torus' : ', twice that of the universe of opposite curvature'}</b><span>by the theorem</span><b style="font-weight:400">${loopOf(UNIV.k3).toFixed(4)} and ${loopOf(-UNIV.k3).toFixed(4)}, from Gauss’s mean of the two square roots</b><span>swap the sign of 3κ</span><b style="font-weight:400">the two loops trade places</b><span>check</span><b style="font-weight:400">a repeats over one tile, and changes sign along the arrow, within ${ten(per)}</b></div>`;
  const NU = 96, NV = 40, G = []; for (let i = 0; i < NU; i++){ G.push([]); for (let j = 0; j < NV; j++) G[i].push(shade(f((i + 0.5) / NU * P, (j + 0.5) / NV * Q), p)); } TOR = {G, p}; drawTorus(); }
function drawTorus(){ if (!TOR) return drawTwist(); const {G, p} = TOR, tn = +$('ut').value * UNIV.show / UNIV.Th.P, k = p.css, turn = UNIV.R.kind === 'turn';
  torus3($('u3'), {G, p, u0: .25, curves: [{f: t => [t / 2, 0], c: k(p.ink), w: 7}, {f: t => [.5 + t / 2, 0], c: k(p.ink), w: 4, dash: [12, 9]}], dots: [{u: 0, v: 0, r: 10, fill: k(p.ink), line: k(p.mid)}, {u: .5, v: 0, r: 10, fill: k(turn ? p.ink : p.mid), line: k(turn ? p.mid : p.ink)}, {u: tn, v: 0, r: 13, fill: k(p.us), line: k(p.ink)}, {u: -tn, v: 0, r: 13, fill: k(p.them), line: k(p.ink)}],
    labels: [{s: 'bang', u: 0, v: 0, dx: -18, dy: -18}, {s: turn ? 'crunch' : 'infinite size', u: .5, v: 0, dx: 10, dy: -20}, {s: 'our history', u: .25, v: 0, dy: 38}, {s: 'the mirror history', u: .75, v: 0, dy: -18}]}); drawTwist(); }
// ---- the twist: the half-turn seen from above; the torus with the two sheets made one; the three half-way shifts
const GAL = -0.9;
function drawTwist(){ const {show, at, amax, Th} = UNIV, tn = +$('ut').value * show, a = at(tn)[0], W = 340, c = W / 2, S = 128 / amax, q = 0.6, X = (r, f) => (c + r * S * Math.cos(f)).toFixed(1), Y = (r, f) => (c - r * S * Math.sin(f)).toFixed(1), R0 = 146, P = (f, r = R0) => `${(c + r * Math.cos(f)).toFixed(1)},${(c - r * Math.sin(f)).toFixed(1)}`;
  let s = `<circle cx="${c}" cy="${c}" r="${(amax * S).toFixed(1)}" fill="none" stroke="var(--line)"/>`; for (let i = 0; i < 12; i++){ const f = q + Math.PI * i / 12; if (i) s += `<line x1="${X(amax, f)}" y1="${Y(amax, f)}" x2="${X(-amax, f)}" y2="${Y(-amax, f)}" stroke="var(--ink)" stroke-width=".8" opacity=".25"/>`; }
  s += `<circle cx="${c}" cy="${c}" r="${(Math.abs(a) * S).toFixed(1)}" fill="var(--ink)" fill-opacity=".04" stroke="var(--muted)" stroke-width="1.6"/><line x1="${X(-amax, q)}" y1="${Y(-amax, q)}" x2="${c}" y2="${c}" stroke="var(--s1)" stroke-width="3"/><line x1="${c}" y1="${c}" x2="${X(amax, q)}" y2="${Y(amax, q)}" stroke="var(--s2)" stroke-width="3"/><circle cx="${c}" cy="${c}" r="4.5" fill="var(--ink)"/>
    <path d="M${P(q + Math.PI - .06)}A${R0},${R0} 0 0 1 ${P(q + .1)}" fill="none" stroke="var(--s3)" stroke-width="2.4"/><path d="M${P(q + .02)}L${P(q + .13, R0 - 6)}L${P(q + .13, R0 + 6)}Z" fill="var(--s3)"/><text class="ink" x="${c - 34}" y="16" text-anchor="middle">half a turn</text>
    <circle cx="${X(-a, q)}" cy="${Y(-a, q)}" r="7" fill="var(--s1)" stroke="var(--panel)" stroke-width="1.5"/><circle cx="${X(a, q)}" cy="${Y(a, q)}" r="7" fill="var(--s2)" stroke="var(--panel)" stroke-width="1.5"/><text x="${c + 8}" y="${c + 18}">bang</text>`;
  const lx = +X(-amax, q), ly = +Y(-amax, q), rx = +X(amax, q), ry = +Y(amax, q); s += `<text class="ink" x="${lx + 4}" y="${ly + 20}">before</text><text class="ink" x="${rx - 6}" y="${ry - 2}" text-anchor="end">after</text>`;
  $('tw1').innerHTML = `<svg viewBox="0 0 ${W} ${W}" style="max-width:260px;margin:0 auto;--fs:16px" role="img" aria-label="a galaxy passing through the bang to the opposite side">${s}</svg>`;
  const cv = $('tw2'); if (!Th){ cv.width = 10; cv.height = 6; $('tw3').innerHTML = '<p class="note" style="margin:0">On the edge 3κ = ±2 the torus is pinched and there is nothing to glue.</p>'; $('twc').textContent = ''; return; }
  const p = pal(), k = p.css, {P: PP, Q, f, zeros} = Th, way = zeros[0] > 0 ? (zeros[1] > 0 ? 'both' : 'time') : 'imag', NU = 96, NV = 40, key = UNIV.k3 + k(p.mid);
  const eta = (u, v) => way === 'both' ? [u * PP / 2, (v - u / 2) * Q] : way === 'time' ? [u * PP / 2, v * Q] : [u * PP, v * Q / 2];
  if (!TWI || TWI.key !== key){ const G = []; for (let i = 0; i < NU; i++){ G.push([]); for (let j = 0; j < NV; j++){ const z = f(...eta((i + .5) / NU, (j + .5) / NV)), m = Math.hypot(z[0], z[1]), t = isFinite(m) ? m / (1 + m) : 1; G[i].push(mixc(p.mid, mixc(p.muted, p.mid, .25), .15 + .85 * t)); } } TWI = {key, G}; }
  const t0 = tn / PP, on2 = x => way === 'both' ? [2 * x, x] : way === 'time' ? [2 * x, 0] : [x, 0], end = on2(.5), tr = way === 'time';
  torus3(cv, {G: TWI.G, p, u0: 0, curves: way === 'time' ? [{f: t => on2(t / 2), c: k(p.us), w: 8}] : [{f: t => on2(.5 + t / 2), c: k(p.them), w: 8}, {f: t => on2(t / 2), c: k(p.us), w: 8}], dots: [{u: 0, v: 0, r: 11, fill: k(p.ink), line: k(p.mid)}, ...(tr ? [] : [{u: end[0], v: end[1], r: 11, fill: k(p.mid), line: k(p.ink)}]), {u: on2(t0)[0], v: on2(t0)[1], r: 13, fill: k(p.us), line: k(p.ink)}],
    labels: [{s: tr ? 'bang = crunch' : 'bang', u: 0, v: 0, dy: -22}, ...(tr ? [] : [{s: 'infinite size', u: end[0], v: end[1], dy: way === 'both' ? 44 : -20}])]});
  $('twc').textContent = {both: 'The two sheets are now one. The tube is glued with half a twist, so our history (orange) ends on the far side of the tube, and it takes the mirror history (blue) and a second time round to get back to the bang', time: 'The two sheets are now one, and there is no twist: a universe that recollapses is back at the start after one time round', imag: 'The two sheets are now one, and there is no twist: time closes after one time round, our history in front of the mirror’s'}[way];
  const cdiv2 = (x, y) => { const d = y[0] * y[0] + y[1] * y[1]; return [(x[0] * y[0] + x[1] * y[1]) / d, (x[1] * y[0] - x[0] * y[1]) / d]; }, T = [[.11, .07], [.19, -.13], [-.08, .21]], E = (h, g) => Math.max(...T.map(([u, v]) => { const z = f(u * PP, v * Q), w = f(u * PP + h[0], v * Q + h[1]), e = g(z); return Math.hypot(w[0] - e[0], w[1] - e[1]) / (1 + Math.hypot(e[0], e[1])); }));
  const maps = [['−a', z => [-z[0], -z[1]], 'the bang’s mirror'], ['1/a', z => cdiv2([1, 0], z), 'big and small trade places'], ['−1/a', z => cdiv2([-1, 0], z), 'Penrose’s step from one aeon to the next']], half = [['half way along time', [PP / 2, 0]], ['half way along imaginary time', [0, Q / 2]], ['half way along both', [PP / 2, Q / 2]]]; let worst = 0;
  const rows = half.map(([n, h]) => { const b = maps.map(m => [E(h, m[1]), m]).sort((x, y) => x[0] - y[0])[0]; worst = Math.max(worst, b[0]); return `<span>${n}</span><b>a ↦ ${b[1][0]}<span style="font-weight:400">, ${b[1][2]}</span></b>`; }).join('');
  $('tw3').dataset.v = worst.toExponential(1); $('tw3').innerHTML = `<h4 style="margin:0 0 6px;font-size:14px">The three half-turns on the torus</h4><div class="kv">${rows}<span>check</span><b style="font-weight:400">each holds within ${ten(worst)}</b></div><p class="note" style="margin:10px 0 0">Doing one of them twice is a full loop, so it changes nothing. Doing two different ones gives the third.</p>`; }
let TWI = null;
{ const set = v => { $('uk').value = v; $('uk2').value = v; setUniverse(+$('uk').value); drawUniverse(); drawTorusMap(); };
  $('upre').innerHTML = [['flat', 0], ['closed, still close to flat', 1.2], ['almost stalls', 1.96], ['stalls at the top', 2], ['recollapses', 2.4], ['open', -1.6]].map(([n, v]) => `<button type="button" class="btn" data-k="${v}">${n}</button>`).join('');
  $('upre').addEventListener('click', e => { const b = e.target.closest('[data-k]'); if (b) set(+b.dataset.k); }); $('uk').addEventListener('input', () => set(+$('uk').value)); $('uk2').addEventListener('input', () => set(+$('uk2').value)); $('ut').addEventListener('input', () => { drawUniverse(); drawTorus(); });
  set(0.6); player('utb', 'ut', 7); onTheme(drawTorusMap); }

// ---- two kinds of bang: p = (½, ½, ½) against kasner u = (−u, 1 + u, u(1 + u))/(1 + u + u²)
on(['fu'], () => { const u = +$('fu').value, D = 1 + u + u * u, p = [-u / D, (1 + u) / D, u * (1 + u) / D], ts = [1, 1 / 3, 0.1, 1 / 30, 0.01], nm = ['t = 1', '1/3', '1/10', '1/30', '1/100']; $('fuv').textContent = u.toFixed(2);
  const cell = (q, t, i) => `<div><svg viewBox="0 0 150 110" role="img" aria-label="a box of space at t = ${nm[i]}">${box(t ** q[0], t ** q[1], t ** q[2], 150, 110, 31)}</svg>${nm[i]}</div>`;
  $('fr').innerHTML = ts.map((t, i) => cell([.5, .5, .5], t, i)).join(''); $('fk').innerHTML = ts.map((t, i) => cell(p, t, i)).join(''); $('fkc').textContent = `p = (${p.map(x => x.toFixed(3).replace('-', '−')).join(', ')}); going back, side 1 (blue) grows and the others close`;
  const T = Array.from({length: 121}, (_, i) => Math.pow(10, -4 + 4 * i / 120)), S = p[0] + p[1] + p[2];
  plot($('fq'), {w: 620, h: 270, x: {min: 1e-4, max: 1, log: true, label: 'time t after the bang (log scale)', fmt: pw}, y: {min: -0.5, max: 1.1, label: 'the rate K μ'}, aria: 'the free boundary quantity near the bang',
    series: [{pts: [[1e-4, 0], [1, 0]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: T.map(t => [t, .5 * Math.sqrt(t)]), line: true, r: 0, color: 'var(--ink)'}, ...p.map((q, i) => ({pts: T.map(t => [t, q * Math.pow(t, S - 1)]), line: true, r: 0, color: AX[i]}))]});
  $('ff').dataset.v = [S - 1, p.reduce((s, x) => s + x * x, 0) - 1].map(x => x.toExponential(1)).join(); $('ff').innerHTML = `<div class="kv"><span>Turok's bang</span><b>∑p = 3/2: the rate ½√t goes to 0. Allowed</b><span>the billiard's</span><b>∑p = 1: the rates stay at ${p.map(x => x.toFixed(2).replace('-', '−')).join(', ')} for ever. Excluded</b><span>check</span><b style="font-weight:400">∑p = 1 and ∑p² = 1, Kasner's two conditions, within ${ten(Math.max(Math.abs(S - 1), Math.abs(p.reduce((s, x) => s + x * x, 0) - 1)))}</b></div><p class="note" style="margin:10px 0 0">So the two pictures of the bang cannot both be right. Which one nature follows is not something the Lean decides.</p>`; });

// ---- the black mirror, m = 1
on(['hs'], () => { const s = +$('hs').value, r = x => 2 * (1 + (x / 4) ** 2), N = x => Math.sqrt(2 / r(x)) * x / 4, W = 520, H = 480; $('hsv').textContent = s.toFixed(2) + ' m';
  const F = funnel({t0: -7, t1: 7, f: r, W, H, sx: 28, top: 76, bottom: 76, lines: 14, col: t => t > 0 ? 'var(--s2)' : 'var(--s1)', rings: [...[2, 4, 6, 7].flatMap(x => [{t: x, c: 'var(--s2)', o: .55}, {t: -x, c: 'var(--s1)', o: .55}]), {t: 0, c: 'var(--ink)', w: 2.6}, {t: s, c: 'var(--s2)', w: 2.5, fill: true}, {t: -s, c: 'var(--s1)', w: 2.5, fill: true}]});
  $('hf').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="two outsides of a black hole joined at the horizon">${F.svg}<text class="ink" x="${W / 2 + 68}" y="${F.Y(0) + 4}">the horizon, r = 2m</text><text x="${W / 2}" y="14" text-anchor="middle">outside, far from the hole</text><text x="${W / 2}" y="${H - 6}" text-anchor="middle">its mirror image, another outside</text></svg>`;
  const X = Array.from({length: 113}, (_, i) => -7 + i / 8); plot($('hn'), {w: 480, h: 240, x: {min: -7, max: 7, label: 'σ / m'}, y: {min: -1, max: 1, label: 'clock rate N'}, aria: 'the clock rate through the horizon',
    series: [{pts: [[-7, 0], [7, 0]], line: true, r: 0, color: 'var(--muted)'}, {pts: [[0, -1], [0, 1]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: X.filter(x => x >= 0).map(x => [x, N(x)]), line: true, r: 0, color: 'var(--s2)'}, {pts: X.filter(x => x <= 0).map(x => [x, N(x)]), line: true, r: 0, color: 'var(--s1)'}, {pts: [[s, N(s), 'here']], r: 5.5, color: 'var(--s2)'}, {pts: [[-s, N(-s), 'the mirror image']], r: 5.5, color: 'var(--s1)'}]});
  const e = Math.max(...X.map(x => Math.abs(N(x) ** 2 - (1 - 2 / r(x))))); $('hff').dataset.v = e.toExponential(1); $('hff').innerHTML = `<div class="kv"><span>here</span><b>r = ${r(s).toFixed(3)} m, clock rate ${N(s).toFixed(3)}</b><span>its mirror image</span><b>the same r, clock rate ${N(-s).toFixed(3).replace('-', '−')}</b><span>at the bang</span><b style="font-weight:400">space shrinks to nothing and a changes sign</b><span>at the horizon</span><b style="font-weight:400">time slows to nothing and N changes sign; space stays 2m wide</b></div>`; });
player('hsb', 'hs', 4);

// ---- the three sums of btv_fixed_ray, n1 = 12: [gauge, spinors, extra scalars, ordinary scalars]
const SUMS = [['cosmological term Λ/G', [2, -2, 2, 1]], ['curvature², β₁', [18, 9 / 2, -12, 3 / 2]], ['curvature², β₂', [-31, -11 / 4, 14, -1 / 2]]];
on(['rh', 'rs', 'r0'], () => { const n = [12, +$('rh').value, +$('rs').value, +$('r0').value], C = ['var(--s1)', 'var(--s2)', 'var(--s3)', 'var(--muted)'], W = 640, H = 330, m = 26, top = 16, zero = 158, tot = SUMS.map(([, w]) => w.reduce((s, x, i) => s + x * n[i], 0)); $('rhv').textContent = n[1]; $('rsv').textContent = n[2]; $('r0v').textContent = n[3];
  let s = `<line x1="8" y1="${zero}" x2="${W - 8}" y2="${zero}" stroke="var(--ink)" stroke-width="1.4"/>`; const cw = (W - 16) / 3;
  SUMS.forEach(([nm, w], j) => { const part = w.map((x, i) => x * n[i]), big = Math.max(part.filter(x => x > 0).reduce((a, b) => a + b, 0), -part.filter(x => x < 0).reduce((a, b) => a + b, 0), 1), sc = 128 / big, x = 8 + cw * j + cw / 2; let up = zero, dn = zero;
    part.forEach((v, i) => { const h = Math.abs(v) * sc; if (h < .5) return; const y = v > 0 ? (up -= h) : dn; if (v < 0) dn += h; s += `<rect x="${x - 58}" y="${y + 1}" width="62" height="${Math.max(1, h - 2)}" rx="3" fill="${C[i]}" data-tip="${['12 force fields', n[1] + ' matter fields', n[2] + ' extra scalars', n[3] + ' ordinary scalars'][i]}: ${v > 0 ? '+' : '−'}${Math.abs(v)}"/>`; });
    const t = tot[j], h = Math.abs(t) * sc; s += h < .5 ? `<circle cx="${x + 38}" cy="${zero}" r="6" fill="var(--sealed)"/>` : `<rect x="${x + 22}" y="${t > 0 ? zero - h : zero}" width="32" height="${h}" rx="3" fill="var(--ink)"/>`;
    s += `<text class="ink" x="${x + 38}" y="${t > 0 ? zero - h - 7 : zero + h + 17}" text-anchor="middle">${t > 0 ? '+' : t < 0 ? '−' : ''}${Math.abs(t)}</text><text x="${x}" y="${H - 8}" text-anchor="middle">${nm}</text>`; });
  $('ry').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the three sums and what makes them up">${s}</svg>`; const ok = tot.every(t => t === 0);
  $('ryf').dataset.v = tot.join(); $('ryf').innerHTML = `<div class="kv"><span>the three totals</span><b>${tot.map(t => String(t).replace('-', '−')).join(', ')}</b><span>verdict</span><b>${ok ? 'all three vanish' : 'not balanced'}</b><span>the only solution</span><b style="font-weight:400">4 matter fields and 3 extra scalars for each force field, and no ordinary scalar (the paper takes the Higgs to be made of the extra ones)</b><span>with 12 force fields</span><b style="font-weight:400">8 gluons, 3 weak, 1 light: 48 and 36</b></div><p class="note" style="margin:10px 0 0">Each group is drawn to its own scale. Point at a bar for its number.</p>`; });
$('rsb').addEventListener('click', () => { $('rh').value = 48; $('r0').value = 0; $('rs').value = 0; let v = 0; const go = () => { v = Math.min(36, v + 1); $('rs').value = v; $('rs').dispatchEvent(new Event('input')); if (v < 36) setTimeout(go, 45); }; go(); });

// ---- the graviton and the ghost
on(['gm'], () => { const M = 10 ** (+$('gm').value) / 1, k = Array.from({length: 121}, (_, i) => 10 ** (-1 + 3.5 * i / 120)); $('gmv').textContent = M.toFixed(2);
  plot($('gp'), {w: 640, h: 300, x: {min: 0.1, max: 316, log: true, label: 'momentum k: long distance ← → short distance', fmt: pw}, y: {min: 1e-9, max: 200, log: true, label: 'strength', ticks: [1e-8, 1e-6, 1e-4, 1e-2, 1, 100], fmt: pw}, aria: 'the graviton, the ghost and their difference',
    series: [{pts: [[M, 1e-9], [M, 200]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: k.map(x => [x, 1 / x ** 2]), line: true, r: 0, color: 'var(--s1)'}, {pts: k.map(x => [x, 1 / (x * x + M * M)]), line: true, r: 0, dash: true, color: 'var(--s2)'}, {pts: k.map(x => [x, M * M / (x * x * (x * x + M * M))]), line: true, r: 0, color: 'var(--ink)'}]});
  const e = Math.max(...k.map(x => Math.abs(1 / x ** 2 - 1 / (x * x + M * M) - M * M / (x * x * (x * x + M * M))) * x * x)); $('gpf').dataset.v = e.toExponential(1);
  $('gpf').innerHTML = `<div class="kv"><span>k far below M</span><b style="font-weight:400">what is left is the graviton: ordinary gravity</b><span>k far above M</span><b style="font-weight:400">the two cancel and M²/k⁴ is left</b><span>at k = 100</span><b>graviton 0.0001, left over ${(M * M / (1e4 * (1e4 + M * M))).toPrecision(2).replace(/e-(\d+)/, (_, d) => ' × 10⁻' + sup(d))}</b></div><p class="note" style="margin:10px 0 0">Dashed line: k = M. The spin-2 part, with the overall 1/M² multiplied out.</p>`; });
// ---- Turok's field in one plane: Ω = T + X, Υ = T − X, norm T² − X² = ΩΥ; the shift is Ω ↦ e^s Ω, Υ ↦ e^{−s} Υ (GhostField.lean)
on(['fs', 'fb', 'fn'], () => { const s = +$('fs').value, B = +$('fb').value, n = +$('fn').value, T = Math.cosh(s), X = Math.sinh(s), O = T + X, U = T - X; $('fsv').textContent = s.toFixed(2).replace('-', '−'); $('fbv').textContent = B.toFixed(2).replace('-', '−'); $('fnv').textContent = n;
  const W = 420, H = 380, R = 2.05, k = 170 / R, cx = W / 2, cy = H / 2, P = (x, t) => `${(cx + x * k).toFixed(1)},${(cy - t * k).toFixed(1)}`, tri = (a, b, c) => `<polygon points="${P(0, 0)} ${P(a[0], a[1])} ${P(b[0], b[1])}" fill="${c}" fill-opacity=".13"/>`;
  let g = tri([-R, R], [R, R], 'var(--s2)') + tri([-R, -R], [R, -R], 'var(--s2)') + tri([R, R], [R, -R], 'var(--s1)') + tri([-R, R], [-R, -R], 'var(--s1)');
  const hyp = (c, up, col, w, o) => { let d = ''; for (let i = -60; i <= 60; i++){ const u = i / 24, a = Math.sqrt(c) * Math.cosh(u), b = Math.sqrt(c) * Math.sinh(u); if (a > R || Math.abs(b) > R) continue; d += (d ? 'L' : 'M') + (up === 't' ? P(b, a) : up === 'b' ? P(b, -a) : up === 'r' ? P(a, b) : P(-a, b)); } return `<path d="${d}" fill="none" stroke="${col}" stroke-width="${w}" opacity="${o}"/>`; };
  for (const c of [.25, 1, 2.25]) for (const u of ['t', 'b', 'l', 'r']) g += hyp(c, u, 'var(--muted)', 1, .45);
  g += hyp(1, 't', 'var(--s3)', 3, 1) + `<path d="M${P(-R, R)}L${P(R, -R)}M${P(-R, -R)}L${P(R, R)}" stroke="var(--ink)" stroke-width="1" opacity=".6"/><path d="M${P(0, -R)}L${P(0, R)}M${P(-R, 0)}L${P(R, 0)}" stroke="var(--line)"/>
    <line x1="${cx}" y1="${cy}" x2="${(cx + X * k).toFixed(1)}" y2="${(cy - T * k).toFixed(1)}" stroke="var(--ink)" stroke-width="2"/><circle cx="${(cx - X * k).toFixed(1)}" cy="${(cy - T * k).toFixed(1)}" r="6" fill="none" stroke="var(--ink)" stroke-width="1.8"/><circle cx="${(cx + X * k).toFixed(1)}" cy="${(cy - T * k).toFixed(1)}" r="7" fill="var(--s3)" stroke="var(--panel)" stroke-width="1.5"/>
    <text class="ink" x="${cx + 6}" y="${cy - 170 + 2}">T, the particle</text><text class="ink" x="${W - 4}" y="${cy - 7}" text-anchor="end">X, the ghost</text><text x="${cx + 118}" y="${cy + 150}">Ω = 0</text><text x="${cx - 118}" y="${cy + 150}" text-anchor="end">Υ = 0</text><text x="${cx}" y="${cy + 62}" text-anchor="middle">positive</text><text x="${cx - 120}" y="${cy - 8}" text-anchor="middle">negative</text>`;
  $('fp').innerHTML = `<svg viewBox="0 0 ${W} ${H}" style="max-width:460px;margin:0 auto" role="img" aria-label="the plane of the two components of the field">${g}</svg>`;
  // the boost as a process: S = (ch, sh; sh, ch) is pseudo-unitary; Prob(particle) = ch², Prob(ghost) = −sh²
  const pr = [T * T, -X * X], tot = pr[0] + pr[1], w2 = 420, h2 = 260, z = 168, sc = 118 / Math.max(3.3, pr[0]), names = ['the particle', 'the ghost', 'together'], col = ['var(--s2)', 'var(--s1)', 'var(--ink)']; let q = `<line x1="20" y1="${z}" x2="${w2 - 10}" y2="${z}" stroke="var(--ink)" stroke-width="1.3"/><line x1="20" y1="${z - sc}" x2="${w2 - 10}" y2="${z - sc}" stroke="var(--muted)" stroke-dasharray="4 4"/><text x="${w2 - 10}" y="${z - sc - 5}" text-anchor="end">one</text>`;
  [...pr, tot].forEach((v, i) => { const x = 60 + 120 * i, h = Math.max(1.5, Math.abs(v) * sc); q += `<rect x="${x}" y="${v >= 0 ? z - h : z}" width="60" height="${h.toFixed(1)}" rx="4" fill="${col[i]}"/><text class="ink" x="${x + 30}" y="${v >= 0 ? (z - h - 7).toFixed(1) : (z + h + 16).toFixed(1)}" text-anchor="middle">${v.toFixed(3).replace('-', '−')}</text><text x="${x + 30}" y="${h2 - 6}" text-anchor="middle">${names[i]}</text>`; });
  $('fr2').innerHTML = `<svg viewBox="0 0 ${w2} ${h2}" role="img" aria-label="the two chances and their sum">${q}</svg>`;
  $('frn').textContent = `The way out is weak ghost symmetry. When there are at least two normal directions, the outcome splits into a part with no ghost, whose chance is ${(T * T - X * X).toFixed(3)}, and a part of norm zero at right angles to it, whose chance is 0. Nothing negative is left to observe.`;
  // φ⁴ at λ = Ω = 1: −ΥB + ½Υ²
  const f = u => -u * B + u * u / 2, us = Array.from({length: 81}, (_, i) => -3 + 6 * i / 80), mn = -B * B / 2; plot($('fq4'), {w: 420, h: 280, x: {min: -3, max: 3, label: 'Υ'}, y: {min: -2.3, max: 4, label: 'φ⁴ density'}, aria: 'the phi four density against Upsilon',
    series: [{pts: [[-3, 0], [3, 0]], line: true, r: 0, color: 'var(--line)'}, {pts: us.map(u => [u, f(u)]), line: true, r: 0, color: 'var(--muted)'}, {pts: [[B, 0], [B, mn]], line: true, r: 0, color: 'var(--s2)'}, {pts: [[B, mn, `Υ = □Ω/(λΩ)² = ${B.toFixed(2)}, value ${mn.toFixed(3)}`]], r: 6, color: 'var(--s2)'}]});
  // the five quartic terms under the shift
  const tm = [['Ω⁴', 4], ['Ω³Υ', 2], ['Ω²Υ²', 0], ['ΩΥ³', -2], ['Υ⁴', -4]], w3 = 340, h3 = 226, z3 = 104, sc3 = 18; let r = `<line x1="8" y1="${z3}" x2="${w3 - 8}" y2="${z3}" stroke="var(--ink)" stroke-width="1.3"/>`;
  tm.forEach(([nm, e], i) => { const x = 16 + 64 * i, v = e * s, h = Math.abs(v) * sc3; r += (e === 0 ? `<rect x="${x + 4}" y="${z3 - 5}" width="44" height="10" rx="4" fill="var(--s3)"/>` : h < 1 ? '' : `<rect x="${x + 6}" y="${v > 0 ? z3 - h : z3}" width="40" height="${h.toFixed(1)}" rx="4" fill="var(--muted)"/>`) + `<text class="ink" x="${x + 26}" y="${h3 - 20}" text-anchor="middle">${nm}</text><text x="${x + 26}" y="${h3 - 4}" text-anchor="middle">${e === 0 ? 'allowed' : 'moves'}</text>`; });
  $('fw4').innerHTML = `<svg viewBox="0 0 ${w3} ${h3}" role="img" aria-label="how the five quartic terms change under the shift">${r}</svg>`;
  let m = ''; for (let i = 0; i < n; i++){ const x = 30 + 40 * (i % 8), y = 40 + 100 * Math.floor(i / 8); m += `<line x1="${x}" y1="${y}" x2="${x}" y2="${y + 40}" stroke="var(--line)" stroke-width="2"/><circle cx="${x}" cy="${y}" r="11" fill="var(--s2)"/><circle cx="${x}" cy="${y + 40}" r="11" fill="var(--s1)"/><text x="${x}" y="${y + 4.5}" text-anchor="middle" style="fill:var(--panel);font-weight:700">+</text><text x="${x}" y="${y + 44.5}" text-anchor="middle" style="fill:var(--panel);font-weight:700">−</text>`; }
  $('fk4').innerHTML = `<svg viewBox="0 0 340 226" role="img" aria-label="positive and negative directions of ${n} modes">${m}<text class="ink" x="170" y="222" text-anchor="middle">${2 * n} directions, Krein index ${n}</text></svg>`;
  // checks: the norm along the orbit; the boost is pseudo-unitary; completing the square; the split b + c of (ch, 0 | sh)
  const N = T * T, a = X * X / N, t = Math.abs(X) * Math.sqrt(N - X * X) / N, c1 = a * T, c2 = t * T, b1 = T - c1, b2 = -c2, e = Math.max(Math.abs(O * U - 1), Math.abs(tot - 1), Math.abs(f(B) - mn), Math.abs(c1 * c1 + c2 * c2 - X * X), Math.abs(b1 * c1 + b2 * c2), Math.abs(b1 * b1 + b2 * b2 - 1));
  $('ffc').dataset.v = e.toExponential(1); $('ffc').innerHTML = `<div class="kv"><span>shifting φ</span><b style="font-weight:400">slides the dot along the green curve: Ω = ${O.toFixed(3)}, Υ = ${U.toFixed(3)}, and ΩΥ = ${(O * U).toFixed(3)} stays put. That is the Ward identity</b><span>why there is a ghost</span><b style="font-weight:400">the norm is ΩΥ = T² − X²: one direction of every mode counts as negative, so the index grows with the field</b>
    <span>why the square survives</span><b style="font-weight:400">quantum corrections may only change the size of Ω²Υ² and of ∂Ω·∂Υ, and either way integrating out Υ gives a perfect square</b><span>check</span><b style="font-weight:400">norm, sum of chances, lowest point and the split agree within ${ten(e)}</b></div>`; });
player('fsb', 'fs', 5);
// ---- the entropy: loopE K = (2 − K) ∫₀^π cos²θ (Δ − 2)/√Δ dθ, Δ = 4 cos²θ + (2 + K) sin²θ (EntropyIntegral.lean); the scale factor on the loop is (√Δ(φ) − c sin φ)/2, c² = K − 2 (Instanton.lean)
const lapse = (K, t) => 4 * Math.cos(t) ** 2 + (2 + K) * Math.sin(t) ** 2, overPi = f => { const n = 600, h = Math.PI / n; let s = 0; for (let i = 0; i < n; i++) s += f((i + .5) * h); return s * h; };
const loopE = K => (2 - K) * overPi(t => Math.cos(t) ** 2 * (lapse(K, t) - 2) / Math.sqrt(lapse(K, t))), halfLoop = K => overPi(t => 1 / Math.sqrt(lapse(K, t))), relS = K => 1.5 * loopE(K) / (Math.abs(K) * Math.sqrt(Math.abs(K)));
const RELS = Array.from({length: 140}, (_, i) => { const K = 0.05 * Math.pow(160, i / 139); return [K, Math.abs(relS(K))]; });
on(['ek', 'ea'], () => { const K = +$('ek').value, u = +$('ea').value, ph = 2 * Math.PI * u, near = Math.abs(K - 2) < 1e-9; $('ekv').textContent = K.toFixed(2).replace('-', '−'); $('eav').textContent = Math.round(100 * u) + '%';
  const at = f => { const R = Math.sqrt(lapse(K, f)), s = Math.sin(f); return K < 2 ? [R / 2, Math.sqrt(2 - K) * s / 2] : [(R - Math.sqrt(K - 2) * s) / 2, 0]; }, W = 440, H = 330, k = K < 2 ? 135 : Math.min(135, 175 / at(-Math.PI / 2)[0]), cx = K < 2 ? W / 2 : 30, cy = H / 2, X = p => (cx + p[0] * k).toFixed(1), Y = p => (cy - p[1] * k).toFixed(1);
  const path = Array.from({length: 121}, (_, i) => at(2 * Math.PI * i / 120)), e1 = at(Math.PI / 2), e2 = at(-Math.PI / 2), now = at(ph), stat = Math.abs(K - 2) < .011;
  $('el').innerHTML = `<svg viewBox="0 0 ${W} ${H}" style="max-width:470px;margin:0 auto;overflow:hidden" role="img" aria-label="the scale factor along the loop of imaginary time"><line x1="6" y1="${cy}" x2="${W - 6}" y2="${cy}" stroke="var(--line)"/><line x1="${cx}" y1="6" x2="${cx}" y2="${H - 6}" stroke="var(--line)"/>
    <circle cx="${cx}" cy="${cy}" r="${k}" fill="none" stroke="var(--muted)" stroke-dasharray="4 4"/><path d="${path.map((p, i) => (i ? 'L' : 'M') + X(p) + ',' + Y(p)).join('')}" fill="none" stroke="var(--s2)" stroke-width="4" stroke-linecap="round"/>
    ${[e1, e2].map(p => `<circle cx="${X(p)}" cy="${Y(p)}" r="5.5" fill="var(--panel)" stroke="var(--ink)" stroke-width="2"/>`).join('')}<circle cx="${X(now)}" cy="${Y(now)}" r="8" fill="var(--s2)" stroke="var(--panel)" stroke-width="1.5"/>
    <text class="ink" x="${(+X(e1)) + (K < 2 ? 12 : 0)}" y="${(+Y(e1)) + (K < 2 ? 0 : 26)}" text-anchor="${K < 2 ? 'start' : 'middle'}">${K < 2 ? 'turning point' : stat ? '' : 'inner turning point'}</text>${K < 2 ? `<text class="ink" x="${(+X(e2)) + 12}" y="${(+Y(e2)) + 10}">turning point</text>` : stat ? '' : `<text class="ink" x="${X(e2)}" y="${(+Y(e2)) + 26}" text-anchor="middle">outer</text>`}
    <text x="${W - 8}" y="${cy - 7}" text-anchor="end">real size a</text><text x="${cx + 6}" y="16">imaginary</text>${K < 2 ? `<text x="${(cx - k * .72).toFixed(0)}" y="${(cy + k * .8).toFixed(0)}" text-anchor="end">|a| = 1</text>` : ''}</svg>`;
  $('elc').textContent = K < 2 ? 'The size a becomes a complex number of length 1 and swings like a pendulum between the two turning points, which ordinary time never reaches' : 'The size stays real and swings like a pendulum between the two turning points: the largest size of the universe that recollapses and the smallest of the one that bounces';
  const r = Math.abs(relS(K)), tk = [.05, .1, .2, .5, 1, 2, 4, 8];
  plot($('es'), {w: 480, h: 330, x: {min: .05, max: 8, log: true, label: 'curvature 3κ/√(λr)', ticks: tk}, y: {min: .01, max: 300, log: true, label: 'entropy / de Sitter', ticks: [.01, .1, 1, 10, 100], fmt: v => String(v)}, aria: 'the gravitational entropy of closed universes',
    series: [{pts: [[.05, 1], [8, 1]], line: true, r: 0, dash: true, color: 'var(--ink)'}, {pts: [[2, .01], [2, 300]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: RELS.filter(p => p[0] < 2), line: true, r: 0, color: 'var(--s2)'}, {pts: RELS.filter(p => p[0] > 2), line: true, r: 0, color: 'var(--s1)'}, ...(K >= .05 && !near ? [{pts: [[K, Math.max(.0101, r), `${r.toPrecision(3)} times de Sitter's`]], r: 6.5, color: K < 2 ? 'var(--s2)' : 'var(--s1)'}] : [])]});
  // the action added up along three different loops of the theta-function solution, λ = r = 1: 6 ∫ a'² dy against 6 √(1/3) loopE
  const Th = near ? null : thetaA(K); let chk = ''; if (Th){ const R = Th.R, end = R.P / 2, N = 1500, h = Th.Q / N, act = x => { let s = 0; for (let i = 0; i < N; i++){ const a = Th.f(x, (i + .5) * h), a2 = [a[0] * a[0] - a[1] * a[1], 2 * a[0] * a[1]], re4 = a2[0] * a2[0] - a2[1] * a2[1]; s += (re4 - K * a2[0] + 1) / 3; } return 6 * s * h; }; const th = 6 * Math.sqrt(1 / 3) * loopE(K), v = [.5, .35, .7].map(q => act(q * end)), e = Math.max(...v.map(w => Math.abs(w - th) / (1 + Math.abs(th))));
    $('ef').dataset.v = e.toExponential(1); chk = `<span>check</span><b style="font-weight:400">the action added up along three different loops of picture 2 gives the formula within ${ten(e)}</b>`; }
  $('ef').innerHTML = `<div class="kv"><span>the entropy</span><b>${near ? 'zero: the static universe has no horizon' : K <= 0 ? (K === 0 ? '8K(½)/√3 · V r^¾ λ^−¼/L² = 8.5636 V r^¾ λ^−¼/L², for any piece of flat space' : `${(2 * Math.sqrt(3) * loopE(K)).toFixed(4)} · V r^¾ λ^−¼/L², V the volume of the open space`) : `${r.toPrecision(4)} times de Sitter’s 24π²/(λL²)`}</b>
    <span>what it means here</span><b style="font-weight:400">${near ? 'the two turning points meet, and there is nothing to go round' : K > 2 ? 'less than de Sitter’s, whatever the curvature: this universe recollapses' : r > 1 ? 'more than de Sitter’s, which already means the universe never turns back' : 'this universe never turns back, but has less than de Sitter’s'}</b>
    <span>length of the loop</span><b>${(2 * Math.sqrt(3) * halfLoop(K)).toFixed(4)} in the light's own time</b><span>first law</span><b style="font-weight:400">${near ? 'add a little radiation and the entropy appears, at a rate equal to the loop' : `add a little radiation energy and the entropy ${K < 2 ? 'grows' : 'shrinks'} by the loop times that energy`}</b><span>temperature</span><b style="font-weight:400">${near ? 'changes sign here' : K < 2 ? 'negative: gravity’s energy is minus the radiation’s, so the entropy grows as gravity’s energy falls' : 'positive: gravity’s energy is minus the radiation’s, and the entropy grows with it'}</b>${chk}</div>`; });
player('eab', 'ea', 6);
'''
