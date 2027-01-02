#!/usr/bin/env python3
"""scripts/dec29view.py — write dag/viewer/dec29.html: the Lean of 29 December 2026.

Tom 2026-12-29: "I think the viewer needs to be updated a ton of stuff is updated and closed now", "things that look open should be closed". The page
opens with what closed, before and after, and then draws four things that no other page draws:
  1. the range of the gap for each number of colours, from the theorem's own inequality, beside the traces of SU(N) and its centre (SU3Floor, PatchWide);
  2. the turn of a clog, which is the phase of a Kerr hole (KerrClog, DiracHands, FractalFabric);
  3. the points of Klein's quartic over every F_p below 200, counted here (KleinCount), beside the SU(3) law that Loeffler's form would sample;
  4. a qubit teleported by the four gates of the price's circuit, run here on the amplitudes (CircuitPrice).
What has a page of its own is linked, not redrawn: τ, the throat, E8's shells, the codes, Ghys's knots, Collatz, Strong BSD. The light files (SpinSlip) are
routes that do not reach α; it is derived in Jan01/OneLagrangian (light_between), and the section says so.

The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py. `--axioms` runs `#print axioms` in two passes, since the port of the
Weil conjectures and the grh-compact files cannot share one environment. Run from the repo root with /usr/bin/python3."""
import os, re, subprocess, sys
import notepage as N
from dec25view import need

W = N.W
CITED_GRH = [
    ('Dec29/PatchWide/Gap', ['uniformGap_wide']), ('Dec29/SU3Floor/Centre', ['uniformGap_three_twentieths', 'uniformGap_sixth', 'uniformGap_centre', 'trace_moment']),
    ('Dec29/SU3Floor/Floor', ['re_trace_ge', 'plaq_centre']), ('Dec29/SU3Floor/Odd', ['re_trace_ge_odd']),
    ('Dec29/GapStrip/Time', ['gap_iff_strip']), ('Dec29/ColourMorph/HeldGap', ['gap_held', 'gap_held_two']), ('Dec29/ColourMorph/Lattice', ['morph_end']),
    ('Dec29/TwistedTorus/Gap', ['twisted_torus_gap']), ('Dec29/CentreDuality/Duality', ['duality']), ('Dec29/CentreDuality/SoftHard', ['twisted_hard_le_soft']),
    ('Dec29/FractalFabric/ClogLimit', ['clog_limit']), ('Dec29/FractalFabric/ClogString', ['string_is_parity']), ('Dec29/FractalFabric/ThickClog', ['thick_area']),
    ('Dec29/DiracHands/ClogHand', ['cheapest_one_hand']), ('Dec29/DiracHands/RestFar', ['recede_tendsto']),
    ('Dec29/KerrClog/KerrClog', ['pull_balance', 'pull_tendsto', 'cos_kturn', 'kturn_kerr', 'kturn_step', 'flow_unique', 'twist_left']),
    ('Dec29/KerrPhase/KerrPhase', ['complex_surface_gravity_rap']), ('Dec29/TrappedLight/TrappedWave', ['frequency_is_light', 'ray_for_each']),
    ('Dec29/HeckeUnfolded/Operator', ['heckeU_commutes']), ('Dec29/HeckeUnfolded/Flow', ['heckeDiag_sampled']),
    ('Dec29/TorsionBounce/Metric', ['sheared_einstein', 'metric_scalar', 'abs_scalar_le', 'shear_takes']), ('Dec29/TorsionBounce/TorsionBounce', ['rate_eq_hubble', 'sheared_free_iff']),
    ('Dec29/RicciMirror/RicciMirror', ['shed_perm', 'ricci_mirror_supplied']),
    ('Dec29/TowerShape/Proved', ['towerLefschetz']), ('Dec29/EichlerSelbergLevel/TauLevel', ['tau_level']), ('Dec29/DeuringCount/DeuringClosed', ['deuringCount_proved']),
    ('Dec29/KleinCount/Count', ['kleinCount_of_not_one']), ('Dec29/KleinCount/JacobiSum', ['kleinCount_jacobi']), ('Dec29/KleinCount/Inert', ['aE_eq_zero_of_mod']),
    ('Dec29/KleinCount/ThreeE', ['kleinTraceIsThreeE_of_deuring']), ('Dec29/LoefflerSU3/Wilson', ['wilson_of_loeffler']),
    ('Dec29/RHPhysics/BrandtHecke', ['brandt_galois_every_level']), ('Dec29/RHPhysics/BrandtFrobenius', ['frobenius_trace_every_level']),
    ('Dec29/JacobiThroat/JacobiThroat', ['jacobi_throat']), ('Dec29/ThroatNodes/ThroatGap', ['gap_eq_strip']), ('Dec29/ThroatNodes/ConwayLeech', ['lat_throat_minimal_iff_leech']),
    ('Dec29/ThroatLattice/ThroatE8Theta', ['throat_e8_theta']), ('Dec29/DimensionVelocity/Eighth', ['velocity_eight']),
    ('Dec29/DimensionVelocity/LehmerDesigns', ['e8Shell_isDesign_eleven_iff', 'lehmerTau_iff_no_design']), ('Dec29/LehmerMahler/Salem', ['coxStar_mahler']),
    ('Dec29/LehmerMahler/Family', ['En_lehmer']),
    ('Dec29/AmplituhedronParity/Consecutive', ['consecutiveFlips']), ('Dec29/AmplituhedronCodes/FlipTiling', ['eight_signs', 'twentyfour_signs']),
    ('Dec29/GhysLink/Ghys', ['ghys']), ('Dec29/DedekindSum/Formula', ['ghys_dedekind']), ('Dec29/CollatzKnot/CollatzKnot', ['collatz_cycle_link']),
    ('Dec29/CollatzWindow/Window', ['K_le_two_m']), ('Dec29/CollatzWindow/Million', ['cycles_million']),
    ('Dec29/CircuitPrice/Gates', ['price_layer_le', 'price_two_le', 'bell_attains']), ('Dec29/CircuitPrice/Pairs', ['price_bells']), ('Dec29/CircuitPrice/Teleport', ['run_teleport']),
    ('Dec29/FormalConjectures/Mills', ['mills_exists', 'mills_exists_least']), ('Dec29/FormalConjectures/AbcProblems', ['fermatCatalan', 'darmonGranville']),
    ('Dec29/FormalConjectures/CriterionDoors', ['li_criterion_door', 'weil_positivity_criterion_door']), ('Dec29/FormalConjectures/Millennium', ['generalized_riemann_hypothesis']),
    ('Dec29/PentagonFour/ConnectedCut', ['pentagon_four_connected']),
    ('Dec29/StrongBSD/Curve', ['sha_eq']), ('Dec29/StrongBSD/CasselsTate', ['sha_card_eq_sq']),
    ('Dec29/GLnWaves/Eigenform', ['isEigenform']), ('Dec29/GLnWaves/Join', ['ramanujan_of_gln', 'waveZerosOnLine_of_gln']),
    ('Dec29/GLnGalois/SatoTate', ['satoTate_of_gln']), ('Dec29/GLnGalois/LatticeParameter', ['wilson_of_wave']), ('Dec29/GLnGalois/Representation', ['deligneDelta_of_gln']),
    ('Dec29/SpinSlip/SeaEnergy', ['second_order']), ('Dec29/SpinSlip/SeaRunning', ['running_whole']), ('Dec29/SpinSlip/SeaValue', ['no_value_follows']),
]
CITED_WEIL = [('Dec29/WeilRH/WeilRH', ['riemannHypothesis', 'langWeil']), ('Dec29/WeilModel/WeilModel', ['weil_H1_curveRoots']),
              ('Dec29/RamanujanTau/Deligne', ['ramanujan_tau_of_towerLefschetz'])]

BODY = r'''
<section>
  <h2>What one day closed</h2>
  <p class="lede">__COUNT__ theorems went into the tree on 29 December 2026. One picture runs through them. At each step something is flipped, and what matters is what the flip costs. For a lattice of gluons the cost is a mass, for an L-function it is the distance of a zero from its line, and for a curve over a finite
  field it is the size of a Frobenius root. That day the gluons' range grew, three counts of curves over finite fields became theorems, and Ramanujan's τ was reached from them.</p>
  <div class="card" style="overflow-x:auto"><table class="n was"><tr><th>statement</th><th>on the 28th</th><th>now</th><th>Lean</th><th>drawn on</th></tr>
    <tr><td>a mass gap for SU(2) in every volume</td><td>β ≤ 2/5</td><td>β ≤ 11/25</td><td>{{uniformGap_wide}}</td><td><a href="yangmills.html#where-s">Yang–Mills</a></td></tr>
    <tr><td>the same for SU(3)</td><td>β ≤ 1/14</td><td>β ≤ 3/20</td><td>{{uniformGap_three_twentieths}}</td><td><a href="#gap-s">below</a></td></tr>
    <tr><td>the same for SU(N), N ≥ 4</td><td>β ≤ 1/14</td><td>β ≤ 1/6</td><td>{{uniformGap_sixth}}</td><td><a href="#gap-s">below</a></td></tr>
    <tr><td>’t Hooft's duality for SU(2)</td><td>a hypothesis</td><td>proved, every β</td><td>{{duality}}</td><td><a href="amplituhedron.html">amplituhedron</a></td></tr>
    <tr><td>Deuring's count of curves by trace</td><td>checked at the primes 5 to 19</td><td>proved, every p ≥ 5</td><td>{{deuringCount_proved}}</td><td><a href="tau.html#count-s">τ</a></td></tr>
    <tr><td>τ(n) from class numbers</td><td>checked at the primes 5 to 19</td><td>proved, every n</td><td>{{tau_level}}</td><td><a href="tau.html#es-s">τ</a></td></tr>
    <tr><td>τ's tower over every 𝔽<sub>pⁿ</sub></td><td>a hypothesis</td><td>proved, every p ≥ 5</td><td>{{towerLefschetz}}</td><td><a href="tau.html#tower-s">τ</a></td></tr>
    <tr><td>Ramanujan's bound for τ, from the Weil side</td><td>two hypotheses</td><td>proved from the tower</td><td>{{ramanujan_tau_of_towerLefschetz}}</td><td><a href="tau.html#deligne-s">τ</a></td></tr>
    <tr><td>the Riemann hypothesis for varieties over finite fields</td><td>curves, and the port of the Weil conjectures</td><td>every smooth proper one</td><td>{{riemannHypothesis}}</td><td><a href="hodge.html">Hodge</a></td></tr>
    <tr><td>the Jacobi tower converges to the throat</td><td>a statement</td><td>proved</td><td>{{jacobi_throat}}</td><td><a href="kerrbench.html#tw-s">the throat’s workbench</a></td></tr>
    <tr><td>a Hecke operator on several coupled points of a universe</td><td>none in the tree</td><td>proved, every coupling, every finite number of points</td><td>{{heckeU_commutes}}</td><td><a href="hartnoll.html#wave-s">Hartnoll and Yang</a></td></tr>
    <tr><td>what the Ricci flow sheds from a prime level’s network is its own mirror image</td><td>computed at 76 levels, provisional at 16</td><td>proved, every p ≥ 5, when one piece left is larger than every other</td><td>{{ricci_mirror_supplied}}</td><td><a href="flow.html">the flow</a></td></tr>
    <tr><td>a flat universe that torsion turns round</td><td>checked symbolically</td><td>an exact solution of Einstein’s equations, with shear or without</td><td>{{sheared_einstein}}</td><td><a href="#lat-s">below, in words</a></td></tr>
    <tr><td>the brackets ⟨Y Z₀ Z<sub>j</sub> Z<sub>j+1</sub> Z<sub>j+2</sub>⟩ flip exactly k times</td><td>not in the tree</td><td>proved, where none is zero</td><td>{{consecutiveFlips}}</td><td><a href="amplituhedron.html">amplituhedron</a></td></tr>
  </table></div>
  <p class="not"><b>One bookkeeping step is left on τ.</b> The tower and the bound from it are both theorems, but they rest on two ports that define twenty of the same names, so Lean cannot load both and print the bound as one theorem. The <a href="tau.html#open-s">τ page</a> says what that takes. And the gap at weak coupling, which the Millennium problem needs, did not close.</p>
</section>

<section id="gap-s">
  <h2>The gap, colour by colour</h2>
  <p class="lede">On a lattice each link carries a matrix of SU(N), and six squares meet at it. When the coupling β is small the squares pull weakly, far links forget each other, and there is a mass. The range is set by how hard one square can pull. The old bound took the worst pull a matrix could give. The new one uses the centre of the group.</p>
  <p class="lede"><b>The centre averages the pull.</b> Haar measure does not notice when a link is multiplied by an N-th root of unity. Turn the link through all N of them and the pulls add up to zero, so the first order cancels. What is left is second order, and there the mean of |tr U|² is exactly 1 for every N ({{trace_moment}}). The gap then follows whenever 14β cosh(2β)√(1 + 36β²) &lt; N and 6β ≤ 1
  ({{uniformGap_centre}}): that is β ≤ 3/20 for SU(3) and β ≤ 1/6 from N = 4 on.</p>
  <div class="controls"><label>colours N = <select id="cn" class="btn"><option>2</option><option selected>3</option><option>4</option><option>5</option><option>6</option></select></label></div>
  <div class="two"><div class="chart"><h4>Every trace of SU(N), and the centre</h4><div class="cap" id="trcap"></div><div id="tr"></div>
      <div class="key"><span><svg viewBox="0 0 12 12"><circle cx="6" cy="6" r="3" fill="var(--s1)"/></svg>traces of matrices</span><span><svg viewBox="0 0 12 12"><circle cx="6" cy="6" r="5" fill="var(--s2)"/></svg>the centre, N times a root of unity</span></div></div>
    <div class="chart"><h4>The range of the gap in β</h4><div class="cap">The first part of each bar is the range on the 28th, the rest is new. The mark is where the centre's theorem alone would stop</div><div id="rng"></div></div></div>
  <p class="lede">For SU(3) no trace has real part below −3/2, and the two other centre elements reach it ({{re_trace_ge}}, {{plaq_centre}}); for every odd N the floor is −N cos(π/N) ({{re_trace_ge_odd}}). For even N the matrix −1 is in the group and the floor is all the way down, so there the floor gives nothing and only the averaging helps. SU(2) has its own proof, by the energy of two links ({{uniformGap_wide}}).</p>
  <p class="lede"><b>The gap is a strip.</b> Read the length of the box as a complex time. Then the gap at every volume is one strip beside the vacuum's pole that holds no other pole, exactly ({{gap_iff_strip}}). It is the same shape of statement as a zero-free strip for ζ.</p>
  <p class="lede"><b>Weak coupling, where something was proved.</b> Hold one colour of SU(3) still and it becomes SU(2) at two thirds of the coupling ({{morph_end}}); held hard enough it has a gap at every size up to β = 33/50 ({{gap_held}}), and SU(2) with a colour held has one at every β ({{gap_held_two}}). On a small torus with one unit of flux, SU(2) has a gap at every weak enough coupling, the same for every long enough side
  ({{twisted_torus_gap}}). Letting the colour go, and letting the small torus grow with β, are open.</p>
</section>

<section id="clog-s">
  <h2>A clog is a turn, and its turn is a Kerr phase</h2>
  <p class="lede">Send one unit of flux through a sheet of an SU(2) lattice and another through the sheet that crosses it. Neither can drain. What is left is a clog, and it is the thing that would make a string between quarks: the string's sign is the parity of the number of clogs ({{string_is_parity}}). As the block grows the cheapest one's cost tends to π² ({{clog_limit}}). On a block of
  any thickness clogs give the string a cost per unit of area at weak coupling ({{thick_area}}).</p>
  <p class="lede"><b>Its shape.</b> Follow the matrix round one row of the lattice as you move away from the clog. It starts at rest, turns through half a circle, and comes to rest again. If each place multiplies tan(θ/2) by e<sup>m</sup> ({{kturn_step}}), the turn is the only orbit of its law ({{flow_unique}}), and it is the phase tanh y + i sech y that sits at both horizons of a spinning black hole, with rapidity
  y = m d at distance d ({{kturn_kerr}}; for every Kerr hole, {{complex_surface_gravity_rap}}). The pull m balances the half turn shared over the l places of the sheet, cosh m − 1 = 1 − cos(π/l) ({{pull_balance}}), and l·m tends to π ({{pull_tendsto}}).</p>
  <div class="controls"><label for="cl">sheet of side l = <b id="clv"></b></label> <input id="cl" type="range" min="2" max="16" step="1" value="2"> <label for="cd">walls D = <b id="cdv"></b> places away</label> <input id="cd" type="range" min="1" max="12" step="1" value="5"></div>
  <div class="two"><div class="chart"><h4>The turn θ, place by place</h4><div class="cap">From rest to rest; the clog sits at the quarter turn</div><div id="turn"></div></div>
    <div class="chart"><h4>The same turn as the phase of a Kerr hole</h4><div class="cap">Across, the boost tanh y. Up, the twist sech y</div><div id="phase"></div></div></div>
  <div class="card" id="clogf" style="overflow-x:auto;margin-top:12px"></div>
  <p class="lede" style="margin-top:12px"><b>One hand.</b> Dirac's spinor in four dimensions has a left and a right half, and they act on two kinds of plaquette plane. On large blocks the cheapest clog uses only one of them, up to any ε ({{cheapest_one_hand}}). Moving the walls out lowers its price to a limit ({{recede_tendsto}}).</p>
  <p class="not">The law, the phase and the pull are theorems. The phase is proved for the side y &gt; 0; the other side is its mirror. That the cheapest clog of the lattice turns this way is computed and not proved; the last columns of the table are those computations. With the walls a fixed 5l places away its price settles a little above π². That it tends to π² as the walls recede is expected, and neither computed nor proved.</p>
</section>

<section id="klein-s">
  <h2>Klein's quartic, and the colour group's own arithmetic</h2>
  <p class="lede">SU(2) appears in the arithmetic of every elliptic curve: its Frobenius at p is a matrix of SU(2) up to scale. For SU(3) one needs something else. David Loeffler wrote down an automorphic form on a unitary group in three variables over ℚ(√−7), and the lattice behind it has a neighbour, the Jacobian of Klein's quartic x³y + y³z + z³x = 0. So the tree counted that curve.</p>
  <p class="lede">If p is not 1 mod 7 the curve has exactly p + 1 points ({{kleinCount_of_not_one}}). If p is 1 mod 7, write 4p = s² + 7b², with the sign of s chosen so that s is 5 mod 7; then it has p + 1 + 3s ({{kleinCount_jacobi}}). The elliptic curve E with complex multiplication by (1 + √−7)/2 has p + 1 points at every prime that is 3, 5 or 6 mod 7 ({{aE_eq_zero_of_mod}}), and where p is 1 mod 7 Klein's curve is E three times over: there the count is p + 1 − 3a<sub>p</sub>(E), which follows from
  Deuring's theorem for E alone, taken as a named hypothesis ({{kleinTraceIsThreeE_of_deuring}}).</p>
  <div class="two"><div class="chart"><h4>Points on Klein's quartic less p + 1, every prime below 200</h4><div class="cap">Dots: counted in this page. Rings: 3s from 4p = s² + 7b². The curves are Weil's bound, 6√p</div><div id="klein"></div></div>
    <div class="card" id="kleinf" style="overflow-x:auto"></div></div>
  <p class="lede" style="margin-top:12px"><b>What it is for.</b> Weight the primes by Wilson's weight, and Loeffler's Frobenius classes sample the law of one plaquette of the SU(3) lattice at every β ({{wilson_of_loeffler}}). That rests on two things. The form's data are taken from Loeffler's paper as a named hypothesis: that its classes lie in SU(3), which is Ramanujan's bound for it, and its value at 2. And one statement is open: that the classes are spread evenly over SU(3), the Sato–Tate law for the form.</p>
</section>

<section id="field-s">
  <h2>Counting over finite fields</h2>
  <p class="lede">AxiomMath's proof of the Weil conjectures finished compiling here late on the 28th. On the 29th it was used. For every smooth proper variety that stays in one piece, in every dimension, the zeros of its zeta function lie on their lines ({{riemannHypothesis}}), and the number of points over each extension is what Lang and Weil said, with the Betti numbers as the constant ({{langWeil}}).
  For an elliptic curve the port's H¹ is the tree's own quadratic x² − ax + q ({{weil_H1_curveRoots}}).</p>
  <p class="lede"><b>τ, counted.</b> Sum a polynomial in the number of points over all the curves y² = x³ + Ax + B over a finite field, and Ramanujan's τ comes out ({{towerLefschetz}}). Then Weil II on the surface 4A³ + 27B² ≠ 0 bounds it ({{ramanujan_tau_of_towerLefschetz}}). The <a href="tau.html">τ page</a> counts every curve in the browser.</p>
  <p class="lede"><b>The networks carry modular forms.</b> At every prime level, each frequency of the step on the supersingular curves, other than the constant's, is a Frobenius trace of the Jacobian J₀(p) ({{frobenius_trace_every_level}}), and a Galois conjugate of a Hecke eigenvalue of a weight-two form of that level ({{brandt_galois_every_level}}).</p>
</section>

<section id="lat-s">
  <h2>Lattices, throats and knots</h2>
  <p class="lede"><b>The throat.</b> The state at the throat of the Kerr factor of ζ is the limit of a tower of finite matrices ({{jacobi_throat}}). At rank n it dies at the rate n/2, and its density has no pole within n/2 of the real line and has one at that distance ({{gap_eq_strip}}). Laid over the even unimodular lattices of rank 24 it is smallest at the Leech lattice and nowhere else ({{lat_throat_minimal_iff_leech}}),
  and over the code of E₈ it is the theta function of E₈ ({{throat_e8_theta}}). Drawn on <a href="kerrbench.html#rk-s">the throat’s workbench</a>.</p>
  <p class="lede"><b>E₈ from every side.</b> Look at a shell of E₈ from any four of its eight dimensions. Its fourth power departs from round by Ramanujan's τ, the sixth also by ΔE₄, and the eighth by all of τ, ΔE₄, ΔE₆ and ΔE₈ ({{velocity_eight}}). Turn it yourself on <a href="unfold.html">the shadows of E₈</a>.</p>
  <p class="lede"><b>Lehmer's two questions.</b> A shell of E₈ is a spherical 8-design exactly when τ(n) = 0, and then it is an 11-design ({{e8Shell_isDesign_eleven_iff}}), so Lehmer's τ conjecture says that no prime shell is one ({{lehmerTau_iff_no_design}}). And the Coxeter element of E₁₀ stretches by Lehmer's number λ = 1.17628…, its Mahler measure ({{coxStar_mahler}}), where E₈'s only turns; from E₁₀ on no Eₙ stretches by less ({{En_lehmer}}). Neither of Lehmer's questions is answered here. Drawn on <a href="unfoldbench.html#lehmer-s">the workbench of E₈</a>.</p>
  <p class="lede"><b>Words of signs.</b> A point of the amplituhedron reads as a word of flips. Every word of 8 signs is one flip or none away from exactly one word of Hamming's code, and every word of 24 signs is at most three flips from exactly one word of Golay's ({{eight_signs}}, {{twentyfour_signs}}). Drawn on <a href="amplituhedron.html">the amplituhedron page</a>.</p>
  <p class="lede"><b>Knots of the billiard.</b> Near a singularity a universe bounces, and an orbit that closes up is a knot in the three-sphere. It links the trefoil by its first era less its second plus its third, and so on over an even number of eras ({{ghys}}), a number that can be read from its matrix alone, (a + d)/c − 12 s(d, c) − 3 ({{ghys_dedekind}}). A Collatz loop is such an orbit: with m odd steps out of K it links the trefoil
  2m − K times ({{collatz_cycle_link}}), and K is never more than 2m ({{K_le_two_m}}). No loop other than 1 → 2 → 1 has fewer than 2966 odd steps ({{cycles_million}}). See <a href="hartnoll.html">Hartnoll and Yang</a> and <a href="collatz.html">the Collatz map</a>.</p>
  <p class="lede"><b>Light that stands still.</b> On the spinning hole of a prime there is, at each latitude of the ergosphere, one direction in which light stands still. The latitude θ gives the number 2√q cos θ, and those are exactly the values Ramanujan's bound allows ({{frequency_is_light}}, {{ray_for_each}}).</p>
  <p class="lede"><b>A universe that turns round.</b> Give a flat universe of dust the term that spin adds in Einstein and Cartan’s theory. It shrinks, turns at a finite size, and grows again. Its whole history is one half turn of a circle, where the universe that freezes is a boost ({{rate_eq_hubble}}). With shear or without, it solves Einstein’s equations exactly, with that term as a fluid of negative density ({{sheared_einstein}}),
  and the shear is paid for out of that term ({{shear_takes}}). Without shear its curvature never passes 9/Δ, Δ the size squared of the cell ({{metric_scalar}}, {{abs_scalar_le}}), and Turok’s condition for a free beginning holds at the turn exactly when there is no shear ({{sheared_free_iff}}). The term is put in, not derived.</p>
  <p class="lede"><b>A pentagon in four.</b> A regular pentagon can be cut into four congruent pieces, each in one connected part, kernel-checked ({{pentagon_four_connected}}).</p>
</section>

<section id="qubit-s">
  <h2>What a qubit circuit costs</h2>
  <p class="lede">OpenAI's proof of the Riemann hypothesis charges prices to tensors, and a wire between two places has a price. A state of qubits is a tensor, so a circuit has a price too. A gate on one qubit is free, if its entries are integers where the price is taken ({{price_layer_le}}). A gate on two costs at most a wire between their places ({{price_two_le}}). Making a Bell pair costs exactly one wire ({{bell_attains}}), and m Bell pairs cost exactly the sum
  of their m wires ({{price_bells}}), whatever circuit makes them.</p>
  <p class="lede"><b>Teleportation.</b> A qubit is moved to a far place with one Bell pair and four gates, along with whatever it is entangled with ({{run_teleport}}). Here the circuit runs on the eight amplitudes of three qubits: q holds the state, b and c share the pair. Read the last picture: whatever q and b show, c holds the state.</p>
  <div class="controls"><label for="tq">the state of q: cos t |0⟩ + sin t |1⟩, t = <b id="tqv"></b></label> <input id="tq" type="range" min="-90" max="90" step="1" value="30"></div>
  <div class="chart"><div id="tele"></div></div>
  <p class="note">The amplitudes are the tree's: the Hadamard gate has entries ±1, so nothing is divided by √2 and states are read up to scale. The labels are q, b, c in that order.</p>
</section>

<section id="fc-s">
  <h2>Named problems, in their own words</h2>
  <p class="lede">Formal Conjectures is a public list of open problems written in Lean. The tree proves several exactly as they are stated there: the Riemann hypothesis for primitive Dirichlet L-functions on the whole plane ({{generalized_riemann_hypothesis}}); Fermat–Catalan and Darmon–Granville, from abc ({{fermatCatalan}}, {{darmonGranville}}); and Mills' theorem, that some A &gt; 1 makes every ⌊A<sup>3ⁿ</sup>⌋ prime, with a least such A
  ({{mills_exists}}, {{mills_exists_least}}). Li's criterion and Weil's are proved equivalent to the Riemann hypothesis without using its proof ({{li_criterion_door}}, {{weil_positivity_criterion_door}}).</p>
</section>

<section id="named-s">
  <h2>Proved, on a theorem that is not compiled here</h2>
  <p class="lede">Some proofs by others are too large to build on this machine. Their theorems enter by name, word for word, as hypotheses, and what is proved here is what follows.</p>
  <ul class="open">
    <li><b>constantterm/gln</b>, a Lean development of automorphic forms on GL<sub>n</sub> (129,496 files). The waves of the billiard near a singularity are its Maass forms, which is proved with no hypothesis ({{isEigenform}}). On its theorems those waves obey Ramanujan's bound ({{ramanujan_of_gln}}), the zeros of their L-functions are on the line ({{waveZerosOnLine_of_gln}}), and they follow the Sato–Tate law ({{satoTate_of_gln}}).
      Weighted by Wilson's weight, their primes sample the law of one SU(2) link ({{wilson_of_wave}}). It also gives Deligne's representation of Δ at every ℓ ({{deligneDelta_of_gln}}).</li>
    <li><b>OpenAI's strong Birch and Swinnerton-Dyer</b>, proved by them on 25 December. On it the L-function gives the order of the Tate–Shafarevich group ({{sha_eq}}), and with their Cassels–Tate pairing that order is a square ({{sha_card_eq_sq}}). See <a href="bsd.html#open-s">the BSD page</a> and <a href="density.html#sbsd-s">density functionals</a>.</li>
  </ul>
</section>

<section id="light-s">
  <h2>Light: what Dirac’s sea can and cannot do</h2>
  <p class="not"><b>The strength of light is derived</b>, from the network at 167 and the roots of E₈: 1/α = 137.0359991494… (<a href="runaway.html">chapter 6</a>). The files of 29 December tried other routes, from Dirac’s sea, a defect angle and the pull of gravity. Those do not reach the number. What they prove stands.</p>
  <p class="lede">Two of its theorems stand by themselves. For any matrix with a gap at zero, the energy of all its negative states in a weak field is second-order perturbation theory, summed over pairs of a full and an empty state ({{second_order}}). From it the one-loop running of the coupling follows from the whole of Dirac's sea ({{running_whole}}). The files also prove what the sea cannot do: it fits every value of
  the coupling at rest, so none follows from it ({{no_value_follows}}).</p>
</section>

<section id="open-s">
  <h2>What is still open</h2>
  <ul class="open">
    <li><b>The gap at weak coupling.</b> For Wilson's theory in four dimensions, past 11/25 for SU(2), 3/20 for SU(3) and 1/6 for more colours, and with it the continuum. <a href="yangmills.html#open-s">The Yang–Mills page</a> has the forms it takes.</li>
    <li><b>Ramanujan's bound for τ as one Lean theorem.</b> Both halves are proved; the names have to be told apart.</li>
    <li><b>Sato–Tate on SU(3)</b> for Loeffler's form, that form itself in Lean, and Deuring's theorem for the curve E.</li>
    <li><b>The clog's price between far walls</b> tending to π², and that its turn is the Kerr phase.</li>
    <li><b>The classical limit of the waves and the continuum of points</b>, the two inputs of <a href="hartnoll.html#open-s">quantum gravity at one point</a> that no other proof supplies.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files. The record of the day is in <a href="notebook.html">the notebook</a>.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
<style>table.was td,table.was th{text-align:left} table.was td:nth-child(2){color:var(--muted)} table.was td:nth-child(3){font-weight:600} #tele svg{width:100%;height:auto} @media (max-width:820px){table.was{min-width:680px}}</style>
'''

SCRIPT = r'''
// the page for 29 December (scripts/dec29view.py)
const G = (el, w, h, aria, s) => { $(el).innerHTML = `<svg viewBox="0 0 ${w} ${h}" role="img" aria-label="${aria}">${s}</svg>`; };
const g4 = v => String(+v.toPrecision(4));

// ---- the traces of SU(N) and the range of the gap. The range on the centre's inequality: 14 β cosh 2β √(1 + 36β²) < N, 6β ≤ 1 (uniformGap_centre)
const crit = n => { const f = b => 14 * b * Math.cosh(2 * b) * Math.sqrt(1 + 36 * b * b); let lo = 0, hi = 1 / 6; if (f(hi) < n) return hi; for (let i = 0; i < 60; i++){ const m = (lo + hi) / 2; f(m) < n ? lo = m : hi = m; } return lo; };
const NOW = n => n === 2 ? 11 / 25 : n === 3 ? 3 / 20 : 1 / 6, WAS = n => n === 2 ? 2 / 5 : 1 / 14, LAB = n => n === 2 ? '11/25' : n === 3 ? '3/20' : '1/6';
function drawTrace(){ const n = +$('cn').value, W = 460, H = 380, R = 158, cx = 236, cy = H / 2, X = x => cx + R * x / n, Y = y => cy - R * y / n;
  let s = `<line x1="${X(-n) - 12}" x2="${X(n) + 12}" y1="${cy}" y2="${cy}" stroke="var(--line)"/><line x1="${cx}" x2="${cx}" y1="${Y(n) - 8}" y2="${Y(-n) + 8}" stroke="var(--line)"/><circle cx="${cx}" cy="${cy}" r="${R}" fill="none" stroke="var(--line)" stroke-dasharray="3 4"/>`;
  // phases a₁ … a_N with sum 0: a low-discrepancy walk through the torus, the same on every visit
  const al = [.7548776662, .5698402910, .8191725134, .6710436067, .5497004779]; let lowest = n;
  for (let k = 1; k <= 1500; k++){ let re = 0, im = 0, sum = 0; for (let j = 0; j < n - 1; j++){ const a = 2 * Math.PI * ((k * al[j]) % 1); sum += a; re += Math.cos(a); im += Math.sin(a); } re += Math.cos(sum); im -= Math.sin(sum); lowest = Math.min(lowest, re); s += `<circle cx="${X(re).toFixed(1)}" cy="${Y(im).toFixed(1)}" r="1.5" fill="var(--s1)" fill-opacity=".45"/>`; }
  const fl = n % 2 ? -n * Math.cos(Math.PI / n) : -n;
  s += `<line x1="${X(fl)}" x2="${X(fl)}" y1="26" y2="${H - 14}" stroke="var(--s2)" stroke-width="1.6" stroke-dasharray="5 4"/><text x="${X(fl)}" y="18" text-anchor="${n % 2 ? 'middle' : 'start'}" font-size="12.5" fill="var(--ink)">floor ${n === 3 ? '−3/2' : g4(fl).replace('-', '−')}</text>`;
  for (let k = 0; k < n; k++){ const a = 2 * Math.PI * k / n; s += `<circle cx="${X(n * Math.cos(a)).toFixed(1)}" cy="${Y(n * Math.sin(a)).toFixed(1)}" r="6" fill="var(--s2)" data-tip="centre element ${k}: trace ${n} e^(2πi·${k}/${n}), real part ${g4(Math.abs(n * Math.cos(a)) < 1e-12 ? 0 : n * Math.cos(a))}"/>`; }
  G('tr', W, H, 'traces of SU(' + n + ') and its centre', s); $('tr').dataset.ok = lowest >= fl - 1e-9; $('trcap').textContent = `The ${n} centre elements add up to zero, so the first order of a pull averages away`;
  const w2 = 460, rows = [2, 3, 4, 5, 6], h2 = 380, rh = 58, x = b => 66 + (w2 - 130) * b / .5; let t = '<g class="ax">';
  for (const b of [0, .1, .2, .3, .4, .5]) t += `<line x1="${x(b)}" x2="${x(b)}" y1="20" y2="${20 + rows.length * rh}"/><text x="${x(b)}" y="${38 + rows.length * rh}" text-anchor="middle">${b}</text>`; t += `<text class="lab" x="${x(.25)}" y="${58 + rows.length * rh}" text-anchor="middle">β</text></g>`;
  rows.forEach((m, i) => { const y = 20 + i * rh + rh / 2, c = crit(m), on = m === n; t += `<text x="58" y="${y + 4}" text-anchor="end" font-size="13" font-weight="${on ? 700 : 400}" fill="var(--ink)">SU(${m})</text>
    <path d="M${x(0)},${y - 11}H${x(NOW(m)) - 4}q4,0 4,4v14q0,4 -4,4H${x(0)}Z" fill="var(--s1)" fill-opacity="${on ? 1 : .55}" data-tip="SU(${m}): proved for 0 ≤ β ≤ ${LAB(m)}"/><path d="M${x(0)},${y - 11}H${x(WAS(m))}v22H${x(0)}Z" fill="var(--panel,#fff)" fill-opacity=".45" data-tip="SU(${m}) on 28 December: β ≤ ${m === 2 ? '2/5' : '1/14'}"/>
    <line x1="${x(c)}" x2="${x(c)}" y1="${y - 15}" y2="${y + 15}" stroke="var(--s2)" stroke-width="2.4" data-tip="the theorem's two conditions hold up to β = ${g4(c)}"/><text x="${x(NOW(m)) + 8}" y="${y + 4}" font-size="13" fill="var(--ink)">${LAB(m)}</text>`; });
  G('rng', w2, h2, 'range of the gap by number of colours', t); $('rng').dataset.ok = crit(3) >= 3 / 20 && crit(4) >= 1 / 6; }
$('cn').addEventListener('input', drawTrace);

// ---- the clog: pull l = 2 arsinh(sin(π/2l)), kturn m d = π/2 + gd(m d), trace −tanh(m d), twist sech(m d)
const pull = l => 2 * Math.asinh(Math.sin(Math.PI / (2 * l))), gd = x => 2 * Math.atan(Math.tanh(x / 2)), kturn = (m, d) => Math.PI / 2 + gd(m * d);
function drawClog(){ const l = +$('cl').value, D = +$('cd').value, m = pull(l); $('clv').textContent = l; $('cdv').textContent = D;
  const W = 460, H = 300, x = d => 44 + (W - 62) * (d + D) / (2 * D), y = t => H - 44 - (H - 68) * t / Math.PI; let s = '<g class="ax">';
  [[0, '0'], [Math.PI / 2, 'π/2'], [Math.PI, 'π']].forEach(([v, q]) => s += `<line x1="44" x2="${W - 18}" y1="${y(v)}" y2="${y(v)}"/><text x="38" y="${y(v) + 4}" text-anchor="end">${q}</text>`);
  const st = Math.max(1, Math.ceil(D / 6)); for (let d = -D; d <= D; d++) if (d % st === 0) s += `<text x="${x(d)}" y="${H - 26}" text-anchor="middle">${d}</text>`; s += `<text class="lab" x="${W / 2 + 10}" y="${H - 6}" text-anchor="middle">distance d from the clog, in places</text></g>`;
  let p = ''; for (let i = 0; i <= 160; i++){ const d = -D + 2 * D * i / 160; p += (i ? 'L' : 'M') + x(d).toFixed(1) + ',' + y(kturn(m, d)).toFixed(1); } s += `<path d="${p}" fill="none" stroke="var(--s1)" stroke-width="2.4"/>`;
  let ok = true; for (let d = -D; d <= D; d++){ s += `<circle cx="${x(d)}" cy="${y(kturn(m, d))}" r="${d ? 4 : 6}" fill="var(${d ? '--s1' : '--s2'})" data-tip="d = ${d}: θ = ${kturn(m, d).toFixed(4)}, tan(θ/2) = ${g4(Math.tan(kturn(m, d) / 2))}"/>`; if (d < D) ok = ok && Math.abs(Math.tan(kturn(m, d + 1) / 2) / Math.tan(kturn(m, d) / 2) / Math.exp(m) - 1) < 1e-6; }
  G('turn', W, H, 'the turn of a clog from rest to rest', s); $('turn').dataset.ok = ok && Math.abs(Math.PI - kturn(m, D) - 2 * Math.atan(Math.exp(-m * D))) < 1e-9 && Math.abs(Math.cosh(m) - 1 - (1 - Math.cos(Math.PI / l))) < 1e-9;
  const R = 190, cx = W / 2, cy = 236; let q = `<line x1="${cx - R - 14}" x2="${cx + R + 14}" y1="${cy}" y2="${cy}" stroke="var(--line)"/><path d="M${cx - R},${cy}A${R},${R} 0 0 1 ${cx + R},${cy}" fill="none" stroke="var(--line)" stroke-width="2"/>`;
  for (let d = -D; d <= D; d++){ const u = m * d, a = Math.tanh(u), b = 1 / Math.cosh(u), X = cx + R * a, Y = cy - R * b; q += `<line x1="${cx}" y1="${cy}" x2="${X}" y2="${Y}" stroke="var(${d ? '--s1' : '--s2'})" stroke-opacity=".35"/><circle cx="${X}" cy="${Y}" r="${d ? 4 : 6}" fill="var(${d ? '--s1' : '--s2'})" data-tip="y = m d = ${u.toFixed(3)}: tanh y = ${a.toFixed(4)}, sech y = ${b.toFixed(4)}"/>`; }
  q += `<text x="${cx - R}" y="${cy + 20}" text-anchor="middle" font-size="12.5" fill="var(--muted)">rest</text><text x="${cx + R}" y="${cy + 20}" text-anchor="middle" font-size="12.5" fill="var(--muted)">rest</text><text x="${cx}" y="${cy - R - 12}" text-anchor="middle" font-size="12.5" fill="var(--muted)">the clog: all twist, no boost</text>`;
  G('phase', W, 270, 'the turn as a point on the unit half circle', q);
  // computed, not proved: compute/thick_clog.py's method; the notebook's 10.380 and the gauge record
  const C = {2: ['1.3169 to 1.3173', '6.67', '7.84'], 3: ['0.965 to 0.977', '9.07', '9.66'], 4: ['0.751 to 0.780', '9.47', '9.80']};
  $('clogf').innerHTML = `<table class="n"><tr><th>side l</th><th>pull m</th><th>l·m</th><th>left over at the walls, π − θ(D)</th><th>computed step of the cheapest clog</th><th>computed price, walls 5l away</th><th>computed price on the closed block</th></tr>` + [...new Set([2, 3, 4, l])].sort((a, b) => a - b).map(k => { const c = C[k] || ['', '', ''], h = k === l; return `<tr${h ? ' style="font-weight:600"' : ''}><td>${k}</td><td>${pull(k).toFixed(4)}</td><td>${(k * pull(k)).toFixed(4)}</td><td>${(Math.PI - kturn(pull(k), D)).toExponential(2)}</td><td>${c[0]}</td><td>${c[1]}</td><td>${c[2]}</td></tr>`; }).join('') + `<tr><td style="white-space:nowrap">l → ∞</td><td>0</td><td style="white-space:nowrap">π, proved</td><td></td><td></td><td>a little above π², expected</td><td>π² = 9.8696, proved</td></tr></table>`; }
$('cl').addEventListener('input', drawClog); $('cd').addEventListener('input', drawClog);

// ---- Klein's quartic x³y + y³z + z³x = 0 over F_p: z = 0 gives two points, z = 1 is x³y + y³ + x = 0
{ const P = []; for (let p = 2; p < 200; p++){ let ok = true; for (let d = 2; d * d <= p; d++) if (p % d === 0) ok = false; if (ok) P.push(p); }
  const rows = P.map(p => { let c = 2; for (let x = 0; x < p; x++){ const x3 = x * x % p * x % p; for (let y = 0; y < p; y++) if ((x3 * y + y * y % p * y + x) % p === 0) c++; }
    let s = 0; if (p % 7 === 1) for (let b = 0; 7 * b * b < 4 * p; b++){ const r = 4 * p - 7 * b * b, t = Math.round(Math.sqrt(r)); if (t * t === r) s = t % 7 === 5 ? t : -t; }   // the sign: s ≡ 5 mod 7, since the count is 3 mod 7
    let a = null; if (p !== 2 && p !== 7){ const sq = new Uint8Array(p); for (let i = 1; i < p; i++) sq[i * i % p] = 1; a = 0; for (let x = 0; x < p; x++){ const r = ((x * x * x - 35 * x - 98) % p + p) % p; a -= r === 0 ? 0 : sq[r] ? 1 : -1; } }
    return {p, c, d: c - p - 1, s, a}; });
  const bad = rows.filter(r => r.d !== 3 * r.s).length, one = rows.filter(r => r.p % 7 === 1), W = 460, H = 330, x = p => 46 + (W - 60) * p / 200, y = v => H / 2 - 10 - (H / 2 - 30) * v / 88; let s = '<g class="ax">';
  for (const v of [-80, -40, 0, 40, 80]) s += `<line x1="46" x2="${W - 14}" y1="${y(v)}" y2="${y(v)}"/><text x="40" y="${y(v) + 4}" text-anchor="end">${String(v).replace('-', '−')}</text>`; for (const v of [0, 50, 100, 150, 200]) s += `<text x="${x(v)}" y="${H - 26}" text-anchor="middle">${v}</text>`; s += `<text class="lab" x="${W / 2 + 14}" y="${H - 6}" text-anchor="middle">p</text></g>`;
  for (const e of [1, -1]){ let q = ''; for (let p = 2; p <= 200; p += 2) q += (q ? 'L' : 'M') + x(p).toFixed(1) + ',' + y(e * 6 * Math.sqrt(p)).toFixed(1); s += `<path d="${q}" fill="none" stroke="var(--muted)" stroke-dasharray="4 4"/>`; }
  rows.forEach(r => { if (r.p % 7 === 1) s += `<circle cx="${x(r.p)}" cy="${y(3 * r.s)}" r="8" fill="none" stroke="var(--s2)" stroke-width="2"/>`; s += `<circle cx="${x(r.p)}" cy="${y(r.d)}" r="3.6" fill="var(--s1)" data-tip="p = ${r.p}: ${r.c} points, p + 1 = ${r.p + 1}"/>`; });
  G('klein', W, H, 'points of the Klein quartic less p + 1', s); $('klein').dataset.bad = bad + one.filter(r => r.d !== -3 * r.a).length;
  $('kleinf').innerHTML = `<table class="n"><tr><th>p ≡ 1 mod 7</th><th>points, counted</th><th>4p = s² + 7b²</th><th>p + 1 + 3s</th><th>p + 1 − 3a<sub>p</sub>(E)</th></tr>` + one.map(r => `<tr><td>${r.p}</td><td>${r.c}</td><td>s = ${String(r.s).replace('-', '−')}</td><td>${r.p + 1 + 3 * r.s}</td><td>${r.p + 1 - 3 * r.a}</td></tr>`).join('') + `</table><p class="note" style="margin:10px 0 0">${rows.length} primes, ${bad === 0 ? 'and every count is the theorem’s' : bad + ' disagree'}. At the ${rows.length - one.length} others the count is p + 1. E is y² = x³ − 35x − 98.</p>`; }

// ---- teleportation: teleIn, then cnot q b, hadamard q (entries ±1), cnot b c, cz q c (unitarySwap)
function drawTele(){ const t = +$('tq').value * Math.PI / 180, psi = [Math.cos(t), Math.sin(t)]; $('tqv').textContent = $('tq').value + '°';
  const Z = [0, 1, 2, 3, 4, 5, 6, 7], bits = z => [z >> 2 & 1, z >> 1 & 1, z & 1], at = (q, b, c) => q * 4 + b * 2 + c; let v = Z.map(z => { const [q, b, c] = bits(z); return b === c ? psi[q] : 0; });
  const steps = [['start', 'q holds the state; b, c a Bell pair', v]];
  v = Z.map(z => { const [q, b, c] = bits(z); return steps[0][2][at(q, b ^ q, c)]; }); steps.push(['1', 'NOT on b, controlled by q', v]);
  v = Z.map(z => { const [q, b, c] = bits(z); return steps[1][2][at(0, b, c)] + (q ? -1 : 1) * steps[1][2][at(1, b, c)]; }); steps.push(['2', 'Hadamard on q', v]);
  v = Z.map(z => { const [q, b, c] = bits(z); return steps[2][2][at(q, b, c ^ b)]; }); steps.push(['3', 'NOT on c, controlled by b', v]);
  v = Z.map(z => { const [q, b, c] = bits(z); return (q && c ? -1 : 1) * steps[3][2][z]; }); steps.push(['4', 'sign on c, controlled by q', v]);
  const nar = innerWidth < 640, per = nar ? 1 : 5, cw = nar ? 400 : 188, ch = 190, W = per * cw, H = Math.ceil(5 / per) * ch; let s = '';
  steps.forEach(([n, lab, a], i) => { const ox = (i % per) * cw, oy = Math.floor(i / per) * ch, x = z => ox + 16 + (cw - 32) * (z + .5) / 8, y = u => oy + 98 - 50 * u; s += `<text x="${ox + 14}" y="${oy + 18}" font-size="12.5" font-weight="600" fill="var(--ink)">${n === 'start' ? 'start' : 'gate ' + n}</text><text x="${ox + 14}" y="${oy + 34}" font-size="11" fill="var(--muted)">${lab}</text><line x1="${ox + 14}" x2="${ox + cw - 14}" y1="${y(0)}" y2="${y(0)}" stroke="var(--line)"/>`;
    Z.forEach(z => { const h = a[z], c = z & 1, w = (cw - 32) / 8 * .62; s += `<rect x="${(x(z) - w / 2).toFixed(1)}" y="${Math.min(y(0), y(h)).toFixed(1)}" width="${w.toFixed(1)}" height="${Math.max(1, Math.abs(y(h) - y(0))).toFixed(1)}" fill="var(${c ? '--s2' : '--s1'})" data-tip="|${bits(z).join('')}⟩: ${h.toFixed(3)}"/><text x="${x(z).toFixed(1)}" y="${oy + 172}" text-anchor="middle" font-size="9.5" fill="var(--muted)">${bits(z).join('')}</text>`; }); });
  G('tele', W, H, 'amplitudes of three qubits after each gate', s); $('tele').dataset.ok = Z.every(z => Math.abs(steps[4][2][z] - psi[z & 1]) < 1e-12); }
$('tq').addEventListener('input', drawTele);
drawTrace(); drawClog(); drawTele(); addEventListener('resize', drawTele);
'''


def main():
    need(W + 'Dec29/SU3Floor/Centre.lean', '(h6 : 6 * β ≤ 1)', '(h : 14 * (β * Real.cosh (2 * β) * Real.sqrt (1 + 36 * β ^ 2)) < N) : UniformGap N β', '(h : β ≤ 3 / 20) : UniformGap 3 β', '(h : β ≤ 1 / 6) : UniformGap N β')
    need(W + 'Dec29/PatchWide/Gap.lean', '(hβ2 : β ≤ 11 / 25) : UniformGap 2 β')
    need(W + 'Dec29/KerrClog/KerrClog.lean', 'def pull (l : ℝ) : ℝ := 2 * arsinh (sin (π / (2 * l)))', 'def kturn (m d : ℝ) : ℝ := π / 2 + WickAngle.gd (m * d)')
    need(W + 'Dec29/CircuitPrice/UnitarySwap.lean', '[cnot b b\', hadamardOn b, cnot b\' c, cz b c]')
    need(W + 'Dec29/CircuitPrice/Teleport.lean', 'ψ (clear2 b\' c z) * bellInd b\' c z')
    if '--axioms' in sys.argv:
        N.axioms_sides('dec29', [('grh', CITED_GRH), ('weil', CITED_WEIL)])
        sys.argv.remove('--axioms')
    count = 0
    for f in subprocess.run(['git', '-C', N.ROOT, 'ls-files', W + 'Dec29/*.lean'], capture_output=True, text=True).stdout.split():
        count += len(re.findall(r'^(?:theorem|lemma) ', open(N.P(f), encoding='utf-8').read(), re.M))
    N.build('dec29', 'New in Lean: 29 December', CITED_GRH + CITED_WEIL, BODY.replace('__COUNT__', f'{count:,}'), SCRIPT,
            [('gap-s', 'The gap by colour'), ('clog-s', 'The clog'), ('klein-s', 'Klein’s quartic'), ('field-s', 'Finite fields'), ('lat-s', 'Lattices and knots'), ('qubit-s', 'Qubits'),
             ('named-s', 'On others’ theorems'), ('open-s', 'Still open'), ('thm-s', 'The theorems')], {})


if __name__ == '__main__':
    main()
