#!/usr/bin/env python3
"""scripts/dec30view.py — write dag/viewer/dec30.html: the Lean of 30 December 2026.

Tom 2026-12-30: "lets look at the new stuff comming in and continue to refine the viewer please", "this fundmental frobiuen number thoery, uncertainty quantum
seed". The page leads with one chain, and draws it from its definitions:
  1. Frobenius on the special curves is a flip, and reading its outcome is a measurement (MeasurementFrobenius);
  2. at 167 the minus outcome is a qubit, the golden block A with A² + A = 1, and its two anticommuting flips give the uncertainty principle (Uncertainty, HeckeGalois);
  3. the two numbers of the qubit, 1/φ and −φ, are 2cos 72° and 2cos 144°, the pentagon's turn and the pentagram's, and twelve of each with 120 units are the 17,280
     points of shell 55 of E₈ (PentagramTurn, ThinRhomb, SeedShell). That 1 and 3 meet in one quadratic is a remark on the page, not a map in Lean; it says so.
Then three pictures that no other page has: de Bruijn's pull on the zeros of the flow H_t (HeatPull), the twin pairs of polynomials over F_q (TwinPrime), and the
waves between twin primes against Kuznetsov's prediction, which is computed and not proved (TwinLink, WindowAverage; compute/pair_primes_2026-12-29).
What has a page of its own is linked: one pattern for every step (cusp.html#one), the rhombs (penrose.html#til-s), the lattices (codes.html, kerr.html), the
half-boost threshold (hysteresis.html#lad-s), Dirac's matrices on the golden plane (thesis10.html), the free theories on E₈ and Leech (strings.html#first-s), and chapter 11's own story of the measurement and the qubit (thesis11.html, thesis11view.py).

The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py. Run from the repo root with /usr/bin/python3."""
import json, re, subprocess
import notepage as N
import ssnetworks as SS
from dec25view import need

W, D = N.W, 'Dec30/'
CITED = [
    (D + 'MeasurementFrobenius/MeasurementFrobenius', ['frobPlace_frobPlace', 'measurement_level_one', 'readout_trivial_iff_monster', 'decoheres_167']),
    (D + 'MeasurementFrobenius/Readout', ['readout_eq_proj', 'monitor_monitor']), (D + 'MeasurementFrobenius/GoldenBell', ['readout_of_minus', 'Z_anticomm_X', 'chsh_golden']),
    (D + 'MeasurementFrobenius/HeckeGalois', ['brandt_goldenR', 'T4_eq_conj', 'T8_eq_Z', 'golden_resonance']),
    (D + 'MeasurementFrobenius/Uncertainty', ['anticomm_uncertainty', 'uncertainty_sum', 'definite_unbiased', 'golden_circle', 'golden_energy_unbiased']),
    (D + 'TwinLink/PentagramTurn', ['turn_traces_golden', 'square_doubles', 'turn_normSq', 'turns_eleven', 'eleven_from_vieta']),
    (D + 'TwinLink/ThinRhomb', ['thick_angles', 'thin_angles', 'inflated_area']), ('Dec27/SeedShell/ShellFiftyFive', ['norm_eleven_ncard', 'shell_fifty_five']),
    (D + 'TwinLink/NormPi', ['norm_pentagon_ncard', 'norm_pentagram_ncard', 'norm_three_add_phi_ncard']), (D + 'TwinLink/TwinSquare', ['shell_is_twin_square', 'wave_twin_link', 'twin_phase']),
    (D + 'TwinLink/OneChain', ['steps_are_vacuum', 'twin_chain_beam']), (D + 'GoldenLadder/EverySplit', ['split_count', 'prime_rung']), (D + 'GoldenLadder/InertTwo', ['count_two']), (D + 'GoldenLadder/RungNine', ['rung_nine']), (D + 'GoldenLadder/OddRungs', ['odd_rung']), (D + 'IcosianPrimes/InertCount', ['inert_count']), (D + 'IcosianPrimes/EveryPrime', ['every_prime']),
    (D + 'ThesisDirac/GoldenDirac', ['gold_eq', 'hecke_on_hands', 'wave_masses']), (D + 'ThesisDirac/GoldenClock', ['colour_turns']), (D + 'ThesisDirac/FccDirac', ['hop_is_dirac']),
    (D + 'HeatPull/HeatPull', ['pair_heat', 'pair_zeros_off', 'pair_landed', 'the_pull', 'landed', 'no_margin', 'heat_pull']),
    ('Dec24/DeBruijnStrip/StripTheorem', ['deBruijnContraction']), (D + 'TwinPrime/QuarticCount', ['sixteen_card_twin_quartic']),
    (D + 'WaveSystem/TrackA/ConstantTerm', ['integral_eisStar_eq']), (D + 'WaveSystem/TrackC1/EveryS', ['lap1_eisCont']), (D + 'WaveSystem/TrackC2/Realisation', ['maassSelbergRealisation']),
    (D + 'BrandtCommute/EveryLevel', ['ss_hecke_comm_every_level']), (D + 'BrandtCommute/CommonEigenform', ['common_cusp_eigenvector']), (D + 'BrandtCommute/HeckeField', ['hecke_field_every_level']),
    (D + 'BrandtCommute/EigenformEveryLevel', ['eigenform_every_level']), (D + 'BrandtCommute/LocalRH', ['local_rh_every_level']), (D + 'LatticeHP/LatticeHP', ['lattice_hilbert_polya']),
    (D + 'TwinPrime/Pellet', ['pellet']), (D + 'TwinPrime/QuadraticCount', ['card_twin_quadratic_chi4']), (D + 'TwinPrime/CubicTorus', ['nine_card_twin_cubic_two']),
    (D + 'TwinPrime/CubicCharacter', ['nine_card_twin_cubic_one_exists']), (D + 'TwinPrime/TwinPrime', ['six_dvd_succ_of_twin']),
    (D + 'WindowAverage/CurvedPhase', ['window_curved_phase']), (D + 'WindowAverage/WickWindow', ['window_wick']), (D + 'WindowAverage/FrobeniusWindow', ['locked_vs_free']),
    (D + 'HermiteJoin/Hermite', ['hermite_eight', 'hermite_twentyFour', 'min_two_iff_leech', 'optimal_centers_lattice']), (D + 'HermiteJoin/E8Unique', ['e8_extremal_iff']),
    (D + 'HermiteJoin/MellinBridge', ['e8_spectrum', 'twinZ_e8_mellin_zeta']), (D + 'HermiteJoin/Throat', ['leech_throat_cold_iff']), (D + 'HalfBoost/HalfBoost', ['half_boost_threshold', 'twist_lt_iff', 'at_threshold']),
    (D + 'OneRule/Rule', ['phi_frobenius']), (D + 'SwapGrowth/Window', ['long_doubling2', 'full_step2']), (D + 'SwapGrowth/BlockStep', ['price_rate']),
]
LEVELS = (23, 37, 61, 89, 167)


def waves():
    """The odd waves' two-prime link from results_linkkuznetsov.txt: by gap, and for twins by the clock turn: (label, measured, error, predicted)."""
    s = open(N.P('compute', 'pair_primes_2026-12-29', 'results_linkkuznetsov.txt'), encoding='utf-8').read()
    odd = s[s.index('=== odd waves'):s.index('=== even waves')]
    num = r'([+-][\d.]+)\s+\+-([\d.]+)\s+\(n=\s*(\d+)\)\s+' + r'[+-][\d.]+\s+' * 3 + r'([+-][\d.]+)'
    gaps = [(int(m[0]), float(m[1]), float(m[2]), float(m[4])) for m in re.findall(r'h =\s*(\d+)[a-z ]*measured ' + num, odd)]
    twins = odd[odd.index(' 4. twin primes only'):]
    turn = [(float(m[0]), float(m[1]), float(m[2]), float(m[3]), float(m[5])) for m in re.findall(r'\[\s*([\d.]+),\s*([\de+.]+)\)\s+measured ' + num, twins)]
    assert len(gaps) == 10 and len(turn) == 13 and re.search(r'twins by turn \(13 bins\):.*nat k=3 2\.0', odd), (len(gaps), len(turn))
    assert s.startswith('odd 1092 and even 1110 waves')
    return {'gaps': gaps, 'turn': turn}


BODY = N.STORY + r'''
<style>:root{--neg:#e34948;--pos:#2a78d6;--mid:#f0efec} @media (prefers-color-scheme: dark){:root:not([data-theme="light"]){--neg:#e66767;--pos:#3987e5;--mid:#383835}} :root[data-theme="dark"]{--neg:#e66767;--pos:#3987e5;--mid:#383835}
table.was td,table.was th{text-align:left} table.was td:nth-child(2){color:var(--muted)} table.was td:nth-child(3){font-weight:600} #c-seed canvas{width:100%;height:auto;display:block} #c-grid [data-a]{cursor:pointer} .kv+.note{margin:12px 0 0} .story sup{line-height:0} @media (max-width:820px){table.was{min-width:680px}}</style>
<section class="story" id="measure-s">
  <h2>From Frobenius to the seed</h2>
  <p>So far 30 December 2026 has brought __COUNT__ theorems. One chain runs through the middle of them. It begins with a flip of curves modulo a prime, and it ends with the 17,280 points of a shell of E₈.</p>
  <h3>Reading a flip</h3>
  <p>Take the special curves modulo a prime q, <a href="cusp.html">the places of a network</a>. Raise every j to the q-th power. That is Frobenius. It moves the places about, and done twice it brings each one back ({{frobPlace_frobPlace}}). So it is a flip, and a flip has two outcomes, plus and minus.</p>
  <p>To measure is to read the outcome. A state is a table ρ, and afterwards it is ½(ρ + WρW), with W the flip. What lies inside plus stays, what lies inside minus stays, and what linked the two is gone ({{readout_eq_proj}}, {{measurement_level_one}}). Read it a little at a time and it goes a little at a time ({{monitor_monitor}}).</p>
  <p>At some primes every special curve stays where it is. Then there is no minus, and reading changes nothing. By Andrew Ogg’s theorem these are the fifteen primes that divide the order of the Monster, the largest of the sporadic groups, and no others ({{readout_trivial_iff_monster}}). The prime 167 is not one of them ({{decoheres_167}}).</p>
  <p>Chapter 11 of the thesis takes this flip for its measurement. <a href="thesis11.html">The page about it</a> tells that story in full, up to the way off the line and back. Here we follow the chain in the other direction, down to the seed.</p>
</section>
<div class="fig"><div class="controls"><span class="muted">prime:</span> <span id="mq"></span> <label for="mr">read out: <b id="mrv"></b></label> <input id="mr" type="range" min="0" max="100" value="100" style="width:160px"> <button class="btn sm" id="mnew">another state</button></div>
  <div class="two"><div class="chart"><h4>A state before</h4><div class="cap">Half of it plus and half of it minus, drawn at random. Blue and red are the two signs</div><div id="c-rho0"></div></div><div class="chart"><h4>The same state after</h4><div class="cap">Between the parts nothing is left when all is read</div><div id="c-rho1"></div></div></div><div class="card" style="margin-top:12px"><div class="kv" id="mkv"></div></div></div>

<section class="story" id="qubit-s">
  <h3>What 167 keeps whole</h3>
  <p>At 167 there are fifteen places, and the flip trades two pairs of them. So the minus outcome has two dimensions. It is a qubit. A measurement touches nothing that lies inside one outcome ({{readout_of_minus}}), so the qubit goes through it whole.</p>
  <p>The step in two acts on it by a small table A, and A² + A = 1 ({{brandt_goldenR}}). Its two values are therefore 1/φ and −φ, with φ the golden ratio. The step in four does the same with the two values exchanged: T₄ = X T₂ X, where X is the exchange ({{T4_eq_conj}}). The step in eight is −√5 Z, and Z is the flip that tells the two values apart ({{T8_eq_Z}}). One angle serves them all, however far you go up ({{golden_resonance}}).</p>
  <p>Now Z and X are both flips, and they get in each other’s way: ZX = −XZ ({{Z_anticomm_X}}). That alone is enough for an uncertainty principle. In every real state ⟨Z⟩² + ⟨X⟩² is at most 1 ({{anticomm_uncertainty}}), so the two spreads together are never less than 1 ({{uncertainty_sum}}). Two flips that anticommute are like two directions at a right angle, and a state is a point no farther out than the circle. For the golden qubit it is always on the circle ({{golden_circle}}).</p>
  <p>Turn the state until the step in two has a certain value. Then the exchange is completely open ({{definite_unbiased}}, {{golden_energy_unbiased}}).</p>
  <p>The same plane carries Dirac’s matrices for the electron, with Z in the place of γ⁵ and X in the place of γ⁰ ({{gold_eq}}). The steps read γ⁵ and never do more ({{hecke_on_hands}}). It takes the colours to turn one hand into the other ({{colour_turns}}). That is <a href="thesis10.html">a story of its own</a>.</p>
</section>
<div class="fig"><div class="controls"><label for="qa">the state, turned by <b id="qav"></b></label> <input id="qa" type="range" min="-900" max="900" value="100" style="flex:1;min-width:180px"> <button class="btn sm" id="qz">certain about Z</button> <button class="btn sm" id="qx">certain about X</button></div>
  <div class="two"><div class="chart"><h4>Every real state is on the circle</h4><div class="cap">Across: ⟨Z⟩. Up: ⟨X⟩. The bars are the two spreads, 1 − ⟨Z⟩² and 1 − ⟨X⟩²</div><div id="c-circ"></div></div><div class="chart"><h4>What the steps in 2, 4 and 8 read on it</h4><div class="cap">Rings: the two values each step can give. Dot: the mean</div><div id="c-read"></div></div></div></div>

<section class="story" id="seed-s">
  <h3>The seed</h3>
  <p>The values 1/φ and −φ are the two solutions of x² + x = 1. The same pair stands somewhere else. Turn by a fifth of a circle, and by two fifths. Then 2 cos 72° = 1/φ and 2 cos 144° = −φ ({{turn_traces_golden}}). The first is the turn of a pentagon and the second the turn of a pentagram. Turn twice, and you go from the one to the other ({{square_doubles}}), as the step in four did.</p>
  <p>Now go two steps straight on and one more at that angle. The squared distance is 5 + 4 cos θ ({{turn_normSq}}). For the pentagon it is 3 + 2φ, for the pentagram 5 − 2φ, and the product is 11 ({{turns_eleven}}). Nothing is needed for this but x² + x = 1 ({{eleven_from_vieta}}). So 11 can be read off the qubit as well. It is the determinant of 5 + 2A.</p>
  <p>There is a shorter way to it. Light’s number is 3, and 3 − A is what a step falls short of light. On the qubit its two values are 3 − 1/φ and 3 + φ, and they too multiply to 11 ({{wave_masses}}). The second is itself the squared length of 1440 icosians, which is 120 · 12 ({{norm_three_add_phi_ncard}}).</p>
</section>
<div class="fig"><div class="controls"><label for="sa">angle θ = <b id="sav"></b></label> <input id="sa" type="range" min="0" max="180" value="72" style="flex:1;min-width:180px"> <button class="btn sm" id="s72">72°</button> <button class="btn sm" id="s144">144°</button></div>
  <div class="two"><div class="chart"><h4>Two steps on, and one at the angle θ</h4><div class="cap" id="tilecap"></div><div id="c-step"></div></div><div class="chart"><h4>The squared distance, 5 + 4 cos θ</h4><div class="cap">The two rings multiply to 11</div><div id="c-len"></div></div></div></div>
<section class="story">
  <p>In four directions there is a pentagon turn for each of the twelve corners of an icosahedron, and a pentagram turn for each, and there are 120 units. The units and all their sums are called icosians. Every icosian of squared length 11 is one pentagon step, one pentagram step and one unit, and in only one way. That makes 120 · 12 · 12 = 17,280 ({{norm_eleven_ncard}}). They are exactly the points of shell 55 of E₈ that the golden window lets through ({{shell_fifty_five}}, and <a href="unfold.html">the shadows of E₈</a>).</p>
</section>
<div class="fig two"><div class="chart"><h4>The seed shell, all 17,280 points</h4><div class="cap">Multiplied out in this page, and laid flat where the 600-cell has thirty-fold symmetry. Orange: your choice</div><div id="c-seed"></div></div>
  <div class="chart"><h4>Twelve turns times twelve</h4><div class="cap">Rows: pentagon turns. Columns: pentagram turns. Click a cell, or the edge for a whole row or column</div><div id="c-grid"></div><p class="note" id="seedsay" style="margin:10px 0 0"></p></div></div>
<section class="story">
  <p>Twelve is 11 + 1. That is also the number by which a step at 11 multiplies light ({{steps_are_vacuum}}). And 144 = 11 · 13 + 1 is the square that stands between the twin primes 11 and 13 ({{shell_is_twin_square}}). Of either step alone there are 120 · 12 ({{norm_pentagon_ncard}}, {{norm_pentagram_ncard}}). Until the 30th, 11 was the only prime with such a count. Now every prime p that ends in 1 or 9 has one, 120 (p + 1)² ({{split_count}}), and so
  does every odd rung of the Fibonacci ladder whose number left is prime ({{prime_rung}}). A prime that ends in 3 or 7 does not break in two, and neither does 2. There the count is 120 (p² + 1) ({{inert_count}}, {{count_two}}). One rule covers every prime of the numbers a + bφ, also the one above 5: there are 120 for each way a step can go, and the number of ways is what light gets there ({{every_prime}}). With the prime 2 the ninth rung is done too, where the number left is 76 = 4 · 19: it has 1,008,000 points ({{rung_nine}}). And so is every odd rung whose number left has no odd prime twice ({{odd_rung}}). The primes that end in 1 or 9 are those at which Frobenius leaves φ alone. At the others, 2 and 5 aside, it trades φ for its partner 1 − φ ({{phi_frobenius}}).</p>
  <p class="not"><b>What is proved, and what is our reading.</b> Each sentence with a name beside it is a theorem, with the hypotheses of its Lean file. That the qubit at 167 and the two turns share their pair of numbers follows from two of them: both pairs solve one equation. No map from the network at 167 to the icosians is in the Lean, and the same equation turns up on other networks, already at 23. The table A is that of the fifteen places the Lean carries for 167, and it is not yet
  proved in Lean that this list is the list of curves. “Measurement”, “qubit” and “seed” are our words for a flip, a plane and a shell. That quantum fluctuation is this exchange is an idea, and no theorem here says so. Heisenberg’s own pair, place and momentum, needs infinitely many dimensions and is not here. Two golden qubits do reach the most that quantum mechanics allows in John Bell’s test, 2√2 ({{chsh_golden}}).</p>
</section>

<section id="table-s">
  <h2>What closed on the 30th</h2>
  <div class="card" style="overflow-x:auto"><table class="n was"><tr><th>statement</th><th>on the 29th</th><th>now</th><th>Lean</th><th>drawn on</th></tr>
    <tr><td>steps at different primes can be exchanged, on every network</td><td>not in the tree</td><td>proved, every prime level</td><td>{{ss_hecke_comm_every_level}}</td><td><a href="cusp.html#one">the networks</a></td></tr>
    <tr><td>one pattern of matter for all steps at once</td><td>open</td><td>proved, every level that has matter</td><td>{{common_cusp_eigenvector}}</td><td><a href="cusp.html#one">the networks</a></td></tr>
    <tr><td>its numbers lie in one number field, each within Ramanujan’s bound</td><td>one prime at a time</td><td>proved, all primes together</td><td>{{hecke_field_every_level}}, {{eigenform_every_level}}</td><td><a href="cusp.html#one">the networks</a></td></tr>
    <tr><td>the measurement of the thesis’s chapter 11 is Frobenius, and changes nothing exactly at the Monster’s fifteen primes</td><td>not in the tree</td><td>proved</td><td>{{readout_trivial_iff_monster}}</td><td><a href="thesis11.html">chapter 11</a></td></tr>
    <tr><td>an uncertainty principle from two flips that anticommute</td><td>not in the tree</td><td>proved, for any such pair</td><td>{{anticomm_uncertainty}}</td><td><a href="#qubit-s">above</a></td></tr>
    <tr><td>icosians of squared length p</td><td>counted at p = 11</td><td>120 (p + 1)² or 120 (p² + 1), every p but 5</td><td>{{split_count}}, {{inert_count}}</td><td><a href="unfold.html">the shadows of E₈</a></td></tr>
    <tr><td>the odd rungs of the ladder</td><td>rung 5</td><td>every one whose number left has no odd prime twice</td><td>{{odd_rung}}, {{rung_nine}}</td><td><a href="unfold.html">the shadows of E₈</a></td></tr>
    <tr><td>Dirac’s matrices on the golden plane at 167, and his operator as a hop between twelve neighbours</td><td>the matrices alone</td><td>proved</td><td>{{gold_eq}}, {{hop_is_dirac}}</td><td><a href="thesis10.html">chapter 10</a></td></tr>
    <tr><td>the shortest step of any lattice with 8 or 24 directions</td><td>not in the tree</td><td>the best bounds, γ₈ ≤ 2 and γ₂₄ ≤ 4</td><td>{{hermite_eight}}, {{hermite_twentyFour}}</td><td><a href="codes.html#golay">the codes</a></td></tr>
    <tr><td>which lattices reach them</td><td>not in the tree</td><td>E₈ and Leech, and no others</td><td>{{e8_extremal_iff}}, {{min_two_iff_leech}}</td><td><a href="codes.html#golay">the codes</a></td></tr>
    <tr><td>the free theory whose charges are the points of E₈</td><td>its lattice alone</td><td>240 σ₃(n) states at the level n, and its sum over all temperatures is ζ(w) ζ(w − 3), up to known factors</td><td>{{e8_spectrum}}, {{twinZ_e8_mellin_zeta}}</td><td><a href="strings.html#first-s">strings</a></td></tr>
    <tr><td>the throat is lowest at the Leech lattice</td><td>among 24 lattices</td><td>among all with one point to a unit of volume, for narrow bells</td><td>{{leech_throat_cold_iff}}</td><td><a href="kerr.html#grid">the throat</a></td></tr>
    <tr><td>the flow pulls the zeros to the line, and leaves no margin</td><td>in pieces</td><td>one statement</td><td>{{heat_pull}}</td><td><a href="#pull-s">below</a></td></tr>
    <tr><td>twin pairs of polynomials of degree 2, 3 and 4</td><td>formulas found by computer</td><td>proved, degree 2 for odd q, degree 3 for q prime to 6, degree 4 for q ≡ 3 mod 4</td><td>{{card_twin_quadratic_chi4}}, {{nine_card_twin_cubic_two}}, {{sixteen_card_twin_quartic}}</td><td><a href="#twin-s">below</a></td></tr>
    <tr><td>Eisenstein’s waves on the modular table: their equation, what they are far up the cusp, and the rule of Maass and Selberg</td><td>open</td><td>proved, at every s but 0, ½ and 1; the rule at every height from 1 on</td><td>{{lap1_eisCont}}, {{integral_eisStar_eq}}, {{maassSelbergRealisation}}</td><td><a href="../../docs/record/networks-and-waves.md">the record</a></td></tr>
    <tr><td>clogs of flux in the SU(2) lattice, when a block doubles</td><td>one question for all four sides</td><td>the two long sides give a factor of four, proved; the thickness is what is left</td><td>{{long_doubling2}}, {{full_step2}}</td><td><a href="yangmills.html#open-s">Yang–Mills</a></td></tr>
    <tr><td>how fast the price of a clog reaches π²</td><td>not known</td><td>within K/L<sup>1/4</sup> at the side L</td><td>{{price_rate}}</td><td><a href="yangmills.html#open-s">Yang–Mills</a></td></tr>
    <tr><td>where the hole takes over from the confined phase</td><td>one rung, read three ways</td><td>the rung where the boost of a Kerr hole passes ½</td><td>{{half_boost_threshold}}</td><td><a href="hysteresis.html#lad-s">hysteresis</a></td></tr>
  </table></div>
</section>

<section class="story" id="pull-s">
  <h2>The pull back to the line</h2>
  <p>Riemann’s function on his line is a sum of waves, each with its own weight. Now change the weights a little: multiply the weight of the wave with the frequency u by e<sup>tu²</sup>. At t = 0 nothing has changed. As t grows the zeros move, and Nicolaas de Bruijn found in 1950 which way. They are pulled to the line.</p>
  <p>Look at one pair first, at the distance y from the line, one zero on each side. Under the flow the square of the distance falls at a steady rate, and after the time y²/2 both have landed ({{pair_heat}}, {{pair_zeros_off}}, {{pair_landed}}). It is like something thrown up. For Riemann’s own function, zeros that start within δ of the line are within √(δ² − 2t) of it at the time t ({{the_pull}}).</p>
  <p>But they had no way to fall. All of them are on the line at t = 0, which is Riemann’s hypothesis, and so they are on it at every later time ({{landed}}). What happens if we let the clock run back? Then pairs meet, and leave the line. For every t below 0, however close, some zero is off ({{no_margin}}). That is a theorem of Brad Rodgers and Terence Tao. So the hypothesis is true with nothing to spare.</p>
</section>
<div class="fig"><div class="controls"><label for="pt">time t = <b id="ptv"></b></label> <input id="pt" type="range" min="-120" max="100" value="-60" style="flex:1;min-width:200px"> <button class="btn sm" id="pgo">let go</button></div>
  <div class="two"><div class="chart"><h4>The zeros as the clock runs</h4><div class="cap">Across: the height on the line, from 10 to 62. Up: the time. Blue: on the line. Orange: pairs that have left it</div><div id="c-pull"></div></div><div class="chart"><h4 id="hstrip"></h4><div class="cap">Across: the height. Up: the distance from the line</div><div id="c-strip"></div></div></div><div class="card" style="margin-top:12px"><div class="kv" id="pkv"></div></div></div>
<section class="story"><p class="note">The zeros are computed in this page from the integral that defines the flow in the Lean. The first pair in this window leaves at about t = −0.34. That some pair has left at every earlier time close to 0 is a fact about zeros far higher up, and no picture of the first ones can show it. The pull is proved for a flow that starts at any time, before 0 as well ({{deBruijnContraction}}).</p></section>

<section class="story" id="twin-s">
  <h2>Twins among polynomials</h2>
  <p>The numbers 11 and 13 are twin primes. Nobody can prove that there are endlessly many such pairs. All that is easy is that every pair after 3 and 5 has a multiple of 6 between its two members ({{six_dvd_succ_of_twin}}).</p>
  <p>Ask the same of polynomials. Take the numbers modulo a prime q, and polynomials with such coefficients. Some of them break into factors, others do not, and those are the primes of this world. Call f and f + 1 twins if neither of them breaks. Now the count can be made, and it is exact. Among the q² polynomials x² + bx + c the twins are q(q − 2 ± 1)/4, with plus if q is 1 more than a multiple of 4 and minus if it is 3 more ({{card_twin_quadratic_chi4}}).</p>
</section>
<div class="fig"><div class="controls"><span class="muted">q:</span> <span id="tq"></span></div><div class="two"><div class="chart"><h4 id="htw"></h4><div class="cap">One cell for each x² + bx + c. Pale blue: it does not break. Orange: neither does x² + bx + c + 1</div><div id="c-twin"></div></div><div class="card" style="overflow-x:auto"><table class="n" id="ttab"></table></div></div></div>
<section class="story">
  <p>With degree 3 something new comes in. If q is 2 more than a multiple of 3 the count is q(q² − q − 2)/9 ({{nine_card_twin_cubic_two}}). If it is 1 more, the count is q(q² − q − 2 + J)/9, and J is made of two Jacobi sums ({{nine_card_twin_cubic_one_exists}}). In numbers J is a² − 2q, where a is the miss of the curve y² = x³ + 16. So the error in counting twins is the Frobenius of a curve. That last reading is checked in the table and not proved in Lean.</p>
  <p>Degree 4 came later the same day, for q that is 3 more than a multiple of 4: q(q + 1)²(q − 3)/16 ({{sixteen_card_twin_quartic}}). There is no error at all. <span id="q4"></span></p>
  <p>Why can it be done here? For whole numbers no one can see from outside whether a number has an even or an odd number of prime factors, and this is where sieves get stuck. For polynomials there is a formula. The discriminant tells, by being a square or not ({{pellet}}).</p>
</section>

<section class="story" id="wave-s">
  <h2>Waves between twin primes</h2>
  <p>The quantum waves of <a href="hartnoll.html">the billiard</a> give every prime p a number b(p), between −2 and 2 in every case that has been computed. The numbers multiply: b(p) b(q) = b(pq). For twins the product p(p + 2) is one less than the square of the number between them, so every wave ties the two together at that place ({{wave_twin_link}}).</p>
  <p>Take many waves and average b(p) b(p + 2). If the two primes did not know of each other the average would be 0. It is not. Below are the 1092 odd waves of the LMFDB’s table, by the distance of the two primes, and beside them what Kuznetsov’s formula says, with no number left to choose. Twins are tied most.</p>
</section>
<div class="fig two"><div class="chart"><h4>How two primes at the distance h are tied</h4><div class="cap">Blue: the mean of b(p) b(p + h), with its error. Orange: Kuznetsov’s formula</div><div id="c-gap"></div></div><div class="chart"><h4>Twins only, by how far the wave turns between them</h4><div class="cap">Across: t log((p + 2)/p), t the wave’s frequency. The curve is drawn through the predictions</div><div id="c-turn"></div></div></div>
<section class="story">
  <p class="not"><b>Computed, not proved.</b> Kuznetsov’s formula is not in the Lean, and these are numbers from the LMFDB. For twins by the turn the two agree with χ² = 2.0 on 13 points. What is in Lean are pieces of the argument: the identity above; the angle at which the first term of the formula meets a twin pair, 2π/K short of whole turns if K stands between the twins, to within π/K³ ({{twin_phase}}); and what averaging over a window of frequencies does to such a term ({{window_curved_phase}}). That window is a Wick
  rotation of the wave’s clock ({{window_wick}}), and it tells a wave that runs with the clock from one that does not ({{locked_vs_free}}).</p>
</section>

<section class="story" id="lat-s">
  <h2>The best lattices, and the threshold</h2>
  <p><b>Optimal means lattice.</b> The proofs of the densest packings in 8 and 24 directions, ported from Math Inc’s Lean, now give Hermite’s bounds: with one point to each unit of volume some step of the lattice is no longer than √2 in 8 directions and 2 in 24 ({{hermite_eight}}, {{hermite_twentyFour}}). Only E₈ keeps all its steps that long in 8, and only Leech in 24 ({{e8_extremal_iff}}, {{min_two_iff_leech}}). And the balls of a best periodic packing in 24 directions sit on one shifted copy of
  the Leech lattice, turned and scaled ({{optimal_centers_lattice}}).</p>
  <p><b>Past one half there is no way back.</b> On rung D of <a href="hysteresis.html#lad-s">the ladder</a> stand a spinning hole, a hole in anti-de Sitter space, and a theory of gluons on a sphere. The boost share of the first is 1 − 2/D. It passes ½ at D = 4, and exactly there the second becomes the stable phase and the third loses its confined well ({{half_boost_threshold}}, {{at_threshold}}). Below that rung both phases are wells. Past it nothing is left to fall back to, and it is the boost that has grown, while
  the twist falls ({{twist_lt_iff}}). What the thesis makes of it is on <a href="thesis11.html">the page for chapter 11</a>.</p>
</section>

<section id="named-s">
  <h2>Proved, on a hypothesis that is named</h2>
  <ul class="open">
    <li><b>One operator for all the networks.</b> On a theorem of constantterm/gln, taken as a named hypothesis, each network with matter carries an L-function with all its zeros on the line, and one self-adjoint operator has the heights of all those zeros, over all prime levels, as its values ({{lattice_hilbert_polya}}). The operator is written down from the zeros, once they are known to be on the line. An operator made from the networks alone, whose values are then found to be the zeros, is not here.</li>
    <li><b>Each wave as a beam.</b> On Ramanujan’s bound for the waves of the billiard, which is open in the tree, each of their numbers at a prime is 2√p cos(γ log p), and a window damps it by one known factor ({{twin_chain_beam}}).</li>
  </ul>
</section>

<section id="open-s">
  <h2>What is still open</h2>
  <ul class="open">
    <li><b>Twin primes</b> among the whole numbers.</li>
    <li><b>The tie between two primes</b> as a theorem. It needs Kuznetsov’s formula in Lean.</li>
    <li><b>The electron’s mass.</b> The thesis has two operators for it, and which one it is, and what fixes its size, is open. See <a href="thesis10.html#mass">chapter 10</a>.</li>
    <li><b>The other rungs.</b> The even ones, and the odd ones whose number left has an odd prime twice. The first of those is rung 55.</li>
    <li><b>The list at 167.</b> That the fifteen places of the Lean’s table are the special curves, in one order that serves the step in two and the flip.</li>
    <li><b>A packing in 8 directions</b> that is best must be a lattice packing. In Lean this step is there for 24 directions, and for 8 only among lattices.</li>
    <li><b>The gap at weak coupling</b>, as before. <a href="yangmills.html#open-s">The Yang–Mills page</a> has the forms it takes.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files. The record of the day is in <a href="notebook.html">the notebook</a>.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = N.STORY_JS + r'''
// the page for 30 December (scripts/dec30view.py)
const NETS = __NETS__, WV = __WAVES__, F = (1 + Math.sqrt(5)) / 2, PI = Math.PI;
let seedn = 11; const rnd = () => { seedn = (seedn * 48271) % 2147483647; return seedn / 2147483647; }, gauss = () => Math.sqrt(-2 * Math.log(rnd())) * Math.cos(2 * PI * rnd());
const hex = v => [1, 3, 5].map(i => parseInt(css(v).slice(i, i + 2), 16)), mix = (a, b, u) => 'rgb(' + a.map((x, i) => Math.round(x + (b[i] - x) * u)).join() + ')', tint = u => mix(hex('--mid'), hex(u < 0 ? '--neg' : '--pos'), Math.min(1, Math.abs(u)));

// ---------- the measurement: ρ ↦ ½(ρ + WρW), in the basis of fixed places and (e_i ± e_f(i))/√2 ----------
let mi = NETS.length - 1, psi = null;
function basis(L){ const n = L.fr.length, P = [], M = []; L.fr.forEach((f, i) => { const v = Array(n).fill(0); if (f === i){ v[i] = 1; P.push(v); } else if (f > i){ const w = v.slice(); v[i] = v[f] = w[i] = Math.SQRT1_2; w[f] = -Math.SQRT1_2; P.push(v); M.push(w); } }); return [P, M]; }
function drawRho(){ const L = NETS[mi], n = L.fr.length, [P, M] = basis(L), E = [...P, ...M], r = +$('mr').value / 100; if (!psi || psi.length !== n){ const c = Array.from({length: n}, () => (rnd() < .5 ? -1 : 1) * (.45 + rnd())), a = Math.hypot(...c.slice(0, P.length)), b = Math.hypot(...c.slice(P.length)) || 1, h = M.length ? Math.SQRT1_2 : 1; psi = Array(n).fill(0); E.forEach((u, i) => u.forEach((x, k) => psi[k] += x * c[i] * h / (i < P.length ? a : b))); } $('mrv').textContent = $('mr').value + '%';
  const rho = psi.map(a => psi.map(b => a * b)), W = L.fr, half = rho.map((R, i) => R.map((x, j) => (1 - r / 2) * x + r / 2 * rho[W[i]][W[j]])), inB = R => E.map(u => E.map(v => u.reduce((s, a, i) => a ? s + a * R[i].reduce((t, x, j) => t + x * v[j], 0) : s, 0))), A = inB(rho), B = inB(half), big = f => Math.max(1e-9, ...A.map((R, i) => R.map((x, j) => f(i < P.length, j < P.length) ? Math.abs(x) : 0)).flat()), mP = big((a, b) => a && b), mC = big((a, b) => a !== b), mM = big((a, b) => !a && !b);
  const S = 420, o = 26, c = (S - o - 6) / n, draw = (id, R, lab) => { let s = ''; R.forEach((row, i) => row.forEach((x, j) => s += `<rect x="${(o + j * c + .5).toFixed(1)}" y="${(o + i * c + .5).toFixed(1)}" width="${(c - 1).toFixed(1)}" height="${(c - 1).toFixed(1)}" rx="1.5" fill="${tint(Math.sign(x) * Math.sqrt(Math.abs(x) / (i < P.length && j < P.length ? mP : i < P.length || j < P.length ? mC : mM)))}" data-tip="${(i < P.length) === (j < P.length) ? 'inside one outcome' : 'between the outcomes'}: ${num(x, 4)}"/>`));
    const b = o + P.length * c; if (M.length) s += `<path d="M${b},${o - 18}V${S - 4}M${o - 18},${b}H${S - 4}" stroke="var(--ink)" stroke-width="1.6" fill="none"/>` + txt((b + S) / 2 - 3, 17, '−', 'text-anchor="middle" font-weight="700"') + txt(10, (b + S) / 2, '−', 'text-anchor="middle" font-weight="700"'); s += txt((o + b) / 2, 17, '+', 'text-anchor="middle" font-weight="700"') + txt(10, (o + b) / 2 + 4, '+', 'text-anchor="middle" font-weight="700"'); svg(id, S, S, lab, s); };
  draw('c-rho0', A, 'the state before the measurement'); draw('c-rho1', B, 'the state after the measurement'); const tr2 = R => R.flat().reduce((s, x) => s + x * x, 0), cross = Math.max(0, ...B.map((row, i) => row.map((x, j) => (i < P.length) === (j < P.length) ? 0 : Math.abs(x))).flat()), same = Math.max(...B.map((row, i) => row.map((x, j) => (i < P.length) === (j < P.length) ? Math.abs(x - A[i][j]) : 0)).flat());
  const mon = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71].includes(L.q); $('c-rho1').dataset.ok = same < 1e-12 && (r < 1 || cross < 1e-12) && mon === (M.length === 0) && E.length === n;
  kv('mkv', [['the prime ' + L.q, `${n} places, ${M.length === 0 ? 'none of them moved' : M.length === 1 ? 'one pair traded' : M.length + ' pairs traded'}`], ['the outcomes', `plus has ${P.length} dimension${P.length > 1 ? 's' : ''}, minus has ${M.length || 'none'}`], ['in the Monster’s order', mon ? 'yes, so reading changes nothing' : 'no'], ['how pure the state is, tr ρ²', `${num(tr2(A), 3)} before, ${num(tr2(B), 3)} after`]]);
  $('mq').querySelectorAll('button').forEach((b, i) => b.classList.toggle('on', i === mi)); }
$('mq').innerHTML = NETS.map(L => `<button class="btn sm">${L.q}</button>`).join(' '); $('mq').querySelectorAll('button').forEach((b, i) => b.onclick = () => { mi = i; psi = null; drawRho(); }); $('mr').addEventListener('input', drawRho); $('mnew').onclick = () => { psi = null; drawRho(); };

// ---------- the golden qubit: A = [[0, −1], [−1, −1]], Z = (2A + 1)/√5, X = [[2, 1], [1, −2]]/√5, Hecke's recursion with q = 2 ----------
const m2 = (a, b) => a.map(r => [0, 1].map(j => r[0] * b[0][j] + r[1] * b[1][j])), lin = (a, A, b) => A.map((r, i) => r.map((x, j) => a * x + (i === j ? b : 0))), sub = (A, B, k) => A.map((r, i) => r.map((x, j) => x - k * B[i][j])), GA = [[0, -1], [-1, -1]], ID = [[1, 0], [0, 1]], Zg = lin(2 / Math.sqrt(5), GA, 1 / Math.sqrt(5)), Xg = [[2, 1], [1, -2]].map(r => r.map(x => x / Math.sqrt(5))), T4 = sub(m2(GA, GA), ID, 2), T8 = sub(m2(GA, T4), GA, 2);
const ev = (T, v) => v[0] * (T[0][0] * v[0] + T[0][1] * v[1]) + v[1] * (T[1][0] * v[0] + T[1][1] * v[1]), near = (A, B) => A.every((r, i) => r.every((x, j) => Math.abs(x - B[i][j]) < 1e-12)); let qang = 10;
function drawQubit(){ const a = qang * PI / 180, v = [Math.cos(a), Math.sin(a)], z = ev(Zg, v), x = ev(Xg, v), S = 440, H = 400, R = 142, cx = 226, cy = 176; $('qav').textContent = num(qang, 1) + '°';
  const px = cx + R * z, py = cy - R * x; let s = `<circle cx="${cx}" cy="${cy}" r="${R}" fill="var(--s1)" fill-opacity=".07" stroke="var(--s1)" stroke-width="1.6"/><path d="M${cx - R - 14},${cy}H${cx + R + 14}M${cx},${cy - R - 14}V${cy + R + 14}" stroke="var(--line)"/><path d="M${px},${py}V${cy}M${px},${py}H${cx}" stroke="var(--muted)" stroke-dasharray="4 4"/><line x1="${cx}" y1="${cy}" x2="${px}" y2="${py}" stroke="var(--s2)" stroke-width="2.4"/><circle cx="${px}" cy="${py}" r="7" fill="var(--s2)"/>` + txt(cx + R + 18, cy + 4, '⟨Z⟩') + txt(cx - 11, cy - R - 18, '⟨X⟩');
  const w = 300, x0 = 96, bar = (y, u, lab) => `<rect x="${x0}" y="${y}" width="${w}" height="12" rx="3" fill="var(--line)" fill-opacity=".5"/><rect x="${x0}" y="${y}" width="${(w * u).toFixed(1)}" height="12" rx="3" fill="var(--s2)"/>` + txt(x0 - 8, y + 11, lab, 'text-anchor="end"') + txt(x0 + w + 6, y + 11, num(u, 2)); s += bar(350, 1 - z * z, 'spread of Z') + bar(372, 1 - x * x, 'spread of X'); svg('c-circ', S, H, 'the state of the golden qubit on the unit circle', s);
  const rows = [['T₂', GA, 1 / F, -F, '1/φ', '−φ'], ['T₄', T4, 1 / F, -F, '1/φ', '−φ'], ['T₈', T8, Math.sqrt(5), -Math.sqrt(5), '√5', '−√5']], X = u => 60 + (u + 2.5) * 350 / 5; let t = ''; rows.forEach(([n, T, hi, lo, h, l], i) => { const y = 74 + i * 108, m = ev(T, v); t += `<line x1="${X(lo)}" x2="${X(hi)}" y1="${y}" y2="${y}" stroke="var(--line)" stroke-width="3"/>` + txt(20, y + 5, n, 'font-weight="700" style="fill:var(--ink)"') + [[hi, h], [lo, l]].map(([u, q]) => `<circle cx="${X(u)}" cy="${y}" r="7" fill="var(--panel)" stroke="var(--s1)" stroke-width="2"/>` + txt(X(u), y + 26, q, 'text-anchor="middle"')).join('') + `<circle cx="${X(m)}" cy="${y}" r="6" fill="var(--s2)"/>` + txt(X(m), y - 14, num(m, 3), 'text-anchor="middle" style="fill:var(--ink)"'); }); t += txt(X(0), 372, z > .9999 || z < -.9999 ? 'the steps are certain, the exchange is open' : Math.abs(x) > .9999 ? 'the exchange is certain, the steps are open' : 'T₄ reads what T₂ would after the exchange', 'text-anchor="middle"'); svg('c-read', 440, H, 'the means of the steps in two, four and eight', t);
  const sw = [Xg[0][0] * v[0] + Xg[0][1] * v[1], Xg[1][0] * v[0] + Xg[1][1] * v[1]]; $('c-circ').dataset.ok = Math.abs(z * z + x * x - 1) < 1e-12 && near(m2(Zg, Zg), ID) && near(m2(Xg, Xg), ID) && near(m2(Zg, Xg), lin(-1, m2(Xg, Zg), 0)) && near(T4, m2(Xg, m2(GA, Xg))) && near(T8, lin(-Math.sqrt(5), Zg, 0)) && Math.abs(ev(T4, v) - ev(GA, sw)) < 1e-12; }
const setq = a => { qang = a; $('qa').value = Math.round(a * 10); drawQubit(); }; $('qa').addEventListener('input', () => { qang = +$('qa').value / 10; drawQubit(); }); $('qz').onclick = () => setq(Math.atan2(-1, F) * 180 / PI); $('qx').onclick = () => setq(Math.atan2(-1, F) * 180 / PI + 45);

// ---------- two steps on and one at θ ----------
function drawStep(){ const d = +$('sa').value, a = d * PI / 180, W = 440, H = 300, u = 110, ox = 58, oy = 232, X = x => ox + u * x, Y = y => oy - u * y, c = Math.cos(a), s1 = Math.sin(a), L2 = 5 + 4 * c, gold = d === 72 || d === 144; $('sav').textContent = d + '°';
  $('tilecap').textContent = d === 72 ? 'The tile on the second step is Penrose’s thick rhomb' : d === 144 ? 'The tile on the second step is Penrose’s thin rhomb' : 'The way is a side of the shaded tile and its diagonal';
  let s = `<path d="M${X(1)},${Y(0)}L${X(2)},${Y(0)}L${X(2 + c)},${Y(s1)}L${X(1 + c)},${Y(s1)}Z" fill="var(${d > 108 ? '--s2' : '--s1'})" fill-opacity="${gold ? .3 : .12}" stroke="var(--line)"/><line x1="${X(1)}" y1="${Y(0)}" x2="${X(2 + c)}" y2="${Y(s1)}" stroke="var(--muted)" stroke-dasharray="4 4"/><path d="M${X(0)},${Y(0)}H${X(2)}L${X(2 + c)},${Y(s1)}" fill="none" stroke="var(--ink)" stroke-width="2.6" stroke-linejoin="round"/><line x1="${X(0)}" y1="${Y(0)}" x2="${X(2 + c)}" y2="${Y(s1)}" stroke="var(--s2)" stroke-width="2.4"/>`;
  [[0, 0], [1, 0], [2, 0], [2 + c, s1]].forEach(([x, y], i) => s += `<circle cx="${X(x)}" cy="${Y(y)}" r="${i === 3 ? 6 : 4}" fill="var(${i === 3 ? '--s2' : '--ink'})"/>`); s += txt(12, 24, `squared distance ${num(L2, 4)}${d === 72 ? ' = 3 + 2φ' : d === 144 ? ' = 5 − 2φ' : ''}`, 'style="fill:var(--ink)" font-weight="600"') + txt(12, 44, `side 1 and diagonal² ${num(2 + 2 * c, 4)}${d === 72 ? ' = φ²' : d === 144 ? ' = 1/φ²' : ''}`); svg('c-step', W, H, 'two steps and a third at an angle', s);
  const x2 = t => 44 + t * 372 / 180, y2 = v => 262 - v * 26; let p = ''; for (let t = 0; t <= 180; t += 3) p += (t ? 'L' : 'M') + x2(t).toFixed(1) + ',' + y2(5 + 4 * Math.cos(t * PI / 180)).toFixed(1); let q = '<g class="ax">' + [0, 3, 6, 9].map(v => `<line x1="44" x2="416" y1="${y2(v)}" y2="${y2(v)}"/><text x="38" y="${y2(v) + 4}" text-anchor="end">${v}</text>`).join('') + [0, 72, 144, 180].map(t => `<text x="${x2(t)}" y="282" text-anchor="middle">${t}°</text>`).join('') + `</g><path d="${p}" fill="none" stroke="var(--s1)" stroke-width="2.4"/>`;
  [[72, '3 + 2φ'], [144, '5 − 2φ']].forEach(([t, l]) => q += `<circle cx="${x2(t)}" cy="${y2(5 + 4 * Math.cos(t * PI / 180))}" r="8" fill="none" stroke="var(--s2)" stroke-width="2.2"/>` + txt(x2(t) + 13, y2(5 + 4 * Math.cos(t * PI / 180)) - 9, l, 'style="fill:var(--ink)"')); q += `<circle cx="${x2(d)}" cy="${y2(L2)}" r="4.5" fill="var(--s2)"/>`; svg('c-len', W, H, 'the squared distance by the angle', q);
  const det = (5 + 2 * GA[0][0]) * (5 + 2 * GA[1][1]) - 4 * GA[0][1] * GA[1][0]; $('c-len').dataset.ok = Math.abs((5 + 4 * Math.cos(.4 * PI)) * (5 + 4 * Math.cos(.8 * PI)) - 11) < 1e-12 && Math.abs(det - 11) < 1e-12 && Math.abs((2 + c) ** 2 + s1 ** 2 - L2) < 1e-12; }
$('sa').addEventListener('input', drawStep); $('s72').onclick = () => { $('sa').value = 72; drawStep(); }; $('s144').onclick = () => { $('sa').value = 144; drawStep(); };

// ---------- the seed shell: (2 + ζ)(2 + ξ²)u over the twelve fifth turns ζ, ξ and the 120 units u ----------
const qm = (a, b) => [a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3], a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2], a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1], a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0]], n2 = x => x.reduce((s, v) => s + v * v, 0);
const U = []; for (let i = 0; i < 4; i++) for (const s of [1, -1]) U.push([0, 1, 2, 3].map(j => j === i ? s : 0)); for (let m = 0; m < 16; m++) U.push([0, 1, 2, 3].map(i => m >> i & 1 ? -.5 : .5));
{ const P = []; (function g(p, r){ if (!r.length) P.push(p); r.forEach((x, i) => g([...p, x], r.filter((_, j) => j !== i))); })([], [0, 1, 2, 3]); for (const p of P){ let c = 0; for (let i = 0; i < 4; i++) for (let j = i + 1; j < 4; j++) c += p[i] > p[j]; if (c % 2) continue; for (let m = 0; m < 8; m++){ const b = [0, (m & 1 ? -.5 : .5) / F, m & 2 ? -.5 : .5, (m & 4 ? -.5 : .5) * F]; U.push(p.map(i => b[i])); } } }
const Zt = U.filter(u => Math.abs(u[0] - .5 / F) < 1e-9), stA = Zt.map(z => [2 + z[0], z[1], z[2], z[3]]), stB = Zt.map(z => { const w = qm(z, z); return [2 + w[0], w[1], w[2], w[3]]; }), PTS = [], seen = new Set(); let pick = [0, -1];
{ const im = u => { const l = Math.hypot(u[1], u[2], u[3]); return [0, u[1] / l, u[2] / l, u[3] / l]; }, n = im(Zt[0]), m = im(U.find(u => Math.abs(u[0] - .5) < 1e-9)), e0 = n.map((x, i) => x + m[i]), l = Math.sqrt(n2(e0)), e = e0.map(x => x / l), f = qm(n, e);   // the plane in which x ↦ e^{2πn/5} x e^{πm/3} is a turn of the 600-cell by a multiple of 12°
  stA.forEach((a, i) => stB.forEach((b, j) => { const c = qm(a, b); U.forEach(u => { const x = qm(c, u); seen.add(x.map(v => Math.round(v * 1e4)).join()); PTS.push([x.reduce((s, v, k) => s + v * e[k], 0), x.reduce((s, v, k) => s + v * f[k], 0), i, j, Math.abs(n2(x) - 11)]); }); })); }
$('c-seed').innerHTML = '<canvas width="960" height="960" role="img" aria-label="the 17,280 points of the seed shell, projected to a plane"></canvas>';
const chosen = p => (pick[0] < 0 || p[2] === pick[0]) && (pick[1] < 0 || p[3] === pick[1]);
function drawSeed(){ const C = $('c-seed').firstChild, g = C.getContext('2d'), k = 470 / Math.sqrt(11); g.clearRect(0, 0, 960, 960); const all = pick[0] < 0 && pick[1] < 0; g.fillStyle = css('--s1'); g.globalAlpha = .38; PTS.forEach(p => { if (all || !chosen(p)){ g.beginPath(); g.arc(480 + k * p[0], 480 - k * p[1], 2, 0, 7); g.fill(); } }); g.globalAlpha = .95; g.fillStyle = css('--s2'); let c = 0; if (!all) PTS.forEach(p => { if (chosen(p)){ c++; g.beginPath(); g.arc(480 + k * p[0], 480 - k * p[1], 3.6, 0, 7); g.fill(); } }); g.globalAlpha = 1;
  $('c-seed').dataset.ok = seen.size === 17280 && PTS.every(p => p[4] < 1e-9) && Zt.length === 12 && U.length === 120; const S = 400, o = 34, w = (S - o - 4) / 12; let s = ''; for (let i = -1; i < 12; i++) for (let j = -1; j < 12; j++){ const on = i < 0 && j < 0 ? all : i < 0 ? pick[1] === j && pick[0] < 0 : j < 0 ? pick[0] === i && pick[1] < 0 : !all && (pick[0] < 0 || pick[0] === i) && (pick[1] < 0 || pick[1] === j), edge = i < 0 || j < 0; s += `<rect data-a="${i}" data-b="${j}" x="${(j < 0 ? 4 : o + j * w + 1).toFixed(1)}" y="${(i < 0 ? 4 : o + i * w + 1).toFixed(1)}" width="${(j < 0 ? o - 8 : w - 2).toFixed(1)}" height="${(i < 0 ? o - 8 : w - 2).toFixed(1)}" rx="3" fill="var(${on ? '--s2' : '--s1'})" fill-opacity="${on ? 1 : edge ? .5 : .2}" data-tip="${i < 0 && j < 0 ? 'all 17,280' : edge ? '1440 points' : '120 points, a copy of the 600-cell'}"/>`; }
  svg('c-grid', S, S, 'twelve pentagon turns times twelve pentagram turns', s); $('c-grid').querySelectorAll('[data-a]').forEach(r => r.addEventListener('click', () => { pick = [+r.dataset.a, +r.dataset.b]; drawSeed(); }));
  $('seedsay').textContent = `${seen.size.toLocaleString('en-US')} different points, each at the squared distance 11 from 0. ${all ? 'Click a cell to pick a copy of the 600-cell.' : c === 120 ? 'One pentagon turn and one pentagram turn: 120 points, a copy of the 600-cell.' : `One turn held still and twelve of the other kind: ${c} points.`}`; }

// ---------- the flow H_t(z) = ∫ e^{tu²} Φ(u) cos(zu) du over u > 0, on the path u = v + iθ, where the factor e^{−θz} comes out ----------
const TH = .62, hv = .02, NV = 100, cm = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], ce = (x, y) => { const r = Math.exp(x); return [r * Math.cos(y), r * Math.sin(y)]; }, PHI = [];
for (let k = 0; k < NV; k++){ const v = k * hv, e2 = ce(2 * v, 2 * TH), a = ce(4.5 * v, 4.5 * TH), b = ce(2.5 * v, 2.5 * TH); let s = [0, 0]; for (let n = 1; n < 30 && PI * n * n * e2[0] < 60; n++){ const p = cm([2 * PI * PI * n ** 4 * a[0] - 3 * PI * n * n * b[0], 2 * PI * PI * n ** 4 * a[1] - 3 * PI * n * n * b[1]], ce(-PI * n * n * e2[0], -PI * n * n * e2[1])); s = [s[0] + p[0], s[1] + p[1]]; } PHI.push(s); }
const wt = t => PHI.map((p, k) => { const v = k * hv, c = cm(p, ce(t * (v * v - TH * TH), 2 * t * v * TH)), m = (k ? 1 : .5) * hv; return [c[0] * m, c[1] * m]; }), onl = (A, z) => { let s = 0; for (let k = 0; k < NV; k++) s += A[k][0] * Math.cos(z * k * hv) - A[k][1] * Math.sin(z * k * hv); return s; };
const newton = (A, z) => { for (let it = 0; it < 40; it++){ let s = [0, 0], d = [0, 0]; for (let k = 0; k < NV; k++){ const v = k * hv, p = cm(A[k], ce(-z[1] * v, z[0] * v)), q = cm([A[k][0], -A[k][1]], ce(z[1] * v, -z[0] * v)); s[0] += p[0] + q[0]; s[1] += p[1] + q[1]; d[0] -= (p[1] - q[1]) * v; d[1] += (p[0] - q[0]) * v; } const m = d[0] ** 2 + d[1] ** 2, w = [(s[0] * d[0] + s[1] * d[1]) / m, (s[1] * d[0] - s[0] * d[1]) / m]; z = [z[0] - w[0], z[1] - w[1]]; if (Math.hypot(...w) < 1e-11) break; } return z; };
const Z0 = 10, Z1 = 66, GZ = .08, TT = [], TMIN = -1.2, NT = 111, COS = [], SIN = []; for (let z = Z0; z <= Z1; z += GZ){ const c = new Float64Array(NV), s = new Float64Array(NV); for (let k = 0; k < NV; k++){ c[k] = Math.cos(z * k * hv); s[k] = Math.sin(z * k * hv); } COS.push(c); SIN.push(s); }
{ let prev = null, off = []; for (let i = NT - 1; i >= 0; i--){ const t = TMIN + .02 * i, A = wt(t), re = []; let p = null; COS.forEach((c, g) => { let q = 0; for (let k = 0; k < NV; k++) q += A[k][0] * c[k] - A[k][1] * SIN[g][k]; if (p !== null && p * q < 0){ let a = Z0 + (g - 1) * GZ, b = a + GZ, fa = p; for (let j = 0; j < 34; j++){ const m = (a + b) / 2, f = onl(A, m); if (f * fa > 0){ a = m; fa = f; } else b = m; } re.push((a + b) / 2); } p = q; });
    off = off.map(z => newton(A, z)); if (prev){ const gone = prev.filter(x => x < 64 && !re.some(y => Math.abs(x - y) < .28)); for (let j = 0; j + 1 < gone.length; j += 2) if (gone[j + 1] - gone[j] < 1.6){ let best = null; for (const y of [.1, .2, .3]){ const z = newton(A, [(gone[j] + gone[j + 1]) / 2, y]); if (z[1] > 1e-4 && Math.abs(z[0] - gone[j]) < 1.5){ best = z; break; } } if (best) off.push(best); } } prev = re; TT[i] = {t, re: re.filter(x => x <= 62), off: off.filter(z => z[0] <= 62).map(z => [z[0], Math.abs(z[1])])}; } }
const PW = 460, PH = 400, pX = z => 30 + (z - 10) * (PW - 44) / 52, pY = t => 18 + (1 - t) * (PH - 58) / 2.2; let pullBase = '<g class="ax">' + [-1, -.5, 0, .5, 1].map(t => `<line x1="30" x2="${PW - 14}" y1="${pY(t)}" y2="${pY(t)}"${t === 0 ? ' style="stroke:var(--ink)"' : ''}/><text x="26" y="${pY(t) + 4}" text-anchor="end">${String(t).replace('-', '−')}</text>`).join('') + [10, 20, 30, 40, 50, 60].map(z => `<text x="${pX(z)}" y="${PH - 14}" text-anchor="middle">${z}</text>`).join('') + '</g>';
TT.forEach(r => { r.re.forEach(z => pullBase += `<circle cx="${pX(z).toFixed(1)}" cy="${pY(r.t).toFixed(1)}" r="1.3" fill="var(--s1)"/>`); r.off.forEach(z => pullBase += `<circle cx="${pX(z[0]).toFixed(1)}" cy="${pY(r.t).toFixed(1)}" r="1.6" fill="var(--s2)"/>`); });
function drawPull(){ const t = +$('pt').value / 100, r = TT[Math.max(0, Math.min(NT - 1, Math.round((t - TMIN) / .02)))]; $('ptv').textContent = num(r.t, 2); svg('c-pull', PW, PH, 'the zeros of the flow by time', pullBase + `<line x1="30" x2="${PW - 14}" y1="${pY(r.t)}" y2="${pY(r.t)}" stroke="var(--s2)" stroke-width="1.6"/>`);
  const H = 300, y = d => 136 - d * 62; let s = `<line x1="30" x2="${PW - 14}" y1="${y(0)}" y2="${y(0)}" stroke="var(--ink)" stroke-width="1.4"/>` + [-1, 1].map(v => `<line x1="30" x2="${PW - 14}" y1="${y(v)}" y2="${y(v)}" stroke="var(--line)" stroke-dasharray="4 4"/>`).join('') + [1, 0, -1].map(v => txt(24, y(v) + 4, num(Math.abs(v)), 'text-anchor="end"')).join('') + [10, 20, 30, 40, 50, 60].map(z => txt(pX(z), H - 12, z, 'text-anchor="middle"')).join(''); r.re.forEach(z => s += `<circle cx="${pX(z)}" cy="${y(0)}" r="4.5" fill="var(--s1)" data-tip="height ${num(z, 3)}, on the line"/>`); r.off.forEach(([z, d]) => { s += `<path d="M${pX(z)},${y(d)}V${y(-d)}" stroke="var(--s2)" stroke-opacity=".4"/>`; [d, -d].forEach(v => s += `<circle cx="${pX(z)}" cy="${y(v)}" r="5" fill="var(--s2)" data-tip="height ${num(z, 3)}, ${num(d, 3)} off the line"/>`); }); svg('c-strip', PW, H, 'the zeros at one time, by height and distance from the line', s); $('hstrip').textContent = `The zeros at t = ${num(r.t, 2)}`;
  const far = Math.max(0, ...r.off.map(z => z[1])); kv('pkv', [['zeros between the heights 10 and 62', `${r.re.length} on the line, ${2 * r.off.length} off it`], ['the farthest', far ? `${num(far, 3)} from the line` : 'on the line'], ['a pair alone, at that distance, would land after', far ? `y²/2 = ${num(far * far / 2, 3)}` : '0']]); }
{ const z0 = TT[60], known = [14.134725, 21.02204, 25.010858, 30.424876, 32.935062, 37.586178, 40.918719, 43.327073, 48.005151, 49.773832, 52.970321, 56.446248, 59.347044, 60.831779]; $('c-pull').dataset.ok = Math.abs(z0.t) < 1e-9 && z0.re.length === 14 && z0.re.every((z, i) => Math.abs(z - known[i]) < 1e-5) && TT.every(r => r.t < -1e-9 || r.off.length === 0) && TT[0].off.length > 0; }
let pr = 0; $('pt').addEventListener('input', () => { cancelAnimationFrame(pr); drawPull(); }); $('pgo').onclick = () => { cancelAnimationFrame(pr); $('pt').value = -120; let t0 = null; const go = n => { t0 = t0 || n; const u = Math.min(1, (n - t0) / 6000); $('pt').value = -120 + 220 * u; drawPull(); if (u < 1) pr = requestAnimationFrame(go); }; pr = requestAnimationFrame(go); };

// ---------- twins among polynomials ----------
const QS = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]; let tqi = 5;
const TW = QS.map(q => { const sq = new Uint8Array(q); for (let i = 1; i < q; i++) sq[i * i % q] = 1; const irr = []; for (let b = 0; b < q; b++) for (let c = 0; c < q; c++){ const d = ((b * b - 4 * c) % q + q) % q; irr.push(d !== 0 && !sq[d]); } const at = (b, c) => irr[b * q + c % q]; let n = 0; for (let b = 0; b < q; b++) for (let c = 0; c < q; c++) n += at(b, c) && at(b, c + 1);
  let M = 0; for (let A = 0; A < q; A++){ const hit = new Uint8Array(q); for (let x = 0; x < q; x++) hit[(q * q * q - (x * x * x + A * x)) % q] = 1; for (let B = 0; B < q; B++) M += !hit[B] && !hit[(B + 1) % q]; }   // every cubic is one shift of one x³ + Ax + B
  let a = 0; for (let x = 0; x < q; x++){ const r = (x * x * x + 16) % q; a -= r === 0 ? 0 : sq[r] ? 1 : -1; } return {q, at, n, f: q * (q - 2 + (q % 4 === 1 ? 1 : -1)) / 4, c: q * M, a, g: q * (q * q - q - 2 + (q % 3 === 1 ? a * a - 2 * q : 0)) / 9}; });
function drawTwin(){ const T = TW[tqi], q = T.q, S = 420, w = S / q; let s = ''; for (let b = 0; b < q; b++) for (let c = 0; c < q; c++){ const i = T.at(b, c), t = i && T.at(b, c + 1); s += `<rect x="${(b * w).toFixed(1)}" y="${(S - (c + 1) * w).toFixed(1)}" width="${(w - .6).toFixed(1)}" height="${(w - .6).toFixed(1)}" fill="${t ? 'var(--s2)' : i ? 'var(--s1)' : 'var(--line)'}" fill-opacity="${t ? 1 : i ? .35 : .35}" data-tip="x² + ${b}x + ${c}: ${t ? 'a twin' : i ? 'does not break' : 'breaks'}"/>`; } svg('c-twin', S, S, 'twin quadratics modulo ' + q, s); $('htw').textContent = `Modulo ${q}: ${T.n} twins among ${q * q}`; $('c-twin').dataset.ok = TW.every(x => x.n === x.f && x.c === x.g);
  $('ttab').innerHTML = '<tr><th>q</th><th>degree 2, counted</th><th>the formula</th><th>degree 3, counted</th><th>the formula</th><th>the miss a of y² = x³ + 16</th></tr>' + TW.map((x, i) => `<tr${i === tqi ? ' style="font-weight:600"' : ''}><td>${x.q}</td><td>${x.n}</td><td>${x.f}</td><td>${x.c}</td><td>${x.g}</td><td>${num(x.a)}</td></tr>`).join(''); $('tq').querySelectorAll('button').forEach((b, i) => b.classList.toggle('on', i === tqi)); }
{ const Q4 = [7, 11, 19, 23, 31].map(q => { const red = new Uint8Array(q * q * q), md = x => ((x % q) + q) % q, id = (b, c, d) => (b * q + c) * q + d; for (let a = 0; a < q; a++) for (let u = 0; u < q; u++) for (let v = 0; v < q; v++) red[id(md(u + v - a * a), md(a * (v - u)), md(u * v))] = 1; for (let b = 0; b < q; b++) for (let c = 0; c < q; c++) for (let x = 0; x < q; x++) red[id(b, c, md(-(x * x % q * x % q * x % q + b * x % q * x + c * x)))] = 1; let M = 0; for (let b = 0; b < q; b++) for (let c = 0; c < q; c++) for (let d = 0; d < q; d++) M += !red[id(b, c, d)] && !red[id(b, c, (d + 1) % q)]; return [q, q * M, q * (q + 1) ** 2 * (q - 3) / 16]; });   // every quartic is one shift of one x⁴ + bx² + cx + d; it breaks if it has a root or is a product (x² + ax + u)(x² − ax + v)
  $('q4').textContent = `Counted here, ${Q4.map(r => `${r[1].toLocaleString('en-US')} for ${r[0]}`).join(', ')}${Q4.every(r => r[1] === r[2]) ? ', as it should be.' : ', which does not agree.'}`; $('q4').dataset.ok = Q4.every(r => r[1] === r[2]); }
$('tq').innerHTML = QS.map(q => `<button class="btn sm">${q}</button>`).join(' '); $('tq').querySelectorAll('button').forEach((b, i) => b.onclick = () => { tqi = i; drawTwin(); });

// ---------- the waves: results_linkkuznetsov.txt, odd waves, plain count, cut at three turning points ----------
{ const W = 460, H = 330, y = v => 40 + (.03 - v) * 250 / .1, x = i => 62 + i * 42; let s = '<g class="ax">' + [.02, 0, -.02, -.04, -.06].map(v => `<line x1="46" x2="${W - 8}" y1="${y(v)}" y2="${y(v)}"${v === 0 ? ' style="stroke:var(--muted)"' : ''}/><text x="42" y="${y(v) + 4}" text-anchor="end">${num(v)}</text>`).join('') + WV.gaps.map((g, i) => `<text x="${x(i)}" y="${H - 28}" text-anchor="middle">${g[0]}</text>`).join('') + `<text class="lab" x="${W / 2}" y="${H - 8}" text-anchor="middle">h</text></g>`;
  WV.gaps.forEach(([h, m, e, p], i) => s += `<line x1="${x(i)}" x2="${x(i)}" y1="${y(m - e)}" y2="${y(m + e)}" stroke="var(--s1)" stroke-width="2"/><circle cx="${x(i)}" cy="${y(m)}" r="4.5" fill="var(--s1)" data-tip="h = ${h}: measured ${num(m, 4)} ± ${num(e, 4)}, predicted ${num(p, 4)}"/><path d="M${x(i) - 11},${y(p)}h22" stroke="var(--s2)" stroke-width="3"/>`); svg('c-gap', W, H, 'the tie between two primes by their distance', s);
  const T = WV.turn.map(([a, b, m, e, p]) => [b > 100 ? 20 : (a + b) / 2, m, e, p]), X = t => 50 + Math.sqrt(t) * 395 / Math.sqrt(20), Y = v => 34 + (.14 - v) * 250 / .33; let q = '<g class="ax">' + [.1, 0, -.1].map(v => `<line x1="46" x2="${W - 8}" y1="${Y(v)}" y2="${Y(v)}"${v === 0 ? ' style="stroke:var(--muted)"' : ''}/><text x="42" y="${Y(v) + 4}" text-anchor="end">${num(v)}</text>`).join('') + [1, 2, 4, 8, 12].map(t => `<text x="${X(t)}" y="${H - 28}" text-anchor="middle">${t}</text>`).join('') + `<text x="${X(20)}" y="${H - 28}" text-anchor="end">16 and more</text><text class="lab" x="${W / 2}" y="${H - 8}" text-anchor="middle">the turn, on a scale of square roots</text></g><path d="${line(T.map(r => [r[0], r[3]]), X, Y)}" fill="none" stroke="var(--s2)" stroke-width="2.4"/>`;
  T.forEach(([t, m, e, p]) => q += `<line x1="${X(t)}" x2="${X(t)}" y1="${Y(m - e)}" y2="${Y(m + e)}" stroke="var(--s1)" stroke-width="2"/><circle cx="${X(t)}" cy="${Y(m)}" r="4.5" fill="var(--s1)" data-tip="measured ${num(m, 4)} ± ${num(e, 4)}, predicted ${num(p, 4)}"/>`); svg('c-turn', W, H, 'the tie between twin primes by the turn of the wave', q);
  const chi = T.reduce((s, [, m, e, p]) => s + ((m - p) / e) ** 2, 0); $('c-turn').dataset.ok = Math.abs(chi - 2) < .1; $('c-turn').dataset.v = chi.toFixed(3); }

drawRho(); drawQubit(); drawStep(); drawSeed(); drawPull(); drawTwin(); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { drawRho(); drawSeed(); });
'''


def main():
    M = W + D + 'MeasurementFrobenius/'
    need(M + 'GoldenBell.lean', '!![1, -2; -2, -1]', '!![2, 1; 1, -2]')
    need(M + 'HeckeGalois.lean', 'T * heckePowM q T (k + 1) - q • heckePowM q T k')
    need('Definitions/Def_RH_Thesis_Polya.lean', '(2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)', '- 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))',
         '((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos (z * u)')
    need(W + D + 'TwinPrime/QuarticCount.lean', 'Fintype.card F * ((Fintype.card F : ℤ) + 1) ^ 2 * (Fintype.card F - 3)')
    need(W + D + 'TwinPrime/QuadraticCount.lean', 'Fintype.card F * (Fintype.card F - 2 + ZMod.χ₄ (Fintype.card F))')
    count = 0
    for f in subprocess.run(['git', '-C', N.ROOT, 'ls-files', W + 'Dec30/*.lean'], capture_output=True, text=True).stdout.split():
        count += len(re.findall(r'^(?:theorem|lemma) ', open(N.P(f), encoding='utf-8').read(), re.M))
    nets = [{'q': q, 'fr': SS.checked(q)['fr']} for q in LEVELS]
    N.build('dec30', 'New in Lean: 30 December', CITED, BODY.replace('__COUNT__', f'{count:,}'), SCRIPT.replace('__NETS__', json.dumps(nets, separators=(',', ':'))).replace('__WAVES__', json.dumps(waves(), separators=(',', ':'))),
            [('measure-s', 'Frobenius'), ('qubit-s', 'Uncertainty'), ('seed-s', 'The seed'), ('table-s', 'What closed'), ('pull-s', 'The pull'), ('twin-s', 'Twins'), ('wave-s', 'Waves'), ('lat-s', 'Lattices'), ('open-s', 'Still open'), ('thm-s', 'The theorems')], {})


if __name__ == '__main__':
    main()
