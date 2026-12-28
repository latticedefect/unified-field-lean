#!/usr/bin/env python3
"""scripts/hartnollview.py — write dag/viewer/hartnoll.html: Hartnoll–Yang's billiard at the end of time and Boyle–Turok's universe, and
what the tree proves about each.

Tom 2026-12-28: "is there a hartnold yang and turok page please?". Hartnoll and Yang's conformal primon gas at the end of time
(arXiv:2502.02661), which is Root I of LIVE_PROOF.md (RH.GravityLaw.Root.RootI); Boyle and Turok's universe (arXiv:2109.06204) and
Turok's recent papers; the Plancherel average of the horizon factor (Hartnoll–Yang eq. 91). Then (Tom: "go for it"): the first five odd
Hecke waves of the table drawn from the LMFDB's rigorously computed Maass forms (scripts/data/lmfdb_maass_level1_odd.json, not Lean; the
page checks them against the walls, z ↦ −1/z and Hecke's relations), RootI's 45 clauses read from Root/Path.lean, a universe put on a
wave (universe_of_weight), and the ball's height and the eras of the BKL map (era_frequency). Then (Tom: "isn't there a big interactions with pi
and 3:2 2:3 and collataz", "can you join them prove them"): the corners' 2 and 3, the (2, 3, n) triangles, and Collatz's loops on the history of log₂ 3. The frame, the reading of the Lean and the
check of the axioms are scripts/notepage.py. Run from the repo root with /usr/bin/python3; `--axioms` asks Lean about what is new."""
import sys
import notepage as N
from dec25view import need

W = N.W
CITED = [('Dec24/GravityLaw/Root/Path', ['RootI']), ('Dec24/GravityLaw/BianchiNine', ['table_of_bianchiNine']), ('Dec24/GravityLaw/GaussErgodic', ['billiard_ergodic']),
         ('Dec21/BilliardBound/EnergyBound', ['energy_bound']), ('Dec21/BilliardBound/WaveDoor', ['wave_on_half_line']), ('Dec21/BilliardBound/Existence', ['exists_wave']),
         ('Dec21/BilliardBound/HeckeWave', ['exists_hecke_wave']), ('Dec21/BilliardBound/HeckeSymm', ['heckeOp_symm']), ('Dec24/GravityLaw/WeylLaw/OnTable', ['table_weyl_law']),
         ('Dec24/GravityLaw/Root/Complete', ['evolution_complete']),
         ('Dec24/PrimeLayer/DecayCone', ['cone_iff_rate', 'cone_iff_local_rh', 'cone_iff_no_horizon', 'wave_cover_rate', 'rp_iff_balanced']), ('Dec25/RootIILimit/CausalWave', ['linear_causal']), ('Dec25/NoEscape/Join', ['noEscape']), ('Dec25/WaveEdge/Edge', ['waveEdge']),
         ('Dec18/TurokCmHartnollMp/FriedmannBilliard', ['beta_pt', 'walls_pt', 'billiard_pt', 'pt_duality', 'wave_pt', 'corner_universes']),
         ('Dec18/TurokCmHartnollMp/HartnollTurok', ['turokX_cay', 'cay_swap', 'cay_modular', 'walls_are_swap_loci', 'turok_eq6_wdw', 'einstein_static_bottom', 'odd_inversion',
                                                    'btv_fixed_ray']),
         ('Dec21/FrontierDeSitter/HartnollTurokVacuum', ['vacuum_selberg', 'window_below_waves', 'universe_of_weight']), ('Dec24/GravityLaw/GaussErgodic/Eras', ['era_frequency']),
         ('Dec14/PrimonAverage/PrimonAverage', ['primonAverage_inside', 'primonAverage_outside', 'kink_third', 'witten_ramanujan']),
         ('Dec14/FabricEntropy/FabricEntropy', ['gas_summable_iff']), ('Dec23/ChemicalPotential/ChargedGas', ['ramanujan_iff_imaginary', 'photon_condenses']),
         ('Dec28/CollatzTable/CollatzTable', ['convergent_era', 'cycle_convergent', 'one_run_convergent', 'table_area_corners', 'weyl_constant', 'circle_wall_is_crossover', 'cycle_reversed_by_wall']),
         ('Dec28/CollatzTable/TwoThreeFive', ['table_is_half_modular', 'two_three_hyperbolic_iff', 'spherical_primes_unique', 'icosahedral_orbifold_order', 'herschfeld_five', 'gap_five_no_cycle', 'nontrivial_cycle_gap_ge_seven',
                                              'two_three_five_cell_and_klein', 'two_three_five_galois_bridge']),
         ('Dec18/TurokCmHartnollMp/TurokRecent', ['cubic_vertex', 'ghost_pole', 'ghost_swap', 'kasner_not_free', 'mirror_radial']),
         ('Dec25/WeakCoupling/OnePrinciple', ['frame_blind', 'action_is_square', 'self_force']),
         ('Dec22/HartnollAdelic/AE3Walls', ['ae3_walls']), ('Dec22/HartnollAdelic/ScatteringJoin', ['ymRenorm_zero_iff_resonance'])]

TB, PA, FE, FB, SS, HT, HA = (W + x for x in ('Dec21/BilliardBound/Table.lean', 'Dec14/PrimonAverage/PrimonAverage.lean', 'Dec14/FabricEntropy/FabricEntropy.lean',
                                              'Dec18/TurokCmHartnollMp/FriedmannBilliard.lean', 'Dec18/TurokCmHartnollMp/SheetSwap.lean',
                                              'Dec18/TurokCmHartnollMp/HartnollTurok.lean', 'Dec14/HeckeAngleLaw/HeckeAngleLaw.lean'))

BODY = r'''
<style>#bil svg,#tur svg{display:block;margin:0 auto} .rootmap .g{margin:0 0 10px} .rootmap .g:last-child{margin:0} .rootmap .g b{display:block;font-size:13px;font-weight:600;color:var(--muted);margin-bottom:2px}
.rootmap a{display:inline-block;font:12px/1.4 var(--mono);padding:2px 7px;margin:3px 4px 0 0;border:1px solid var(--line);border-radius:6px;text-decoration:none;color:var(--ink)} .rootmap a:hover{background:var(--soft,rgba(128,140,180,.18))}</style>
<section>
  <h2>Two pictures of the beginning</h2>
  <p class="lede">Sean Hartnoll and Ming Yang describe the universe near a singularity at the start or end of time. At each point of space its shape is a ball bouncing on a small table in the hyperbolic
  plane, the table 0 ≤ x ≤ ½, x² + y² ≥ 1, and its quantum states are the standing waves of that table (<i>The conformal primon gas at the end of time</i>, 2025). Latham Boyle and Neil Turok describe a
  universe that is its own mirror image in time, whose expansion obeys a quadratic λA² − 3κA + r in A = a², with λ the dark energy, κ the curvature and r the radiation (2021, and papers since).</p>
  <p class="lede">The tree proves the first picture, at one point of space, as one Lean theorem with no hypothesis left. It proves that the second lands on the first: a universe of Boyle and Turok is a point
  of Hartnoll and Yang's table, its two turning points are the two conformal weights of a wave, and Turok's duality is a wall of the table.</p>
  <p class="not"><b>What is not claimed.</b> That our universe is either. Both are pictures; the theorems are about the pictures. Four inputs of Root I and everything past one point of space are open, and
  the section at the end lists them.</p>
</section>

<section id="bil-s">
  <h2>The singularity is a billiard</h2>
  <p class="lede">Near the singularity of a vacuum Bianchi IX universe the potential of Einstein's equations tends to 0 inside the table and to +∞ beyond each of its walls ({{table_of_bianchiNine}}), so the
  shape of space moves freely and bounces. The motion is chaotic in the strongest sense: for almost every starting state there is one path, the flow is ergodic for Liouville measure of total mass π²/3, and
  its return map to the wall x = 0 is the map of Belinski, Khalatnikov and Lifshitz ({{billiard_ergodic}}).</p>
  <div class="controls"><div class="ctl"><label for="bx">start x = <b id="bxv"></b></label><input id="bx" type="range" min="0.02" max="0.48" step="0.005" value="0.31"></div>
    <div class="ctl"><label for="bt">direction = <b id="btv"></b></label><input id="bt" type="range" min="0" max="360" step="0.5" value="62"></div>
    <div class="ctl"><label for="bn">bounces = <b id="bnv"></b></label><input id="bn" type="range" min="1" max="160" step="1" value="40"></div></div>
  <div class="two"><div class="chart"><h4>The ball on Hartnoll and Yang's table</h4><div class="cap">The walls x = 0, x = ½ and x² + y² = 1; the cusp goes on upward</div><div id="bil"></div></div><div class="card" id="bilf"></div></div>
  <div class="two"><div class="chart"><h4>How high the ball climbs</h4><div class="cap">The height y along the path, on a log scale; dots mark the bounces on the circle</div><div id="bht"></div></div>
    <div class="chart"><h4>The lengths of the eras</h4><div class="cap">20,000 eras of the BKL map, counted in this page, against the Gauss–Kuzmin law</div><div id="era"></div>
    <div class="key"><span><svg viewBox="0 0 12 12"><rect y="2" width="12" height="10" rx="2" fill="var(--s1)"/></svg>counted</span><span><svg viewBox="0 0 12 12"><rect y="2" width="12" height="10" rx="2" fill="var(--s2)"/></svg>log₂(1 + 1/(k(k + 2)))</span></div></div></div>
  <p class="lede">In the Lean the return map of the flow to the wall x = 0 is conjugate to the two-sided BKL map (a clause of {{billiard_ergodic}}), which steps u ↦ u − 1 inside an era and u ↦ 1/(u − 1) to the
  next, and for almost every history the share of eras with k epochs tends to log₂(1 + 1/(k(k + 2))), the Gauss–Kuzmin law ({{era_frequency}}). Read on the table, and not a Lean statement: two bounces on the
  straight walls compose to a translation z ↦ z ± 1, the step inside an era, and a long era is a long climb into the cusp before the ball comes back to the circle.</p>
</section>

<section id="wave-s">
  <h2>Its quantum states are Hecke waves on the line</h2>
  <p class="lede">Quantised, the ball becomes a wave ψ on the table that vanishes on the walls, with −y²Δψ = s(1 − s)ψ. The table is narrow, so every such wave has energy at least 4π² times its norm
  ({{energy_bound}}). Hence every nonzero wave of finite energy has Re s = ½ and (Im s)² ≥ 4π² − ¼ ({{wave_on_half_line}}): Selberg's bound for the odd waves of level one, and the
  conformal weights s, 1 − s of Hartnoll and Yang. Such waves exist ({{exists_wave}}), and they can be taken to be eigenfunctions of every Hecke operator ({{exists_hecke_wave}}), which are symmetric, so their
  eigenvalues are real ({{heckeOp_symm}}).</p>
  <div class="controls"><div class="ctl"><label for="wf">wave</label><select id="wf">__WOPTS__</select></div></div>
  <div class="two"><div class="chart"><h4>An odd Hecke wave on Hartnoll and Yang's table</h4><div class="cap">ψ = Σ a(n) √y K<sub>ir</sub>(2πny) sin 2πnx with the LMFDB's coefficients; orange above zero, blue below</div>
    <canvas id="wav" style="display:block;margin:6px auto 0;width:200px;max-width:100%" role="img" aria-label="a wave on the table"></canvas></div><div class="card" id="wavf"></div></div>
  <p class="lede"><b>The light cone at each prime.</b> At a prime p a wave's Hecke eigenvalue λ<sub>p</sub> has two roots, α + β = λ<sub>p</sub> and αβ = p, and the wave is inside the light cone at p
  when λ<sub>p</sub>² ≤ 4p. Inside, and only there, the sum over the covers of degree p<sup>k</sup> grows no faster than e<sup>τ/2</sup> in the area time τ = k log p ({{cone_iff_rate}}), the zeros of
  the local factor are on Re s = ½ ({{cone_iff_local_rh}}), and the hole of λ has no two distinct real horizons ({{cone_iff_no_horizon}}). For a wave, the summed covers balance its own decay
  e<sup>−τ/2</sup> exactly when λ<sub>p</sub> is inside the cone ({{wave_cover_rate}}). So Ramanujan–Petersson, the first open input of Root I, is one statement: at no prime does any universe's covers
  outgrow its own decay ({{rp_iff_balanced}}).</p>
  <div class="chart"><h4>The light cone λ² ≤ 4p, and the selected wave's eigenvalues λ<sub>p</sub> = √p·a(p) at the primes below 100</h4><div class="cap" id="conec">The two curves are ±2√p</div><div id="cone"></div></div>
  <p class="lede">They are a complete basis of states, counted by Weyl's law, the number with |Im s| ≤ T being T²/24 to leading order ({{table_weyl_law}}). Every state of the table evolves by one unitary
  group in the time log s, with frequencies at least √(4π² − ¼) ({{evolution_complete}}). No mass of the waves escapes into the cusp, uniformly over the basis, which is Soundararajan's theorem
  ({{noEscape}}); and no wave's L-function vanishes on the edge of its strip ({{waveEdge}}).</p>
  <p class="lede">All of this is one theorem, Root I of the proof path: 45 clauses, each a theorem of the tree, from Kasner's solutions and the bounce through the table, the waves, their L-functions and
  the unitary evolution to N coupled points that decouple at the singularity ({{RootI}}). Here are the 45, read from the statement in its own groups, each linked to its theorem:</p>
  <div class="card rootmap">__ROOTMAP__</div>
  <p class="lede">What would complete it, and where each piece goes: Ramanujan–Petersson and the zeros on the centre line extend the L-functions; Lindenstrauss's limit, with no-escape (proved), extends the
  classical billiard to quantum unique ergodicity; the continuum core extends the many points. Three inputs that were open on 24 December are proved: no escape, the edge of the strip, and the symmetric
  square entire.</p>
  <p class="not">Four inputs stay open: Ramanujan–Petersson for the waves, the zeros of their L-functions on the centre line, Lindenstrauss's limit of the densities (the classical limit), and the continuum
  past N points. The waves drawn here are not computed in Lean: their spectral parameters and coefficients are the LMFDB's rigorous ones (scripts/data/lmfdb_maass_level1_odd.json), and |a(p)| ≤ 2 at the
  primes below 100 is Ramanujan–Petersson as numbers, not a proof.</p>
</section>

<section id="two-s">
  <h2>Two, three, five</h2>
  <p class="lede"><b>The table is made of 2, 3 and π.</b> Its corner i is fixed by a turn of order 2 and its corner at the top of the arc by a turn of order 3, and the area is what the two corners leave of a
  half-turn: π(1 − ½ − ⅓) = π/6 ({{table_area_corners}}). Divided by 4π that is 1/24, the constant in Weyl's count of the waves ({{weyl_constant}}). The table is half of the triangle orbifold (2, 3, ∞)
  ({{table_is_half_modular}}), the last member of a family: replace the cusp by a corner of order n. Up to n = 5 the triangle lies on a sphere, at 6 it is flat, from 7 on it is hyperbolic
  ({{two_three_hyperbolic_iff}}). So 5 is where 2 and 3 stop closing up, and (2, 3, 5) is the only spherical triangle whose three orders are different primes ({{spherical_primes_unique}}).</p>
  <div class="controls"><div class="ctl"><label for="tn">third corner n = <b id="tnv"></b></label><input id="tn" type="range" min="2" max="13" step="1" value="5"></div></div>
  <div class="two"><div class="chart"><h4>The area of the (2, 3, n) orbifold, in units of π</h4><div class="cap">2(1 − ½ − ⅓ − 1/n); the dashed line is the cusp, 1/3, twice the table</div><div id="tri"></div></div><div class="card" id="trif"></div></div>
  <p class="lede"><b>Collatz walks the same table.</b> A Collatz loop with K steps, m of them odd, needs 2<sup>K</sup> just above 3<sup>m</sup>, so K/m just above log₂ 3. Start the billiard's map at log₂ 3 and read the
  lengths of its eras: they are the digits of the continued fraction ({{convergent_era}}). A loop with one run of five or more odd steps has K/m at one of the fractions they build
  ({{one_run_convergent}}), and so has any loop whose smallest number is at least 2m² ({{cycle_convergent}}). Steiner's theorem, that 1 → 2 → 1 is the only loop with one run, is a check along this one history of
  the ball. And the circle wall, which is the swap τ ↦ −1/τ after the mirror x = 0 ({{circle_wall_is_crossover}}), runs a loop backwards: once round, distances from the
  loop shrink by 3<sup>m</sup>/2<sup>K</sup>, and the wall turns that into growth by 2<sup>K</sup>/3<sup>m</sup> ({{cycle_reversed_by_wall}}).</p>
  <div class="card" style="overflow-x:auto"><table class="n" id="erat"></table><p class="note" style="margin:10px 0 0">The history of log₂ 3, computed in this page. The proof uses 29 of these fractions, each checked in the kernel (<a href="collatz.html#cyc-s">the Collatz page</a>).</p></div>
  <p class="lede" style="margin-top:12px"><b>Five is not a gap.</b> The gap of a loop is 2<sup>K</sup> − 3<sup>m</sup>. It is 5 only for 8 − 3 and 32 − 27, which is Herschfeld's theorem of 1936 ({{herschfeld_five}}), and none of the
  13 patterns with those counts closes, so no loop of any length has gap 5 ({{gap_five_no_cycle}}). Every loop but 1 → 2 → 1 therefore has gap at least 7, and 1 → 2 → 1 walked twice has exactly 7
  ({{nontrivial_cycle_gap_ge_seven}}). The same 2, 3, 5 are the orders of the 120 icosians up to sign, the exponents of Klein's identity and the triple of the extremal hole in eight dimensions
  ({{two_three_five_cell_and_klein}}); and how often 5 divides a gap is read from Frobenius at 2 and at 3 on the roots of unity of order 5, 25, 125 and so on, the first of
  which carry the golden ratio ({{two_three_five_galois_bridge}}).</p>
  <p class="not">The Collatz conjecture is open. Loops with three or more runs are not ruled out, and a gap of 7 or more is not excluded here. The triangle (2, 3, n) with n the gap is a way to read the number; the triangle group does
  not act on the loop in the Lean.</p>
</section>

<section id="tur-s">
  <h2>Turok's universe is a point of the table</h2>
  <p class="lede">Boyle and Turok's quadratic λA² − 3κA + r has two turning points. For a universe close to flat, (3κ)² &lt; 4λr, they are complex, and the one above the axis is a point pt of the upper
  half plane. The three scale-factor exponents of Hartnoll and Yang are linear in Turok's parameters there, β₁ : β₂ : β₃ = 3κ : 2λ − 3κ : 2r − 3κ ({{beta_pt}}); the walls are the flat universes,
  3κ = λ, and the self-dual universes λ = r ({{walls_pt}}); and the table is exactly 0 ≤ 3κ ≤ λ ≤ r ({{billiard_pt}}). Turok's duality λ ↔ r is the reflection in the wall x² + y² = 1 ({{pt_duality}}).
  The flat self-dual universe is the corner i and the isotropic one the corner e<sup>iπ/3</sup> ({{corner_universes}}).</p>
  <p class="lede">The universe has a conformal weight s = pt/(2 Re pt), on the line Re s = ½, with eigenvalue s(1 − s) = λr/(3κ)² ({{wave_pt}}). The ratio of the two weights, m = s/(1 − s), is Turok's
  modulus: his x = (1 + m)²/m is the reciprocal eigenvalue ({{turokX_cay}}), his swap m ↦ 1/m is s ↦ 1 − s ({{cay_swap}}), and the map is a modular transformation ({{cay_modular}}). The mirrors of the
  table's walls are the critical line and Turok's close-to-flat circle ({{walls_are_swap_loci}}). Turok's sixth equation is the Wheeler–DeWitt equation: a universe is close to flat exactly when its wave
  is on the line, and far from flat exactly when it is real and off it ({{turok_eq6_wdw}}); Einstein's static universe is the bottom ¼ of the spectrum ({{einstein_static_bottom}}). A state odd under
  the inversion x ↦ 1/x vanishes at x = 1, the fixed point of Turok's swap, which is Hartnoll and Yang's boundary condition ({{odd_inversion}}).</p>
  <div class="controls"><div class="ctl"><label for="tl">dark energy λ = <b id="tlv"></b></label><input id="tl" type="range" min="0.2" max="3" step="0.01" value="1"></div>
    <div class="ctl"><label for="tk">curvature 3κ = <b id="tkv"></b></label><input id="tk" type="range" min="-1.5" max="3.5" step="0.01" value="0.7"></div>
    <div class="ctl"><label for="tr">radiation r = <b id="trv"></b></label><input id="tr" type="range" min="0.2" max="10" step="any" value="1.6"></div></div>
  <div class="controls"><div class="ctl"><label for="tw">put the universe on a wave</label><select id="tw">__WOPTS__</select></div><button type="button" id="twb" class="btn">put it there</button></div>
  <p class="lede" style="margin-top:0">For a wave of weight s on the line, a dark energy λ and a curvature κ ≠ 0, the radiation r = (3κ)²(¼ + (Im s)²)/λ gives a close-to-flat universe with the wave's eigenvalue,
  on the table when λ/(2π) &lt; 3κ &lt; λ ({{universe_of_weight}}). The button takes λ = 1 and 3κ = 0.18, inside that window.</p>
  <div class="two"><div class="chart"><h4>The universe pt and its dual on the upper half plane</h4><div class="cap">Shaded: the table. Dashed: the line x = ½ and the unit circle, the mirrors of its walls.</div><div id="tur"></div></div><div class="card" id="turf"></div></div>
  <div class="two"><div class="card"><pre class="lean">__TURN__</pre><pre class="lean">__ATTR__</pre><pre class="lean">__PT__</pre><pre class="lean">__CAY__</pre></div>
    <div class="card"><dl class="f"><dt>turning λ κ r A</dt><dd>Boyle and Turok's Friedmann polynomial in A = a²; its zeros are the turning points</dd><dt>attractor A q</dt><dd>the root of z² − Az + q above the axis</dd><dt>pt λ κ r</dt><dd>the universe's point: the turning point above the axis</dd><dt>cay s</dt><dd>the ratio of the two conformal weights, Turok's modulus m</dd></dl></div></div>
  <p class="lede">The same quadratic is the volume potential of De Luca, Silverstein and Torroba's de Sitter model in M theory: at a well the vacuum energy is positive, zero or negative exactly as the wave is on
  the line, at its bottom, or off it ({{vacuum_selberg}}), and the window of positive energy lies below every wave of the table ({{window_below_waves}}).</p>
</section>

<section id="gas-s">
  <h2>The primon gas</h2>
  <p class="lede">Hartnoll and Yang add the waves up along the axis iy against the tones y<sup>s−1</sup>; what comes out are L-functions, the partition
  functions of gases whose particles are the primes. At one prime the tree's version is the horizon factor
  1 − λρ + qρ² of a Hecke eigenvalue λ = 2√q cos θ. Averaged over θ against the Plancherel measure of the tree, it is −((q − 1)/2) log(1 − ρ²) inside the Ramanujan radius ρ₀ = 1/√q, Hartnoll and Yang's
  equation 91 ({{primonAverage_inside}}), and log(qρ²) − ((q − 1)/2) log(1 − 1/(q²ρ²)) outside it ({{primonAverage_outside}}). The two agree to second order at ρ₀ and the third derivative jumps there
  ({{kink_third}}): at that radius the horizon factor is the edge's, |1 − e<sup>iθ</sup>|² ({{witten_ramanujan}}).</p>
  <div class="controls"><div class="ctl"><label for="gq">q = <b id="gqv"></b></label><input id="gq" type="range" min="1.2" max="12" step="0.01" value="3"></div></div>
  <div class="two"><div class="chart"><h4>The Plancherel average A(ρ), integrated in this page</h4><div class="cap">Dots: the integral of log(1 − λρ + qρ²) against μ<sub>q</sub>; lines: the two closed forms, solid where each is proved</div><div id="gas"></div>
    <div class="key"><span><svg viewBox="0 0 12 12"><rect y="5" width="12" height="2" fill="var(--s1)"/></svg>inside form</span><span><svg viewBox="0 0 12 12"><rect y="5" width="12" height="2" fill="var(--s2)"/></svg>outside form</span></div></div><div class="card" id="gasf"></div></div>
  <div class="two"><div class="card"><pre class="lean">__WIT__</pre><pre class="lean">__PLAN__</pre><pre class="lean">__IN__</pre><pre class="lean">__OUT__</pre></div>
    <div class="card"><p class="lede" style="margin:0">The gas of one prime converges exactly while its fugacity is below the small hole 1/α ({{gas_summable_iff}}). Ramanujan's bound is the statement that the gas's chemical
    potential is imaginary ({{ramanujan_iff_imaginary}}), and the photon, the trivial eigenvalue, condenses at s = 1 at every prime ({{photon_condenses}}). The <a href="hysteresis.html">hysteresis page</a>
    puts these condensations on the band between Ramanujan's bound and the vacuum.</p></div></div>
</section>

<section id="rec-s">
  <h2>Turok's recent papers, and Hartnoll's</h2>
  <p class="lede">Turok's papers since 2024 were read equation by equation against the same quadratic. The cubic vertex of his four-derivative scalar is half the quadratic's discriminant ({{cubic_vertex}}).
  The inverse of a quadratic splits into two poles of opposite sign, which in quadratic gravity are the graviton and the ghost ({{ghost_pole}}), and his ghost symmetry exchanges the two null fields
  ({{ghost_swap}}). The radial equation of his black mirror is the tree's horizon function less Λr⁴, and without mass his Friedmann polynomial ({{mirror_radial}}). The beta functions of Boyle, Turok and
  Vaibhav vanish together exactly on one ray of field content ({{btv_fixed_ray}}).</p>
  <p class="lede">One difference is a theorem. Turok's free boundary at the bang asks a quantity to vanish as t → 0, and Kasner's solutions, the epochs of Hartnoll and Yang's billiard, keep it equal to an
  exponent at every time ({{kasner_not_free}}): his condition excludes the bouncing approach.</p>
  <p class="lede">Turok's route to a gap, one symmetry that fixes the action to one square, was followed step by step on Wilson's SU(2) lattice: a price blind to the frame is a function of the trace of the
  plaquette ({{frame_blind}}), Wilson's action is that square with one coupling ({{action_is_square}}), and it acts on itself only through what does not commute ({{self_force}}). His turns commute and the
  lattice's do not, which is where the two theories part. On Hartnoll's newer papers: the table's walls are the simple roots of the Kac–Moody algebra AE₃, whose reflections are the table's
  ({{ae3_walls}}), and the zeros in the strip of the Yang–Mills torus's area transform are the scattering resonances of the modular surface ({{ymRenorm_zero_iff_resonance}}).</p>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>Root I with nothing left open.</b> Three of its four open inputs are about the waves: Ramanujan–Petersson for every odd Hecke wave; the zeros of their L-functions on the centre line;
    Lindenstrauss's theorem that the densities tend to the area, which with Soundararajan's no-escape (proved) gives quantum unique ergodicity. The fourth is the continuum of points, below. And no single
    statement in the shape of OpenAI's JointExistence is written for the 45 clauses to prove.</li>
    <li><b>Past one point.</b> N coupled points have a unitary evolution that decouples at the singularity, for every finite N. The linear Gowdy lattice has no signal outside the light cone of the
    Gowdy metric in the limit, uniformly in the number of points ({{linear_causal}}); that signals reach the edge of that cone is not proved. The continuum of points and the whole metric, Root II, are open.</li>
    <li><b>From the waves to the primon gas.</b> Hartnoll and Yang's gas is built from the waves; the tree's gas is a theta function on the same axis and an average over one prime. No map from the waves
    to that gas is in Lean.</li>
    <li><b>Nature.</b> That the universe is mirror-symmetric in time, or that its beginning is this billiard, is not claimed. Turok's free boundary and the billiard disagree on the approach to the bang, and
    which one nature follows is not a theorem.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the Hartnoll–Yang and Turok page (scripts/hartnollview.py)
const on = (ids, f) => { ids.forEach(i => $(i).addEventListener('input', f)); f(); };
const f3 = x => (Math.abs(x) < 5e-4 ? 0 : x).toFixed(3);
const MAASS = __MAASS__;
// e^{πr/2} K_{ir}(x), x > 0: the series of I_{ir} for x ≤ r + 2 (K = −π Im I_{ir}/sinh πr), the integral ∫₀^∞ e^{−x cosh t} cos(rt) dt beyond
const cmul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], cdiv = (a, b) => { const d = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d]; };
function cgamma(z){ // Lanczos, g = 7, for Re z > 0.5
  const g = 7, c = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
  const w = [z[0] - 1, z[1]]; let s = [c[0], 0]; for (let i = 1; i < 9; i++) s = [s[0] + cdiv([c[i], 0], [w[0] + i, w[1]])[0], s[1] + cdiv([c[i], 0], [w[0] + i, w[1]])[1]];
  const t = [w[0] + g + 0.5, w[1]], lt = [Math.log(Math.hypot(t[0], t[1])), Math.atan2(t[1], t[0])], e = [(w[0] + 0.5) * lt[0] - w[1] * lt[1] - t[0], (w[0] + 0.5) * lt[1] + w[1] * lt[0] - t[1]];
  const m = Math.exp(e[0]) * Math.sqrt(2 * Math.PI); return cmul([m * Math.cos(e[1]), m * Math.sin(e[1])], s); }
function kscaled(r, x){
  if (x <= r + 2){ const L = Math.log(x / 2), q = (x / 2) ** 2; let term = cdiv([Math.cos(r * L), Math.sin(r * L)], cgamma([1, r])), sum = term.slice();
    for (let k = 1; k < 400; k++){ term = cmul(term, cdiv([q / k, 0], [k, r])); sum = [sum[0] + term[0], sum[1] + term[1]]; if (k > x && Math.hypot(term[0], term[1]) < 1e-18 * Math.hypot(sum[0], sum[1])) break; }
    return -2 * Math.PI * sum[1] / (Math.exp(Math.PI * r / 2) - Math.exp(-1.5 * Math.PI * r)); }
  const T = Math.acosh(Math.max(1, 60 / x + 1)), n = Math.max(400, Math.ceil(T * r * 8 / Math.PI) * 2), h = T / n; let s = 0;
  for (let i = 0; i <= n; i++){ const t = i * h, w = i === 0 || i === n ? 1 : i % 2 ? 4 : 2; s += w * Math.exp(-x * Math.cosh(t) + Math.PI * r / 2) * Math.cos(r * t); }
  return s * h / 3; }

// ---- the waves: ψ(x + iy) = Σ a(n) √y K_{ir}(2πny) sin 2πnx (times e^{πr/2}); checks against the table's walls, z ↦ −1/z, Hecke's relations and the trivial bound
const PR = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97];
function wave(F){ const r = F.r, a = F.a; return (x, y) => { let s = 0; for (let n = 1; n <= a.length; n++){ const X = 2 * Math.PI * n * y; if (X > r + 60) break; s += a[n - 1] * Math.sqrt(y) * kscaled(r, X) * Math.sin(2 * Math.PI * n * x); } return s; }; }
function hexrgb(c){ c = c.trim(); if (c[0] === '#'){ const n = parseInt(c.length === 4 ? c.slice(1).split('').map(d => d + d).join('') : c.slice(1), 16); return [n >> 16 & 255, n >> 8 & 255, n & 255]; } const m = c.match(/\d+(\.\d+)?/g); return m ? m.slice(0, 3).map(Number) : [128, 128, 128]; }
function drawWave(){ const F = MAASS[+$('wf').value], r = F.r, a = F.a, cs = getComputedStyle(document.documentElement), neg = hexrgb(cs.getPropertyValue('--s1')), pos = hexrgb(cs.getPropertyValue('--s2')), mid = hexrgb(cs.getPropertyValue('--panel') || '#fff');
  const Y0 = Math.sqrt(3) / 2, Y1 = 2.3, NX = 100, NY = Math.round(NX * (Y1 - Y0) / 0.5), cv = $('wav'), dpr = 1;
  const rows = []; for (let j = 0; j < NY; j++){ const y = Y1 - (Y1 - Y0) * (j + 0.5) / NY, K = []; for (let n = 1; n <= a.length; n++){ const X = 2 * Math.PI * n * y; if (X > r + 60) break; K.push(a[n - 1] * Math.sqrt(y) * kscaled(r, X)); } rows.push([y, K]); }
  const NN = Math.max(...rows.map(q => q[1].length)), S = []; for (let i = 0; i < NX; i++){ const x = 0.5 * (i + 0.5) / NX; S.push(Array.from({length: NN}, (_, n) => Math.sin(2 * Math.PI * (n + 1) * x))); }
  const V = rows.map(([y, K]) => S.map(sn => K.reduce((t, k, n) => t + k * sn[n], 0)));
  let mx = 0; V.forEach((row, j) => row.forEach((v, i) => { const x = 0.5 * (i + 0.5) / NX; if (x * x + rows[j][0] ** 2 >= 1) mx = Math.max(mx, Math.abs(v)); }));
  cv.width = NX * 2; cv.height = NY * 2; const g = cv.getContext('2d'), im = g.createImageData(NX, NY);
  V.forEach((row, j) => row.forEach((v, i) => { const x = 0.5 * (i + 0.5) / NX, k = 4 * (j * NX + i), inside = x * x + rows[j][0] ** 2 >= 1, t = Math.min(1, Math.abs(v) / mx), c = v >= 0 ? pos : neg;
    for (let q = 0; q < 3; q++) im.data[k + q] = inside ? Math.round(mid[q] + (c[q] - mid[q]) * t) : mid[q]; im.data[k + 3] = inside ? 255 : 0; }));
  const tmp = document.createElement('canvas'); tmp.width = NX; tmp.height = NY; tmp.getContext('2d').putImageData(im, 0, 0); g.imageSmoothingEnabled = true; g.clearRect(0, 0, cv.width, cv.height); g.drawImage(tmp, 0, 0, cv.width, cv.height);
  g.strokeStyle = cs.getPropertyValue('--ink') || '#000'; g.lineWidth = 2; g.beginPath(); const X = x => x / 0.5 * cv.width, Yp = y => (Y1 - y) / (Y1 - Y0) * cv.height; g.moveTo(X(0), 0); g.lineTo(X(0), Yp(1)); for (let i = 0; i <= 40; i++){ const x = 0.5 * i / 40; g.lineTo(X(x), Yp(Math.sqrt(1 - x * x))); } g.lineTo(X(0.5), 0); g.stroke();
  const psi = wave(F); let arc = 0; for (let i = 0; i <= 100; i++){ const x = 0.5 * i / 100; arc = Math.max(arc, Math.abs(psi(x, Math.sqrt(1 - x * x)))); }
  let sv = 0; for (let k = 0; k < 20; k++){ const x = 0.03 + 0.44 * (k % 5) / 4, y = Math.sqrt(1 - x * x) + 0.05 + 0.3 * Math.floor(k / 5), d = x * x + y * y; sv = Math.max(sv, Math.abs(psi(x, y) - psi(-x / d, y / d))); }
  const A = n => a[n - 1], gcd = (m, n) => n ? gcd(n, m % n) : m; let mul = 0; for (let m = 2; m <= 100; m++) for (let n = m + 1; m * n <= 100; n++) if (gcd(m, n) === 1) mul = Math.max(mul, Math.abs(A(m * n) - A(m) * A(n)));
  let pw = 0; PR.forEach(q => { for (let e = q; e * q <= 100; e *= q) pw = Math.max(pw, Math.abs(A(e * q) - A(q) * A(e) + (e === q ? 1 : A(e / q)))); });
  const big = PR.reduce((b, q) => Math.abs(A(q)) > Math.abs(A(b)) ? q : b, 2);
  $('wavf').dataset.v = [arc / mx, sv / mx, mul, pw].map(v => v.toExponential(1)).join(); $('wavf').innerHTML = `<div class="kv"><span>the wave</span><b>${F.label}, r = ${F.rs}</b><span>its weight</span><b>s = ½ + ${r.toFixed(6)}i</b><span>its energy</span><b>¼ + r² = ${(0.25 + r * r).toFixed(4)}</b><span>(Im s)² against 4π² − ¼</span><b>${(r * r).toFixed(2)} ≥ ${(4 * Math.PI ** 2 - 0.25).toFixed(2)}</b><span>on the circle |z| = 1</span><b>|ψ| ≤ ${(arc / mx).toExponential(1)} of its largest value</b><span>ψ(−1/z) − ψ(z)</span><b>≤ ${(sv / mx).toExponential(1)} of it, at 20 points</b><span>a(mn) = a(m)a(n), coprime, mn ≤ 100</span><b>off by ${mul.toExponential(1)}</b><span>a(p^{k+1}) = a(p)a(p^k) − a(p^{k−1})</span><b>off by ${pw.toExponential(1)}</b><span>largest |a(p)|, p &lt; 100</span><b>${Math.abs(A(big)).toFixed(4)} at p = ${big}, below 2</b></div>
    <p class="note" style="margin:10px 0 0">The straight walls are zero by the sine series. The circle and z ↦ −1/z test the data: only an odd wave that is invariant under the modular group vanishes there. In the Lean's normalisation the eigenvalue of T<sub>p</sub> is √p·a(p), and Ramanujan–Petersson is (Re λ<sub>p</sub>)² ≤ 4p.</p>`; }
function drawCone(){ const F = MAASS[+$('wf').value], ps = PR.map(q => [q, Math.sqrt(q) * F.a[q - 1], `p = ${q}: λ = ${(Math.sqrt(q) * F.a[q - 1]).toFixed(3)}, a(p) = ${F.a[q - 1].toFixed(4)}`]), edge = Array.from({length: 101}, (_, i) => i);
  plot($('cone'), {w: 900, h: 300, x: {min: 0, max: 100, label: 'prime p'}, y: {min: -21, max: 21, label: 'λ_p'}, aria: 'the light cone and the eigenvalues of the wave',
    series: [{pts: edge.map(q => [q, 2 * Math.sqrt(q)]), line: true, r: 0, color: 'var(--muted)'}, {pts: edge.map(q => [q, -2 * Math.sqrt(q)]), line: true, r: 0, color: 'var(--muted)'}, {pts: ps, r: 4.5, color: 'var(--s2)'}]});
  const out = ps.filter(([q, l]) => l * l > 4 * q).map(p => p[0]); $('conec').textContent = 'The two curves are ±2√p. ' + (out.length ? `Outside the cone at p = ${out.join(', ')}.` : `${F.label} is inside the cone at all ${ps.length} primes below 100.`); }
on(['wf'], () => { drawWave(); drawCone(); });

// ---- the billiard: geodesics of the upper half plane, x' = y cos θ, y' = y sin θ, θ' = −cos θ (unit hyperbolic speed), reflected at x = 0, x = ½, |z| = 1
function billiard(x0, y0, th0, nb){ const F = (x, y, t) => [y * Math.cos(t), y * Math.sin(t), -Math.cos(t)];
  const step = (x, y, t, h) => { const a = F(x, y, t), b = F(x + h / 2 * a[0], y + h / 2 * a[1], t + h / 2 * a[2]), c = F(x + h / 2 * b[0], y + h / 2 * b[1], t + h / 2 * b[2]), d = F(x + h * c[0], y + h * c[1], t + h * c[2]);
    return [x + h / 6 * (a[0] + 2 * b[0] + 2 * c[0] + d[0]), y + h / 6 * (a[1] + 2 * b[1] + 2 * c[1] + d[1]), t + h / 6 * (a[2] + 2 * b[2] + 2 * c[2] + d[2])]; };
  const out = (x, y) => x < 0 ? 'x = 0' : x > 0.5 ? 'x = ½' : x * x + y * y < 1 ? 'the circle' : null;
  let x = x0, y = y0, t = th0, top = y0, len = 0; const P = [[x, y, 0]], hits = [], C = [];
  for (let k = 0; k < 400000 && hits.length < nb; k++){ const h = 0.004, [a, b, c] = step(x, y, t, h), w = out(a, b);
    if (!w){ x = a; y = b; t = c; len += h; if (k % 3 === 0) P.push([x, y, len]); top = Math.max(top, y); continue; }
    let lo = 0, hi = h; for (let i = 0; i < 40; i++){ const m = (lo + hi) / 2, [u, v] = step(x, y, t, m); if (out(u, v)) hi = m; else lo = m; }
    [x, y, t] = step(x, y, t, lo); len += lo; P.push([x, y, len]); hits.push(w); if (w === 'the circle') C.push([len, y, `bounce ${hits.length} on the circle`]);
    if (w === 'the circle'){ const r = Math.hypot(x, y), nx = x / r, ny = y / r, dx = Math.cos(t), dy = Math.sin(t), dn = dx * nx + dy * ny; t = Math.atan2(dy - 2 * dn * ny, dx - 2 * dn * nx); }
    else t = Math.PI - t; }
  return {P, hits, top, len, C}; }
on(['bx', 'bt', 'bn'], () => { const x0 = +$('bx').value, th = +$('bt').value, nb = +$('bn').value, y0 = 1.25 + 0 * x0;
  $('bxv').textContent = x0.toFixed(3); $('btv').textContent = th.toFixed(1) + '°'; $('bnv').textContent = nb;
  const {P, hits, top, len, C} = billiard(x0, Math.max(y0, Math.sqrt(1 - x0 * x0) + 0.05), th * Math.PI / 180, nb);
  const X0 = -0.06, X1 = 0.56, Y0 = 0.82, Y1 = 2.3, S = 330, W = (X1 - X0) * S, H = (Y1 - Y0) * S, px = x => ((x - X0) * S).toFixed(1), py = y => ((Y1 - y) * S).toFixed(1);
  let arc = ''; for (let i = 0; i <= 40; i++){ const x = 0.5 * i / 40; arc += (i ? 'L' : 'M') + px(x) + ',' + py(Math.sqrt(1 - x * x)); }
  const table = `M${px(0)},${py(Y1)}L${px(0)},${py(1)}` + arc.replace(/^M/, 'L') + `L${px(0.5)},${py(Y1)}Z`;
  const path = P.map((p, i) => (i ? 'L' : 'M') + px(p[0]) + ',' + py(Math.min(p[1], Y1 + 2))).join('');
  $('bil').innerHTML = `<svg viewBox="0 0 ${W.toFixed(0)} ${H.toFixed(0)}" style="max-width:${W.toFixed(0)}px" role="img" aria-label="a billiard path on the table"><defs><clipPath id="bclip"><rect width="${W}" height="${H}"/></clipPath></defs>
    <path d="${table}" fill="var(--s1)" fill-opacity=".09"/><g clip-path="url(#bclip)"><path d="${path}" fill="none" stroke="var(--s2)" stroke-width="1.3" stroke-linejoin="round"/></g>
    <path d="M${px(0)},${py(Y1)}L${px(0)},${py(1)}${arc.replace(/^M/, 'L')}L${px(0.5)},${py(Y1)}" fill="none" stroke="var(--ink)" stroke-width="1.6"/>
    <circle cx="${px(P[0][0])}" cy="${py(P[0][1])}" r="4.5" fill="var(--s2)"/><text x="${px(0) - 4}" y="${py(1) + 14}" text-anchor="end" font-size="11" fill="var(--muted)">i</text><text x="${(+px(0.5)) + 4}" y="${py(Math.sqrt(3) / 2) + 12}" font-size="11" fill="var(--muted)">e<tspan dy="-5" font-size="9">iπ/3</tspan></text></svg>`;
  const c = w => hits.filter(h => h === w).length, runs = hits.join('|').split('the circle').map(s => s.split('|').filter(Boolean).length).slice(1, -1);
  plot($('bht'), {w: 620, h: 260, x: {min: 0, max: len, label: 'hyperbolic length along the path'}, y: {min: 0.8, max: Math.max(3, top * 1.3), log: true, label: 'height y'}, aria: 'the height of the ball along its path',
    series: [{pts: P.map(p => [p[2], p[1]]), line: true, r: 0, color: 'var(--s2)'}, {pts: C, r: 3.5, color: 'var(--s1)'}]});
  $('bilf').dataset.v = [hits.length, c('x = 0'), c('x = ½'), c('the circle')].join(); $('bilf').innerHTML = `<div class="kv"><span>bounces</span><b>${hits.length}</b><span>on x = 0</span><b>${c('x = 0')}</b><span>on x = ½</span><b>${c('x = ½')}</b><span>on the circle</span><b>${c('the circle')}</b><span>highest point</span><b>y = ${top.toFixed(2)}</b><span>hyperbolic length</span><b>${len.toFixed(2)}</b><span>straight-wall runs between circle bounces</span><b style="font-weight:400">${runs.length ? runs.slice(0, 16).join(', ') + (runs.length > 16 ? ' …' : '') : 'none yet: add bounces'}</b><span>the walls in order</span><b style="font-weight:400">${hits.slice(0, 24).map(h => ({'x = 0': '0', 'x = ½': '½', 'the circle': '○'})[h]).join(' ')}${hits.length > 24 ? ' …' : ''}</b></div>
    <p class="note" style="margin:10px 0 0">Each bounce is a reflection, an isometry of the hyperbolic plane. The ball can run far up into the cusp, the long Kasner epochs, but it always comes back down: the table has finite area, π/6.</p>`; });

// ---- the eras of bkl: epochs u = ⌊u⌋, era u = 1/(u − ⌊u⌋) (Eras.lean), from u = π; the share with k epochs against log₂(1 + 1/(k(k + 2)))
{ const N = 20000, cnt = new Array(10).fill(0); let u = Math.PI; for (let i = 0; i < N; i++){ const k = Math.floor(u); cnt[Math.min(k, 9)]++; u = 1 / (u - k); if (!isFinite(u) || u > 1e12) u = Math.PI + i * 1e-3; }
  const law = k => Math.log2(1 + 1 / (k * (k + 2)));
  bars($('era'), {w: 620, h: 260, y: {max: 0.45, label: 'share of eras'}, cats: [1, 2, 3, 4, 5, 6, 7, 8].map(k => ({label: String(k), bars: [{v: cnt[k] / N, color: 'var(--s1)', tip: `${k} epochs: ${(cnt[k] / N).toFixed(4)} counted`, text: ''}, {v: law(k), color: 'var(--s2)', tip: `${k} epochs: ${law(k).toFixed(4)} by the law`, text: ''}]}))});
  $('era').dataset.v = [1, 2, 3].map(k => (cnt[k] / N - law(k)).toFixed(4)).join(); }

// ---- the (2, 3, n) orbifold: groupArea 2 3 n = 2π(1 − 1/2 − 1/3 − 1/n)
on(['tn'], () => { const n = +$('tn').value, ar = k => 2 * (1 - 1 / 2 - 1 / 3 - 1 / k), ks = Array.from({length: 12}, (_, i) => i + 2), kind = k => k <= 5 ? 'spherical' : k === 6 ? 'flat' : 'hyperbolic'; $('tnv').textContent = n;
  plot($('tri'), {w: 620, h: 290, x: {min: 1.5, max: 13.5, ticks: ks, label: 'n'}, y: {min: -0.8, max: 0.45, label: 'area / π'}, aria: 'the area of the (2, 3, n) orbifold', hlines: [{y: 0, label: 'flat', color: 'var(--muted)'}],
    series: [{pts: [[1.5, 1 / 3], [13.5, 1 / 3]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: ks.filter(k => k <= 5).map(k => [k, ar(k), `(2, 3, ${k}): ${ar(k).toFixed(4)}π, spherical`]), r: 4, color: 'var(--s2)'},
      {pts: [[6, 0, '(2, 3, 6): flat']], r: 4, color: 'var(--muted)'}, {pts: ks.filter(k => k >= 7).map(k => [k, ar(k), `(2, 3, ${k}): ${ar(k).toFixed(4)}π, hyperbolic`]), r: 4, color: 'var(--s1)'}, {pts: [[n, ar(n)]], r: 8, open: true, color: 'var(--ink)'}]});
  const g = (a, b) => b ? g(b, a % b) : a, num = n - 6, den = 3 * n, d = g(Math.abs(num), den) || 1, a = num === 0 ? '0' : `${num < 0 ? '−' : ''}${Math.abs(num) / d === 1 ? '' : Math.abs(num) / d}π/${den / d}`, cop = n < 6 ? 12 * n / (6 - n) : 0;
  const nm = {2: 'the dihedral group of order 6', 3: 'the tetrahedral group, order 12', 4: 'the octahedral group, order 24', 5: 'the icosahedral group, order 60', 7: 'Hurwitz’s triangle; 168 copies make Klein’s quartic'}[n];
  $('trif').dataset.v = [n, ar(n).toFixed(6), cop].join(); $('trif').innerHTML = `<div class="kv"><span>triangle</span><b>(2, 3, ${n}), ${kind(n)}</b><span>area</span><b>${a}</b>${n < 6 ? `<span>copies that cover the sphere</span><b>4π ÷ ${a.replace('−', '')} = ${cop}</b>` : ''}${nm ? `<span>known as</span><b>${nm}</b>` : ''}</div>
    <p class="note" style="margin:10px 0 0">The signs for every n, and the counts at 5 and 7 (60 copies make the sphere, 168 make a surface of genus 3), are theorems ({{icosahedral_orbifold_order}}). The names of the other groups are the usual ones and are not in the Lean on this page.</p>`; });

// ---- log₂ 3 on the BKL map: eras epochs u = ⌊u⌋, era u = 1/(u − ⌊u⌋); the convergents h/k; 2^h − 3^k exactly
{ let u = Math.log2(3), h = [1n, 0n], k = [0n, 1n], rows = '', dig = []; const sup = v => `<sup>${v}</sup>`;
  for (let i = 0; i < 10; i++){ const a = BigInt(Math.floor(u)); dig.push(a); h = [a * h[0] + h[1], h[0]]; k = [a * k[0] + k[1], k[0]]; u = 1 / (u - Number(a));
    const G = 2n ** h[0] - 3n ** k[0], s = String(G < 0n ? -G : G), above = G > 0n;
    rows += `<tr><td>${a}</td><td>${h[0]}/${k[0]}</td><td>${s.length < 12 ? (G < 0n ? '−' : '') + s : (G < 0n ? '−' : '') + `a number of ${s.length} digits`}</td><td>${above ? 'above' : 'below'}</td><td>${above ? (h[0] === 2n ? '1 → 2 → 1' : 'allowed by size; no loop with one or two runs') : 'no loop: 2' + sup('K') + ' < 3' + sup('m')}</td></tr>`; }
  $('erat').dataset.v = dig.join(); $('erat').innerHTML = '<tr><th>length of the era</th><th>K/m</th><th>2<sup>K</sup> − 3<sup>m</sup></th><th>K/m against log₂ 3</th><th>a loop with K steps, m odd</th></tr>' + rows; }

// ---- Turok's universe: pt = attractor(3κ/λ, r/λ), the root of λz² − 3κz + r above the axis
function drawTurok(){ const l = +$('tl').value, k3 = +$('tk').value, r = +$('tr').value; $('tlv').textContent = l.toFixed(2); $('tkv').textContent = k3.toFixed(2); $('trv').textContent = r.toFixed(2);
  const disc = k3 * k3 - 4 * l * r, X0 = -0.75, X1 = 1.35, Y0 = 0, Y1 = 2.25, S = 230, W = (X1 - X0) * S, H = (Y1 - Y0) * S, px = x => ((x - X0) * S).toFixed(1), py = y => ((Y1 - y) * S).toFixed(1);
  let circ = '', arc = ''; for (let i = 0; i <= 90; i++){ const a = Math.PI * i / 90; circ += (i ? 'L' : 'M') + px(Math.cos(a)) + ',' + py(Math.sin(a)); } for (let i = 0; i <= 30; i++){ const x = 0.5 * i / 30; arc += 'L' + px(x) + ',' + py(Math.sqrt(1 - x * x)); }
  let svg = `<path d="M${px(0)},${py(Y1)}L${px(0)},${py(1)}${arc}L${px(0.5)},${py(Y1)}Z" fill="var(--s1)" fill-opacity=".12"/><line x1="0" y1="${py(0)}" x2="${W}" y2="${py(0)}" stroke="var(--line)"/>
    <path d="${circ}" fill="none" stroke="var(--muted)" stroke-dasharray="4 4"/><line x1="${px(0.5)}" y1="${py(0)}" x2="${px(0.5)}" y2="0" stroke="var(--muted)" stroke-dasharray="4 4"/><line x1="${px(0)}" y1="${py(0)}" x2="${px(0)}" y2="0" stroke="var(--line)"/>
    <circle cx="${px(0)}" cy="${py(1)}" r="3" fill="var(--muted)"/><text x="${(+px(0)) - 5}" y="${(+py(1)) - 5}" text-anchor="end" font-size="11" fill="var(--muted)">i</text><circle cx="${px(0.5)}" cy="${py(Math.sqrt(3) / 2)}" r="3" fill="var(--muted)"/><text x="${(+px(0.5)) + 5}" y="${(+py(Math.sqrt(3) / 2)) + 13}" font-size="11" fill="var(--muted)">e<tspan dy="-5" font-size="9">iπ/3</tspan></text>`;
  let kv;
  if (disc < 0){ const x = k3 / (2 * l), y = Math.sqrt(4 * r / l - (k3 / l) ** 2) / 2, n2 = x * x + y * y, dx = x / n2, dy = y / n2, on = k3 >= 0 && k3 <= l && l <= r;
    const sIm = y / (2 * x), eig = l * r / (k3 * k3), tx = k3 * k3 / (l * r), mArg = 2 * Math.atan2(y, x);
    svg += `<line x1="${px(x)}" y1="${py(y)}" x2="${px(dx)}" y2="${py(dy)}" stroke="var(--muted)" stroke-width=".8"/><circle cx="${px(dx)}" cy="${py(dy)}" r="5" fill="var(--panel)" stroke="var(--s1)" stroke-width="2"/><circle cx="${px(x)}" cy="${py(y)}" r="6" fill="var(--s2)"/>`;
    kv = `<span>the universe</span><b>close to flat: (3κ)² &lt; 4λr</b><span>its point pt</span><b>${f3(x)} + ${f3(y)}i, |pt|² = r/λ = ${(r / l).toFixed(3)}</b><span>β₁ : β₂ : β₃</span><b>${f3(k3)} : ${f3(2 * l - k3)} : ${f3(2 * r - k3)}</b><span>on the table</span><b>${on ? 'yes: 0 ≤ 3κ ≤ λ ≤ r' : 'no: 0 ≤ 3κ ≤ λ ≤ r fails'}</b><span>its dual (λ ↔ r)</span><b>${f3(dx)} + ${f3(dy)}i, the reflection in |z| = 1</b>`
      + (Math.abs(k3) > 1e-9 ? (() => { const W = MAASS.find(F => Math.abs(l * r / (k3 * k3) - 0.25 - F.r * F.r) < 1e-6 * (0.25 + F.r * F.r)); return W ? `<span>a wave of the table</span><b>${W.label}: this universe has its eigenvalue, ¼ + r² = ${(0.25 + W.r * W.r).toFixed(4)}; λ/(2π) &lt; 3κ &lt; λ ${l / (2 * Math.PI) < k3 && k3 < l ? 'holds' : 'fails'}</b>` : ''; })() + `<span>its wave</span><b>s = ½ ${sIm >= 0 ? '+' : '−'} ${Math.abs(sIm).toFixed(3)}i</b><span>eigenvalue s(1 − s)</span><b>λr/(3κ)² = ${eig.toFixed(4)}</b><span>Turok's x</span><b>(3κ)²/(λr) = ${tx.toFixed(4)} = 1/eigenvalue</b><span>his modulus m</span><b>pt/conj pt, on the unit circle, angle ${(mArg * 180 / Math.PI).toFixed(1)}°</b>` : `<span>its wave</span><b>κ = 0: a flat universe, on the wall x = 0</b>`); }
  else if (Math.abs(disc) < 1e-9) kv = `<span>the universe</span><b>(3κ)² = 4λr: Einstein's static universe</b><span>its wave</span><b>s = ½, the bottom ¼ of the spectrum</b>`;
  else { const A1 = (k3 + Math.sqrt(disc)) / (2 * l), A2 = (k3 - Math.sqrt(disc)) / (2 * l);
    kv = `<span>the universe</span><b>far from flat: (3κ)² &gt; 4λr</b><span>turning points</span><b>A = ${A1.toFixed(3)} and ${A2.toFixed(3)}, real</b><span>its wave</span><b>real s, off the line: an exceptional eigenvalue, below ¼</b>`; }
  $('tur').innerHTML = `<svg viewBox="0 0 ${W.toFixed(0)} ${H.toFixed(0)}" role="img" aria-label="the universe as a point of the upper half plane">${svg}</svg>`;
  $('turf').dataset.v = disc.toFixed(6); $('turf').innerHTML = `<div class="kv">${kv}</div><p class="note" style="margin:10px 0 0">Orange: the universe. Open circle: its dual under λ ↔ r. Close-to-flat universes inside the shaded table have 0 ≤ 3κ ≤ λ ≤ r; the waves of the table itself have eigenvalue at least 4π² ≈ 39.5.</p>`; }
on(['tl', 'tk', 'tr'], drawTurok);
$('twb').addEventListener('click', () => { const F = MAASS[+$('tw').value]; $('tl').value = 1; $('tk').value = 0.18; $('tr').value = 0.18 ** 2 * (0.25 + F.r * F.r); drawTurok(); });

// ---- the primon average: A(ρ) = ∫₀^π log(1 − 2√q cos θ ρ + qρ²) μ_q(θ) dθ, μ_q = law q⁻¹ = (2/π) sin²θ (1 + 1/q)/(1 − (2/q) cos 2θ + 1/q²)
on(['gq'], () => { const q = +$('gq').value, r0 = 1 / Math.sqrt(q); $('gqv').textContent = q.toFixed(2);
  const mu = t => 2 / Math.PI * Math.sin(t) ** 2 * (1 + 1 / q) / (1 - 2 / q * Math.cos(2 * t) + 1 / q ** 2);
  const A = rho => { const n = 2000, h = Math.PI / n; let s = 0; for (let i = 0; i <= n; i++){ const t = i * h, w = (i === 0 || i === n) ? 1 : (i % 2 ? 4 : 2); const v = 1 - 2 * Math.sqrt(q) * Math.cos(t) * rho + q * rho * rho; s += w * Math.log(Math.max(v, 1e-300)) * mu(t); } return s * h / 3; };
  const inF = rho => -((q - 1) / 2) * Math.log(1 - rho * rho), outF = rho => Math.log(q * rho * rho) - ((q - 1) / 2) * Math.log(1 - 1 / (q * q * rho * rho));
  const xs = Array.from({length: 161}, (_, i) => 0.005 + 1.6 * i / 160), inS = xs.filter(x => x < r0).map(x => [x, inF(x)]), inD = xs.filter(x => x >= r0 && x < 0.985).map(x => [x, inF(x)]),
    outS = xs.filter(x => x > r0).map(x => [x, outF(x)]), outD = xs.filter(x => x <= r0 && q * q * x * x > 1.02).map(x => [x, outF(x)]);
  const dots = Array.from({length: 17}, (_, i) => 0.05 + 1.5 * i / 16).map(x => { const a = A(x); return [x, a, `ρ = ${x.toFixed(2)}: A = ${a.toFixed(4)}`]; });
  const all = [...inS, ...outS, ...dots].map(p => p[1]), lo = Math.min(...all), hi = Math.max(...all), pad = (hi - lo) * 0.12;
  plot($('gas'), {w: 620, h: 300, x: {min: 0, max: 1.6, label: 'ρ'}, y: {min: lo - pad, max: hi + pad, label: 'A(ρ)'}, aria: 'the Plancherel average of the horizon factor',
    series: [{pts: [[r0, lo - pad], [r0, hi + pad]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: [[1, lo - pad], [1, hi + pad]], line: true, r: 0, dash: true, color: 'var(--line)'},
      {pts: inD, line: true, r: 0, dash: true, color: 'var(--s1)'}, {pts: outD, line: true, r: 0, dash: true, color: 'var(--s2)'}, {pts: inS, line: true, r: 0, color: 'var(--s1)'}, {pts: outS, line: true, r: 0, color: 'var(--s2)'},
      {pts: dots, r: 4, color: 'var(--ink)'}]});
  const err = Math.max(...dots.map(([x, a]) => Math.abs(a - (x < r0 ? inF(x) : outF(x))))), j3 = -8 * (q + 1) * q ** 2.5 / (q - 1) ** 2;
  $('gasf').dataset.v = err; $('gasf').innerHTML = `<div class="kv"><span>Ramanujan radius</span><b>ρ₀ = 1/√q = ${r0.toFixed(4)}</b><span>Hawking–Page</span><b>ρ = 1, where the inside form diverges and A(1) = ${A(1).toFixed(4)} is finite</b><span>integral against the forms</span><b>largest difference ${err.toExponential(1)}</b><span>jump of A‴ at ρ₀</span><b>−8(q + 1)q^{5/2}/(q − 1)² = ${j3.toPrecision(4)}</b></div>
    <p class="note" style="margin:10px 0 0">Left dashed line: ρ₀; right: ρ = 1. The dots are computed here by Simpson's rule from the definitions; they sit on the inside form left of ρ₀ and on the outside form right of it, as the two theorems say.</p>`; });
'''


def rootmap():
    """The clauses of RootI as its statement groups them (the `--` comments of Root/Path.lean), each linked to the file and line of its theorem."""
    import glob, html, os, re
    path = W + 'Dec24/GravityLaw/Root/Path.lean'
    st = open(N.P(path), encoding='utf-8').read()
    st = st[st.index('theorem RootI :'):]
    st = st[:st.index(':=')]
    groups = []
    for line in st.split('\n'):
        m = re.match(r'\s*-- (.+)$', line)
        if m:
            groups.append((m.group(1), []))
            continue
        if groups:
            groups[-1][1].extend(re.findall(r'type_of% \(@?([\w.]+?)(?:\.\{0\})?\)', line))
    files = [f for f in glob.glob(N.P('Vendor', 'Whole', '**', '*.lean'), recursive=True) if '/Axioms/' not in f and any(k in f for k in ('GravityLaw', '/Dec25/', '/Dec26/'))]
    texts = {f: open(f, encoding='utf-8').read() for f in files}
    out, total = [], 0
    for g, names in groups:
        chips = []
        for n in names:
            short, pre = n.split('.')[-1], n.split('.')[:-1]
            hits = [(f, t[:m.start()].count('\n') + 1) for f, t in texts.items() for m in re.finditer(r'^(?:protected )?(?:theorem|lemma) ' + re.escape(short) + r'[\s({\[:]', t, re.M)]
            if len(hits) > 1 and pre:
                hits = [h for h in hits if all(q in h[0] for q in pre)] or hits
            if len(hits) != 1:
                sys.exit(f'hartnoll: RootI clause {n} found {len(hits)} times')
            f, line = hits[0]
            chips.append(f'<a href="../../{os.path.relpath(f, N.ROOT)}#L{line}" title="{html.escape(n)}">{html.escape(short)}</a>')
        total += len(names)
        out.append(f'<div class="g"><b>{html.escape(g)} ({len(names)})</b>{"".join(chips)}</div>')
    if total != 45:
        sys.exit(f'hartnoll: RootI has {total} clauses, the page says 45')
    return ''.join(out)


def maass():
    import json
    d = json.load(open(N.P('scripts', 'data', 'lmfdb_maass_level1_odd.json'), encoding='utf-8'))
    forms = [{'label': f['label'], 'r': float(f['r']), 'rs': f['r'][:12], 'a': f['a']} for f in d['forms']]
    if any(len(f['a']) != 100 or f['a'][0] != 1.0 for f in forms):
        sys.exit('hartnoll: the LMFDB data is not 100 coefficients with a(1) = 1')
    return forms


def main():
    need(TB, 'def table : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ 1 < p.1 ^ 2 + p.2 ^ 2}')
    need(FE, 'noncomputable def attractor (A q : ℝ) : ℂ := ⟨A / 2, √(4 * q - A ^ 2) / 2⟩')
    need(FB, 'noncomputable def pt (lam κ r : ℝ) : ℂ := attractor (3 * κ / lam) (r / lam)')
    need(SS, 'def turning (lam κ r A : K) : K := lam * A ^ 2 - 3 * κ * A + r')
    need(HT, 'noncomputable def cay (s : ℂ) : ℂ := s / (1 - s)')
    need(PA, 'noncomputable def witten (q ρ θ : ℝ) : ℝ := 1 - 2 * √q * cos θ * ρ + q * ρ ^ 2', 'noncomputable def insideForm (q ρ : ℝ) : ℝ := -((q - 1) / 2) * Real.log (1 - ρ ^ 2)',
         'Real.log (q * ρ ^ 2) - ((q - 1) / 2) * Real.log (1 - 1 / (q ^ 2 * ρ ^ 2))')
    need(HA, 'noncomputable def haar (θ : ℝ) : ℝ := 2 / π * sin θ ^ 2', 'noncomputable def letter (r θ : ℝ) : ℝ := 1 - 2 * r * cos (2 * θ) + r ^ 2',
         'noncomputable def law (r θ : ℝ) : ℝ := haar θ * (1 + r) / letter r θ', 'noncomputable def plancherel (q θ : ℝ) : ℝ := law q⁻¹ θ')
    code = {'__TURN__': N.block(SS, 'def turning'), '__ATTR__': N.block(FE, 'noncomputable def attractor'), '__PT__': N.block(FB, 'noncomputable def pt'),
            '__CAY__': N.block(HT, 'noncomputable def cay'), '__WIT__': N.block(PA, 'noncomputable def witten'), '__PLAN__': N.block(HA, 'noncomputable def plancherel'),
            '__IN__': N.block(PA, 'noncomputable def insideForm'), '__OUT__': N.block(PA, 'noncomputable def outsideForm')}
    import json
    forms = maass()
    opts = ''.join(f'<option value="{i}">{f["label"]}, r = {f["rs"][:7]}</option>' for i, f in enumerate(forms))
    body = BODY.replace('__WOPTS__', opts).replace('__ROOTMAP__', rootmap())
    script = SCRIPT.replace('__MAASS__', json.dumps([{'label': f['label'], 'r': f['r'], 'rs': f['rs'], 'a': f['a']} for f in forms]))
    N.build('hartnoll', 'Hartnoll–Yang and Turok', CITED, body, script, [('bil-s', 'The billiard'), ('wave-s', 'The waves'), ('two-s', 'Two, three, five'), ('tur-s', "Turok's universe"), ('gas-s', 'The primon gas'),
            ('rec-s', 'Recent papers'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
