#!/usr/bin/env python3
"""scripts/chainview.py — write dag/viewer/chain.html: Tom's derivation chain (docs/DERIVATION_CHAIN_CLEAN.md, January 2026) and what of it is a
theorem in Lean.

Tom 2026-12-30: "get it into lean and see how it oconnects", "we have it for all level", "All five", and "what ever should be mined shuldn't we be
putting theses rresulting into a viewer or a page". The Lean is Vendor/Whole/Dec30/OpenEnd/ (joins 478, 486, 494, 500, 501, 506, 518) and
Vendor/Whole/Dec30/MassRule/; the chain's statements that the tree had already proved are cited where they are.

Drawn in the browser: the ten shell phases 2cos(kπ/5) and the two rings of five whose eigenvalues they are, the eigenvalues computed again by Jacobi's
method; the network at 167 (built from Φ₂ by scripts/ssnetworks.py), its fifteen notes, and for any note the winding of its Ihara factor round
|u| = 2^(−σ), counted from the roots and again as a contour integral. The frame, the reading of the Lean and the axiom check are scripts/notepage.py;
`--axioms` rewrites dag/viewer/chain.axioms.out. Run from the repo root with /usr/bin/python3 (standard library only)."""
import json
import notepage as N, ssnetworks

O, MR = 'Dec30/OpenEnd/', 'Dec30/MassRule/'
CITED = [
    (O + 'Echo', ['echo', 'echo_unit', 'closed_mirror', 'echo_ihara', 'photon_bound', 'dark_mode']),
    (O + 'Rounds', ['rounds_are_paths', 'closed_rounds']),
    (O + 'Ray', ['ray_echo', 'ray_zeta', 'ray_half', 'ray_unit', 'two_echoes']),
    (O + 'RayLight', ['serre_law_of_rays', 'photon_is_vacuum_bound_state']),
    (O + 'At167', ['golden_dark', 'opened_167']),
    (O + 'EveryLevel', ['rounds_are_rungs', 'open_end_every_level']),
    (O + 'Shells', ['phase_rounds', 'phase_values', 'off_phase', 'rounds_log', 'shells_golden']),
    (O + 'ShellJoins', ['ihPow_eq_lucasV', 'lucas_loops', 'golden167_loops', 'serre_shell_mean']),
    (O + 'SerreExchange', ['shells_averaged']),
    (O + 'Resonances167', ['open_green', 'secular', 'green_taylor', 'echo_green', 'weight_eq', 'leaking167', 'cusp_ramanujan']),
    (O + 'Pentagon', ['rim_det', 'phase_on_rim', 'plain_spectrum', 'twisted_spectrum', 'golden_planes', 'P_det', 'to167_hop', 'to167_photon',
                      'mobius_eq', 'mobius_hops', 'tetra_gap', 'lap_det', 'breathing_modes']),
    (O + 'Winding', ['wind_root', 'ssh_winding', 'wind_two_roots', 'ihara_winding_sigma', 'winding_duality', 'halfway', 'ramanujan_iff_no_halfway',
                     'cusp_winding', 'photon_walls', 'edge_root', 'zero_mode_eq', 'edge_summable_iff', 'bulk_edge']),
    (O + 'FractalInvariance', ['cof_spec', 'fractal_invariance', 'cof_sum', 'cof_values', 'orbit', 'order_68', 'modulus']),
    (O + 'GoldenAngle', ['fib_div_phi_sq', 'golden_angle', 'golden_angle_sub', 'golden_angle_floor']),
    (O + 'WindingFamily', ['mass_hop', 'eigen_sq_le', 'vacuum_walls', 'mode_walls']),
    (O + 'WindingEveryLevel', ['every_level_walls']),
    (O + 'ResonanceLocation', ['null_quadratic', 'resonance_outside', 'resonance_left_of_line', 'resonance_167']),
    (O + 'ResonanceEveryLevel', ['symm_herm', 'family_diag', 'family_secular', 'family_resonance', 'every_level_resonances']),
    (O + 'CuspForms', ['dark_stays', 'dark_on_line', 'every_level_cusp_forms']),
    (O + 'ArithmeticEcho', ['echo_mirror', 'modular_resonance', 'number_field_resonance']),
    (O + 'OneSide', ['one_side']),
    (O + 'LeakRate', ['leak_rate', 'family_leak_rate', 'every_level_leak_rate']),
    (MR + 'MassRule', ['mass_rule', 'light_iff', 'energy_momentum']),
    (MR + 'TurnCost', ['pair_is_dirac', 'mass_of_phase', 'fair_turns_no_mass']),
    (MR + 'TurnHand', ['crystal_no_mass', 'every_turn', 'mass_is_rate']),
    ('Dec24/EisensteinTorus/RhoLattice', ['hasSum_lattice']),
    ('Dec26/TwinNode/PentagonQuasi', ['tet_never_closes', 'tet_irrational', 'gap_irrational']),
    ('Dec25/AbcStacking/TwistedNode', ['gap', 'sky_nodes', 'two_skies']),
    ('Dec26/TwinNode/TwinNode', ['twelve_pentagons'])]

BODY = N.STORY + r'''
<section class="story" id="chain">
  <h2>The chain and the tree</h2>
  <p>In January 2026 Tom wrote the derivation chain, <span class="mono">docs/DERIVATION_CHAIN_CLEAN.md</span>: 36,514 lines that start from equilateral triangles and stacked layers and run through light, mass, the shells of the fine-structure constant, scattering, and the Riemann zeros. Most of the mathematics in this tree grew out of it. This page sets its statements beside the Lean that now proves them, and says plainly which of them are theorems, which were already theorems elsewhere in the tree, and which are readings.</p>
  <p class="not"><b>Proved in Lean</b>, every theorem on the standard axioms: the echo of an open network and the closed rounds it is made of, on any finite network, on Serre's ray and at every prime level; the chain's shells as closed rounds and their sum as one logarithm, averaged over Serre's law; the leaking resonances at 167 as the roots of one secular equation; the pentagon and its Möbius ring; mass as the turning between coloured steps; the winding of a local factor. <b>Readings, not proved:</b> that these networks are physical space, that the shells give α (the derivation from the network is <a href="runaway.html">chapter 6’s</a>), and every step from them to the zeros of ζ.</p>
</section>

<section class="story" id="echo">
  <h2>An open network echoes its closed rounds</h2>
  <p>Open a network at one cell and send a wave in. What comes back is the echo S = −D(z⁻¹)/D(z), where D is the determinant of the opened network ({{echo}}); for a real network it has size one on the unit circle ({{echo_unit}}). In the Ihara variable the opened determinant is the closed one at the mirror point ({{closed_mirror}}, {{echo_ihara}}), and the closed determinant counts the closed rounds, the paths that come back without turning round ({{rounds_are_paths}}, {{closed_rounds}}). The photon cannot leave a bound network ({{photon_bound}}), and a mode that vanishes at the opened cell is dark ({{dark_mode}}).</p>
  <p>On Serre's ray, the tree over a function field, the same echo is ξ(2s − 1)/ξ(2s) of that field ({{ray_echo}}, {{ray_zeta}}), of size one on Re s = ½ ({{ray_half}}, {{ray_unit}}); it is the echo of the modular surface with ζ replaced by its function-field twin ({{two_echoes}}). Tom's two rays carry Serre's law ({{serre_law_of_rays}}), and the photon is the vacuum's bound state ({{photon_is_vacuum_bound_state}}). At 167 the golden pair is dark at a flip-fixed cell and never leaks ({{golden_dark}}, {{opened_167}}). At every prime level the closed rounds are the rungs of the exponent ladder ({{rounds_are_rungs}}, {{open_end_every_level}}).</p>
</section>

<section class="story" id="shells">
  <h2>The shells are closed rounds</h2>
  <p>The chain's shell phase 2cos(kπ/5) is the golden step's closed round of length k: Ihara's weight at λ = φ, q = 1 ({{phase_rounds}}, {{phase_values}}), which is Tom's Lucas sequence ({{ihPow_eq_lucasV}}). The chain's own coefficients do not follow that phase law ({{off_phase}}). Summed over every length, the rounds are one logarithm, Σ ihPow(q, λ, m) uᵐ/m = −log(1 − λu + qu²) ({{rounds_log}}); with u = 1/12 the golden shells give −log((145 − 12φ)/144) ({{shells_golden}}), the Lucas shells −log(1 − u − u²) ({{lucas_loops}}), and at 167 the golden pair a rational factor of the network's determinant ({{golden167_loops}}). Averaged over Serre's law, the shells give Ihara's factor of a regular graph, ((q − 1)/2) log(1 − u²) ({{serre_shell_mean}}), and the whole sum averages to the same, by dominated convergence ({{shells_averaged}}). These shells do not give α. It is derived from the network at 167, 1/α = 137.0359991494…: <a href="runaway.html">chapter 6</a>.</p>
</section>

<section class="story" id="leak">
  <h2>Leaking at 167</h2>
  <p>Opening a cell multiplies the closed determinant by 1 + (u − qu²)G<sub>c</sub>(u), where G<sub>c</sub> is the network's Green function at that cell ({{open_green}}, {{secular}}); its Taylor coefficients are the Hecke operators' diagonal entries there ({{green_taylor}}), and the echo is its ratio at the two mirror points ({{echo_green}}). At 167, G<sub>c</sub> is the Stieltjes transform of a probability measure with weight U<sub>ci</sub>² on mode i ({{weight_eq}}), every pole but the photon's on Ramanujan's range ({{cusp_ramanujan}}, {{leaking167}}).</p>
  <p>Where those resonances lie follows from the opened matrix read on its own null vector ψ: its weight N, its weight M at the opened cell and ⟨ψ, Bψ⟩ satisfy a real quadratic in u ({{null_quadratic}}), so a non-real resonance has q|u|²(N − M) = N. It lies on or outside the critical circle, on it exactly when its mode is dark at the cell ({{resonance_outside}}); in u = q<sup>−s</sup>, Re s ≤ ½ ({{resonance_left_of_line}}), at every cell of the 167 network ({{resonance_167}}). Opening a cell pushes every mode that touches it off the critical line, always to the same side, each to its own radius; the golden pair, dark at a flip-fixed cell, stays on the line.</p>
  <p>None of this is special to 167. For every half-step family the balance of the masses makes the symmetrised step Hermitian ({{symm_herm}}), so the spectral theorem diagonalises the step with nonnegative weights at each cell ({{family_diag}}): opened at any cell, the resonances are the roots of one secular equation with a probability measure of weights ({{family_secular}}), and every non-real one has Re s ≤ ½ ({{family_resonance}}). With the tree's supersingular Hecke family this holds at every prime level p and every ℓ ≠ p ({{every_level_resonances}}).</p>
</section>

<section class="story" id="side">
  <h2>Every echo leaks to one side</h2>
  <p>A network opened at one cell, with an end attached there, is the graph form of a surface with one cusp, and its echo is the scattering matrix. A mode with no weight at the cell has no constant term at the cusp: it is a cusp form. It keeps its roots when the cell is opened ({{dark_stays}}), on the critical circle for a Ramanujan mode ({{dark_on_line}}), and at every prime level the resonances on the critical line are exactly these ({{every_level_cusp_forms}}). Everything else leaks to Re s &lt; ½, each mode to its own depth.</p>
  <p>The modular surface has one cusp too. Its echo Λ(2s − 1)/Λ(2s) is lossless across the line ({{echo_mirror}}), and every resonance of it in the strip lies on Re s = ¼, by the Riemann hypothesis ({{modular_resonance}}); for every number field the same, by OpenAI's theorem ({{number_field_resonance}}). Together ({{one_side}}): every echo leaks to the same side of the critical line, the finite networks to many depths, the arithmetic echoes to one. One depth for every resonance is the Riemann hypothesis read on the cusp.</p>
  <p>How fast each mode leaks is set by one number, the fraction f of its null vector's weight that sits at the opened cell: ½ − Re s = −log(1 − f)/(2 log q) ({{leak_rate}}), for every half-step family ({{family_leak_rate}}) and at every prime level p and every ℓ ≠ p ({{every_level_leak_rate}}). In the time log x a resonance goes as x<sup>s − ½</sup> against the line, so this is its rate of decay: f/(2 log q) to first order, Fermi's golden rule, and exact here. A cusp form, f = 0, does not decay. The arithmetic echoes decay every mode at the one rate ¼, which in the network's terms is f = 1 − q<sup>−1/2</sup> for every mode.</p>
</section>

<section class="story" id="pent">
  <h2>The pentagon and its Möbius ring</h2>
  <p>§3.0.9 of the chain couples five sites in a ring and finds the eigenvalues 2, φ − 1 and −φ; later it says a defect needs two turns, 720°, "like a Möbius strip". Put a seam ε in the ring: the hop across one edge is ε. For ε = ±1 the characteristic polynomial is the fifth closed round of the step less twice the seam, ihPow(1, x, 5) − 2ε ({{rim_det}}). So the shell phase 2cos(kπ/5) is an eigenvalue of the ring whose seam is (−1)ᵏ ({{phase_on_rim}}): the even shells live on the ring, with eigenvalues 2, φ − 1, −φ ({{plain_spectrum}}), and the odd shells on the Möbius ring, with −2, φ, 1 − φ ({{twisted_spectrum}}). The odd shells close only after two turns.</p>
  <p>The ring is the photon and two copies of the golden block of the network at 167 ({{golden_planes}}, {{P_det}}), and a map into that network carries the ring's hop to the network's and kills the photon ({{to167_hop}}, {{to167_photon}}): Tom's pentagon is a local copy of the 167 golden pair. On an odd ring the twist is the sign of the hop ({{mobius_eq}}), and on its golden plane the Möbius ring is the Fibonacci matrix, so n + 1 hops are F<sub>n</sub>, F<sub>n+1</sub>, F<sub>n+2</sub> ({{mobius_hops}}), growing as φⁿ. That is a statement about hops; the chain's masses m<sub>n</sub> = m<sub>e</sub>φⁿ are not proved. Five regular tetrahedra round an edge leave a gap because 2cos of their angle, 2/3, exceeds the pentagon phase φ − 1 ({{tetra_gap}}). The chain's breathing modes are the ring's Laplacian, 2 less each eigenvalue: 0, 3 − φ and 2 + φ ({{lap_det}}, {{breathing_modes}}).</p>
</section>
<div class="fig two"><div class="chart"><h4>The ten shell phases</h4><div class="cap">The points e<sup>ikπ/5</sup>; their shadows on the line are 2cos(kπ/5). Blue: even k, eigenvalues of the ring. Orange: odd k, of the Möbius ring</div><div id="c-ring"></div><div class="controls" style="margin:8px 0 0"><label>shell k = <b id="kv"></b> <input id="kk" type="range" min="0" max="9" value="2" aria-label="the shell"></label></div></div>
<div><div class="chart"><h4>The ring with seam ε, and its eigenvalues</h4><div class="cap">Computed here by Jacobi's method. Dashed edge: the seam. Dots: the eigenvalues; rings: the shell phases of that parity</div><div id="c-rspec"></div><div class="controls" style="margin:8px 0 0"><button class="btn sm on" id="s1">ε = +1, the ring</button> <button class="btn sm" id="s2">ε = −1, the Möbius ring</button></div></div><div class="card" style="margin-top:12px"><div class="kv" id="rkv"></div></div></div></div>

<section class="story" id="mass">
  <h2>Mass is between the steps</h2>
  <p>The chain says mass is trapped light, with time along [111] and three coloured steps, red, green and blue, along the face diagonals. In the crystal each step is light-like, and a path's squared mass is 4 for every pair of its steps of different colours ({{mass_rule}}); a path is light-like exactly when all its steps have one colour ({{light_iff}}), and squared mass is energy squared less momentum squared ({{energy_momentum}}). Give every turn a weight and sum over all paths: two colour waves obey Dirac's equation with mass √3 Im μ ({{pair_is_dirac}}), set by the phase of one round red, green, blue ({{mass_of_phase}}). If turning either way costs the same there is no mass ({{fair_turns_no_mass}}), and the crystal's own symmetry is fair ({{crystal_no_mass}}). What gives the turn its hand is a rotation about the time axis ({{every_turn}}), and the mass is its rate ({{mass_is_rate}}).</p>
</section>

<section class="story" id="wind">
  <h2>The winding: an integer that cannot stop halfway</h2>
  <p>§17.3 of the chain takes the loop h(k) = σ + (1 − σ)e<sup>−ik</sup>: it winds once for σ &lt; ½ and not at all for σ &gt; ½ ({{ssh_winding}}, as a contour integral, {{wind_root}}). Tom's later paper takes the same count for the local factor of a Hecke mode, 1 − λu + qu², round the circle |u| = q<sup>−σ</sup>. The winding is the number of its roots inside ({{wind_two_roots}}). For a mode on Ramanujan's range, λ² ≤ 4q, both roots lie on |u| = 1/√q, so the winding is 2 below σ = ½ and 0 above ({{ihara_winding_sigma}}), with ν(σ) + ν(1 − σ) = 2 ({{winding_duality}}). Past the bound the roots are real and of different sizes, and on the critical circle the winding is 1 ({{halfway}}). So a mode is Ramanujan exactly when its winding never stops at 1 ({{ramanujan_iff_no_halfway}}). At 167 every cusp mode jumps at σ = ½ ({{cusp_winding}}), and the photon, λ = 3, has its walls at σ = 0 and σ = 1 ({{photon_walls}}).</p>
  <p>The same holds at every prime level. For a half-step family, Ward's q + 1 and Eichler's balance make the step self-adjoint for the masses ({{mass_hop}}), so the tree's quadratic-form Ramanujan bound gives λ² ≤ 4q for every eigenvalue but the vacuum's ({{eigen_sq_le}}); the vacuum's factor (1 − u)(1 − qu) has its walls at σ = 0 and 1 ({{vacuum_walls}}), and every mode of the family has its walls at 0, ½ or 1 ({{mode_walls}}). With the tree's Ramanujan bound for the supersingular Hecke family at every prime level and every ℓ ≠ p, this is unconditional ({{every_level_walls}}).</p>
  <p>The chain's edge states hold for its own toy exactly. On the half-infinite chain every state of zero energy is one state, the bulk loop's root raised to the site ({{edge_root}}, {{zero_mode_eq}}); it is normalisable exactly when σ &lt; ½ ({{edge_summable_iff}}), so an edge state exists exactly when the bulk winds once ({{bulk_edge}}).</p>
  <p>This is a statement about each local factor, Ramanujan's bound prime by prime. No map takes ζ to the loop, and the zeros of ζ do not follow from it.</p>
</section>
<div class="fig"><div class="controls"><label>λ = <b id="lv"></b> <input id="ll" type="range" min="-340" max="340" value="62" style="width:220px" aria-label="the eigenvalue"></label> <label>σ = <b id="gv"></b> <input id="gg" type="range" min="-50" max="150" value="30" style="width:220px" aria-label="sigma"></label> <span id="lb"></span></div>
<div class="two"><div class="chart"><h4>The roots of 1 − λu + 2u² and the circle |u| = 2<sup>−σ</sup></h4><div class="cap">Orange: a root inside the circle. Dashed: the critical circle 1/√2</div><div id="c-u"></div></div>
<div><div class="chart"><h4>The winding as σ runs</h4><div class="cap">The number of roots inside |u| = 2<sup>−σ</sup>; the dot is the present σ</div><div id="c-step"></div></div><div class="card" style="margin-top:12px"><div class="kv" id="wkv"></div></div></div></div></div>

<section class="story" id="scale">
  <h2>144 and 137</h2>
  <p>The chain's fractal invariance, 144ⁿ ≡ 7ⁿ (mod 137), is the one fact 144 − 7 = 137. Take its recurrence c<sub>n+1</sub> = 144c<sub>n</sub> + 7ⁿ as the definition: then 137c<sub>n</sub> + 7ⁿ = 144ⁿ ({{cof_spec}}, {{fractal_invariance}}), and each cofactor is the sum of all products of n − 1 factors 144 and 7 ({{cof_sum}}): 1, 151, 21793 = 19 · 31 · 37, 3138535 ({{cof_values}}). Read modulo 137, the scale 144 has order 68 and reaches −1 at 34 ({{orbit}}, {{order_68}}): the orbit comes back reversed after half its period. The modulus is the square Fibonacci number less 7: 144 = F(12) is the only square past 1 among them ({{modulus}}). That 137 is α⁻¹ is a reading.</p>
  <p>The chain reads the golden angle 360°/φ² = 137.5077…° as α⁻¹ + ½. It is exactly (5/2)(F₁₀ + φ⁻¹²) ({{golden_angle}}), because F(n + 2)/φ² = F(n) + ψⁿ⁺² ({{fib_div_phi_sq}}) and 360 = (5/2)F₁₂: its 137.5 is 360 · 55/144, the remainder (5/2)φ⁻¹² = 0.0077640… is the error of that Fibonacci convergent ({{golden_angle_sub}}), and its floor is 137 = F₁₂ − 7, the same modulus ({{golden_angle_floor}}). Against the measured α⁻¹ = 137.035999177 it misses α⁻¹ + ½ by 0.028; this reading of α is not the derivation, which is <a href="runaway.html">chapter 6’s</a>.</p>
</section>

<section class="story" id="had">
  <h2>Already in the tree</h2>
  <p>Three of the statements the chain lists as proven theorems were proved in this tree before they were read off it. The hexagonal lattice's zeta function, Σ<sub>(m,n)≠0</sub>(m² + mn + n²)<sup>−s</sup> = 6ζ(s)L(s, χ<sub>−3</sub>) ({{hasSum_lattice}}). Dehn and Niven: no number of regular tetrahedra round an edge makes a whole number of turns ({{tet_never_closes}}), the tetrahedral angle over 2π is irrational ({{tet_irrational}}), and so is the gap of the five ({{gap_irrational}}); five leave a gap and six do not fit ({{gap}}). The closure of §1.3.3: on a closed sky of triangles the sixths missing at the nodes add up to 12 ({{sky_nodes}}), so a sky of five- and six-fold nodes has exactly twelve of five ({{two_skies}}), and a ball of pentagons and hexagons exactly twelve pentagons ({{twelve_pentagons}}).</p>
</section>

<section class="story" id="open-s">
  <h2>What is proved, and what is reading</h2>
  <p class="not"><b>Proved</b> in Lean: every theorem named on this page, on the standard axioms only.</p>
  <p class="not"><b>Computed</b> in this page: the eigenvalues of the two rings, the network at 167 and its notes, the roots of each note's local factor and its winding, counted and integrated.</p>
  <p class="not"><b>Readings.</b> That the networks are physical space and their modes particles; the photon's weight as the mass share; the chain's mass ladder φⁿ; the chain’s own values of α; the spin-½ reading of the Möbius ring.</p>
  <p class="not"><b>Not so.</b> The chain's own shell coefficients break its phase law ({{off_phase}}); its gap of the five tetrahedra, 7π/72, is 17.5°, while the gap is 7.356°; and its steps from these toys to the zeros of ζ do not follow (the tree's reading, <span class="mono">intake/raw/plans_2026-11-21/drh_challenge/DERIVATION_READING.md</span>).</p>
  <p class="not"><b>Open.</b> The real resonances of an opened network, which the null-vector argument does not place; several open cells at once.</p>
  <details class="card"><summary>The two definitions behind the pentagon and the winding</summary><pre class="lean">__RIM__</pre><pre class="lean">__WIND__</pre><pre class="lean">__IH__</pre></details>
  <details class="card"><summary>The theorems on this page</summary><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + N.NET_JS + r'''
const NET = __NET__, PHI = (1 + Math.sqrt(5)) / 2, R2 = Math.SQRT2, Q = 2;
const ih5 = x => x ** 5 - 5 * x ** 3 + 5 * x;   // ihPow 1 x 5
const rim = e => [[0, 1, 0, 0, e], [1, 0, 1, 0, 0], [0, 1, 0, 1, 0], [0, 0, 1, 0, 1], [e, 0, 0, 1, 0]];

// ---- the ten phases and the two rings
let K = 2, SEAM = 1;
function drawRing(){
  $('kv').textContent = K; $('kk').value = K;
  const W = 440, H = 300, cx = 220, cy = 140, R = 110; let s = `<line x1="40" x2="${W - 40}" y1="${cy}" y2="${cy}" stroke="var(--line)"/><circle cx="${cx}" cy="${cy}" r="${R}" fill="none" stroke="var(--line)"/>`;
  for (let k = 0; k < 10; k++){ const a = k * Math.PI / 5, x = cx + R * Math.cos(a), y = cy - R * Math.sin(a), col = k % 2 ? 'var(--s2)' : 'var(--s1)', on = k === K;
    s += `<line x1="${x.toFixed(1)}" y1="${y.toFixed(1)}" x2="${x.toFixed(1)}" y2="${cy}" stroke="${col}" stroke-opacity="${on ? .9 : .25}" stroke-dasharray="3 3"/><circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="${on ? 8 : 5.5}" fill="${col}" fill-opacity="${on ? 1 : .7}"/>`;
    s += txt(cx + (R + 16) * Math.cos(a), cy - (R + 16) * Math.sin(a) + 4, k, 'text-anchor="middle"'); }
  const v = 2 * Math.cos(K * Math.PI / 5); s += txt(cx + R * v / 2, cy + 22, '2cos(' + K + 'π/5) = ' + num(v, 4), 'text-anchor="middle" fill="var(--ink)"');
  svg('c-ring', W, H, 'the ten shell phases on the circle and their shadows', s);
  if ((K % 2 ? -1 : 1) !== SEAM){ SEAM = K % 2 ? -1 : 1; }
  drawRim(); }
function drawRim(){
  $('s1').classList.toggle('on', SEAM === 1); $('s2').classList.toggle('on', SEAM === -1);
  const E = jacobi(rim(SEAM)).vals, W = 440, H = 230, cx = 110, cy = 100, r = 70; let s = '';
  const P = [0, 1, 2, 3, 4].map(i => [cx + r * Math.sin(2 * Math.PI * i / 5), cy - r * Math.cos(2 * Math.PI * i / 5)]);
  for (let i = 0; i < 5; i++){ const j = (i + 1) % 5, seam = i === 4; s += `<line x1="${P[i][0].toFixed(1)}" y1="${P[i][1].toFixed(1)}" x2="${P[j][0].toFixed(1)}" y2="${P[j][1].toFixed(1)}" stroke="${seam && SEAM < 0 ? 'var(--s2)' : 'var(--muted)'}" stroke-width="2" ${seam && SEAM < 0 ? 'stroke-dasharray="6 4"' : ''}/>`; }
  P.forEach(([x, y], i) => { s += `<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="8" fill="var(--panel)" stroke="var(--ink)"/>` + txt(x, y + 4, i, 'text-anchor="middle"'); });
  const X = v => 230 + (v + 2.2) / 4.4 * 190, ph = []; for (let k = 0; k < 10; k++) if ((k % 2 ? -1 : 1) === SEAM) ph.push(2 * Math.cos(k * Math.PI / 5));
  s += `<line x1="${X(-2.2)}" x2="${X(2.2)}" y1="${cy}" y2="${cy}" stroke="var(--line)"/>`;
  for (const t of [-2, -1, 0, 1, 2]) s += txt(X(t), cy + 40, num(t), 'text-anchor="middle"');
  const seen = {}; E.forEach(e => { const key = e.toFixed(6); seen[key] = (seen[key] || 0) + 1; s += `<circle cx="${X(e).toFixed(1)}" cy="${cy - 14 * (seen[key] - 1)}" r="6" fill="${SEAM > 0 ? 'var(--s1)' : 'var(--s2)'}"/>`; });
  ph.forEach(p => { s += `<circle cx="${X(p).toFixed(1)}" cy="${cy + 16}" r="7" fill="none" stroke="var(--ink)"/>`; });
  svg('c-rspec', W, H, 'the ring of five with its seam and its eigenvalues', s);
  const ok = E.every(e => Math.abs(ih5(e) - 2 * SEAM) < 1e-9) && ph.every(p => E.some(e => Math.abs(e - p) < 1e-9));
  $('c-rspec').dataset.ok = ok;
  kv('rkv', [['seam ε', SEAM > 0 ? '+1, the ring' : '−1, the Möbius ring'], ['eigenvalues', E.map(e => num(e, 4)).join(', ')], ['ihPow(1, λ, 5) at each', E.map(e => num(ih5(e), 6)).join(', ')],
    ['characteristic polynomial', SEAM > 0 ? '(x − 2)(x² + x − 1)²' : '(x + 2)(x² − x − 1)²'], ['golden pair', SEAM > 0 ? 'φ − 1 = ' + num(PHI - 1, 4) + ', −φ = ' + num(-PHI, 4) + ': the 167 golden block' : 'φ = ' + num(PHI, 4) + ', 1 − φ = ' + num(1 - PHI, 4) + ': the Fibonacci matrix'], ['check', ok ? 'every eigenvalue is a shell phase of this parity' : 'mismatch']]); }
$('kk').addEventListener('input', () => { K = +$('kk').value; drawRing(); });
$('s1').addEventListener('click', () => { SEAM = 1; if (K % 2) K = 2; drawRing(); });
$('s2').addEventListener('click', () => { SEAM = -1; if (!(K % 2)) K = 1; drawRing(); });
drawRing();

// ---- the winding of a local factor at 167
const SP = spectrum(NET), NOTES = SP.map(e => e.lam);
const roots = l => { const d = l * l - 4 * Q; return d >= 0 ? [[(l + Math.sqrt(d)) / (2 * Q), 0], [(l - Math.sqrt(d)) / (2 * Q), 0]] : [[l / (2 * Q), Math.sqrt(-d) / (2 * Q)], [l / (2 * Q), -Math.sqrt(-d) / (2 * Q)]]; };
function windInt(l, r){ const n = 4000; let s = 0;   // (2πi)⁻¹ ∮ P'/P dz with z = r e^{it}: the mean of Re(z P'(z)/P(z))
  for (let k = 0; k < n; k++){ const t = 2 * Math.PI * (k + .5) / n, zr = r * Math.cos(t), zi = r * Math.sin(t), pr = Q * (zr * zr - zi * zi) - l * zr + 1, pi = 2 * Q * zr * zi - l * zi, dr = 2 * Q * zr - l, di = 2 * Q * zi, den = pr * pr + pi * pi, fr = (dr * pr + di * pi) / den, fi = (di * pr - dr * pi) / den; s += fr * zr - fi * zi; }
  return s / n; }
let LAM = 0.62, SIG = 0.3;
function drawWind(){
  $('lv').textContent = num(LAM, 4); $('gv').textContent = num(SIG, 2); $('ll').value = Math.round(LAM * 100); $('gg').value = Math.round(SIG * 100);
  const rt = roots(LAM), rad = 2 ** -SIG, W = 440, H = 340, S = 150, cx = 220, cy = 170, X = x => cx + S * x, Y = y => cy - S * y;
  let s = `<line x1="10" x2="${W - 10}" y1="${cy}" y2="${cy}" stroke="var(--line)"/><line x1="${cx}" x2="${cx}" y1="10" y2="${H - 10}" stroke="var(--line)"/>`;
  s += `<circle cx="${cx}" cy="${cy}" r="${(S / R2).toFixed(1)}" fill="none" stroke="var(--muted)" stroke-dasharray="4 4"/><circle cx="${cx}" cy="${cy}" r="${(S * Math.min(rad, 2.2)).toFixed(1)}" fill="var(--s1)" fill-opacity=".08" stroke="var(--s1)" stroke-width="2"/>`;
  const inside = rt.filter(([x, y]) => Math.hypot(x, y) < rad).length;
  rt.forEach(([x, y]) => { const ins = Math.hypot(x, y) < rad; s += `<circle cx="${X(x).toFixed(1)}" cy="${Y(y).toFixed(1)}" r="6.5" fill="${ins ? 'var(--s2)' : 'var(--muted)'}"/>`; });
  s += txt(cx + S / R2 + 4, cy + 16, '1/√2') + txt(cx + 4, 20, 'Im u') + txt(W - 14, cy - 8, 'Re u', 'text-anchor="end"');
  svg('c-u', W, H, 'the roots of the local factor and the circle of radius 2 to the minus sigma', s);
  const sz = rt.map(([x, y]) => Math.hypot(x, y)), cnt = sg => sz.filter(m => m < 2 ** -sg).length, W2 = 440, H2 = 190, Xs = sg => 40 + (sg + .5) / 2 * (W2 - 60), Yw = w => 160 - w * 60;
  let t = `<line x1="${Xs(-.5)}" x2="${Xs(1.5)}" y1="${Yw(0)}" y2="${Yw(0)}" stroke="var(--line)"/>`;
  for (const g of [0, .5, 1]) t += `<line x1="${Xs(g)}" x2="${Xs(g)}" y1="20" y2="${Yw(0)}" stroke="var(--line)" stroke-dasharray="3 3"/>` + txt(Xs(g), Yw(0) + 18, g === .5 ? '½' : num(g), 'text-anchor="middle"');
  for (const w of [0, 1, 2]) t += txt(Xs(-.5) - 10, Yw(w) + 4, w, 'text-anchor="end"');
  const pts = []; for (let g = -.5; g <= 1.5 + 1e-9; g += .002) pts.push([g, cnt(g)]);
  t += `<path d="${line(pts, Xs, Yw)}" fill="none" stroke="var(--s1)" stroke-width="2.2"/><circle cx="${Xs(SIG).toFixed(1)}" cy="${Yw(cnt(SIG))}" r="6" fill="var(--s2)"/>`;
  svg('c-step', W2, H2, 'the winding as a function of sigma', t);
  const onRoot = sz.some(m => Math.abs(m - rad) < 1e-9), wi = onRoot ? NaN : windInt(LAM, rad), ram = LAM * LAM <= 4 * Q + 1e-12;
  const walls = [...new Set(sz.map(m => -Math.log2(m)).map(g => +g.toFixed(4)))].sort((a, b) => a - b);
  $('c-step').dataset.ok = (onRoot || Math.abs(wi - inside) < 1e-6) && SP.filter(e => e.lam < 3 - 1e-9).every(e => roots(e.lam).every(([x, y]) => Math.abs(Math.hypot(x, y) - 1 / R2) < 1e-9));
  kv('wkv', [['the mode', ram ? 'on Ramanujan’s range, λ² ≤ 8' : 'past the bound, λ² > 8'], ['roots', rt.map(([x, y]) => num(x, 4) + (y ? (y > 0 ? ' + ' : ' − ') + num(Math.abs(y), 4) + 'i' : '')).join(',  ')], ['their sizes', sz.map(m => num(m, 4)).join(', ')],
    ['the circle', '|u| = 2^(−σ) = ' + num(rad, 4)], ['winding, roots inside', onRoot ? 'the circle passes through a root' : inside], ['winding, contour integral', onRoot ? '—' : num(wi, 6)], ['the jumps', 'σ = ' + walls.map(g => num(g, 4)).join(' and ')]]); }
$('ll').addEventListener('input', () => { LAM = +$('ll').value / 100; drawWind(); });
$('gg').addEventListener('input', () => { SIG = +$('gg').value / 100; drawWind(); });
const cusp = NOTES.filter(l => l < 3 - 1e-9);
$('lb').innerHTML = [['photon 3', 3], ['past the bound 2.95', 2.95], ['cusp ' + num(cusp[0], 3), cusp[0]], ['cusp ' + num(cusp[cusp.length - 1], 3), cusp[cusp.length - 1]], ['−φ', -PHI], ['φ − 1', PHI - 1]].map(([t, v]) => `<button class="btn sm" data-l="${v}">${t}</button>`).join(' ');
$('lb').addEventListener('click', e => { if (e.target.dataset.l){ LAM = +e.target.dataset.l; drawWind(); } });
drawWind();
'''

if __name__ == '__main__':
    net = ssnetworks.checked(167)
    dump = lambda x: json.dumps(x, separators=(',', ':'))
    PENT, WIND = N.W + O + 'Pentagon.lean', N.W + O + 'Winding.lean'
    code = {'__RIM__': N.block(PENT, 'def rim'), '__WIND__': N.block(WIND, 'def wind'), '__IH__': N.block(WIND, 'def iharaLog')}
    N.build('chain', 'The derivation chain, in Lean', CITED, BODY, SCRIPT.replace('__NET__', dump({k: net[k] for k in ('B', 'w', 'fr')})),
            [('chain', 'The chain'), ('echo', 'Echoes'), ('shells', 'Shells'), ('leak', 'Leaking at 167'), ('side', 'One side'), ('pent', 'The pentagon'), ('mass', 'Mass'),
             ('wind', 'The winding'), ('scale', '144 and 137'), ('had', 'Already proved'), ('open-s', 'What is proved')], code)
