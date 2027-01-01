#!/usr/bin/env python3
"""scripts/thesis11view.py — write dag/viewer/thesis11.html: thesis chapter 11, quantum mechanics from the flip, told as one story.

Tom 2026-12-30: "read chapter 11 of the thesis final", "explain the physics in the math", "you want to update the viewer maybe make a page chapter 11 thesis".
The chapter is private; the reading of it with its Lean is
dag/plans/2026-12-30_thesis_ch11_math.md, and the joins are 425 (the measurement is Frobenius), 434 (one power of 2 up is the Galois swap, the uncertainty
principle) and 437 (the half-boost threshold).

Everything drawn is computed in the browser: the network at 167 (built from Φ₂ by scripts/ssnetworks.py) with its even and odd notes under Frobenius, the
golden qubit's expectations, Hecke's recursion at 2 on the golden note, and the free energy of the hole of AdS₅ at the rung's temperature. The frame, the
reading of the Lean and the check of the axioms are scripts/notepage.py; `--axioms` rewrites dag/viewer/thesis11.axioms.out.
Run from the repo root with /usr/bin/python3 (standard library only)."""
import json
import notepage as N, ssnetworks

MF = 'Dec30/MeasurementFrobenius/'
CITED = [
    ('Nov16/TurokLetter/TurokLetter167', ['massForm167_symm']), ('Nov16/LightCone', ['re_half_iff_confined']),
    (MF + 'MeasurementFrobenius', ['Tp_sq_eq_one', 'readout_trivial_iff_monster', 'decoheres_iff_not_monster', 'decoheres_167', 'measurement_level_one']),
    (MF + 'Readout', ['readout_eq_proj', 'readout_eq_self_iff']), ('Dec24/OggTheorem/OggJoins', ['ogg']),
    ('Theorems/Thm_RH_Connect_BrandtGolden_frob_minus_space', ['frob_minus_space']), ('Theorems/Thm_RH_Connect_BrandtGolden_brandt_on_golden', ['brandt_on_golden']),
    (MF + 'GoldenBell', ['Z_anticomm_X', 'readout_of_minus', 'H_ker', 'chsh_golden']),
    (MF + 'Uncertainty', ['anticomm_uncertainty', 'uncertainty_sum', 'golden_circle', 'golden_energy_unbiased']),
    (MF + 'HeckeGalois', ['tower_goldenR', 'T4_eq_conj', 'T4_brandt', 'golden_resonance']), ('Dec13/BoostRotation/BoostRotation', ['heckePow_rotation']),
    ('Dec14/HorizonHecke/HorizonHecke', ['hecke_cosh', 'hecke_eq_ramanujan_iff', 'horizon_iff_root', 'hecke_one', 'hecke_exchange', 'hawkingPage_is_vacuum_boost']),
    ('Theorems/Thm_RH_Thesis_Ramanujan167_ihara_root_on_circle', ['ihara_root_on_circle']),
    ('Dec28/Hysteresis/DoubleWell', ['single_well', 'double_well', 'band_eq', 'window_is_strip', 'isLocalMin_iff', 'hasDerivAt_large', 'large_photon', 'latent']),
    ('Dec28/Hysteresis/Ladder', ['ladder_loop', 'cusp_one_well_167', 'photon_rung']), ('Dec30/ConfinedPeak/ConfinedPeak', ['moves']), ('Dec30/HotHole/HotHole', ['hot_hole_is_photon_speed', 'stefan_boltzmann']), ('Dec30/HotHole/SoundSpeed', ['sound_speed', 'soundSq_pos_iff_well', 'sound_speed_ads5']),
    ('Dec30/HalfBoost/HalfBoost', ['half_boost_threshold', 'half_boost_closed', 'threshold_s', 'twist_lt_iff', 'boost_boltzmann', 'at_threshold'])]

BODY = N.STORY + r'''
<section class="story" id="flip">
  <h2>The flip is the Hamiltonian</h2>
  <p class="lede"><b>New to this chapter? Read its story first: <a href="chapter11.html">What happens when you look?</a></b> This page follows more of the chapter.</p>
  <p>Take the elliptic curves in characteristic 167 that have no points of order 167. Up to isomorphism there are fifteen of them, the supersingular curves, and from each one three maps of degree 2 lead to others. Chapter 11 of the thesis reads the matrix that counts those maps as a Hamiltonian: a particle hops from curve to curve, three ways out of each.</p>
  <p>Every such map can be walked back: an isogeny has a dual, and going there and back is multiplication by 2. Counted with the weights of the curves, which are 2 at j = 1728 and 3 at j = 0, the matrix is therefore symmetric ({{massForm167_symm}}). So the evolution it generates is unitary, and the total probability is kept. Its notes, the eigenvalues, are waves that travel: each is λ = 2<sup>s</sup> + 2<sup>1−s</sup> with s on the line Re s = ½, apart from the light at λ = 3 ({{re_half_iff_confined}}). None of them is bound.</p>
</section>

<section class="story" id="measure">
  <h2>Measuring is forgetting which conjugate you are on</h2>
  <p>Frobenius, raising every coordinate to the power 167, moves the fifteen curves among themselves. Eleven stay where they are: they are defined over the field of 167 elements. Two pairs are exchanged. Applied twice, Frobenius gives back every curve, at every level prime to the characteristic ({{Tp_sq_eq_one}}).</p>
  <p>Chapter 11's measurement averages a state with its Frobenius image. That keeps the part that is even under the swap, keeps the part that is odd, and erases exactly the coherence between them ({{readout_eq_proj}}). A state survives untouched exactly when it commutes with the swap ({{readout_eq_self_iff}}). The collapse is not added to the hopping: it is the arithmetic of the curves.</p>
  <p>The odd part is empty exactly when Frobenius fixes every curve. Ogg proved that this happens for exactly fifteen primes ({{ogg}}), and they are the primes that divide the order of the Monster group. So measuring changes nothing exactly at the Monster's primes ({{readout_trivial_iff_monster}}, {{decoheres_iff_not_monster}}, {{measurement_level_one}}). 167 is not one of them ({{decoheres_167}}).</p>
</section>
<div class="fig two"><div class="chart"><h4>The fifteen curves at 167</h4><div class="cap">Orange: the two pairs that Frobenius exchanges. Grey: the eleven curves it fixes. A line for each map of degree 2</div><div id="c-net"></div></div>
<div><div class="chart"><h4>Their notes, even and odd</h4><div class="cap">Blue: even under Frobenius, the part measuring keeps whole. Orange: odd. The light is the note at 3</div><div id="c-spec"></div></div><div class="card" style="margin-top:12px"><div class="kv" id="nkv"></div></div></div></div>

<section class="story" id="qubit">
  <h2>The golden qubit</h2>
  <p>At 167 the odd part is two-dimensional. It is spanned by the differences of the exchanged pairs ({{frob_minus_space}}), and the hop acts on it by the golden block, a 2 × 2 matrix A with A² + A = 1 ({{brandt_on_golden}}). Its notes are 1/φ and −φ. The centred energy Z = (2A + 1)/√5 and the Galois swap X, which exchanges the two notes, anticommute ({{Z_anticomm_X}}): together they are a qubit. The whole qubit lies inside the odd outcome, so measuring leaves its inside alone ({{readout_of_minus}}).</p>
  <p>Two such qubits that pay for every mismatch in both channels, with energy 2 − Z⊗Z − X⊗X, have the Bell state as their only ground state ({{H_ker}}). In it the CHSH sum is 2√2, Tsirelson's bound ({{chsh_golden}}). In this reading, entanglement is what matching forces.</p>
  <p>The uncertainty principle is then a picture. Two observables that square to one and anticommute behave like two perpendicular unit vectors: (aZ + bX)² = a² + b². So the pair (⟨Z⟩, ⟨X⟩) of any state lies in the unit disc ({{anticomm_uncertainty}}), and ΔZ² + ΔX² ≥ 1 ({{uncertainty_sum}}). For the golden qubit every real state lies on the circle itself ({{golden_circle}}). The state of definite energy sits at ⟨X⟩ = 0 ({{golden_energy_unbiased}}): sharp in one direction, blind in the other.</p>
</section>
<div class="fig two"><div class="chart"><h4>Where a state of the golden qubit lies</h4><div class="cap">The point is (⟨Z⟩, ⟨X⟩). Turn the state and it runs round the circle; it never leaves it</div><div id="c-circ"></div><div class="controls" style="margin:8px 0 0"><label>state angle <input id="aa" type="range" min="-180" max="180" value="-32" aria-label="the angle of the state"></label> <button class="btn sm" id="aen">definite energy</button> <button class="btn sm" id="asw">swap it</button></div></div>
<div class="card"><div class="kv" id="ckv"></div></div></div>

<section class="story" id="up">
  <h2>One dimension up is the swap</h2>
  <p>The hops at 4, 8, 16, … are Hecke's recursion in the hop at 2: T<sub>2<sup>k+2</sup></sub> = T<sub>2</sub> T<sub>2<sup>k+1</sup></sub> − 2 T<sub>2<sup>k</sup></sub>. The odd plane carries all of them ({{tower_goldenR}}). Going up one power of 2 is conjugation by the swap: T<sub>4</sub> = X T<sub>2</sub> X ({{T4_eq_conj}}, and on the fifteen curves {{T4_brandt}}). It exchanges the two notes 1/φ and −φ.</p>
  <p>On the state of definite energy the whole tower is one angle θ, with 1/φ = 2√2 cos θ, read in every dimension of SU(2): T<sub>2<sup>k</sup></sub> acts as √2<sup>k</sup> χ<sub>k</sub>(θ), where χ<sub>k</sub> is the character of the representation of dimension k + 1 ({{golden_resonance}}, from {{heckePow_rotation}}). Tom reads quantum fluctuation as this resonance across dimensions. The theorem is the statement about the tower; the reading is his.</p>
</section>
<div class="fig two"><div class="chart"><h4>One angle in every dimension</h4><div class="cap">Bars: Hecke's recursion at 2 on the note 1/φ, divided by √2<sup>k</sup>. Dots: the SU(2) character χ<sub>k</sub>(θ). Dimension k + 1</div><div id="c-tow"></div></div>
<div class="chart"><h4>T<sub>2</sub> and T<sub>4</sub> on the qubit</h4><div class="cap">The step up exchanges the two notes</div><div id="c-swap"></div></div></div>

<section class="story" id="back">
  <h2>Off the line and back</h2>
  <p>Turn time imaginary and a note leaves the line. Its value becomes 2√2 cosh η ({{hecke_cosh}}), and the equation it solves is the horizon of a black hole in five-dimensional anti-de Sitter space at that temperature. Below 2√2 there is no hole and one well, empty space ({{single_well}}). Above it there are a small hole and a large one, and two wells ({{double_well}}). Between 2√2 and 3, which is ½ &lt; s &lt; 1, the large hole is a well but lies above empty space ({{band_eq}}, {{window_is_strip}}), and the confined gauge theory on the same rung is still a well ({{ladder_loop}}). Both phases are there, and the system can fall back.</p>
  <p>Read the same rung as a spinning (Kerr) hole. Its boost share is κ<sub>−</sub> = 1 − 1/(2s), and it reaches ½ exactly at s = 1. There the hole becomes the stable phase and the confined phase has no well left ({{half_boost_threshold}}, {{half_boost_closed}}, {{threshold_s}}, {{at_threshold}}). Past that point there is nothing to fall back to. The twist share falls as the boost grows ({{twist_lt_iff}}): what keeps a note off the line is boost, not spin. The boost share is the gauge side's Boltzmann factor doubled through tanh, and its value ½ is the Hagedorn point ({{boost_boltzmann}}).</p>
  <p>Coming back is the other branch of the loop. A large hole grows as it is heated and shrinks as it cools ({{hasDerivAt_large}}), and it stays a well as long as 2ρ² &gt; 1 ({{isLocalMin_iff}}): through the band and down to 2√2, where its two horizons merge ({{hecke_eq_ramanujan_iff}}) and it is back on the line. Chapter 11 puts the muon at s = 7.69 and the tau at s = 11.76, by reading the mass ratio to the electron as the note. In that reading the muon decaying to the electron is this cooling. The value falls from 207 through 3, through the band, and lands at 1, on the line, where the electron is. A large hole in a closed box does not cool by itself: something has to carry the energy away, and in the decay the neutrinos do. Every note of the network itself stays on the line ({{cusp_one_well_167}}), and on the line there is one well, so there is nothing lower to fall into.</p>
</section>
<div class="fig"><div class="controls"><label>temperature λ = <b id="lv"></b></label> <input id="ll" type="range" min="0" max="1000" value="380" style="flex:1;min-width:200px" aria-label="the temperature"> <span id="lb"></span> <button class="btn sm" id="cool">cool the muon</button></div>
<div class="two"><div class="chart"><h4>The free energy of a hole of radius ρ</h4><div class="cap">Measured from empty space, at temperature λ, in AdS₅. Dots: empty space at ρ = 0 and the large hole</div><div id="c-well"></div></div>
<div><div class="chart"><h4>The hole's phase, boost against twist</h4><div class="cap">κ<sub>−</sub> + iΩ<sub>−</sub> on the unit circle. Dashed: boost share ½</div><div id="c-phase"></div></div><div class="card" style="margin-top:12px"><p id="wst" style="margin:0 0 8px"></p><div class="kv" id="wkv"></div></div></div></div></div>

<section class="story" id="cascade">
  <h2>The cascade, and where cooling stops</h2>
  <p>On this reading the decays of the charged leptons are a cascade of coolings, and the neutrinos carry the energy away each time. The tau, at 3477, slides along the branch of the stable hole to the muon at 207. The hole shrinks from radius 1739 to 103 and stays the stable phase the whole way: nothing changes but its size. The muon crosses everything. It passes λ = 3, where the wells are level, then the band, where the hole lies above empty space but is still a well, and then the edge 2√2, where the well disappears and the two horizons meet ({{hecke_eq_ramanujan_iff}}). That meeting is the only jump in the cascade, and it happens at Ramanujan's bound, not at the Hawking–Page point.</p>
  <p>The horizons are the two roots of 1 − λρ + 2ρ² = 0 ({{horizon_iff_root}}). At the edge they are equal: the hole is extremal, and on the Kerr rung its surface gravity goes to zero. Below the edge, on the line, they do not separate again. They turn: they become a pair of complex conjugates, both of size 1/√2 ({{ihara_root_on_circle}}), at angles ±θ with cos θ = λ/(2√2). The electron, at λ = 1, is such a pair, turned by the angle θ with cos² θ = 1/8, which is chapter 11's number for it. So the electron is not the extremal hole itself. It is the extremal pair turned off the real axis: two horizons of the same size, a phase apart. It has no boost and no hole to shed, so there is nothing for it to cool by.</p>
</section>
<div class="fig two"><div class="chart"><h4>The two horizons as the hole cools</h4><div class="cap">The roots of 1 − λρ + 2ρ² = 0 in the complex plane. Circle: size 1/√2. On the real axis, the small and the large hole; on the circle, the line</div><div id="c-hor"></div><div class="controls" style="margin:8px 0 0"><label>λ = <b id="hv"></b> <input id="hh" type="range" min="0" max="450" value="100" aria-label="the temperature"></label> <span id="hb"></span></div></div>
<div class="card"><div class="kv" id="hkv"></div></div></div>

<section class="story" id="three">
  <h2>Three places: the electron, the photon, the heavy leptons</h2>
  <p>Put together, the reading has three places, and each has its own theorems.</p>
</section>
<div class="fig card"><div style="overflow-x:auto"><table class="n" id="three-t" style="text-align:left">
<tr><th style="text-align:left"></th><th style="text-align:left">where</th><th style="text-align:left">what it is</th><th style="text-align:left">why it stays or goes</th></tr>
<tr><td>electron</td><td style="text-align:left">on the line, λ = 1</td><td style="text-align:left">the extremal pair of horizons turned by θ, cos² θ = 1/8, both of size 1/√2 ({{ihara_root_on_circle}}); at rest, no boost</td><td style="text-align:left">one well, nothing to shed ({{single_well}}); what stops it turning to a smaller λ is not in the picture</td></tr>
<tr><td>photon</td><td style="text-align:left">at the threshold, λ = q + 1 = 3, s = 1</td><td style="text-align:left">the hole whose horizon is the AdS radius, ρ = 1, with its partner at ½ ({{hecke_one}}, {{large_photon}}, {{hecke_exchange}}); the vacuum's own boost ({{hawkingPage_is_vacuum_boost}})</td><td style="text-align:left">free energy 0, level with empty space, and the Polyakov loop massless ({{photon_rung}}); boost share ½ ({{at_threshold}}); sound speed 1/3</td></tr>
<tr><td>muon, tau</td><td style="text-align:left">past the threshold, s = 7.69 and 11.76</td><td style="text-align:left">large holes of radius 103 and 1739, the stable phase ({{half_boost_threshold}})</td><td style="text-align:left">they cool only when the energy is carried away, by the neutrinos, down the cascade to the line</td></tr>
</table></div></div>
<section class="story">
  <p>The photon is the one note of the network off the line: Ramanujan's bound keeps every other note on it. It sits on the boundary between falling back and not, where the two phases have the same free energy, and the jump there is of first order, with the hole's entropy term as its latent heat ({{latent}}). Two cautions. In the tree “photon” is the name of the constant state that every flip keeps, the eigenvalue q + 1; the match with the physical photon is as the conserved, massless mode. And the dictionary does not give it the speed of light: its boost share is ½, and the body of the two rays 2<sup>s</sup> and 2<sup>1−s</sup> moves at tanh((s − ½) log 2) ({{moves}}), which at s = 1 is 1/3. That 1/3 is a speed of heat: it is the hole's sound speed at the photon point. Along the hole the square of the sound speed is c<sub>s</sub>² = tanh η · tanh(η + log ρ), the photon point's speed times the body's, so at the photon point c<sub>s</sub> = tanh η = 1/(d − 1) ({{sound_speed}}). On the line, where the horizons meet, it is 0, and it is real exactly where the hole is a well ({{soundSq_pos_iff_well}}). The same number is light's equation of state, pressure over energy: the hole has p/ε = tanh η · tanh(log ρ), zero at the photon point and rising to tanh η as the hole gets hot and its pressure grows as T<sup>d</sup> ({{hot_hole_is_photon_speed}}, {{stefan_boltzmann}}). Hot, sound and heat move at the relativistic 1/√3 ({{sound_speed_ads5}}).</p>
</section>

<section class="story" id="open-s">
  <h2>What is proved, and what is our way of speaking</h2>
  <p class="not"><b>Proved</b> in Lean. The symmetry of the hop at 167 and the travelling waves. Frobenius as an involution at every level prime to the characteristic, the readout as a projection that erases exactly the cross block, and its triviality exactly at the Monster's primes. The golden qubit, the Bell state as the only ground state of the matching energy, CHSH 2√2. The uncertainty principle for any two anticommuting involutions, and the circle for the golden qubit. The tower at 2 on the odd plane, T<sub>4</sub> = X T<sub>2</sub> X, the resonance in every dimension. The double well of the hole, the band, the loop with the gauge side, and the half-boost threshold. Every theorem named here has the standard axioms only.</p>
  <p class="not"><b>Computed</b> in this page. The network at 167, built again from the polynomial that joins curves related by a map of degree 2. Its notes and their split under Frobenius. The expectations of the qubit, the recursion at 2, the free energy curves.</p>
  <p class="not"><b>Our way of speaking.</b> That the hop is the physical Hamiltonian and an isogeny the physical amplitude. That two curves compose by the tensor product. That quantum fluctuation is the resonance through dimensions. That the muon and tau are the notes 207 and 3477 off the line, that a decay is the cooling branch with the neutrinos as the sink, and that the electron is the extremal pair of horizons turned on the circle. The line stops cooling; what keeps the electron from turning to a smaller λ along the circle is not in the picture, and in physics it is that no lighter charged particle exists. Every value above 3 lies past the threshold, so placing the heavy leptons there tests nothing by itself.</p>
  <p class="not"><b>Not here.</b> Which outcome a single measurement gives. Why amplitudes are complex numbers. The lifetimes of the muon and the tau, and the fifth power of the mass in their decay rates. The motion through the loop: the jump at the threshold is of first order, but its rate is not computed.</p>
  <details class="card"><summary>The theorems on this page</summary><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + N.NET_JS + r'''
const NET = __NET__, PHI = (1 + Math.sqrt(5)) / 2, R2 = Math.SQRT2;

// ---- the network and its notes under Frobenius
{ const n = NET.B.length, P = spring(NET.B, .7).map(([x, y]) => [230 + 190 * x, 205 + 175 * y]), sw = i => NET.fr[i] !== i; let s = '';
  for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) if (NET.B[i][j] || NET.B[j][i]) s += `<line x1="${P[i][0]}" y1="${P[i][1]}" x2="${P[j][0]}" y2="${P[j][1]}" stroke="var(--muted)" stroke-width="${.8 + .7 * Math.max(NET.B[i][j], NET.B[j][i])}" stroke-opacity=".65"/>`;
  for (let i = 0; i < n; i++) if (sw(i) && i < NET.fr[i]){ const [a, b] = [P[i], P[NET.fr[i]]]; s += `<path d="M${a[0]},${a[1]}Q${(a[0] + b[0]) / 2 + 30},${(a[1] + b[1]) / 2 - 30} ${b[0]},${b[1]}" fill="none" stroke="var(--s2)" stroke-width="2.2" stroke-dasharray="5 4"/>`; }
  P.forEach(([x, y], i) => { s += `<circle cx="${x}" cy="${y}" r="${7 + (NET.w[i] > 1 ? 2 : 0)}" fill="${sw(i) ? 'var(--s2)' : 'var(--panel)'}" stroke="var(--ink)" stroke-width="1.2"/>`; });
  svg('c-net', 460, 410, 'the fifteen supersingular curves at 167 and their maps of degree 2', s);
  const SP = spectrum(NET), W = 440, H = 120, X = v => 20 + (v + 3) / 6.2 * (W - 40); let t = `<line x1="${X(-3)}" x2="${X(3.1)}" y1="60" y2="60" stroke="var(--line)"/>`;
  for (let v = -3; v <= 3; v++) t += txt(X(v), 104, num(v), 'text-anchor="middle"');
  SP.forEach(e => { t += `<circle cx="${X(e.lam).toFixed(1)}" cy="${e.odd ? 38 : 60}" r="6" fill="${e.odd ? 'var(--s2)' : 'var(--s1)'}" fill-opacity=".85"/>`; });
  t += txt(X(1 / PHI), 22, '1/φ', 'text-anchor="middle" fill="var(--s2)"') + txt(X(-PHI), 22, '−φ', 'text-anchor="middle" fill="var(--s2)"');
  svg('c-spec', W, H, 'the fifteen notes at 167, split into even and odd under Frobenius', t);
  const odd = SP.filter(e => e.odd).map(e => e.lam).sort((a, b) => a - b), fixed = NET.fr.filter((j, i) => j === i).length;
  kv('nkv', [['curves Frobenius fixes', fixed], ['pairs it exchanges', (n - fixed) / 2], ['odd notes', odd.map(v => num(v, 6)).join(', ')], ['1/φ and −φ', num(1 / PHI, 6) + ', ' + num(-PHI, 6)], ['the light', num(SP[0].lam, 6)]]);
  $('c-spec').dataset.ok = odd.length === 2 && Math.abs(odd[0] + PHI) < 1e-9 && Math.abs(odd[1] - 1 / PHI) < 1e-9 && Math.abs(SP[0].lam - 3) < 1e-9 && fixed === 11; }

// ---- the golden qubit: Z = M/√5, X = N/√5 with M = 2A + 1 = [[1, −2], [−2, −1]], N = [[2, 1], [1, −2]]
const S5 = Math.sqrt(5), Mq = [[1, -2], [-2, -1]], Nq = [[2, 1], [1, -2]], ex = (O, v) => (v[0] * (O[0][0] * v[0] + O[0][1] * v[1]) + v[1] * (O[1][0] * v[0] + O[1][1] * v[1])) / S5;
const AEN = Math.atan2(-1, PHI) * 180 / Math.PI; let AL = AEN;
function drawCirc(){ $('aa').value = Math.round(AL); const a = AL * Math.PI / 180, v = [Math.cos(a), Math.sin(a)], z = ex(Mq, v), x = ex(Nq, v), S = 360, R = 140, c = S / 2;
  let s = `<line x1="14" x2="${S - 14}" y1="${c}" y2="${c}" stroke="var(--line)"/><line y1="14" y2="${S - 14}" x1="${c}" x2="${c}" stroke="var(--line)"/><circle cx="${c}" cy="${c}" r="${R}" fill="var(--s1)" fill-opacity=".06" stroke="var(--s1)" stroke-width="1.6"/>`;
  s += `<line x1="${c}" y1="${c}" x2="${c + R * z}" y2="${c - R * x}" stroke="var(--s2)" stroke-width="2"/><circle cx="${c + R * z}" cy="${c - R * x}" r="7" fill="var(--s2)"/>` + txt(S - 16, c - 6, '⟨Z⟩', 'text-anchor="end"') + txt(c + 6, 26, '⟨X⟩');
  svg('c-circ', S, S, 'the expectations of Z and X of a state of the golden qubit, on the unit circle', s);
  kv('ckv', [['⟨Z⟩', num(z, 4)], ['⟨X⟩', num(x, 4)], ['⟨Z⟩² + ⟨X⟩²', num(z * z + x * x, 6)], ['ΔZ² = 1 − ⟨Z⟩²', num(1 - z * z, 4)], ['ΔX² = 1 − ⟨X⟩²', num(1 - x * x, 4)], ['ΔZ² + ΔX²', num(2 - z * z - x * x, 6)]]);
  $('c-circ').dataset.ok = Math.abs(z * z + x * x - 1) < 1e-12; }
$('aa').addEventListener('input', () => { AL = +$('aa').value; drawCirc(); }); $('aen').addEventListener('click', () => { AL = AEN; drawCirc(); });
$('asw').addEventListener('click', () => { const a = AL * Math.PI / 180, v = [Math.cos(a), Math.sin(a)], w = [(Nq[0][0] * v[0] + Nq[0][1] * v[1]) / S5, (Nq[1][0] * v[0] + Nq[1][1] * v[1]) / S5]; AL = Math.atan2(w[1], w[0]) * 180 / Math.PI; drawCirc(); }); drawCirc();

// ---- the tower at 2 on the note 1/φ, and the swap
{ const lam = 1 / PHI, th = Math.acos(lam / (2 * R2)), K = 16, H = [1, lam]; for (let k = 2; k <= K; k++) H.push(lam * H[k - 1] - 2 * H[k - 2]);
  const chi = k => Math.sin((k + 1) * th) / Math.sin(th), W = 460, Hh = 280, top = 1 / Math.sin(th) * 1.05, X = k => 30 + k * (W - 50) / K, Y = v => Hh / 2 - v / top * (Hh / 2 - 24); let s = `<line x1="24" x2="${W - 10}" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--line)"/>`, ok = true;
  for (let k = 0; k <= K; k++){ const b = H[k] / R2 ** k; if (Math.abs(b - chi(k)) > 1e-9) ok = false; s += `<rect x="${X(k) - 9}" y="${Math.min(Y(0), Y(b))}" width="18" height="${Math.abs(Y(b) - Y(0))}" fill="var(--s1)" fill-opacity=".55"/><circle cx="${X(k)}" cy="${Y(chi(k))}" r="3.6" fill="var(--s2)"/>`; if (k % 2 === 0) s += txt(X(k), Hh - 6, k + 1, 'text-anchor="middle"'); }
  s += txt(30, 16, 'θ = ' + num(th * 180 / Math.PI, 3) + '°');
  svg('c-tow', W, Hh, 'Hecke recursion at 2 on the golden note, against the SU(2) characters', s); $('c-tow').dataset.ok = ok;
  const T2 = [1 / PHI, -PHI], T4 = T2.map(v => -1 - v), Wd = 300, Hd = 200, Xd = v => 30 + (v + 2) / 3.2 * (Wd - 50); let d = '';
  [[60, 'T₂', T2], [150, 'T₄', T4]].forEach(([y, nm, vs]) => { d += `<line x1="${Xd(-2)}" x2="${Xd(1.2)}" y1="${y}" y2="${y}" stroke="var(--line)"/>` + txt(8, y + 4, nm); vs.forEach((v, i) => { d += `<circle cx="${Xd(v)}" cy="${y}" r="7" fill="${i ? 'var(--s2)' : 'var(--s1)'}"/>` + txt(Xd(v), y - 12, num(v, 3), 'text-anchor="middle"'); }); });
  T2.forEach((v, i) => { d += `<line x1="${Xd(v)}" y1="70" x2="${Xd(T4[i])}" y2="140" stroke="${i ? 'var(--s2)' : 'var(--s1)'}" stroke-width="1.6" stroke-dasharray="4 3"/>`; });
  svg('c-swap', Wd, Hd, 'the notes of T2 and T4 on the golden qubit, exchanged', d); $('c-swap').dataset.ok = Math.abs(T4[0] - T2[1]) < 1e-12 && Math.abs(T4[1] - T2[0]) < 1e-12; }

// ---- the hole of AdS5 at temperature λ: F(ρ) = (ρ² + ρ⁴)/2 − λρ³/3, q = 2
const F = (l, r) => (r * r + r ** 4) / 2 - l * r ** 3 / 3, EDGE = 2 * R2, LMIN = .5, LMAX = 4000, lOf = u => Math.exp(Math.log(LMIN) + u / 1000 * Math.log(LMAX / LMIN)), uOf = l => 1000 * Math.log(l / LMIN) / Math.log(LMAX / LMIN);
let LAM = 2.9, anim = 0;
function drawWell(){ $('lv').textContent = num(LAM, LAM < 10 ? 3 : 1); $('ll').value = Math.round(uOf(LAM)); const off = LAM > EDGE, rp = off ? (LAM + Math.sqrt(LAM * LAM - 8)) / 4 : 0, rm = off ? (LAM - Math.sqrt(LAM * LAM - 8)) / 4 : 0, rmax = Math.max(1.6, 1.35 * rp), N0 = 400, pts = [];
  for (let i = 0; i <= N0; i++){ const r = rmax * i / N0; pts.push([r, F(LAM, r)]); }
  const lo = Math.min(...pts.map(p => p[1])), hiV = Math.max(...pts.filter(p => p[0] <= Math.max(rp, 1) * 1.05).map(p => p[1]), 1e-9), span = Math.max(hiV, -lo, 1e-9), ylo = Math.min(lo, -.15 * span), yhi = Math.max(hiV, .15 * span) * 1.15, W = 460, H = 330;
  const X = r => 34 + r / rmax * (W - 50), Y = v => 16 + (yhi - Math.min(yhi, Math.max(ylo, v))) / (yhi - ylo) * (H - 46);
  let s = `<line x1="30" x2="${W - 10}" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--line)"/><path d="${line(pts, X, Y)}" fill="none" stroke="var(--s1)" stroke-width="2.2"/><circle cx="${X(0)}" cy="${Y(0)}" r="6" fill="var(--panel)" stroke="var(--ink)" stroke-width="1.4"/>`;
  if (off){ s += `<circle cx="${X(rp)}" cy="${Y(F(LAM, rp))}" r="7" fill="var(--s2)"/>` + txt(X(rp), Y(F(LAM, rp)) + 20, 'large hole', 'text-anchor="middle"'); s += `<circle cx="${X(rm)}" cy="${Y(F(LAM, rm))}" r="3.5" fill="var(--muted)"/>`; }
  s += txt(W - 12, H - 8, 'ρ', 'text-anchor="end"') + txt(X(0) + 8, Y(0) - 8, 'empty space');
  svg('c-well', W, H, 'the free energy of a hole at the chosen temperature', s);
  // the phase: on the rung s = 1/2 + arccosh(λ/2√2)/log 2
  const sR = off ? .5 + Math.acosh(LAM / EDGE) / Math.LN2 : .5, ka = off ? 1 - 1 / (2 * sR) : 0, om = Math.sqrt(1 - ka * ka), S = 300, R = 230, ox = 34, oy = 266;
  let p = `<path d="M${ox + R},${oy}A${R},${R} 0 0 0 ${ox},${oy - R}" fill="none" stroke="var(--line)" stroke-width="1.4"/><line x1="${ox}" x2="${ox + R + 10}" y1="${oy}" y2="${oy}" stroke="var(--line)"/><line x1="${ox}" x2="${ox}" y1="${oy}" y2="${oy - R - 10}" stroke="var(--line)"/>`;
  p += `<line x1="${ox + R / 2}" x2="${ox + R / 2}" y1="${oy}" y2="${oy - R * Math.sqrt(3) / 2}" stroke="var(--muted)" stroke-dasharray="4 4"/><line x1="${ox}" y1="${oy}" x2="${ox + R * ka}" y2="${oy - R * om}" stroke="var(--s2)" stroke-width="2"/><circle cx="${ox + R * ka}" cy="${oy - R * om}" r="7" fill="var(--s2)"/>`;
  p += txt(ox + R + 6, oy + 18, 'boost κ₋', 'text-anchor="end"') + txt(ox + 6, oy - R - 2, 'twist Ω₋') + txt(ox + R / 2, oy + 18, '½', 'text-anchor="middle"');
  svg('c-phase', S, 290, 'the unit phase of the Kerr hole on the rung, boost against twist', p);
  const st = !off ? `On the line. One well, empty space: nothing lower to fall into${LAM <= EDGE + 1e-9 ? '' : ''}.` : LAM < 3 - 5e-4 ? 'In the band. The hole is a well but lies above empty space, and the confined phase is still a well. Cooled, the hole stays a well down to 2√2, where its two horizons merge, and falls back to the line.' : LAM <= 3 + 5e-4 ? 'At the threshold. The two wells are level, the boost share is ½, the loop is massless.' : 'Past the threshold. The hole is the stable phase and the confined phase has no well. It comes back only if the energy is carried away.';
  $('wst').textContent = st; const loop = off ? 2 * Math.sqrt(4 * sR - 1) * (1 - sR) : NaN;
  kv('wkv', [['s', off ? num(sR, 4) : '½ + ' + num(Math.acos(Math.max(-1, Math.min(1, LAM / EDGE))) / Math.LN2, 4) + 'i'], ['boost share κ₋ = 1 − 1/(2s)', off ? num(ka, 4) : '0'], ['twist share Ω₋', num(om, 4)], ['large hole ρ₊', off ? num(rp, 4) : 'none'], ['its free energy', off ? num(F(LAM, rp), 4) : '—'], ['Polyakov loop, mass squared', off ? num(loop, 4) : '—']]);
  $('c-well').dataset.ok = Math.abs(F(3, 1)) < 1e-12 && (!off || Math.abs(rp * (1 - LAM * rp + 2 * rp * rp)) < 1e-6 * rp ** 3) && (!off || (F(LAM, rp) < 0) === (LAM > 3)); }
const stopCool = () => { cancelAnimationFrame(anim); anim = 0; $('cool').textContent = 'cool the muon'; };
$('ll').addEventListener('input', () => { stopCool(); LAM = lOf(+$('ll').value); drawWell(); });
$('lb').innerHTML = [['electron', 1], ['edge 2√2', EDGE], ['band', 2.9], ['threshold', 3], ['muon', 206.768], ['tau', 3477.23]].map(([t, v]) => `<button class="btn sm" data-l="${v}">${t}</button>`).join(' ');
$('lb').addEventListener('click', e => { if (e.target.dataset.l){ stopCool(); LAM = +e.target.dataset.l; drawWell(); } });
$('cool').addEventListener('click', () => { if (anim){ stopCool(); return; } $('cool').textContent = 'stop'; LAM = 206.768; let last = performance.now(); const go = t => { const dt = Math.min(60, t - last); last = t; LAM = Math.exp(Math.log(LAM) - dt * .00062); if (LAM <= 1){ LAM = 1; drawWell(); stopCool(); return; } drawWell(); anim = requestAnimationFrame(go); }; anim = requestAnimationFrame(go); });
drawWell();
// ---- the two horizons: roots of 2ρ² − λρ + 1 = 0
let HL = 1; const ELEC = 1;
function drawHor(){ $('hv').textContent = num(HL, 3); $('hh').value = Math.round(HL * 100); const d = HL * HL - 8, W = 440, H = 340, X = x => 40 + (x + .3) / 2.6 * (W - 60), Y = y => H / 2 - y / 2.6 * (W - 60), r0 = 1 / R2;
  const roots = d >= 0 ? [[(HL - Math.sqrt(d)) / 4, 0], [(HL + Math.sqrt(d)) / 4, 0]] : [[HL / 4, Math.sqrt(-d) / 4], [HL / 4, -Math.sqrt(-d) / 4]];
  let s = `<line x1="20" x2="${W - 10}" y1="${Y(0)}" y2="${Y(0)}" stroke="var(--line)"/><line x1="${X(0)}" x2="${X(0)}" y1="12" y2="${H - 12}" stroke="var(--line)"/><circle cx="${X(0)}" cy="${Y(0)}" r="${X(r0) - X(0)}" fill="none" stroke="var(--s1)" stroke-width="1.6"/>`;
  const path = []; for (let l = 0; l <= 4.5; l += .01){ const e = l * l - 8; path.push(e >= 0 ? [(l + Math.sqrt(e)) / 4, 0] : [l / 4, Math.sqrt(-e) / 4]); } s += `<path d="${line(path, X, Y)}" fill="none" stroke="var(--muted)" stroke-dasharray="3 4"/>`;
  roots.forEach(([x, y]) => { s += `<line x1="${X(0)}" y1="${Y(0)}" x2="${X(x)}" y2="${Y(y)}" stroke="var(--s2)" stroke-opacity=".5"/><circle cx="${X(x)}" cy="${Y(y)}" r="6.5" fill="var(--s2)"/>`; });
  s += txt(X(r0) + 4, Y(0) + 16, '1/√2') + txt(X(2.2), Y(0) - 8, 'ρ', 'text-anchor="end"') + txt(X(1.75), Y(0) + 16, 'muon 103 →', 'text-anchor="middle"');
  svg('c-hor', W, H, 'the two horizons of the hole in the complex plane as the temperature falls', s);
  const m = Math.hypot(...roots[0]), th = d < 0 ? Math.acos(HL / (2 * R2)) : 0, st = d > 1e-12 ? (HL > 3 ? 'two real horizons, the large hole the stable phase' : 'two real horizons, in the band') : d >= -1e-12 ? 'the horizons meet: the extremal hole' : 'on the line: two horizons of size 1/√2, turned by ±θ';
  kv('hkv', [['state', st], ['the horizons', roots.map(([x, y]) => num(x, 4) + (y ? (y > 0 ? ' + ' : ' − ') + num(Math.abs(y), 4) + 'i' : '')).join(',  ')], ['their sizes', roots.map(([x, y]) => num(Math.hypot(x, y), 4)).join(', ')], ['angle θ', num(th * 180 / Math.PI, 3) + '°'], ['cos² θ', num(Math.cos(th) ** 2, 5)]]);
  const re = [ELEC / 4, Math.sqrt(8 - ELEC * ELEC) / 4]; $('c-hor').dataset.ok = Math.abs(re[0] ** 2 + re[1] ** 2 - .5) < 1e-12 && Math.abs((ELEC / (2 * R2)) ** 2 - 1 / 8) < 1e-12 && (d >= 0 || Math.abs(m * m - .5) < 1e-12); }
$('hh').addEventListener('input', () => { HL = +$('hh').value / 100; drawHor(); });
$('hb').innerHTML = [['electron', 1], ['edge 2√2', EDGE], ['threshold', 3], ['band', 2.9]].map(([t, v]) => `<button class="btn sm" data-h="${v}">${t}</button>`).join(' ');
$('hb').addEventListener('click', e => { if (e.target.dataset.h){ HL = +e.target.dataset.h; drawHor(); } }); drawHor();
'''

if __name__ == '__main__':
    net = ssnetworks.checked(167)
    dump = lambda x: json.dumps(x, separators=(',', ':'))
    N.build('thesis11', 'Quantum mechanics from the flip (thesis chapter 11)', CITED, BODY, SCRIPT.replace('__NET__', dump({k: net[k] for k in ('B', 'w', 'fr')})),
            [('flip', 'The flip'), ('measure', 'Measuring'), ('qubit', 'The golden qubit'), ('up', 'One dimension up'), ('back', 'Off the line and back'), ('cascade', 'The cascade'), ('three', 'Three places'), ('open-s', 'What is proved')], {})
