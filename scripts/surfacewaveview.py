#!/usr/bin/env python3
"""scripts/surfacewaveview.py — write dag/viewer/surfacewave.html: the wave on the modular surface.

Tom 2026-12-30: "and you taking the big ones and filling pages or what", then "Push, then the page: build the page for the surface's wave".
Major milestone 22 of README.md. The wave system of 30 December (Vendor/Whole/Dec30/WaveSystem/, plan dag/plans/2026-12-30_wave_system.md):
the even part of L² on the space of lattices taken apart (constants, no constant term, one copy of L²(ℝ₊) on which Δ is ¼ + t²), the wave
equation there, the wave group as a plain shift with the factor φ(½ + it) between what comes in and what goes out, and what is left for
Lax and Phillips (the zeros of ζ as rates of decay, not in Lean for the surface itself).

Three pictures, each computed in the page and checked there (data-ok): the echo of a wave packet (scat = 𝓕⁻¹ φ(½ + i·) 𝓕, by a discrete
Fourier sum, with ‖scat g‖ = ‖g‖); the phase of φ(½ + it) beside that of Serre's ray over 𝔽₂, both −1 at t = 0; the poles of φ left of the
line at half the first ten zeros of ζ, each zero checked to |ζ(½ + iγ)| < 10⁻⁶. ζ is computed by Euler–Maclaurin and log Γ by Stirling's
series, in the page and again here at generation. The frame, the reading of the Lean and the check of the axioms are scripts/notepage.py.
Run from the repo root with /usr/bin/python3."""
import cmath, math
import notepage as N
from dec25view import need

W, D = N.W, 'Dec30/WaveSystem/'
CITED = [
    (D + 'TrackA/ConstantTerm', ['integral_eisStar_eq']), (D + 'EisensteinLine', ['eisCont_functional']), (D + 'HalfPoint', ['lap1_eisStar_all']),
    (D + 'PhiBound', ['norm_phi_le']), (D + 'TrackD2/PhiStrip', ['norm_phiT_line', 'phi_mul_sub_pole']), (D + 'TrackC2/Realisation', ['maassSelbergRealisation']),
    (D + 'Plancherel', ['plancherel_pseis_spectral']), (D + 'TrackE1/Constants', ['oneH_mem_closure']), (D + 'TrackE1/Decomp', ['decomp_three']),
    (D + 'TrackE1/Range', ['range_eisTransform']), (D + 'ContinuousSpectrum', ['continuous_spectrum']), (D + 'TrackE2/Transform', ['inner_lap_ge_norm']),
    (D + 'TrackF1/Shift', ['kappa_shift']), (D + 'TrackF1/HalfWave', ['halfWave_mul', 'continuous_halfWave', 'dAlembert']), (D + 'TrackF1/WaveEq', ['wave_equation']),
    (D + 'TrackF1/Energy', ['energy_norm']), (D + 'TrackF2/TransRep', ['transRep_wave', 'scat_transl']), (D + 'TrackF2/Automorphic', ['norm_sq_energyData']),
    (D + 'TrackF2/Incoming', ['inRep_inData', 'outRep_inData', 'inRep_mem_Dm']), (D + 'TrackF2/Outgoing', ['outRep_outData', 'outRep_mem_Dp']),
    ('Dec30/OpenEnd/Ray', ['ray_zeta', 'two_echoes']), ('Dec30/LatticeHP/LatticeGenerator', ['res_quarter']),
    (D + 'TrackG1/Orth', ['scat_mem_DmL2', 'Dp_orth_Dm']), (D + 'TrackG2/Dense', ['closure_span_outData']), (D + 'TrackG2/DenseIn', ['closure_span_inData']),
    (D + 'TrackG1/Resonance', ['res_mem_K']), (D + 'Resonances', ['Z_resVec', 'surface_isEigen_of_pole', 'surface_resonance_decay']),
    (D + 'TrackH1/Eigen', ['isEigen_iff_orth']), (D + 'TrackH2/Gram', ['orth_iff_phiT_eq_zero']), (D + 'TrackH2/AtOne', ['inner_expL_scat_gT']), (D + 'TrackH1/Check', ['exists_isEigen_hardy']),
    (D + 'ModularSpectrum', ['surface_modularSpectrum', 'surface_isEigen_iff_zeta', 'surface_rh_iff_vertical']),
    (D + 'Wired', ['surface_isEigen_iff_res', 'surface_eigen_lattice_mode', 'surface_spectrum_inner_depth', 'inner_resVec', 'inner_resVec_ne_zero']),
    (D + 'TrackJ1/Decay', ['norm_Z_sq', 'tendsto_Z', 'isEigen_re_neg']),
    (D + 'TrackJ1/Spectral', ['cusp_eigenspaces_dense', 'finiteDimensional_eigenspace_KopC', 'smooth_of_eigen']), (D + 'EvenCoeff', ['evenCoeffL2_eigen']), (D + 'TrackK2/Exists', ['evenWave_of_eigenvalue', 'exists_evenWave']),
    (D + 'TrackJ2/Surface', ['surfaceZ_isEigenZ']), (D + 'TrackJ2/RayModel', ['ray_no_eigen']),
    (D + 'TrackJ2/Spectrum167', ['modularSpectrum_167', 'photon_not_eigen_167', 'photon_constraint_167', 'golden_not_eigen_167']),
    (D + 'TrackK1/BoundState', ['bound_real', 'vacuum_pole', 'none_above_vacuum']), (D + 'TrackK1/Edges', ['below_unique_z', 'above_exists_z']),
    (D + 'TrackK1/Converse', ['second_bound_state']), (D + 'TrackK1/Consequences', ['isEigenZ_of_resonance_nonreal']), (D + 'TrackK1/Loops167', ['only_vacuum_167']),
    (D + 'TrackK1/Resonance167', ['nonzero_eigen_167']), (D + 'TrackK1/EveryLevel', ['bound_states_every_level']),
    (D + 'EvenSector', ['even_waves_of_selberg', 'even_sector']),
    (D + 'TrackL4/Count', ['even_cusp_count', 'cusp_infinite']), (D + 'Bump/Approx', ['approx_identity']), (D + 'Bump/EvenExt', ['KopB_hb']),
    (D + 'Bump/Exists', ['exists_evenWaveB']), (D + 'Bump/Selberg', ['selbergEven_bump', 'even_waves']),
    ('Dec30/QueEisenstein/ProfileApprox', ['profileApprox']), ('Dec30/QueEisenstein/EisPartQue', ['eisensteinPartR_of_que']),
    ('Dec30/QueEisenstein/MellinShiftRH', ['mellinShift', 'que_forces_symSq', 'lindenstrauss_forces_symSq', 'eisensteinPartR_iff_symSqLine']),
    ('Dec30/QueEisenstein/RightOfLine', ['symSqLineSmooth_iff_right']),
]
# the first ten ordinates of the zeros of ζ (Odlyzko's tables); each is checked here and in the page
GAMMA = [14.134725141734693, 21.022039638771555, 25.010857580145688, 30.424876125859513, 32.935061587739189,
         37.586178158825671, 40.918719012147495, 43.327073280914999, 48.005150881167159, 49.773832477672302]
B2K = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6, -3617 / 510, 43867 / 798, -174611 / 330]


def zeta(s, n=40):
    """Riemann's ζ by Euler–Maclaurin with n terms and ten Bernoulli corrections; good to about 1e-10 for |Im s| ≤ 120, Re s > -1."""
    z = sum(k ** -s for k in range(1, n)) + n ** (1 - s) / (s - 1) + n ** -s / 2
    poch, npow, fact = s, n ** (-s - 1), 2.0
    for k, b in enumerate(B2K, 1):
        z += b / fact * poch * npow
        poch *= (s + 2 * k - 1) * (s + 2 * k)
        npow /= n * n
        fact *= (2 * k + 1) * (2 * k + 2)
    return z


def loggamma(z):
    """log Γ(z) for Re z > 0, continuous in z: Stirling's series at z + 8, then the recurrence with principal logarithms."""
    w = z + 8
    r = (w - .5) * cmath.log(w) - w + .5 * math.log(2 * math.pi) + sum(b / ((2 * k) * (2 * k - 1) * w ** (2 * k - 1)) for k, b in enumerate(B2K[:6], 1))
    return r - sum(cmath.log(z + k) for k in range(8))


def phi_half(t):
    """φ(½ + it) = ξ(2it)/ξ(1 + 2it) = conj Λ(1 + 2it)/Λ(1 + 2it), Λ(w) = π^{-w/2} Γ(w/2) ζ(w)."""
    w = 1 + 2j * t
    lam = cmath.exp(-w / 2 * math.log(math.pi) + loggamma(w / 2)) * zeta(w)
    return lam.conjugate() / lam


BODY = N.STORY + r'''
<style>#c-echo svg,#c-phase svg,#c-res svg,#c-bump svg{width:100%;height:auto;display:block} #c-gram svg{width:100%;max-width:480px;height:auto;display:block;margin:0 auto} .two3{display:grid;grid-template-columns:minmax(0,2fr) minmax(0,1fr);gap:14px;align-items:start} @media (max-width:820px){.two3{grid-template-columns:minmax(0,1fr)}}</style>
<section class="story" id="top-s">
  <h2>The wave on the modular surface</h2>
  <p>Take every lattice in the plane, and call two of them the same when one is the other turned and scaled. What is left is a surface, the modular surface. It looks like a drum with one horn that goes up for ever, the cusp. Its sound, the waves the drum can carry, is where the zeros of ζ live.</p>
  <p>On 30 December the Lean proved the half of that sound that comes in from the horn. This page tells it. The pieces are named as they go. The whole list is at the end.</p>
  <h3>The wave that comes in from the cusp</h3>
  <p>Far up the horn, at height y, a wave of the drum is a mix of two simple ones: y<sup>s</sup> going down and y<sup>1−s</sup> coming back. Eisenstein’s series is the wave that is sent in as y<sup>s</sup>. It comes back as φ(s) y<sup>1−s</sup>, and nothing else is seen far up ({{integral_eisStar_eq}}). The number φ(s) is the echo. It is ξ(2s − 1)/ξ(2s), made of Riemann’s ζ with its Gamma factor ({{eisCont_functional}}).</p>
  <p>The series is a wave of the drum at every s but 0 and 1: the Laplacian multiplies it by s(1 − s) ({{lap1_eisStar_all}}). On the line Re s = ½ that number is ¼ + t², and there the echo has size one. Nothing is lost, the wave is only turned ({{norm_phiT_line}}). Right of the line the echo is bounded, by an inequality of Hans Maass and Atle Selberg ({{norm_phi_le}}, {{maassSelbergRealisation}}). At s = 1 it has one pole, with residue 3/π ({{phi_mul_sub_pole}}): that is the constant wave, which does not move at all.</p>
</section>

<section class="story" id="pieces-s">
  <h2>Three pieces</h2>
  <p>Every wave on the surface that is even under its mirror is the sum of three, at right angles to each other ({{decomp_three}}). The constants. The waves with no part that goes up the horn, the cusp forms. And everything else, a space we call H<sub>c</sub>, made from bundles of Eisenstein’s waves.</p>
  <p>Even the constants are limits of such bundles, pushed further and further up the horn ({{oneH_mem_closure}}). The bundles have a Plancherel formula: their size is a part from the constants plus an integral over the line Re s = ½ ({{plancherel_pseis_spectral}}). So H<sub>c</sub> is one copy of the square-integrable functions of a pitch t &gt; 0 ({{continuous_spectrum}}). On it the Laplacian only multiplies, by ¼ + t², and so it is never below ¼ there ({{inner_lap_ge_norm}}). Every pitch from ¼ up is heard once.</p>
  <p>The way through the transform is exact. It goes onto the functions on the line with F(−t) = φ(½ + it) F(t) ({{range_eisTransform}}). The zeros of ζ enter H<sub>c</sub> only as this phase, φ on the line.</p>
</section>

<section class="story" id="wave-s">
  <h2>The wave equation</h2>
  <p>On H<sub>c</sub> the wave equation u″ = −(Δ − ¼)u is solved, and the energy does not change ({{wave_equation}}, {{energy_norm}}). The solutions form a group of motions, unitary and continuous in time ({{halfWave_mul}}, {{continuous_halfWave}}).</p>
  <p>Up the horn the motion is the simplest there is. A bundle is given by a profile in log y. Moving it in time is moving the profile along the horn ({{kappa_shift}}), and the even part of the motion sends half of it up and half down, as Jean d’Alembert found for a string ({{dAlembert}}).</p>
</section>

<section class="story" id="shift-s">
  <h2>A plain shift, and the echo</h2>
  <p>On its energy, the group is a shift on a line: the wave slides by exactly τ in the time τ ({{transRep_wave}}), and the length on that line is the energy ({{norm_sq_energyData}}). There are two such lines. On the first, a wave sent down the horn is its own profile, turned round ({{inRep_inData}}). On the second, a wave that goes up the horn is its own profile ({{outRep_outData}}). Data that starts high up stays on its half of each line ({{inRep_mem_Dm}}, {{outRep_mem_Dp}}).</p>
  <p>The same wave on the two lines differs by one thing. What comes in goes out as 𝓕<sup>−1</sup> φ(½ + i·) 𝓕 of its profile: Fourier transform it, multiply by the echo at each pitch, transform back ({{outRep_inData}}). That operation commutes with every shift ({{scat_transl}}). The picture does it to a short pulse.</p>
</section>
<div class="fig"><div class="controls"><label for="et">time: <b id="etv"></b></label> <input id="et" type="range" min="-60" max="60" value="0" style="flex:1;min-width:200px"> <label for="ew">pulse width: <b id="ewv"></b></label> <input id="ew" type="range" min="15" max="80" value="35" style="width:140px"></div>
  <div class="chart"><h4>One pulse, on the incoming line and on the outgoing line</h4><div class="cap">Above: the pulse as it is sent down the horn. Below: the same wave as it comes back up, after the echo φ(½ + it) has turned each of its pitches. Blue is the real part, the grey band its size, each panel drawn to its own height. Both slide with time; the energy is the same</div><div id="c-echo"></div></div>
  <div class="card" style="margin-top:12px"><div class="kv" id="ekv"></div></div></div>
<section class="story">
  <p>The pulse comes back with the same energy and another shape: a long slow tail on one side, small ripples on the other. Each pitch t is moved along the line by how fast the echo turns there, the slope of its phase, which the next picture draws. On the line every pitch keeps its size, so the energy is the same before and after: the picture checks it to nine digits.</p>
</section>

<section class="story" id="phase-s">
  <h2>The echo’s phase</h2>
  <p>On the line, φ(½ + it) is a point on the unit circle. At t = 0 it is −1. As t grows it turns, faster and faster, and the Gamma factor sets the speed. ζ on the line Re s = 1 adds a ripple.</p>
  <p>Over a finite field 𝔽<sub>q</sub> the same picture is small enough to hold in the hand. Serre’s ray is the cusp of the tree of 𝔽<sub>q</sub>((1/t)). A wave sent down it comes back with ξ<sub>q</sub>(2s − 1)/ξ<sub>q</sub>(2s), the zeta function of 𝔽<sub>q</sub>(t) in the same place as ζ ({{ray_zeta}}). It too has size one on the line and inverts under s ↦ 1 − s, exactly as φ does ({{two_echoes}}). But its zeta function has no zeros, and its echo repeats itself every π/log q in t. The modular surface’s never repeats.</p>
</section>
<div class="fig two3"><div class="chart"><h4>The phase of the echo, unwound</h4><div class="cap">Blue: the modular surface, θ(t) with φ(½ + it) = e<sup>iθ</sup>. Orange: Serre’s ray over 𝔽₂. Both start at π, the echo −1</div><div id="c-phase"></div></div>
  <div class="chart"><h4>The echo at one pitch</h4><div class="cap">φ(½ + it) on the unit circle; drag t</div><div id="c-circ"></div><div class="controls"><label for="pt">t = <b id="ptv"></b></label> <input id="pt" type="range" min="0" max="300" value="0" style="flex:1"></div></div></div>

<section class="story" id="zeros-s">
  <h2>Where the zeros are</h2>
  <p>Left of the line the echo has poles. They sit at half the zeros of ζ, at s = ρ/2 (the Lean’s <span class="mono">resEquiv</span>), and since the Riemann hypothesis is proved they all have Re s = ¼ ({{res_quarter}}). Peter Lax and Ralph Phillips read them as tones.</p>
  <p>Their recipe has three steps, and the Lean has done each for the modular surface. Take the waves that leave the horn and the waves that enter it. Each is a closed space, spanned by the bundles moving up or down the horn ({{closure_span_outData}}, {{closure_span_inData}}). The echo never turns an incoming wave into an outgoing one ({{scat_mem_DmL2}}), so the two spaces are at right angles ({{Dp_orth_Dm}}). Take both away and watch what is left, as time runs.</p>
  <p>For every zero ρ of ζ there is a wave in what is left, the one whose echo would have a pole at 1 − ρ/2, where φ is zero instead ({{res_mem_K}}). The motion only shrinks and turns it, by e<sup>(ρ̄/2 − ½)τ</sup> ({{Z_resVec}}). So every pole s of the echo is a tone s − ½ of the drum ({{surface_isEigen_of_pole}}), and each one dies at exactly e<sup>−τ/4</sup> ({{surface_resonance_decay}}).</p>
  <p>And the drum has no other tones. On what is left the motion is a shift cut off at one end, so a tone is a single exponential ({{isEigen_iff_orth}}), and it survives exactly where the echo is zero ({{orth_iff_phiT_eq_zero}}). At s = 1 the residue 3/π stays, so the constant wave is not one ({{inner_expL_scat_gT}}). The tones of the modular surface are exactly ρ/2 − ½, one for each zero ρ of ζ ({{surface_modularSpectrum}}, {{surface_isEigen_iff_zeta}}). By Hardy’s theorem there are infinitely many ({{exists_isEigen_hardy}}). And the Riemann hypothesis is the same statement as this: the space of lattices rings down at one rate, e<sup>−τ/4</sup> ({{surface_rh_iff_vertical}}). This is Lax and Phillips’ theorem, for the surface itself, in Lean.</p>
</section>
<div class="fig"><div class="chart"><h4>The first six tones, dying away</h4><div class="cap">The real part of e<sup>(s − ½)τ</sup> for the poles s = ¼ + iγ/2 at the first six zeros of ζ, against time τ. The grey band is e<sup>−τ/4</sup>, the same for all of them</div><div id="c-tones"></div></div></div>
<div class="fig"><div class="chart"><h4>The echo in the plane of s</h4><div class="cap">The line Re s = ½ carries the continuous sound, with |φ| = 1. The pole at s = 1 is the constant wave. The red points are the poles left of the line, at ¼ + iγ/2 for the first ten zeros ½ + iγ of ζ, each checked in this page. Hover a point</div><div id="c-res"></div><p class="note" id="ressay" style="margin:10px 0 0"></p></div></div>

<section class="story" id="roads-s">
  <h2>Three roads to one drum</h2>
  <p>The tree had reached the numbers ρ/2 − ½ three times, by roads that did not meet: a model built on the poles of the echo, an operator on a list of the resonances; the inner horizon of a spinning black hole; and the drum itself. They are one thing. The model’s resonances are exactly the drum’s tones moved by ½ ({{surface_isEigen_iff_res}}), and each tone μ of the drum is a mode e<sup>μt</sup> of the model ({{surface_eigen_lattice_mode}}). Take the Kerr hole of mass 1 and spin √3/2, the photon’s rung: its inner horizon is at r₋ = ½, and every tone of the drum has real part (r₋ − M)/2 = −¼ ({{surface_spectrum_inner_depth}}). The rate at which the space of lattices rings down is half the depth of that horizon.</p>
  <p>The roads agree on the numbers and differ in shape. The drum’s tones are carried by vectors e<sub>ρ</sub>, and their inner products are 1/(1 − ρ/2 − ρ̄′/2), the Cauchy kernel of the half plane ({{inner_resVec}}). That is never zero ({{inner_resVec_ne_zero}}): no two tones of the drum are at right angles, while in the model every two are. The model has the right spectrum and the wrong geometry. The picture shows the angles for the first ten zeros.</p>
  <p>Why do the tones die at all? Not because of anything about ζ. Once the incoming and outgoing waves are taken away, the energy left at time τ is the part of the outgoing profile still beyond −τ ({{norm_Z_sq}}). It runs out up the horn and tends to zero ({{tendsto_Z}}), so every tone has Re μ &lt; 0 from leakage alone ({{isEigen_re_neg}}). Where on the left they sit is ζ’s business.</p>
</section>
<div class="fig"><div class="chart"><h4>How far from right angles the tones are</h4><div class="cap">The cosine of the angle between the tones e<sub>ρ</sub> and e<sub>ρ′</sub> for the first ten zeros ½ + iγ of ζ, from the Cauchy kernel: |⟨e<sub>ρ</sub>, e<sub>ρ′</sub>⟩|/(‖e<sub>ρ</sub>‖ ‖e<sub>ρ′</sub>‖) = 1/√(1 + (γ − γ′)²). Darker is nearer to parallel; none is zero. Hover a square</div><div id="c-gram"></div><p class="note" id="gramsay" style="margin:10px 0 0"></p></div></div>

<section class="story" id="graph-s">
  <h2>The same theorem on a network</h2>
  <p>The tree also has a drum made of a graph: the 167 network, fifteen classes joined by the step at 2, with Serre’s ray hung on one of the two loops of the class 12 as its horn. Time there comes in steps, so the recipe is the discrete one, and it holds for the surface sampled in time and for the graph alike ({{surfaceZ_isEigenZ}}). The network’s theorem is the drum’s, with its echo −D(z<sup>−1</sup>)/D(z) in place of φ: the tones are exactly the zeros of the echo inside the unit disc ({{modularSpectrum_167}}).</p>
  <p>The parts line up one by one. The surface’s constant wave, the pole of φ at s = 1, is the network’s photon, a pole of the echo at z = 1/√2. Neither is a tone ({{photon_not_eigen_167}}), and each puts one condition on what comes in: ∫ g(u) e<sup>u/2</sup> du = 0 on the surface, Σ<sub>j</sub> 2<sup>−j/2</sup> g(−1 − j) = 0 on the ray ({{photon_constraint_167}}). The network’s golden pair cancels out of the echo and is never a tone ({{golden_not_eigen_167}}), as the cusp forms never enter the surface’s sound. And the ray alone, with no network on its end, has no tones at all ({{ray_no_eigen}}).</p>
  <p>The same holds at every prime level, for every supersingular network opened at any of its classes ({{bound_states_every_level}}). A bound state there is a wave that only leaves, and its energy is real ({{bound_real}}). The photon is a simple pole of the echo that nothing cancels ({{vacuum_pole}}), and between it and the top of the band there is nothing ({{none_above_vacuum}}). Below the band, and between the band and the photon, there is at most one more bound state each ({{below_unique_z}}). Whether it is there is decided by the echo at the two ends of the band ({{above_exists_z}}): the count is 1 + [P(−1) &lt; 0] + [P(1) &gt; 0], Levinson’s rule, which a computer checked on 168 opened cells.</p>
  <p>Ramanujan’s bound does not forbid those extra states. Where opening a loop leaves two halves, the photon’s mirror image at E = −3 is bound too. But the converse is the true one: a single tone outside the band always makes one more bound state ({{second_bound_state}}). That is the network’s form of a zero off the line showing itself. Every tone of the network that is not real is a tone of its Lax–Phillips system, with no condition ({{isEigenZ_of_resonance_nonreal}}). At the three classes of 167 with a loop the photon is the only bound state ({{only_vacuum_167}}), and the network opened at the class 12 has a tone besides 0, a real one ({{nonzero_eigen_167}}).</p>
</section>

<section id="selberg-s">
  <h2>Selberg’s theorem: the even cusp forms exist</h2>
  <p class="lede">Besides the continuous sound of the horn, the drum has tones of its own: the even Hecke–Maaß cusp forms. That they exist is Selberg’s theorem. It is proved here, with no hypothesis ({{even_waves}}).</p>
  <p><b>How many.</b> Wall the surface into small boxes and take the waves in them with energy at most T². There are about T² of them. The horn’s continuous sound can take only O(T log T) of those dimensions, by Maass and Selberg’s rule on the critical line and the winding of the echo’s phase. The rest belong to the cusp forms. So the even cusp forms fill at least c T² − C T log T dimensions below T ({{even_cusp_count}}), and they are infinitely many ({{cusp_infinite}}). It is Weyl’s law minus the winding of the scattering phase.</p>
  <p><b>A wave, not just a count.</b> The tree smooths with a small bump to make a cusp form into a wave. On the cusp forms the smoothing has finite-dimensional eigenspaces of smooth even functions, with Fourier coefficients square-integrable up the horn ({{cusp_eigenspaces_dense}}, {{finiteDimensional_eigenspace_KopC}}, {{smooth_of_eigen}}, {{evenCoeffL2_eigen}}). Each nonzero eigenspace holds an even Hecke–Maaß wave ({{evenWave_of_eigenvalue}}). But one fixed bump can miss every cusp form, because its Selberg transform can vanish at every even eigenvalue. So the chain is rebuilt for any bump ({{KopB_hb}}: the old one is a case of it), and the bump is allowed to shrink. A shrinking bump tends to the identity ({{approx_identity}}), so some bump keeps a nonzero even cusp form ({{selbergEven_bump}}). The chain then gives a wave that solves the Laplace equation, is an eigenvector of every Hecke operator, and keeps its mass out of the horn ({{exists_evenWaveB}}, {{even_waves}}). The named form, {{even_waves_of_selberg}}, is no longer needed. The whole even sector — constants, continuous sound, cusp forms — is one theorem ({{even_sector}}). The odd cusp forms are counted by the tree’s Weyl law on the table: T²/24 below T (<span class="mono">RH.GravityLaw.WeylLaw.table_weyl_law</span>).</p>
</section>

<div class="fig"><div class="chart"><h4>How the theorem is put together</h4><div class="cap">Each box is a theorem in the tree, standard axioms only. The fixed bump of the old chain may miss every cusp form; the bump that shrinks cannot.</div><svg id="sel-chain" viewBox="0 0 860 180" role="img" aria-label="Selberg’s count gives a nonzero even cusp form; a shrinking bump keeps it; the eigenwave chain for any bump turns it into an even Hecke–Maaß wave" style="width:100%;height:auto;display:block"><defs><marker id="sel-arr" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto"><path d="M1 1L9 5L1 9" fill="none" stroke="var(--muted)" stroke-width="1.5"/></marker></defs><rect x="10" y="16" width="150" height="84" rx="8" fill="var(--s1)" fill-opacity=".08" stroke="var(--s1)"/><text x="85" y="40" text-anchor="middle" font-size="13" fill="var(--ink)" font-weight="500">Selberg’s count</text><text x="85" y="58" text-anchor="middle" font-size="13" fill="var(--ink)">≥ cT² − CT log T</text><text x="85" y="84" text-anchor="middle" font-size="11" fill="var(--muted)" font-family="var(--mono,monospace)">even_cusp_count</text><rect x="180" y="16" width="150" height="84" rx="8" fill="var(--s1)" fill-opacity=".08" stroke="var(--s1)"/><text x="255" y="40" text-anchor="middle" font-size="13" fill="var(--ink)" font-weight="500">a nonzero even</text><text x="255" y="58" text-anchor="middle" font-size="13" fill="var(--ink)">cusp form f</text><text x="255" y="84" text-anchor="middle" font-size="11" fill="var(--muted)" font-family="var(--mono,monospace)">exists_cusp_ne_zero</text><rect x="350" y="16" width="150" height="84" rx="8" fill="var(--s1)" fill-opacity=".08" stroke="var(--s1)"/><text x="425" y="40" text-anchor="middle" font-size="13" fill="var(--ink)" font-weight="500">a shrinking bump</text><text x="425" y="58" text-anchor="middle" font-size="13" fill="var(--ink)">keeps f</text><text x="425" y="84" text-anchor="middle" font-size="11" fill="var(--muted)" font-family="var(--mono,monospace)">approx_identity</text><rect x="520" y="16" width="150" height="84" rx="8" fill="var(--s1)" fill-opacity=".08" stroke="var(--s1)"/><text x="595" y="40" text-anchor="middle" font-size="13" fill="var(--ink)" font-weight="500">the eigenwave chain,</text><text x="595" y="58" text-anchor="middle" font-size="13" fill="var(--ink)">for any bump</text><text x="595" y="84" text-anchor="middle" font-size="11" fill="var(--muted)" font-family="var(--mono,monospace)">exists_evenWaveB</text><rect x="690" y="16" width="150" height="84" rx="8" fill="var(--s1)" fill-opacity=".08" stroke="var(--s1)"/><text x="765" y="40" text-anchor="middle" font-size="13" fill="var(--ink)" font-weight="500">an even</text><text x="765" y="58" text-anchor="middle" font-size="13" fill="var(--ink)">Hecke–Maaß wave</text><text x="765" y="84" text-anchor="middle" font-size="11" fill="var(--muted)" font-family="var(--mono,monospace)">even_waves</text><line x1="160" y1="58" x2="178" y2="58" stroke="var(--muted)" stroke-width="1.5" marker-end="url(#sel-arr)"/><line x1="330" y1="58" x2="348" y2="58" stroke="var(--muted)" stroke-width="1.5" marker-end="url(#sel-arr)"/><line x1="500" y1="58" x2="518" y2="58" stroke="var(--muted)" stroke-width="1.5" marker-end="url(#sel-arr)"/><line x1="670" y1="58" x2="688" y2="58" stroke="var(--muted)" stroke-width="1.5" marker-end="url(#sel-arr)"/><rect x="300" y="128" width="260" height="40" rx="8" fill="var(--neg,#e34948)" fill-opacity=".08" stroke="var(--neg,#e34948)" stroke-dasharray="4 3"/><text x="430" y="153" text-anchor="middle" font-size="12" fill="var(--ink)">one fixed bump may miss every cusp form</text><line x1="430" y1="102" x2="430" y2="126" stroke="var(--neg,#e34948)" stroke-dasharray="3 3"/></svg></div></div>
<div class="fig"><div class="controls"><label for="br">bump radius ρ: <b id="brv"></b></label> <input id="br" type="range" min="5" max="90" value="42" style="flex:1;min-width:200px"></div>
  <div class="chart"><h4>A bump’s Selberg transform, as the bump shrinks</h4><div class="cap">The smoothing by a bump acts on a wave of eigenvalue ¼ + r² as multiplication by h(r), here h(r)/h(i/2) for a bump of the tree’s shape, exp(1 − 1/(1 − u/U)), of hyperbolic radius ρ, computed in the page from the Legendre function P<sub>−½+ir</sub>(cosh d). Where h has a zero, that bump erases the wave. Shrink the bump: the zeros move out and h tends to 1, which is the approximate identity of {{approx_identity}}. The dashed line is the first even cusp form, r ≈ 13.78, a numerical value shown for scale; the proof does not use it</div><div id="c-bump"></div><div class="card" style="margin-top:12px"><div class="kv" id="bkv"></div></div></div></div>

<section class="story" id="que-s">
  <h2>The classical limit, and the symmetric square</h2>
  <p>A drum’s high tones should spread evenly over it: the higher the tone, the more its energy looks like the area. For the modular surface this is quantum unique ergodicity. Elon Lindenstrauss proved it, with Kannan Soundararajan’s bound on how much mass can escape up the horn. The tree holds Lindenstrauss’s theorem as a named statement and proves Soundararajan’s bound.</p>
  <p>Tested against a bundle of Eisenstein’s waves, the even spread is exactly two terms ({{eisensteinPartR_iff_symSqLine}}). One is the mean, which comes from the residue at s = 1. The other is the tone’s symmetric square, integrated along the critical line. The two steps between them are now theorems. Every profile can be pinched between smooth ones ({{profileApprox}}). The line can be moved past the pole, using the bound on 1/ζ that the Riemann hypothesis gives ({{mellinShift}}). So the even spread holds against every such bundle ({{eisensteinPartR_of_que}}).</p>
  <p>And it runs the other way. The classical limit forces the symmetric square of every high tone to die away on the critical line ({{que_forces_symSq}}, {{lindenstrauss_forces_symSq}}). That is a statement about L(½ + it, Sym² ψ) which number theory otherwise gets only from Lindelöf’s bound. The line can sit anywhere strictly between ½ and 1 ({{symSqLineSmooth_iff_right}}). In the physics, near a spacelike singularity the high-energy states of the billiard spread as the classical flow does. The part that would not spread is carried by the horn’s continuous sound, ¼ + t², and the classical limit makes it vanish.</p>
</section>

<section id="open-s">
  <h2>What is still open</h2>
  <ul class="open">
    <li><b>The Laplacian on all of H<sub>c</sub>.</b> It is proved on a dense family of bundles. Its closure as a self-adjoint operator is not written yet.</li>
    <li><b>The symmetric square on the line, directly.</b> The tree has its zeros on the line for every tone (constantterm/gln’s theorem). Turning that into the size the classical limit needs is Lindelöf’s bound, by the route the tree already uses for ζ. Not written yet.</li>
    <li><b>The cusp-form part of the classical limit.</b> It needs each even wave to be bounded on the surface. Their Fourier coefficients give that, but it is not written yet.</li>
    <li><b>The network’s full count.</b> 25 tones at the class 12 is a computer count. The Lean proves that the photon is the only bound state there and that there is a real tone.</li>
    <li><b>The tones as a basis.</b> Whether the tone vectors e<sub>ρ</sub> fill what is left. The spectrum does not need it; with the Cauchy kernel it would make the drum similar to the model, never unitarily equivalent.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files. The plan with every step is <a href="../../dag/plans/2026-12-30_wave_system.md">the wave system’s plan</a>, and the record is <a href="../../docs/record/networks-and-waves.md">networks and waves</a>.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = N.STORY_JS + r'''
// the page of the surface's wave (scripts/surfacewaveview.py)
const PI = Math.PI, GAMMA = __GAMMA__, B2K = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6, -3617 / 510, 43867 / 798, -174611 / 330];
const C = (a, b = 0) => [a, b], ad = (x, y) => [x[0] + y[0], x[1] + y[1]], sb = (x, y) => [x[0] - y[0], x[1] - y[1]], ml = (x, y) => [x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]];
const dv = (x, y) => { const d = y[0] * y[0] + y[1] * y[1]; return [(x[0] * y[0] + x[1] * y[1]) / d, (x[1] * y[0] - x[0] * y[1]) / d]; }, sc = (x, k) => [x[0] * k, x[1] * k];
const cex = x => { const e = Math.exp(x[0]); return [e * Math.cos(x[1]), e * Math.sin(x[1])]; }, clg = x => [Math.log(Math.hypot(x[0], x[1])), Math.atan2(x[1], x[0])], ab = x => Math.hypot(x[0], x[1]), cj = x => [x[0], -x[1]];
const npow = (n, s) => cex(sc(s, -Math.log(n)));            // n^{-s}
function zeta(s, n = 40){ let z = C(0); for (let k = 1; k < n; k++) z = ad(z, npow(k, s));
  z = ad(z, dv(npow(n, sb(s, C(1))), sb(s, C(1)))); z = ad(z, sc(npow(n, s), .5));
  let poch = s, np = npow(n, ad(s, C(1))), fact = 2; B2K.forEach((b, i) => { const k = i + 1; z = ad(z, sc(ml(poch, np), b / fact)); poch = ml(poch, ml(ad(s, C(2 * k - 1)), ad(s, C(2 * k)))); np = sc(np, 1 / (n * n)); fact *= (2 * k + 1) * (2 * k + 2); }); return z; }
function lgam(z){ const w = ad(z, C(8)); let r = sb(ml(sb(w, C(.5)), clg(w)), w); r = ad(r, C(.5 * Math.log(2 * PI)));
  for (let k = 1; k <= 6; k++){ let wp = C(1); for (let j = 0; j < 2 * k - 1; j++) wp = ml(wp, w); r = ad(r, sc(dv(C(1), wp), B2K[k - 1] / ((2 * k) * (2 * k - 1)))); }
  for (let k = 0; k < 8; k++) r = sb(r, clg(ad(z, C(k)))); return r; }
// φ(½ + it) = conj Λ(1 + 2it)/Λ(1 + 2it) = e^{iθ}, θ = 2t log π − 2 Im log Γ(½ + it) − 2 arg ζ(1 + 2it); arg ζ unwound along t from t → 0+, where it is −π/2
const argZ = (() => { let last = -PI / 2, tl = 0; return t => { if (t < tl) { last = -PI / 2; tl = 0; } const a = Math.atan2(...(z => [z[1], z[0]])(zeta(C(1, 2 * t)))); let d = a - last; d -= 2 * PI * Math.round(d / (2 * PI)); last += d; tl = t; return last; }; })();
function thetaAt(ts){ return ts.map(t => t === 0 ? PI : 2 * t * Math.log(PI) - 2 * lgam(C(.5, t))[1] - 2 * argZ(t)); }   // ts increasing from 0
const phiHalf = t => { if (Math.abs(t) < 1e-12) return C(-1); const w = C(1, 2 * Math.abs(t)), lam = ml(cex(ad(sc(w, -.5 * Math.log(PI)), lgam(sc(w, .5)))), zeta(w)), p = dv(cj(lam), lam); return t > 0 ? p : cj(p); };
// Serre's ray over 𝔽_q: (q − z²)/(1 − q z²), z = q^{−it}; its phase unwound, π at t = 0
const rayPhi = (q, t) => { const z2 = cex(C(0, -2 * t * Math.log(q))); return dv(sb(C(q), z2), sb(C(1), sc(z2, q))); };

// ---------- the echo of a pulse: scat = 𝓕⁻¹ φ(½ + i·) 𝓕 on a grid, one discrete Fourier sum each way (outRep_inData, scat_transl) ----------
const NG = 768, UL = 24, du = 2 * UL / NG, UG = Array.from({length: NG}, (_, n) => -UL + n * du), TG = Array.from({length: NG}, (_, k) => 2 * PI * (k - NG / 2) / (NG * du));
const PHG = TG.map(t => phiHalf(t)), CSc = new Float64Array(NG * NG), CSs = new Float64Array(NG * NG);
for (let k = 0; k < NG; k++) for (let n = 0; n < NG; n++){ const a = TG[k] * UG[n]; CSc[k * NG + n] = Math.cos(a); CSs[k * NG + n] = Math.sin(a); }
let ECHO = null;
function echo(w){ const g = UG.map(u => Math.exp(-(u * u) / (2 * w * w))), c0 = du / Math.sqrt(2 * PI), dt = 2 * PI / (NG * du), c1 = dt / Math.sqrt(2 * PI);
  const Gr = new Float64Array(NG), Gi = new Float64Array(NG), Hr = new Float64Array(NG), Hi = new Float64Array(NG);
  for (let k = 0; k < NG; k++){ let a = 0, b = 0; for (let n = 0; n < NG; n++){ a += g[n] * CSc[k * NG + n]; b += g[n] * CSs[k * NG + n]; } Gr[k] = a * c0; Gi[k] = b * c0;   // G(t) = (2π)^{-½} ∫ g e^{iut} du
    const [pr, pi] = PHG[k]; Hr[k] = pr * Gr[k] - pi * Gi[k]; Hi[k] = pr * Gi[k] + pi * Gr[k]; }
  const out = UG.map((u, n) => { let a = 0, b = 0; for (let k = 0; k < NG; k++){ const c = CSc[k * NG + n], si = CSs[k * NG + n]; a += Hr[k] * c + Hi[k] * si; b += Hi[k] * c - Hr[k] * si; } return [a * c1, b * c1]; });   // (2π)^{-½} ∫ φG e^{-iut} dt
  let e0 = 0, e1 = 0, eG = 0; for (let n = 0; n < NG; n++){ e0 += g[n] * g[n] * du; e1 += (out[n][0] ** 2 + out[n][1] ** 2) * du; eG += (Gr[n] ** 2 + Gi[n] ** 2) * dt; }
  return {g, out, e0, e1, eG, m: Math.max(...out.map(ab))}; }
function drawEcho(){ const tau = +$('et').value / 10, w = +$('ew').value / 100; $('etv').textContent = num(tau, 1); $('ewv').textContent = num(w, 2);
  if (!ECHO || ECHO.w !== w){ ECHO = echo(w); ECHO.w = w; }
  const W0 = 860, H0 = 300, L = 54, R = 12, X0 = -10, X1 = 14, sx = u => L + (u - X0) / (X1 - X0) * (W0 - L - R), sy0 = v => 70 - v * 55, sy1 = v => 220 - v / ECHO.m * 55;
  const pick = (arr, f) => UG.map((u, n) => [u + tau, f(arr[n])]).filter(p => p[0] >= X0 && p[0] <= X1);
  let s = `<line x1="${L}" x2="${W0 - R}" y1="70" y2="70" stroke="var(--line)"/><line x1="${L}" x2="${W0 - R}" y1="220" y2="220" stroke="var(--line)"/>`;
  s += txt(4, 74, 'in') + txt(4, 224, 'out');
  s += txt(W0 - 150, 276, 'position on the line');
  for (let u = -10; u <= 14; u += 2) s += `<line x1="${sx(u).toFixed(1)}" x2="${sx(u).toFixed(1)}" y1="282" y2="287" stroke="var(--muted)"/>` + txt(sx(u) - 6, 299, num(u, 0));
  const band = (pts, sy) => 'M' + pts.map(p => sx(p[0]).toFixed(1) + ',' + sy(p[1]).toFixed(1)).join('L') + 'L' + pts.slice().reverse().map(p => sx(p[0]).toFixed(1) + ',' + sy(-p[1]).toFixed(1)).join('L') + 'Z';
  const gi = pick(ECHO.g, x => x), oa = pick(ECHO.out, x => ab(x)), or = pick(ECHO.out, x => x[0]);
  s += `<path d="${band(gi, sy0)}" fill="var(--line)" opacity=".7"/><path d="${line(gi, sx, sy0)}" fill="none" stroke="var(--s1)" stroke-width="1.8"/>`;
  s += `<path d="${band(oa, sy1)}" fill="var(--line)" opacity=".7"/><path d="${line(or, sx, sy1)}" fill="none" stroke="var(--s1)" stroke-width="1.5"/>`;
  svg('c-echo', W0, H0, 'a pulse before and after the echo', s);
  kv('ekv', [['energy of the pulse in', num(ECHO.e0, 9)], ['energy of what goes out', num(ECHO.e1, 9)], ['energy in the pitches, ∫|𝓕g|²', num(ECHO.eG, 9)], ['tallest point, in and out', `1 and ${num(ECHO.m, 3)}`], ['pitches used', `|t| ≤ ${num(TG[NG - 1], 1)}, ${NG} of them`]]);
  $('c-echo').dataset.ok = Math.abs(ECHO.e0 - ECHO.e1) < 1e-9 * ECHO.e0 && Math.abs(ECHO.e0 - ECHO.eG) < 1e-9 * ECHO.e0 && PHG.every(p => Math.abs(ab(p) - 1) < 1e-9); }
$('et').oninput = drawEcho; $('ew').oninput = drawEcho; drawEcho();

// ---------- the phase of the echo, unwound, beside Serre's ray over 𝔽₂ (two_echoes, ray_zeta) ----------
{ const T1 = 30, ts = Array.from({length: 601}, (_, i) => i * T1 / 600), th = thetaAt(ts);
  let last = PI; const thq = ts.map(t => { const p = rayPhi(2, t), a = Math.atan2(p[1], p[0]); let d = a - last; d -= 2 * PI * Math.round(d / (2 * PI)); last += d; return last; });
  const lo = Math.min(...th, ...thq) - 4, hi = Math.max(...th, ...thq) + 6, W0 = 560, H0 = 300, L = 46, sx = t => L + t / T1 * (W0 - L - 10), sy = v => 12 + (hi - v) / (hi - lo) * (H0 - 40);
  let s = '';
  for (let v = Math.ceil(lo / 20) * 20; v <= hi; v += 20) s += `<line x1="${L}" x2="${W0 - 10}" y1="${sy(v).toFixed(1)}" y2="${sy(v).toFixed(1)}" stroke="var(--line)"/>` + txt(4, sy(v) + 4, num(v, 0));
  for (let t = 0; t <= T1; t += 5) s += txt(sx(t) - 5, H0 - 8, num(t, 0));
  s += `<path d="${line(ts.map((t, i) => [t, thq[i]]), sx, sy)}" fill="none" stroke="var(--s2)" stroke-width="1.8"/><path d="${line(ts.map((t, i) => [t, th[i]]), sx, sy)}" fill="none" stroke="var(--s1)" stroke-width="2"/>`;
  s += txt(sx(T1) - 140, sy(thq[600]) + 22, 'Serre’s ray over 𝔽₂', 'fill="var(--s2)"') + txt(sx(T1) - 140, sy(th[600]) - 10, 'the modular surface', 'fill="var(--s1)"');
  svg('c-phase', W0, H0, 'the phase of the echo against t', s);
  const per = PI / Math.log(2), rep = ts.filter(t => t + per <= T1).every(t => { const a = rayPhi(2, t), b = rayPhi(2, t + per); return ab(sb(a, b)) < 1e-9; });
  const p0 = phiHalf(1e-5), q0 = rayPhi(2, 0), z2 = zeta(C(2)), unit = ts.every(t => Math.abs(ab(phiHalf(t)) - 1) < 1e-9 && Math.abs(ab(rayPhi(2, t)) - 1) < 1e-12);
  const agree = ts.every((t, i) => i === 0 || ab(sb(phiHalf(t), cex(C(0, th[i])))) < 1e-7);
  $('c-phase').dataset.ok = ab(sb(p0, C(-1))) < 1e-3 && ab(sb(q0, C(-1))) < 1e-12 && Math.abs(z2[0] - PI * PI / 6) < 1e-10 && unit && rep && agree;
  const drawCirc = () => { const t = +$('pt').value / 10, p = phiHalf(t), R0 = 80, cx = 110, cy = 100; $('ptv').textContent = num(t, 1);
    let c = `<circle cx="${cx}" cy="${cy}" r="${R0}" fill="none" stroke="var(--line)"/><line x1="${cx - R0 - 8}" x2="${cx + R0 + 8}" y1="${cy}" y2="${cy}" stroke="var(--line)"/><line x1="${cx}" x2="${cx}" y1="${cy - R0 - 8}" y2="${cy + R0 + 8}" stroke="var(--line)"/>`;
    c += txt(cx - R0 - 22, cy + 4, '−1') + txt(cx + R0 + 4, cy + 4, '1');
    c += `<line x1="${cx}" y1="${cy}" x2="${(cx + R0 * p[0]).toFixed(1)}" y2="${(cy - R0 * p[1]).toFixed(1)}" stroke="var(--s1)" stroke-width="1.5"/><circle cx="${(cx + R0 * p[0]).toFixed(1)}" cy="${(cy - R0 * p[1]).toFixed(1)}" r="6" fill="var(--s1)"/>`;
    const q = rayPhi(2, t); c += `<circle cx="${(cx + R0 * q[0]).toFixed(1)}" cy="${(cy - R0 * q[1]).toFixed(1)}" r="4.5" fill="var(--s2)"/>`;
    c += txt(8, 196, `|φ| = ${num(ab(p), 9)}`); svg('c-circ', 220, 205, 'the echo on the unit circle', c); };
  $('pt').oninput = drawCirc; drawCirc(); }

// ---------- the first six tones, e^{(s − ½)τ} at s = ¼ + iγ/2 (surface_isEigen_of_pole, surface_resonance_decay) ----------
{ const W0 = 860, rows = 6, rh = 58, H0 = rows * rh + 30, L = 120, T1 = 14, sx = t => L + t / T1 * (W0 - L - 12);
  let s = '', worst = 0;
  for (let k = 0; k < rows; k++){ const y0 = 20 + k * rh + rh / 2, sy = v => y0 - v * rh * .42, g = GAMMA[k], sres = C(.25, g / 2);
    const pts = Array.from({length: 701}, (_, i) => { const t = i * T1 / 700, z = cex(sc(sb(sres, C(.5)), t)); worst = Math.max(worst, Math.abs(ab(z) - Math.exp(-t / 4))); return [t, z[0]]; });
    const env = Array.from({length: 141}, (_, i) => i * T1 / 140);
    s += `<path d="M${env.map(t => sx(t).toFixed(1) + ',' + sy(Math.exp(-t / 4)).toFixed(1)).join('L')}L${env.slice().reverse().map(t => sx(t).toFixed(1) + ',' + sy(-Math.exp(-t / 4)).toFixed(1)).join('L')}Z" fill="var(--line)" opacity=".6"/>`;
    s += `<path d="${line(pts, sx, sy)}" fill="none" stroke="var(--s1)" stroke-width="1.4"/>` + txt(6, y0 + 4, `γ = ${num(g, 3)}`); }
  for (let t = 0; t <= T1; t += 2) s += txt(sx(t) - 4, H0 - 6, num(t, 0));
  svg('c-tones', W0, H0, 'the first six resonances as decaying oscillations', s);
  $('c-tones').dataset.ok = worst < 1e-12; }

// ---------- the poles of φ left of the line, at half the zeros of ζ (res_quarter), each zero checked ----------
{ const W0 = 860, H0 = 330, L = 50, sx = x => L + x / 1.15 * (W0 - L - 20), sy = y => H0 - 26 - y / 26 * (H0 - 46);
  const chk = GAMMA.map(g => ab(zeta(C(.5, g))));
  let s = `<line x1="${sx(0)}" x2="${sx(1.15)}" y1="${sy(0)}" y2="${sy(0)}" stroke="var(--muted)"/><line x1="${sx(0)}" x2="${sx(0)}" y1="${sy(0)}" y2="${sy(26)}" stroke="var(--muted)"/>`;
  [0, .25, .5, 1].forEach(x => s += txt(sx(x) - 8, H0 - 8, x === .25 ? '¼' : x === .5 ? '½' : num(x, 0)));
  for (let y = 5; y <= 25; y += 5) s += txt(18, sy(y) + 4, num(y, 0));
  s += `<line x1="${sx(.5)}" x2="${sx(.5)}" y1="${sy(0)}" y2="${sy(26)}" stroke="var(--s1)" stroke-width="3" opacity=".6"/>` + txt(sx(.5) + 6, sy(25), 'Re s = ½: the continuous sound, |φ| = 1', 'fill="var(--s1)"');
  s += `<line x1="${sx(.25)}" x2="${sx(.25)}" y1="${sy(0)}" y2="${sy(26)}" stroke="var(--line)" stroke-dasharray="4 4"/>`;
  s += `<circle cx="${sx(1)}" cy="${sy(0)}" r="6" fill="none" stroke="var(--ink)" stroke-width="2"/>` + txt(sx(1) - 120, sy(0) - 12, 's = 1: the constant wave, residue 3/π');
  GAMMA.forEach((g, i) => s += `<circle class="rz" data-i="${i}" cx="${sx(.25)}" cy="${sy(g / 2).toFixed(1)}" r="6" fill="var(--neg,#e34948)"/>`);
  svg('c-res', W0, H0, 'the poles of the echo at half the zeros of zeta', s);
  document.querySelectorAll('#c-res .rz').forEach(el => el.onmouseenter = () => { const i = +el.dataset.i; $('ressay').textContent = `s = ¼ + ${num(GAMMA[i] / 2, 6)}i, half of the zero ½ + ${num(GAMMA[i], 6)}i of ζ; there |ζ| = ${chk[i].toExponential(1)} in this page`; });
  $('ressay').textContent = `The largest |ζ(½ + iγ)| over the ten points, computed here: ${Math.max(...chk).toExponential(1)}.`;
  $('c-res').dataset.ok = chk.every(x => x < 1e-6); }

// ---------- the angles between the tone vectors, from the Cauchy kernel (inner_resVec, inner_resVec_ne_zero) ----------
{ const n = GAMMA.length, cell = 36, L = 70, W0 = L + n * cell + 20, H0 = n * cell + 50;
  const G = (i, j) => ab(dv(C(1), sb(sb(C(1), C(.25, GAMMA[i] / 2)), C(.25, -GAMMA[j] / 2))));   // |1/(1 − ρ/2 − ρ̄′/2)|, ρ = ½ + iγ
  let s = '', worst = 0, least = 1;
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++){
    const c = G(i, j) / Math.sqrt(G(i, i) * G(j, j)), d = GAMMA[i] - GAMMA[j];
    worst = Math.max(worst, Math.abs(c - 1 / Math.sqrt(1 + d * d))); if (i !== j) least = Math.min(least, c);
    s += `<rect class="gq" data-i="${i}" data-j="${j}" data-c="${c}" x="${L + j * cell}" y="${20 + i * cell}" width="${cell - 2}" height="${cell - 2}" fill="var(--s1)" fill-opacity="${(.08 + .92 * c).toFixed(3)}"/>`; }
  GAMMA.forEach((g, i) => { s += txt(4, 20 + i * cell + cell / 2 + 4, num(g, 2)); s += txt(L + i * cell + 2, H0 - 12, num(g, 1)); });
  svg('c-gram', W0, H0, 'cosines of the angles between the resonance vectors of the first ten zeros', s);
  document.querySelectorAll('#c-gram .gq').forEach(el => el.onmouseenter = () => { const i = +el.dataset.i, j = +el.dataset.j; $('gramsay').textContent = `γ = ${num(GAMMA[i], 4)} and γ′ = ${num(GAMMA[j], 4)}: cosine ${num(+el.dataset.c, 5)}, angle ${num(Math.acos(Math.min(1, +el.dataset.c)) * 180 / PI, 2)}°`; });
  $('gramsay').textContent = `The smallest cosine between two different tones here is ${num(least, 4)}, at the farthest pair: never zero, so never at right angles.`;
  $('c-gram').dataset.ok = worst < 1e-12 && least > 0; }

// ---------- Selberg's theorem: a bump's Selberg transform as the bump shrinks (approx_identity, selbergEven_bump) ----------
{ const R0 = 13.7798, RMAX = 40, W0 = 860, H0 = 300, L = 46, LO = -0.45, HI = 1.08, ND = 70, NT = 48;
  const sx = r => L + r / RMAX * (W0 - L - 16), sy = v => H0 - 30 - (v - LO) / (HI - LO) * (H0 - 50);
  const bumpH = (rho, rs) => { const U = 2 * (Math.cosh(rho) - 1), dd = rho / ND, dth = PI / NT, ws = [], A = [], Lg = [];
    let m = 0;
    for (let i = 0; i < ND; i++){ const d = (i + .5) * dd, t = 2 * (Math.cosh(d) - 1) / U, k = t < 1 ? Math.exp(1 - 1 / (1 - t)) : 0, w = k * Math.sinh(d) * dd; ws.push(w); m += w;
      const c = Math.cosh(d), sh = Math.sinh(d), a = [], l = [];
      for (let j = 0; j < NT; j++){ const x = c + sh * Math.cos((j + .5) * dth); a.push(1 / Math.sqrt(x)); l.push(Math.log(x)); } A.push(a); Lg.push(l); }
    return rs.map(r => { let h = 0; for (let i = 0; i < ND; i++){ let q = 0; for (let j = 0; j < NT; j++) q += A[i][j] * Math.cos(r * Lg[i][j]); h += ws[i] * q / NT; } return h / m; }); };
  const RS = Array.from({length: 201}, (_, i) => RMAX * i / 200);
  const zeroOf = hs => { for (let i = 1; i < hs.length; i++) if (hs[i - 1] > 0 && hs[i] <= 0) return RS[i - 1] + (RS[i] - RS[i - 1]) * hs[i - 1] / (hs[i - 1] - hs[i]); return null; };
  const drawBump = () => { const rho = +$('br').value / 100; $('brv').textContent = num(rho, 2);
    const hs = bumpH(rho, RS), v = bumpH(rho, [R0])[0], z = zeroOf(hs), cl = x => Math.max(LO, Math.min(HI, x));
    let c = `<line x1="${sx(0)}" x2="${sx(RMAX)}" y1="${sy(0)}" y2="${sy(0)}" stroke="var(--muted)"/><line x1="${sx(0)}" x2="${sx(RMAX)}" y1="${sy(1)}" y2="${sy(1)}" stroke="var(--line)" stroke-dasharray="2 4"/><line x1="${sx(0)}" x2="${sx(0)}" y1="${sy(LO)}" y2="${sy(HI)}" stroke="var(--muted)"/>`;
    [0, 10, 20, 30, 40].forEach(r => c += txt(sx(r) - 6, H0 - 8, num(r, 0)));
    c += txt(sx(0) - 16, sy(0) + 4, '0') + txt(sx(0) - 16, sy(1) + 4, '1') + txt(sx(RMAX) - 70, H0 - 8, 'r', '');
    c += `<line x1="${sx(R0)}" x2="${sx(R0)}" y1="${sy(LO)}" y2="${sy(HI)}" stroke="var(--muted)" stroke-width="1.5" stroke-dasharray="6 4"/>` + txt(sx(R0) + 6, sy(HI) + 12, 'first even cusp form, r ≈ 13.78');
    c += `<path d="${line(RS.map((r, i) => [r, cl(hs[i])]), sx, sy)}" fill="none" stroke="var(--s1)" stroke-width="2"/>`;
    c += `<circle cx="${sx(R0)}" cy="${sy(cl(v)).toFixed(1)}" r="6" fill="var(--s1)"/>`;
    svg('c-bump', W0, H0, `the Selberg transform of a bump of radius ${num(rho, 2)}: ${num(v, 3)} at r = 13.78`, c);
    kv('bkv', [['h(13.78)/h(i/2)', num(v, 3)], ['first zero of h', z === null ? 'beyond r = 40' : 'r ≈ ' + num(z, 1)],
      ['this bump on that wave', Math.abs(v) < .03 ? 'nearly erases it: a zero sits on it' : (z !== null && z < R0 ? 'keeps it, though zeros have passed it' : 'keeps it: the zeros are beyond it')]]); };
  $('br').oninput = drawBump; drawBump();
  const z1 = zeroOf(bumpH(.15, RS)), z2 = zeroOf(bumpH(.6, RS));
  $('c-bump').dataset.ok = Math.abs(bumpH(.05, [0])[0] - 1) < 2e-3 && z2 !== null && (z1 === null || z1 > z2); }
'''


def main():
    need(W + D + 'ContinuousSpectrum.lean', '((1 / 4 + t ^ 2 : ℝ) : ℂ) * U (TrackE1.QcL P) t')
    need(W + D + 'TrackF2/TransRep.lean', 'transRep (wave τ x) = transl τ (transRep x)', 'outRep x = scat (inRep x)')
    need(W + D + 'TrackF2/Incoming.lean', 'outRep (inData P) = scat (I • (kapRS (velP P)).toLp 2 volume)')
    need(W + D + 'TrackD2/PhiStrip.lean', '‖phiT (1 / 2 + t * I)‖ = 1')
    need(W + 'Dec30/OpenEnd/Ray.lean', 'rayPhi q s = q * zetaFq q (2 * s - 1) / zetaFq q (2 * s)')
    need(W + 'Dec30/LatticeHP/LatticeGenerator.lean', 'r.1.re = 1 / 4', 'Complex.exp ((r.1 - 1 / 2) * t)')
    # the numbers the page draws, checked here apart from its script
    assert abs(zeta(2) - math.pi ** 2 / 6) < 1e-10 and abs(zeta(4) - math.pi ** 4 / 90) < 1e-10
    for g in GAMMA:
        assert abs(zeta(.5 + 1j * g)) < 1e-6, g
    assert abs(phi_half(1e-5) + 1) < 1e-3 and all(abs(abs(phi_half(t)) - 1) < 1e-9 for t in (.3, 1, 7.5, 20, 60))
    q = 2
    ray = lambda t: (q - q ** (-2j * t)) / (1 - q * q ** (-2j * t))
    assert abs(ray(0) + 1) < 1e-12 and abs(ray(3.1) - ray(3.1 + math.pi / math.log(q))) < 1e-12 and abs(abs(ray(1.7)) - 1) < 1e-12
    # the Kerr hole of the photon's rung, M = 1, a = sqrt 3/2: r- = 1/2 and (r- - M)/2 = -1/4; the Gram cosines
    rm = 1 - math.sqrt(1 - 3 / 4); assert abs(rm - .5) < 1e-15 and abs((rm - 1) / 2 + .25) < 1e-15
    cos = [[abs(1 / (1 - (.25 + .5j * a) - (.25 - .5j * b))) / 2 for b in GAMMA] for a in GAMMA]
    assert all(abs(cos[i][j] - 1 / math.sqrt(1 + (GAMMA[i] - GAMMA[j]) ** 2)) < 1e-12 and cos[i][j] > 0 for i in range(10) for j in range(10))
    need(W + D + 'Bump/Selberg.lean', 'theorem even_waves', 'theorem selbergEven_bump')
    need(W + D + 'Wired.lean', 'surface.IsEigen μ ↔ ∃ r : Res', '⟪resVec h1, resVec h1\'⟫_ℂ ≠ 0')
    N.build('surfacewave', 'The wave on the modular surface', CITED, BODY, SCRIPT.replace('__GAMMA__', repr(GAMMA)),
            [('top-s', 'The echo'), ('pieces-s', 'Three pieces'), ('wave-s', 'The wave'), ('shift-s', 'A shift'), ('phase-s', 'The phase'),
             ('zeros-s', 'The zeros'), ('roads-s', 'Three roads'), ('graph-s', 'A network'), ('selberg-s', 'Selberg'), ('que-s', 'Classical limit'), ('open-s', 'Still open'), ('thm-s', 'The theorems')], {})


if __name__ == '__main__':
    main()
