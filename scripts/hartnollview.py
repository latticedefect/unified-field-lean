#!/usr/bin/env python3
"""scripts/hartnollview.py — write dag/viewer/hartnoll.html: Hartnoll–Yang's billiard at the end of time and Boyle–Turok's universe, and
what the tree proves about each.

Tom 2026-12-28: "is there a hartnold yang and turok page please?". Hartnoll and Yang's conformal primon gas at the end of time
(arXiv:2502.02661), which is Root I of LIVE_PROOF.md (RH.GravityLaw.Root.RootI); Boyle and Turok's universe (arXiv:2109.06204) and
Turok's recent papers; the Plancherel average of the horizon factor (Hartnoll–Yang eq. 91). The frame, the reading of the Lean and the
check of the axioms are scripts/notepage.py. Run from the repo root with /usr/bin/python3; `--axioms` asks Lean about what is new."""
import notepage as N
from dec25view import need

W = N.W
CITED = [('Dec24/GravityLaw/Root/Path', ['RootI']), ('Dec24/GravityLaw/BianchiNine', ['table_of_bianchiNine']), ('Dec24/GravityLaw/GaussErgodic', ['billiard_ergodic']),
         ('Dec21/BilliardBound/EnergyBound', ['energy_bound']), ('Dec21/BilliardBound/WaveDoor', ['wave_on_half_line']), ('Dec21/BilliardBound/Existence', ['exists_wave']),
         ('Dec21/BilliardBound/HeckeWave', ['exists_hecke_wave']), ('Dec21/BilliardBound/HeckeSymm', ['heckeOp_symm']), ('Dec24/GravityLaw/WeylLaw/OnTable', ['table_weyl_law']),
         ('Dec24/GravityLaw/Root/Complete', ['evolution_complete']), ('Dec25/NoEscape/Join', ['noEscape']), ('Dec25/WaveEdge/Edge', ['waveEdge']),
         ('Dec18/TurokCmHartnollMp/FriedmannBilliard', ['beta_pt', 'walls_pt', 'billiard_pt', 'pt_duality', 'wave_pt', 'corner_universes']),
         ('Dec18/TurokCmHartnollMp/HartnollTurok', ['turokX_cay', 'cay_swap', 'cay_modular', 'walls_are_swap_loci', 'turok_eq6_wdw', 'einstein_static_bottom', 'odd_inversion',
                                                    'btv_fixed_ray']),
         ('Dec21/FrontierDeSitter/HartnollTurokVacuum', ['vacuum_selberg', 'window_below_waves']),
         ('Dec14/PrimonAverage/PrimonAverage', ['primonAverage_inside', 'primonAverage_outside', 'kink_third', 'witten_ramanujan']),
         ('Dec14/FabricEntropy/FabricEntropy', ['gas_summable_iff']), ('Dec23/ChemicalPotential/ChargedGas', ['ramanujan_iff_imaginary', 'photon_condenses']),
         ('Dec18/TurokCmHartnollMp/TurokRecent', ['cubic_vertex', 'ghost_pole', 'ghost_swap', 'kasner_not_free', 'mirror_radial']),
         ('Dec25/WeakCoupling/OnePrinciple', ['frame_blind', 'action_is_square', 'self_force']),
         ('Dec22/HartnollAdelic/AE3Walls', ['ae3_walls']), ('Dec22/HartnollAdelic/ScatteringJoin', ['ymRenorm_zero_iff_resonance'])]

TB, PA, FE, FB, SS, HT, HA = (W + x for x in ('Dec21/BilliardBound/Table.lean', 'Dec14/PrimonAverage/PrimonAverage.lean', 'Dec14/FabricEntropy/FabricEntropy.lean',
                                              'Dec18/TurokCmHartnollMp/FriedmannBilliard.lean', 'Dec18/TurokCmHartnollMp/SheetSwap.lean',
                                              'Dec18/TurokCmHartnollMp/HartnollTurok.lean', 'Dec14/HeckeAngleLaw/HeckeAngleLaw.lean'))

BODY = r'''
<style>#bil svg,#tur svg{display:block;margin:0 auto}</style>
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
    <div class="ctl"><label for="bn">bounces = <b id="bnv"></b></label><input id="bn" type="range" min="1" max="80" step="1" value="24"></div></div>
  <div class="two"><div class="chart"><h4>The ball on Hartnoll and Yang's table</h4><div class="cap">The walls x = 0, x = ½ and x² + y² = 1; the cusp goes on upward</div><div id="bil"></div></div><div class="card" id="bilf"></div></div>
</section>

<section id="wave-s">
  <h2>Its quantum states are Hecke waves on the line</h2>
  <p class="lede">Quantised, the ball becomes a wave ψ on the table that vanishes on the walls, with −y²Δψ = s(1 − s)ψ. The table is narrow, so every such wave has energy at least 4π² times its norm
  ({{energy_bound}}). Hence every nonzero wave of finite energy has Re s = ½ and (Im s)² ≥ 4π² − ¼ ({{wave_on_half_line}}): Selberg's bound for the odd waves of level one, and the
  conformal weights s, 1 − s of Hartnoll and Yang. Such waves exist ({{exists_wave}}), and they can be taken to be eigenfunctions of every Hecke operator ({{exists_hecke_wave}}), which are symmetric, so their
  eigenvalues are real ({{heckeOp_symm}}).</p>
  <p class="lede">They are a complete basis of states, counted by Weyl's law, the number with |Im s| ≤ T being T²/24 to leading order ({{table_weyl_law}}). Every state of the table evolves by one unitary
  group in the time log s, with frequencies at least √(4π² − ¼) ({{evolution_complete}}). No mass of the waves escapes into the cusp, uniformly over the basis, which is Soundararajan's theorem
  ({{noEscape}}); and no wave's L-function vanishes on the edge of its strip ({{waveEdge}}).</p>
  <p class="lede">All of this is one theorem, Root I of the proof path: 45 clauses, each a theorem of the tree, from Kasner's solutions and the bounce through the table, the waves, their L-functions and
  the unitary evolution to N coupled points that decouple at the singularity ({{RootI}}).</p>
  <p class="not">Four inputs stay open: Ramanujan–Petersson for the waves, the zeros of their L-functions on the centre line, Lindenstrauss's limit of the densities (the classical limit), and the continuum
  past N points. The lowest wave of the table is not computed in Lean; a quick test outside it gives an energy of 91.14, Im s ≈ 9.53.</p>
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
    <div class="ctl"><label for="tr">radiation r = <b id="trv"></b></label><input id="tr" type="range" min="0.2" max="4" step="0.01" value="1.6"></div></div>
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
    <li><b>Past one point.</b> N coupled points have a unitary evolution that decouples at the singularity, for every finite N. The continuum of points and the whole metric, Root II, are open.</li>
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

// ---- the billiard: geodesics of the upper half plane, x' = y cos θ, y' = y sin θ, θ' = −cos θ (unit hyperbolic speed), reflected at x = 0, x = ½, |z| = 1
function billiard(x0, y0, th0, nb){ const F = (x, y, t) => [y * Math.cos(t), y * Math.sin(t), -Math.cos(t)];
  const step = (x, y, t, h) => { const a = F(x, y, t), b = F(x + h / 2 * a[0], y + h / 2 * a[1], t + h / 2 * a[2]), c = F(x + h / 2 * b[0], y + h / 2 * b[1], t + h / 2 * b[2]), d = F(x + h * c[0], y + h * c[1], t + h * c[2]);
    return [x + h / 6 * (a[0] + 2 * b[0] + 2 * c[0] + d[0]), y + h / 6 * (a[1] + 2 * b[1] + 2 * c[1] + d[1]), t + h / 6 * (a[2] + 2 * b[2] + 2 * c[2] + d[2])]; };
  const out = (x, y) => x < 0 ? 'x = 0' : x > 0.5 ? 'x = ½' : x * x + y * y < 1 ? 'the circle' : null;
  let x = x0, y = y0, t = th0, top = y0, len = 0; const P = [[x, y]], hits = [];
  for (let k = 0; k < 400000 && hits.length < nb; k++){ const h = 0.004, [a, b, c] = step(x, y, t, h), w = out(a, b);
    if (!w){ x = a; y = b; t = c; len += h; if (k % 3 === 0) P.push([x, y]); top = Math.max(top, y); continue; }
    let lo = 0, hi = h; for (let i = 0; i < 40; i++){ const m = (lo + hi) / 2, [u, v] = step(x, y, t, m); if (out(u, v)) hi = m; else lo = m; }
    [x, y, t] = step(x, y, t, lo); len += lo; P.push([x, y]); hits.push(w);
    if (w === 'the circle'){ const r = Math.hypot(x, y), nx = x / r, ny = y / r, dx = Math.cos(t), dy = Math.sin(t), dn = dx * nx + dy * ny; t = Math.atan2(dy - 2 * dn * ny, dx - 2 * dn * nx); }
    else t = Math.PI - t; }
  return {P, hits, top, len}; }
on(['bx', 'bt', 'bn'], () => { const x0 = +$('bx').value, th = +$('bt').value, nb = +$('bn').value, y0 = 1.25 + 0 * x0;
  $('bxv').textContent = x0.toFixed(3); $('btv').textContent = th.toFixed(1) + '°'; $('bnv').textContent = nb;
  const {P, hits, top, len} = billiard(x0, Math.max(y0, Math.sqrt(1 - x0 * x0) + 0.05), th * Math.PI / 180, nb);
  const X0 = -0.06, X1 = 0.56, Y0 = 0.82, Y1 = 2.3, S = 330, W = (X1 - X0) * S, H = (Y1 - Y0) * S, px = x => ((x - X0) * S).toFixed(1), py = y => ((Y1 - y) * S).toFixed(1);
  let arc = ''; for (let i = 0; i <= 40; i++){ const x = 0.5 * i / 40; arc += (i ? 'L' : 'M') + px(x) + ',' + py(Math.sqrt(1 - x * x)); }
  const table = `M${px(0)},${py(Y1)}L${px(0)},${py(1)}` + arc.replace(/^M/, 'L') + `L${px(0.5)},${py(Y1)}Z`;
  const path = P.map((p, i) => (i ? 'L' : 'M') + px(p[0]) + ',' + py(Math.min(p[1], Y1 + 2))).join('');
  $('bil').innerHTML = `<svg viewBox="0 0 ${W.toFixed(0)} ${H.toFixed(0)}" style="max-width:${W.toFixed(0)}px" role="img" aria-label="a billiard path on the table"><defs><clipPath id="bclip"><rect width="${W}" height="${H}"/></clipPath></defs>
    <path d="${table}" fill="var(--s1)" fill-opacity=".09"/><g clip-path="url(#bclip)"><path d="${path}" fill="none" stroke="var(--s2)" stroke-width="1.3" stroke-linejoin="round"/></g>
    <path d="M${px(0)},${py(Y1)}L${px(0)},${py(1)}${arc.replace(/^M/, 'L')}L${px(0.5)},${py(Y1)}" fill="none" stroke="var(--ink)" stroke-width="1.6"/>
    <circle cx="${px(P[0][0])}" cy="${py(P[0][1])}" r="4.5" fill="var(--s2)"/><text x="${px(0) - 4}" y="${py(1) + 14}" text-anchor="end" font-size="11" fill="var(--muted)">i</text><text x="${(+px(0.5)) + 4}" y="${py(Math.sqrt(3) / 2) + 12}" font-size="11" fill="var(--muted)">e<tspan dy="-5" font-size="9">iπ/3</tspan></text></svg>`;
  const c = w => hits.filter(h => h === w).length;
  $('bilf').dataset.v = [hits.length, c('x = 0'), c('x = ½'), c('the circle')].join(); $('bilf').innerHTML = `<div class="kv"><span>bounces</span><b>${hits.length}</b><span>on x = 0</span><b>${c('x = 0')}</b><span>on x = ½</span><b>${c('x = ½')}</b><span>on the circle</span><b>${c('the circle')}</b><span>highest point</span><b>y = ${top.toFixed(2)}</b><span>hyperbolic length</span><b>${len.toFixed(2)}</b><span>the walls in order</span><b style="font-weight:400">${hits.slice(0, 24).map(h => ({'x = 0': '0', 'x = ½': '½', 'the circle': '○'})[h]).join(' ')}${hits.length > 24 ? ' …' : ''}</b></div>
    <p class="note" style="margin:10px 0 0">Each bounce is a reflection, an isometry of the hyperbolic plane. The ball can run far up into the cusp, the long Kasner epochs, but it always comes back down: the table has finite area, π/6.</p>`; });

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
      + (Math.abs(k3) > 1e-9 ? `<span>its wave</span><b>s = ½ ${sIm >= 0 ? '+' : '−'} ${Math.abs(sIm).toFixed(3)}i</b><span>eigenvalue s(1 − s)</span><b>λr/(3κ)² = ${eig.toFixed(4)}</b><span>Turok's x</span><b>(3κ)²/(λr) = ${tx.toFixed(4)} = 1/eigenvalue</b><span>his modulus m</span><b>pt/conj pt, on the unit circle, angle ${(mArg * 180 / Math.PI).toFixed(1)}°</b>` : `<span>its wave</span><b>κ = 0: a flat universe, on the wall x = 0</b>`); }
  else if (Math.abs(disc) < 1e-9) kv = `<span>the universe</span><b>(3κ)² = 4λr: Einstein's static universe</b><span>its wave</span><b>s = ½, the bottom ¼ of the spectrum</b>`;
  else { const A1 = (k3 + Math.sqrt(disc)) / (2 * l), A2 = (k3 - Math.sqrt(disc)) / (2 * l);
    kv = `<span>the universe</span><b>far from flat: (3κ)² &gt; 4λr</b><span>turning points</span><b>A = ${A1.toFixed(3)} and ${A2.toFixed(3)}, real</b><span>its wave</span><b>real s, off the line: an exceptional eigenvalue, below ¼</b>`; }
  $('tur').innerHTML = `<svg viewBox="0 0 ${W.toFixed(0)} ${H.toFixed(0)}" role="img" aria-label="the universe as a point of the upper half plane">${svg}</svg>`;
  $('turf').dataset.v = disc.toFixed(6); $('turf').innerHTML = `<div class="kv">${kv}</div><p class="note" style="margin:10px 0 0">Orange: the universe. Open circle: its dual under λ ↔ r. Close-to-flat universes inside the shaded table have 0 ≤ 3κ ≤ λ ≤ r; the waves of the table itself have eigenvalue at least 4π² ≈ 39.5.</p>`; }
on(['tl', 'tk', 'tr'], drawTurok);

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
    N.build('hartnoll', 'Hartnoll–Yang and Turok', CITED, BODY, SCRIPT, [('bil-s', 'The billiard'), ('wave-s', 'The waves'), ('tur-s', "Turok's universe"), ('gas-s', 'The primon gas'),
            ('rec-s', 'Recent papers'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
