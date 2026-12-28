#!/usr/bin/env python3
"""scripts/densityview.py — write dag/viewer/density.html: density functional theory's shape, on the primes.

Tom 2026-12-28: "All four, BSD first"; 2026-12-24: "I sort of applied densitry function theomr what we use in chemsitry to this and it sort of worked".
The density of a prime; Hohenberg and Kohn's theorem for the Hecke waves; the rank as a residue of the densities, drawn for four curves; the Legendre
transform between a charge and its potential; and what is missing. The frame, the reading of the Lean and the check of the axioms are
scripts/notepage.py. Run from the repo root with /usr/bin/python3; `--axioms` asks Lean again."""
import notepage as N
from dec25view import need

W = N.W
DF = W + 'Dec24/DensityFunctional/'
HK, RK, LG, CG = DF + 'HohenbergKohn.lean', DF + 'Rank.lean', DF + 'Legendre.lean', W + 'Dec23/ChemicalPotential/ChargedGas.lean'
CITED = [('Dec24/DensityFunctional/HohenbergKohn', ['density_moments', 'eigenvalue_of_density', 'hohenberg_kohn', 'hohenberg_kohn_rp', 'wave_functional']),
         ('Dec24/DensityFunctional/Rank', ['hasDerivAt_logL', 'rank_residue']), ('Dec24/DensityFunctional/RankJoins', ['wave_rank_residue', 'waveRank_spec']),
         ('Dec24/DensityFunctional/WeakBSDProof', ['rank_density_curve_unconditional']),
         ('Dec24/DensityFunctional/Legendre', ['exists_potential', 'meanCharge_strictMonoOn', 'free_isGreatest', 'grand_isGreatest', 'hasDerivAt_free', 'free_strictConvexOn', 'free_min', 'hyFactor_legendre'])]

BODY = r'''
<style>:root{--s3:#00b894;--s4:#f2a600} @media (prefers-color-scheme: dark){:root:where(:not([data-theme="light"])){--s3:#00a888;--s4:#d28e05}} :root[data-theme="dark"]{--s3:#00a888;--s4:#d28e05}</style>
<section>
  <h2>An idea from chemistry</h2>
  <p class="lede">A molecule with a hundred electrons has a wavefunction in three hundred variables. In 1964 Hohenberg and Kohn showed that one does not need it. The density of the electrons, a function of three variables, already determines the forces acting on them, and with that everything else about the ground state. Most of computational chemistry rests on this.</p>
  <p class="lede">This page has the same shape of argument with primes in place of points in space. The system is a wave on the modular surface or an elliptic curve. The potential is its list of eigenvalues, one for each prime. The density is a curve on a circle, one for each prime. The tree proves that the densities determine the wave, that a rank can be read off them, and that charge and
  potential are exchanged by a Legendre transform.</p>
  <p class="not"><b>These theorems are not about electrons, and the likeness is a likeness.</b> The heart of the method in chemistry, an energy that the true density minimises, has no counterpart here yet.</p>
</section>

<section id="dens-s">
  <h2>The density of a prime</h2>
  <p class="lede">An eigenvalue λ at the prime p, if it satisfies Ramanujan's bound |λ| ≤ 2√p, is an angle: λ = 2√p cos θ<sub>p</sub>. The density is Poisson's kernel on the circle, turned to that angle. At a large σ it is almost flat. As σ goes down to 0 it sharpens to a spike at θ<sub>p</sub>.</p>
  <div class="two"><div class="card"><pre class="lean">__POI__</pre><pre class="lean">__ANG__</pre><pre class="lean">__DEN__</pre></div>
    <div class="card"><dl class="f"><dt>poissonK r θ</dt><dd>positive, with average 1 round the circle</dd><dt>angle</dt><dd>the angle of the eigenvalue at p</dd><dt>density</dt><dd>the kernel of radius p<sup>−σ</sup>, turned by that angle. Its total is 2π, and the average of e<sup>iθ</sup> under it is p<sup>−σ</sup> e<sup>iθₚ</sup> ({{density_moments}})</dd></dl></div></div>
  <p class="lede">So the eigenvalue is the first moment of its density ({{eigenvalue_of_density}}). For an elliptic curve the eigenvalue is p + 1 minus the number of points modulo p, which the page can count:</p>
  <div class="controls"><label>curve <select id="dc" class="btn"></select></label> <label>prime <select id="dp" class="btn"></select></label> <label for="ds">σ</label> <input id="ds" type="range" min="0.05" max="1.5" step="0.01" value="0.35"> <span id="dsv" class="mono"></span></div>
  <div class="two"><div class="chart"><div id="den"></div></div><div class="card" id="denf"></div></div>
</section>

<section id="hk-s">
  <h2>The densities determine the wave</h2>
  <p class="lede">Take two waves of the kind studied by Hartnoll and Yang: odd Maass forms on the modular surface that are eigenfunctions of every Hecke operator. Suppose both satisfy Ramanujan's bound at every prime, and that at every prime they have the same density. Then they have the same eigenvalues and the same energy, and one is a multiple of the other
  ({{hohenberg_kohn}}).</p>
  <div class="card"><pre class="lean">__HK__</pre></div>
  <p class="lede">Ramanujan's bound for these waves is a famous open conjecture. It enters as the two hypotheses c₁ and c₂. If the conjecture is true they can be dropped ({{hohenberg_kohn_rp}}).</p>
  <p class="lede"><b>One functional.</b> In chemistry the second half of the theorem says that there is one functional of the density, the same for every molecule. Here the L-function of a wave is ζ(2σ) times the product over the primes of the densities at θ = 0, for σ &gt; 1 ({{wave_functional}}). The product takes a family of densities and nothing else. It is the same for every wave.</p>
</section>

<section id="rank-s">
  <h2>The rank is a residue of the densities</h2>
  <p class="lede">In chemistry the integral of the density is the number of electrons. Here too a whole number comes out. Add up over the primes log p times the density at θ = 0, less its average 1. This sum, the excess, is minus the logarithmic derivative of the product ({{hasDerivAt_logL}}). It converges only for σ &gt; 1, but it has a continuation, and at the centre the continuation has a
  pole. Its residue there is minus the order to which the L-function vanishes ({{rank_residue}}).</p>
  <p class="lede">For an elliptic curve over ℚ that order is the rank, by OpenAI's theorem on the <a href="bsd.html">BSD page</a>. So the number of independent rational points is minus the residue of the excess of the densities, with no hypothesis ({{rank_density_curve_unconditional}}). For a wave the same number is always at least 1 ({{wave_rank_residue}}, {{waveRank_spec}}).</p>
  <div class="chart"><h4>(s − 1) times the logarithmic derivative of L(E, s)</h4><div class="cap">At s = 1 each curve arrives at its rank. This is minus (s − 1) times the excess, up to terms that vanish at s = 1</div><div id="res"></div><div class="key" id="resk"></div></div>
  <p class="lede" style="margin-top:14px">To the right of s = 3/2 the sum over the primes converges, and the two sides can be compared. At s = 5/2, with the primes up to 5,000:</p>
  <div class="card" style="overflow-x:auto"><table class="n" id="cmp"></table></div>
</section>

<section id="leg-s">
  <h2>Charge and potential</h2>
  <p class="lede">Elliott Lieb put the theory in its cleanest form: energy as a function of the potential, and energy as a function of the density, are Legendre transforms of each other. The tree has this for one prime. Its gas has two kinds of quanta, with charges +1 and −1 and the same energy ε. The more the potential μ favours one kind, the larger the mean charge q.</p>
  <p class="lede">Every charge belongs to exactly one potential below ε ({{exists_potential}}, {{meanCharge_strictMonoOn}}). The free energy F(q) is the greatest value of μq − Ω(μ), where Ω is the logarithm of the partition function ({{free_isGreatest}}), and the other way round ({{grand_isGreatest}}). The slope of F at q is the potential ({{hasDerivAt_free}}). F is convex and lowest at zero charge
  ({{free_strictConvexOn}}, {{free_min}}).</p>
  <div class="controls"><label for="lq">charge q</label> <input id="lq" type="range" min="-4" max="4" step="0.05" value="1.5"> <span id="lqv" class="mono"></span> <label for="le">energy ε</label> <input id="le" type="range" min="0.2" max="2" step="0.05" value="0.8"> <span id="lev" class="mono"></span></div>
  <div class="two"><div class="chart"><h4>Free energy F against charge</h4><div class="cap">The slope of the tangent is μ</div><div id="ff"></div></div><div class="chart"><h4>Ω against potential</h4><div class="cap">The slope of the tangent is q</div><div id="gg"></div></div></div>
  <div class="card" id="legf"></div>
  <p class="lede">At a prime this is a statement about a factor of an L-function: when the eigenvalue is beyond Ramanujan's bound, the logarithm of the factor is such a greatest value ({{hyFactor_legendre}}). Within the bound the potential is imaginary, and there is no transform.</p>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>A minimum principle.</b> In chemistry the true density makes the energy least, and that is how it is found. Nothing here says that the densities of a real wave minimise anything. The project conjectures it, with a ground state on the critical line. That is number 12 in the <a href="notebook.html#claims">list of claims</a>.</li>
    <li><b>Equations to solve.</b> Without a minimum there is no counterpart to the equations of Kohn and Sham, which are what one computes with.</li>
    <li><b>Which densities occur.</b> The theorem says that at most one wave has given densities. It does not say which families of densities come from a wave.</li>
    <li><b>Ramanujan's bound.</b> For the waves it is assumed. For elliptic curves it is Hasse's theorem.</li>
    <li><b>All primes together.</b> The Legendre transform is for one prime at a time.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files; the <i>light cone</i> there is Ramanujan's bound, and the <i>photon's angle</i> is θ = 0.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the density functional page (scripts/densityview.py)
const num = x => x.toLocaleString('en-US'), md = (a, p) => ((a % p) + p) % p, LIM = 5000, PR = (() => { const s = new Uint8Array(LIM + 1), r = []; for (let i = 2; i <= LIM; i++){ if (s[i]) continue; r.push(i); for (let j = i * i; j <= LIM; j += i) s[j] = 1; } return r; })();
const CV = [{n: 'y² + y = x³ − x²', c: [-1, 1, 0, 0], N: 11, w: 1, r: 0, k: 's1'}, {n: 'y² + y = x³ − x', c: [0, 1, -1, 0], N: 37, w: -1, r: 1, k: 's2'}, {n: 'y² + y = x³ + x² − 2x', c: [1, 1, -2, 0], N: 389, w: 1, r: 2, k: 's3'}, {n: 'y² + y = x³ − 7x + 6', c: [0, 1, -7, 6], N: 5077, w: -1, r: 3, k: 's4'}];
function trace([a2, a3, a4, a6], p){ if (p === 2){ let c = 1; for (let x = 0; x < 2; x++) for (let y = 0; y < 2; y++) if (md(y * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6), 2) === 0) c++; return 3 - c; } const q = new Uint8Array(p); for (let x = 1; x <= p >> 1; x++) q[x * x % p] = 2; q[0] = 1; let s = 0; for (let x = 0; x < p; x++) s += q[md(((4 * x + 4 * a2) * x + 4 * a4) % p * x + 4 * a6 + a3 * a3, p)]; return p - s; }
CV.forEach(e => { e.a = {}; PR.forEach(p => { e.a[p] = trace(e.c, p); }); });
const pois = (r, t) => (1 - r * r) / (1 - 2 * r * Math.cos(t) + r * r);

CV.forEach((e, i) => $('dc').add(new Option(`rank ${e.r}: ${e.n}`, i))); PR.filter(p => p > 2 && p < 100).forEach(p => $('dp').add(new Option(p, p))); $('dp').value = 13; $('dc').value = 1;
function drawDen(){ const e = CV[+$('dc').value], p = +$('dp').value, s = +$('ds').value, a = e.a[p], r = p ** -s, t0 = Math.acos(a / Math.sqrt(p) / 2), pts = []; $('dsv').textContent = s.toFixed(2); for (let i = 0; i <= 240; i++){ const t = 2 * Math.PI * i / 240; pts.push([t, pois(r, t - t0)]); } const top = Math.max(2, Math.ceil((1 + r) / (1 - r) * 1.1));
  plot($('den'), {aria: 'the density of a prime', x: {min: 0, max: 2 * Math.PI, label: 'θ', ticks: [0, 1, 2, 3, 4].map(k => k * Math.PI / 2), fmt: v => ['0', 'π/2', 'π', '3π/2', '2π'][Math.round(v / Math.PI * 2)]}, y: {min: 0, max: top, label: 'density'}, hlines: [{y: 1, label: 'average 1', color: 'var(--muted)'}], series: [{pts, line: true, r: 0, color: 'var(--s1)'}, {pts: [[0, pois(r, t0), `at θ = 0: ${pois(r, t0).toFixed(3)}`]], r: 5, color: 'var(--s2)'}]});
  const M = 4096; let m = 0; for (let i = 0; i < M; i++){ const t = 2 * Math.PI * i / M; m += Math.cos(t) * pois(r, t - t0); } m *= 2 * Math.PI / M; const back = Math.sqrt(p) * p ** s / Math.PI * m; $('denf').dataset.err = Math.abs(back - a);
  $('denf').innerHTML = `<div class="kv"><span>points modulo ${p}</span><b>${p + 1 - a}</b><span>eigenvalue</span><b>${p} + 1 − ${p + 1 - a} = ${a}</b><span>its angle</span><b>θ = ${t0.toFixed(4)}</b><span>∫ cos θ · density</span><b>${m.toFixed(5)}</b><span>times √p · p^σ/π</span><b>${back.toFixed(6)}, the eigenvalue again</b><span>density at θ = 0</span><b>${pois(r, t0).toFixed(4)}</b></div>`; }
['dc', 'dp', 'ds'].forEach(i => $(i).addEventListener('input', drawDen));

// Λ(s) = ∫₁^∞ F(y)(y^{s−1} + w y^{1−s}) dy with F(y) = Σ aₙ e^{−2πny/√N}; L(s) = Λ(s)(2π)^s N^{−s/2}/Γ(s)
function coeffs(e, M){ const A = new Float64Array(M + 1); A[1] = 1; const spf = new Int32Array(M + 1); for (const p of PR){ if (p > M) break; for (let j = p; j <= M; j += p) if (!spf[j]) spf[j] = p; } for (let n = 2; n <= M; n++){ const p = spf[n]; let m = n / p, q = p; while (m % p === 0){ m /= p; q *= p; } A[n] = m > 1 ? A[m] * A[q] : q === p ? e.a[p] : e.a[p] * A[q / p] - (e.N % p === 0 ? 0 : p) * A[q / p / p]; } return A; }
const digam = x => { let r = 0; while (x < 8){ r -= 1 / x; x++; } const f = 1 / (x * x); return r + Math.log(x) - .5 / x - f * (1 / 12 - f * (1 / 120 - f * (1 / 252 - f / 240))); };
CV.forEach(e => { const M = Math.ceil(40 * Math.sqrt(e.N) / (2 * Math.PI)) + 5, A = coeffs(e, M), U = Math.log(40 * Math.sqrt(e.N) / (2 * Math.PI)), n = 600, h = U / n; e.g = []; for (let i = 0; i <= n; i++){ const u = i * h, y = Math.exp(u); let F = 0; for (let k = 1; k <= M; k++){ const x = 2 * Math.PI * k * y / Math.sqrt(e.N); if (x > 45) break; F += A[k] * Math.exp(-x); } e.g.push([u, F * (i === 0 || i === n ? 1 : i & 1 ? 4 : 2) * h / 3]); }
  // the logarithmic derivative of L at s; near s = 1 both integrals vanish to high order, so s stays off 1
  e.ld = s => { let a = 0, b = 0; e.g.forEach(([u, f]) => { const p = Math.exp(u * s), q = e.w * Math.exp(u * (2 - s)); a += f * (p + q); b += f * u * (p - q); }); return b / a + Math.log(2 * Math.PI) - .5 * Math.log(e.N) - digam(s); }; });
{ plot($('res'), {w: 760, h: 320, aria: 'the residue at the centre', x: {min: 1, max: 3, label: 's'}, y: {min: -.5, max: 3.5, label: '(s − 1) L′/L', ticks: [0, 1, 2, 3]}, series: CV.flatMap(e => { const pts = []; for (let i = 0; i <= 120; i++){ const s = 1.02 + 1.98 * i / 120; pts.push([s, (s - 1) * e.ld(s)]); } e.at = .02 * e.ld(1.02); return [{pts: [[1, e.r], ...pts], line: true, r: 0, color: `var(--${e.k})`}, {pts: [[1, e.r, `rank ${e.r}`]], r: 5, color: `var(--${e.k})`}]; })}); $('resk').innerHTML = CV.map(e => `<span><svg viewBox="0 0 12 12"><rect y="4" width="12" height="4" rx="2" fill="var(--${e.k})"/></svg>rank ${e.r}: ${e.n}</span>`).join(''); $('res').dataset.at = CV.map(e => e.at.toFixed(4)).join();
  let bad = 0; $('cmp').innerHTML = '<tr><th>curve</th><th>the excess, summed over primes</th><th>from L(E, s)</th></tr>' + CV.map(e => { let x = 0; PR.forEach(p => { const c = p === e.N ? 0 : e.a[p] / Math.sqrt(p), r = p ** -2; x += Math.log(p) * (pois(r, Math.acos(c / 2)) - 1); }); const s = 2.5, l = Math.log(e.N), aN = e.N <= LIM ? e.a[e.N] : trace(e.c, e.N), v = aN * e.N ** -s, u = e.N ** (1 - 2 * s), G = -v * l / (1 - v) - 2 * l * u / (1 + u), y = G - e.ld(s); if (Math.abs(x - y) > 2e-4) bad++; return `<tr><td>${e.n}</td><td>${x.toFixed(5)}</td><td>${y.toFixed(5)}</td></tr>`; }).join(''); $('cmp').dataset.bad = bad; }

// the gas of one prime at temperature 1: Ω = −log(1 − 2r cosh μ + r²), r = e^{−ε} (exp_grand); q = Ω′; F(q) = μq − Ω
const Om = (e, m) => -Math.log((1 - Math.exp(m - e)) * (1 - Math.exp(-m - e))), Qm = (e, m) => 1 / (Math.exp(e - m) - 1) - 1 / (Math.exp(e + m) - 1), potOf = (e, q) => { let a = -e, b = e; for (let i = 0; i < 80; i++){ const m = (a + b) / 2; if (Qm(e, m) < q) a = m; else b = m; } return (a + b) / 2; }, Fr = (e, q) => { const m = potOf(e, q); return m * q - Om(e, m); };
function drawLeg(){ const e = +$('le').value, q = +$('lq').value, m = potOf(e, q), F = Fr(e, q), O = Om(e, m); $('lqv').textContent = q.toFixed(2); $('lev').textContent = e.toFixed(2); const A = [], T = []; for (let i = 0; i <= 160; i++){ const x = -4 + i / 20; A.push([x, Fr(e, x)]); } const f0 = Fr(e, 0), ymin = Math.floor(f0) - .5, ymax = Math.max(1, Math.ceil(Fr(e, 4))) + .5; [-4, 4].forEach(x => T.push([x, F + m * (x - q)])); const clip = (P, lo, hi) => { const [a, b] = P, sl = (b[1] - a[1]) / (b[0] - a[0]), at = y => (y - a[1]) / sl + a[0], f = p => p[1] < lo ? [at(lo), lo] : p[1] > hi ? [at(hi), hi] : p; return sl === 0 ? P : [f(a), f(b)]; };
  plot($('ff'), {aria: 'free energy', x: {min: -4, max: 4, label: 'charge q'}, y: {min: ymin, max: ymax, label: 'F'}, series: [{pts: clip(T, ymin, ymax), line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: A, line: true, r: 0, color: 'var(--s1)'}, {pts: [[q, F, `F = ${F.toFixed(4)}`]], r: 5, color: 'var(--s2)'}]});
  const B = [], gm = Math.max(1, Om(e, potOf(e, 4.5))); for (let i = 1; i < 200; i++){ const x = -e + 2 * e * i / 200, y = Om(e, x); if (y <= gm) B.push([x, y]); } const gmin = Math.min(0, Om(e, 0)) - .5; plot($('gg'), {aria: 'grand potential', x: {min: -e, max: e, label: 'potential μ'}, y: {min: gmin, max: gm, label: 'Ω'}, series: [{pts: clip([[-e, O + q * (-e - m)], [e, O + q * (e - m)]], gmin, gm), line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: B, line: true, r: 0, color: 'var(--s1)'}, {pts: [[m, O, `Ω = ${O.toFixed(4)}`]], r: 5, color: 'var(--s2)'}]});
  const slope = (Fr(e, q + 1e-4) - Fr(e, q - 1e-4)) / 2e-4; $('legf').dataset.err = Math.max(Math.abs(slope - m), Math.abs(m * q - O - F)); $('legf').innerHTML = `<div class="kv"><span>potential of this charge</span><b>μ = ${m.toFixed(5)}</b><span>slope of F at q</span><b>${slope.toFixed(5)}</b><span>F(q)</span><b>${F.toFixed(5)}</b><span>μq − Ω(μ)</span><b>${(m * q - O).toFixed(5)}</b></div>`; }
['lq', 'le'].forEach(i => $(i).addEventListener('input', drawLeg));
drawDen(); drawLeg();
'''


def main():
    need(HK, 'poissonK ((p : ℝ) ^ (-σ)) (θ - angle lam p)', "∏' p : Nat.Primes, ((ρ (p : ℕ) 0 : ℝ) : ℂ)")
    need(RK, 'Real.log ((p : ℕ) : ℝ) * (poissonK (((p : ℕ) : ℝ) ^ (-σ)) (arccos (c p / 2)) - 1)')
    need(LG, 'exp (grand t ε μ) = (1 - 2 * exp (-(ε / t)) * cosh (μ / t) + exp (-(ε / t)) ^ 2)⁻¹', 'potentialOf t ε q * q - grand t ε (potentialOf t ε q)')
    code = {'__POI__': N.block(W + 'Nov05/Hammer/EulerPoisson.lean', 'noncomputable def poissonK'), '__ANG__': N.block(HK, 'def angle'), '__DEN__': N.block(HK, 'def density'), '__HK__': N.statement(HK, 'theorem hohenberg_kohn ')}
    N.build('density', 'Density functionals', CITED, BODY, SCRIPT, [('dens-s', 'The density'), ('hk-s', 'Hohenberg and Kohn'), ('rank-s', 'The rank'), ('leg-s', 'Charge and potential'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
