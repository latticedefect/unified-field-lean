#!/usr/bin/env python3
"""scripts/tauview.py — write dag/viewer/tau.html: Ramanujan's τ, counted on elliptic curves over finite fields.

Tom 2026-12-29: "Build the τ page". Deuring's count of curves by trace, Eichler–Selberg for τ at every level, τ's tower over every 𝔽_{pⁿ},
and Deligne's bound from Weil II on the surface {4A³ + 27B² ≠ 0}, which is proved from the tower and stands as two halves (the AxiomWeil
port and the grh-compact/FLT files share twenty root-level names, so no one Lean environment loads both). The frame, the reading of the
Lean and the check of the axioms are scripts/notepage.py; `--axioms` runs `#print axioms` in two passes, one per side, and merges them.
Run from the repo root with /usr/bin/python3."""
import os, shutil, sys
import notepage as N
import dec25view
from dec25view import need

W = N.W
TC = W + 'Dec18/TurokCmHartnollMp/TowerCancellation.lean'
DS = W + 'Dec29/WeilES/DeuringSelberg.lean'
ES12 = W + 'Dec29/WeilES/EichlerShimura12.lean'
DEL = W + 'Dec29/RamanujanTau/Deligne.lean'

# the grh-compact/FLT side and the AxiomWeil side are run separately (one environment cannot load both)
CITED_GRH = [('Dec29/DeuringCount/DeuringClosed', ['deuringCount_proved']), ('Dec29/DeuringCount/PZCore', ['khPrime']),
             ('Dec29/EichlerSelberg/PeriodDataDelta', ['eichlerSelberg12']), ('Dec29/EichlerSelberg/TowerOne', ['towerOne']),
             ('Dec29/EichlerSelbergLevel/TauLevel', ['tau_level']), ('Dec29/EichlerSelbergLevel/KHLevel', ['classSum_zero_level']),
             ('Dec29/HurwitzP2/Relation', ['hurwitzH_p2']), ('Dec29/TowerShape/ClassIdentity', ['classIdentity']),
             ('Dec29/TowerShape/CurveSide', ['symTrace_ten_split', 'curve_side']), ('Dec29/TowerShape/Exact', ['exact_of_mass']),
             ('Dec29/DeuringQ/DeuringUpperQ', ['deuringUpperQ']), ('Dec29/SupersingularQ/Tower', ['hss', 'ss_sum_even', 'ss_sum_odd']),
             ('Dec29/SupersingularQ/Traces', ['trace_sq_of_even']), ('Dec29/TowerShape/Proved', ['towerLefschetz', 'towerShape']),
             ('Dec29/TowerShape/Corollaries', ['ramanujan_iff_cancellation'])]
CITED_WEIL = [('Dec29/RamanujanTau/Deligne', ['ramanujan_tau_of_towerLefschetz', 'deligneBound_of_towerLefschetz']),
              ('Dec29/Sym10Weil/OnU', ['exists_sym10_hasDeligneConclusions']), ('Dec29/RamanujanTau/Comparison', ['gamma_bound']),
              ('Dec29/SymPower/SymPower', ['trace_symPow', 'charpoly_symPow'])]

BODY = r'''
<section>
  <h2>τ, from curves over finite fields</h2>
  <p class="lede">Expand Δ = q ∏ (1 − qⁿ)²⁴ = q − 24q² + 252q³ − 1472q⁴ + … and call the coefficient of qⁿ τ(n). Ramanujan conjectured in 1916 that |τ(p)| ≤ 2p<sup>11/2</sup> at every prime p.
  Deligne proved it in 1974, after building the cohomology that makes it a Riemann hypothesis. This page follows another road through the same country: count the elliptic curves
  y² = x³ + Ax + B over the field with q elements, weight each by a polynomial in its number of points, and τ appears.</p>
  <p class="lede">Three counts are proved here with no hypothesis. Deuring's count of curves by trace over 𝔽<sub>p</sub>, for p ≥ 5; the Eichler–Selberg trace formula for τ(n) at every n, through the tiling of
  Popa and Zagier; and τ's tower: the weighted count over every 𝔽<sub>pⁿ</sub> is −(pⁿ − 1)(1 + γ₁ⁿ + γ₂ⁿ), with γ₁ + γ₂ = τ(p) and γ₁γ₂ = p¹¹ ({{towerLefschetz}}). Weil II, in AxiomMath's
  Lean, then gives Ramanujan's bound from the tower ({{ramanujan_tau_of_towerLefschetz}}).</p>
  <p class="not"><b>Deligne's bound is proved in two halves.</b> The tower and the bound from it are both theorems with only the standard axioms, but they live on ports that define twenty of the same
  names, so Lean cannot yet load them together and state the bound as one theorem. The section <a href="#open-s">What is missing</a> says what that would take.</p>
</section>

<section id="count-s">
  <h2>Counting curves by trace</h2>
  <p class="lede">Over 𝔽<sub>p</sub> a curve y² = x³ + Ax + B has p + 1 − t points, and Hasse's bound says t² ≤ 4p. Deuring found how many curves have each trace t: the Hurwitz class number
  H(4p − t²), which counts the binary quadratic forms of discriminant t² − 4p, weighted by their symmetries. In models, (p − 1)/2 · H(4p − t²) pairs (A, B) have trace t
  ({{deuringCount_proved}}). Summed over t the class numbers give 2p, the Kronecker–Hurwitz relation ({{khPrime}}), which Popa and Zagier read as a tiling of the Euclidean plane by semi-infinite triangles, one for each element of PSL₂(ℤ). Both are proved at every prime p ≥ 5.</p>
  <div class="two"><div class="card"><pre class="lean">__DC__</pre></div>
    <div class="card"><dl class="f"><dt>modelsWithTrace p t</dt><dd>the pairs (A, B) ∈ 𝔽<sub>p</sub>² with 4A³ + 27B² ≠ 0 whose curve has trace t</dd><dt>hurwitzH D</dt><dd>the reduced forms (a, b, c) of discriminant −D, weighted 1, or ½ for a(x² + y²), or ⅓ for a(x² + xy + y²)</dd><dt>hasseRange p</dt><dd>the integers t with t² &lt; 4p</dd></dl></div></div>
  <div class="controls"><label>p = <select id="dp" class="btn"><option>5</option><option>7</option><option>11</option><option selected>13</option><option>17</option><option>19</option><option>23</option><option>29</option><option>31</option><option>37</option><option>41</option></select></label></div>
  <div class="two"><div class="chart"><h4>Models by trace, counted here</h4><div class="cap">Bars: the pairs (A, B) with each trace. Dots: (p − 1)/2 · H(4p − t²)</div><div id="dbars"></div></div>
    <div class="card" id="dinfo"></div></div>
</section>

<section id="es-s">
  <h2>τ from class numbers</h2>
  <p class="lede">Weight each trace t by h₁₀(t, n), the trace of the tenth symmetric power of a matrix with trace t and determinant n, so that h₁₀(t, n) = Σᵢ αⁱβ¹⁰⁻ⁱ for α + β = t, αβ = n. Then the
  class numbers give τ: τ(n) = −½ Σ<sub>t² &lt; 4n</sub> h₁₀(t, n) H(4n − t²) − ½ Σ<sub>d | n</sub> min(d, n/d)¹¹, plus 11n⁵/12 when n is a square ({{tau_level}}, at every n; at primes
  {{eichlerSelberg12}}). The proof is Popa and Zagier's: a Hecke element acts on polynomials of degree 10, its trace there is the class-number sum, computed over the same tiling, and on the
  three-dimensional space of period polynomials it acts by 1 + p¹¹ and twice τ(p), through the periods ∫₀^∞ Δ(it) tʲ dt, which cannot vanish because Δ(it) never changes sign.
  At weight 0 the same tiling gives Kronecker–Hurwitz at every n ({{classSum_zero_level}}).</p>
  <div class="controls"><label>n <input id="tn" type="number" min="1" max="299" value="25"></label> <span class="note" style="margin:0">n &lt; 300</span></div>
  <div class="card" id="tinfo"></div>
</section>

<section id="tower-s">
  <h2>τ's tower over every finite field</h2>
  <p class="lede">Over 𝔽<sub>q</sub>, q = pⁿ, sum h₁₀(t, q) over all the curves y² = x³ + Ax + B with 4A³ + 27B² ≠ 0, t their trace. The tower identity says the sum is
  −(q − 1)(1 + γ₁ⁿ + γ₂ⁿ), where γ₁ and γ₂ are the roots of X² − τ(p)X + p¹¹: in cohomology, one Eisenstein class and τ's pair. It is proved at every prime p ≥ 5 and every n
  ({{towerLefschetz}}, {{towerShape}}).</p>
  <div class="two"><div class="card"><pre class="lean">__TS__</pre><pre class="lean">__TL__</pre></div>
    <div class="card"><dl class="f"><dt>towerSum p n</dt><dd>the sum of h₁₀(t, pⁿ) over the nonsingular pairs (A, B) over 𝔽<sub>pⁿ</sub></dd><dt>powSum (τ p) (p¹¹) n</dt><dd>γ₁ⁿ + γ₂ⁿ, from s₀ = 2, s₁ = τ(p), s<sub>k+2</sub> = τ(p)s<sub>k+1</sub> − p¹¹s<sub>k</sub></dd><dt>TowerLefschetz p</dt><dd>the identity at every n ≥ 1</dd></dl></div></div>
  <div class="controls"><label>q = <select id="tq" class="btn"><option value="5,1">5</option><option value="7,1">7</option><option value="5,2" selected>25</option><option value="7,2">49</option><option value="11,2">121</option><option value="5,3">125</option><option value="13,2">169</option></select></label> <span class="note" style="margin:0">every curve over 𝔽<sub>q</sub> is counted in your browser</span></div>
  <div class="card" id="towf" style="overflow-x:auto"></div>
  <p class="lede" style="margin-top:12px"><b>How it is proved.</b> Split the curves by their trace. If p does not divide t the curve is ordinary and Deuring's count holds over 𝔽<sub>q</sub> too: the lifting
  argument gives (q − 1)/2 · H(4q − t²) as an upper bound ({{deuringUpperQ}}), and counting all q² − q models makes it exact ({{exact_of_mass}}). If p divides t the curve is supersingular, its trace
  has t² ∈ {0, q, 4q} ({{hss}}, {{trace_sq_of_even}}), and there h₁₀ = 2q⁴h₂ + q³h₄ ({{symTrace_ten_split}}), so the supersingular curves are fixed by the weights 4 and 6, which count to −(q − 1)
  with no cusp form ({{curve_side}}). For even n the supersingular models number q − 1 times the supersingular j-invariants ({{ss_sum_even}}); for odd n only the curves of trace 0 over 𝔽<sub>p</sub> count ({{ss_sum_odd}}). What is left is an identity of class numbers alone; the
  Hurwitz relation H(p²N) + (−N/p)H(N) + pH(N/p²) = (p + 1)H(N) ({{hurwitzH_p2}}) moves it down two levels at a time, and Eichler–Selberg at the levels pᵏ closes it ({{classIdentity}}).</p>
</section>

<section id="deligne-s">
  <h2>Deligne's bound</h2>
  <p class="lede">The tower makes Ramanujan's bound a statement about the sizes of γ₁ and γ₂: |τ(p)| ≤ 2p<sup>11/2</sup> exactly when the tower sums, divided by pⁿ − 1 and with the 1 taken off, are of order p<sup>11n/2</sup>
  ({{ramanujan_iff_cancellation}}, p ≥ 5). The sizes come from Weil II, applied on the surface U = {4A³ + 27B² ≠ 0} itself.</p>
  <div class="two"><div class="chart"><h4>τ(p) / 2p<sup>11/2</sup>, every prime below 300</h4><div class="cap">Computed here from the product for Δ. Every point lies between the lines</div><div id="dscat"></div></div>
    <div class="card"><table class="n" id="degs"></table><p class="note" style="margin:8px 0 0">The sign is the sign of degree i in the trace formula; the bound is Weil II's, for the eigenvalues of Frobenius on Hⁱ<sub>c</sub>.</p></div></div>
  <p class="lede" style="margin-top:12px"><b>The argument.</b> On U the monodromy of the universal curve is a representation of the fundamental group in GL₂(ℚ<sub>ℓ</sub>), whose Frobenius at a point has the curve's trace and its field size as
  determinant. Its tenth symmetric power, twisted to weight 0, is an 11-dimensional representation ({{trace_symPow}}, {{charpoly_symPow}}) that meets Weil II's hypothesis with nothing assumed: its Frobenius
  polynomials are rational, their roots have absolute value 1 by Hasse's bound, and the ℓ′-adic monodromy gives the companions ({{exists_sym10_hasDeligneConclusions}}). The trace formula writes the tower sum as
  Σ<sub>i ≤ 4</sub> (−1)ⁱ Σ zᴺ over the eigenvalues z on Hⁱ<sub>c</sub>, and Weil II puts each at most p<sup>(10 + i)/2</sup>. The tower writes the same sum as −pᴺ − (pγ₁)ᴺ − (pγ₂)ᴺ + 1 + γ₁ᴺ + γ₂ᴺ. If |γ₂| were
  larger than p<sup>11/2</sup>, the term −(pγ₂)ᴺ would carry a negative sign that no other term can cancel, so it would have to come from an odd degree, 1 or 3, where it is at most p<sup>13/2</sup>; that is a
  contradiction ({{gamma_bound}}). So |γ₁|, |γ₂| ≤ p<sup>11/2</sup> and |τ(p)| ≤ 2p<sup>11/2</sup> ({{deligneBound_of_towerLefschetz}}, from {{towerLefschetz}}).</p>
  <div class="card"><pre class="lean">__DEL__</pre></div>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>One environment.</b> The bound is proved from the tower identity on the AxiomWeil port, and the tower identity is proved on files that reach grh-compact and the FLT tree. Those define twenty of
      the same root-level names (<span class="mono">reprMap</span>, <span class="mono">Module.depth</span>, the monoidal structure on sheaves of modules, and others), and Lean refuses to load two modules that define one
      name. Renaming them on the grh-compact and FLT side would rebuild about 2,000 modules; until then the two theorems are joined at the statement <span class="mono">TowerLefschetz p</span>.</li>
    <li><b>Weil II is AxiomMath's.</b> The weight bound for compactly supported cohomology is their Lean, compiled here with no hypothesis left; the tree supplies its inputs for Sym¹⁰ on U, not its proof.</li>
    <li><b>p = 2 and 3.</b> The tower is stated at p ≥ 5. At p = 2 and 3 the bound is checked from the values of τ.</li>
    <li><b>No second reader.</b> Lean has checked the proofs. Nobody outside the project has checked that the definitions say what they should.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The record is
  <a href="../../docs/record/arithmetic.md">the arithmetic record</a>; the routes are <a href="../../dag/plans/2026-12-29_towershape_route.md">the tower's</a> and <a href="../../dag/plans/2026-12-29_sym10_route.md">the bound's</a>.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the τ page (scripts/tauview.py)
const isqrt = n => { let r = Math.floor(Math.sqrt(n)); while (r * r > n) r--; while ((r + 1) * (r + 1) <= n) r++; return r; };
// twelve times the Hurwitz class number: reduced forms (a, b, c) of discriminant −D, weighted 12, or 6 for a(x² + y²), or 4 for a(x² + xy + y²)
function H12(D){ if (D <= 0) return 0; let s = 0; for (let a = 1; a * a <= D; a++) for (let b = -a + 1; b <= a; b++){ if ((b * b + D) % (4 * a)) continue; const c = (b * b + D) / (4 * a); if (c < a || (a === c && b < 0)) continue; s += (b === 0 && a === c) ? 6 : (b === a && a === c) ? 4 : 12; } return s; }
// h_k(t, q) over the integers
function hk(k, t, q){ let a = 1n, b = BigInt(t); if (k === 0) return a; for (let i = 2; i <= k; i++){ [a, b] = [b, BigInt(t) * b - BigInt(q) * a]; } return b; }
// τ(n), n < N, from Δ = q ∏ (1 − qⁿ)²⁴
const N = 300, PROD = Array(N).fill(0n); PROD[0] = 1n; for (let n = 1; n < N; n++) for (let r = 0; r < 24; r++) for (let k = N - 1; k >= n; k--) PROD[k] -= PROD[k - n];
const tau = n => PROD[n - 1];
const isPrime = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
const big = x => x.toLocaleString('en-US');

// Deuring's count over 𝔽_p
function drawDeuring(){ const p = +$('dp').value, sq = Array(p).fill(false); for (let x = 1; x < p; x++) sq[x * x % p] = true;
  const cnt = new Map(); for (let A = 0; A < p; A++) for (let B = 0; B < p; B++){ if ((4 * A * A * A + 27 * B * B) % p === 0) continue; let s = 0; for (let x = 0; x < p; x++){ const r = (x * x * x + A * x + B) % p; s += r === 0 ? 0 : sq[r] ? 1 : -1; } const t = -s; cnt.set(t, (cnt.get(t) || 0) + 1); }
  const T = []; for (let t = -isqrt(4 * p - 1); t <= isqrt(4 * p - 1); t++) T.push(t); let bad = 0, total = 0, sumH = 0;
  const pred = t => (p - 1) * H12(4 * p - t * t) / 24; T.forEach(t => { const c = cnt.get(t) || 0; total += c; sumH += H12(4 * p - t * t); if (Math.abs(c - pred(t)) > 1e-9) bad++; });
  const Wd = 470, Hd = 230, mx = Math.max(...T.map(t => Math.max(cnt.get(t) || 0, pred(t)))), bw = Wd / T.length, Y = v => Hd - 22 - (Hd - 34) * v / mx; let g = `<line x1="0" y1="${Y(0)}" x2="${Wd}" y2="${Y(0)}" stroke="var(--line)"/>`;
  T.forEach((t, i) => { const c = cnt.get(t) || 0, x = i * bw; g += `<rect x="${(x + bw * .15).toFixed(1)}" y="${Y(c).toFixed(1)}" width="${(bw * .7).toFixed(1)}" height="${(Y(0) - Y(c)).toFixed(1)}" fill="var(--s1)" fill-opacity=".8" data-tip="t = ${t}: ${c} models"/><circle cx="${(x + bw / 2).toFixed(1)}" cy="${Y(pred(t)).toFixed(1)}" r="3.4" fill="var(--s2)"/>`; if (T.length < 16 || i % 2 === 0) g += `<text x="${(x + bw / 2).toFixed(1)}" y="${Hd - 6}" text-anchor="middle" font-size="11" fill="var(--muted)">${t}</text>`; });
  $('dbars').innerHTML = `<svg viewBox="0 0 ${Wd} ${Hd}" role="img" aria-label="models by trace">${g}</svg>`; $('dbars').dataset.bad = bad;
  $('dinfo').innerHTML = `<div class="kv"><span>models</span><b>${total} = p² − p = ${p * p - p}</b><span>traces</span><b>${T.length}, from ${T[0]} to ${T[T.length - 1]}</b><span>Deuring</span><b>${bad === 0 ? 'every count equals (p − 1)/2 · H(4p − t²)' : bad + ' traces disagree'}</b><span>Kronecker–Hurwitz</span><b>Σ H(4p − t²) = ${sumH / 12} = 2p</b></div>`; }
$('dp').addEventListener('input', drawDeuring);

// Eichler–Selberg at n
function drawES(){ let n = Math.round(+$('tn').value); if (!(n >= 1 && n < N)) n = 25; let S = 0n; for (let t = -isqrt(4 * n); t <= isqrt(4 * n); t++){ if (t * t >= 4 * n) continue; S += hk(10, t, n) * BigInt(H12(4 * n - t * t)); }
  let lam = 0n; for (let d = 1; d <= n; d++) if (n % d === 0) lam += BigInt(Math.min(d, n / d)) ** 11n; const sqr = isqrt(n) ** 2 === n;
  // 24 τ(n) = −S − 12 λ₁₁(n) + [n = □] · 22 n⁵, with S = Σ h₁₀ · 12H
  const num24 = -S - 12n * lam + (sqr ? 22n * BigInt(n) ** 5n : 0n), es = num24 / 24n, ok = num24 % 24n === 0n && es === tau(n);
  $('tinfo').innerHTML = `<div class="kv"><span>τ(${n}), from the product</span><b>${big(tau(n))}</b><span>from class numbers</span><b>${big(es)}${num24 % 24n === 0n ? '' : ' (not an integer)'}</b><span>the terms</span><b>−½ Σ h₁₀ H = ${big(-S)}/24, −½ Σ min(d, n/d)¹¹ = ${big(-lam)}/2${sqr ? ', square term 11n⁵/12' : ''}</b><span>agree</span><b>${ok ? 'yes' : 'no'}</b></div>`; $('tinfo').dataset.ok = ok; }
$('tn').addEventListener('input', drawES);

// a finite field with q = pⁿ elements, n ≤ 3: elements are base-p digit strings, tables for + and ×
function field(p, n){ const q = p ** n, dig = e => { const d = []; for (let i = 0; i < n; i++){ d.push(e % p); e = Math.floor(e / p); } return d; }, enc = d => d.reduceRight((a, x) => a * p + x, 0);
  let c = null; for (let code = 0; code < q && !c; code++){ const cc = dig(code); if (n === 1){ c = cc; break; } let root = false; for (let r = 0; r < p && !root; r++){ let pw = 1, s = 0; for (let i = 0; i < n; i++){ s = (s + cc[i] * pw) % p; pw = pw * r % p; } if ((s + pw) % p === 0) root = true; } if (!root) c = cc; }
  const add = new Int32Array(q * q), mul = new Int32Array(q * q), D = Array.from({length: q}, (_, e) => dig(e));
  for (let a = 0; a < q; a++) for (let b = 0; b < q; b++){ add[a * q + b] = enc(D[a].map((x, i) => (x + D[b][i]) % p)); const r = Array(2 * n - 1).fill(0); for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) r[i + j] += D[a][i] * D[b][j];
    for (let i = 2 * n - 2; i >= n; i--){ const k = r[i] % p; if (k) for (let j = 0; j < n; j++) r[i - n + j] -= k * c[j]; r[i] = 0; } mul[a * q + b] = enc(r.slice(0, n).map(x => ((x % p) + p) % p)); }
  return {q, add, mul, k: m => enc([((m % p) + p) % p].concat(Array(n - 1).fill(0)))}; }

function drawTower(){ const [p, n] = $('tq').value.split(',').map(Number), F = field(p, n), q = F.q, A_ = F.add, M_ = F.mul, mu = (a, b) => M_[a * q + b], ad = (a, b) => A_[a * q + b];
  const sq = new Uint8Array(q); for (let x = 1; x < q; x++) sq[mu(x, x)] = 1; const cube = new Int32Array(q); for (let x = 0; x < q; x++) cube[x] = mu(mu(x, x), x); const four = F.k(4), tw7 = F.k(27);
  const cnt = new Map(); for (let A = 0; A < q; A++) for (let B = 0; B < q; B++){ if (ad(mu(four, cube[A]), mu(tw7, mu(B, B))) === 0) continue; let pts = 1; for (let x = 0; x < q; x++){ const r = ad(ad(cube[x], mu(A, x)), B); pts += r === 0 ? 1 : sq[r] ? 2 : 0; } const t = q + 1 - pts; cnt.set(t, (cnt.get(t) || 0) + 1); }
  let S = 0n, bad = 0; const ss = []; for (const [t, c] of [...cnt].sort((a, b) => a[0] - b[0])){ S += BigInt(c) * hk(10, t, q); if (t % p === 0) ss.push([t, c]); else if (24 * c !== (q - 1) * H12(4 * q - t * t)) bad++; }
  const tp = tau(p), P11 = BigInt(p) ** 11n; let s0 = 2n, s1 = tp; for (let k = 1; k < n; k++) [s0, s1] = [s1, tp * s1 - P11 * s0]; const target = -(BigInt(q) - 1n) * (1n + s1);
  $('towf').dataset.ok = S === target && bad === 0;
  $('towf').innerHTML = `<div class="kv"><span>field</span><b>𝔽<sub>${q}</sub>, q = ${p}${n > 1 ? '<sup>' + n + '</sup>' : ''}</b><span>the weighted count, here</span><b>Σ h₁₀(t, q) = ${big(S)}</b><span>the tower</span><b>−(q − 1)(1 + γ₁${n > 1 ? '<sup>' + n + '</sup>' : ''} + γ₂${n > 1 ? '<sup>' + n + '</sup>' : ''}) = ${big(target)}, with τ(${p}) = ${big(tp)}</b><span>agree</span><b>${S === target ? 'yes' : 'no'}</b><span>ordinary traces</span><b>${bad === 0 ? 'every count equals (q − 1)/2 · H(4q − t²)' : bad + ' disagree'}</b></div>
    <table class="n" style="margin-top:12px"><tr><th>supersingular trace t</th><th>t² / q</th><th>models</th><th>h₁₀(t, q)</th></tr>${ss.map(([t, c]) => `<tr><td>${t}</td><td>${(t * t / q).toFixed(t * t % q ? 3 : 0)}</td><td>${c}</td><td>${big(hk(10, t, q))}</td></tr>`).join('')}</table>`; }
$('tq').addEventListener('input', drawTower);

// Deligne: τ(p)/2p^{11/2}
function drawDeligne(){ const Wd = 470, Hd = 260, X = p => 34 + (Wd - 44) * p / N, Y = v => Hd / 2 - (Hd / 2 - 18) * v; let g = [-1, 1].map(v => `<line x1="34" y1="${Y(v)}" x2="${Wd - 6}" y2="${Y(v)}" stroke="var(--s2)" stroke-dasharray="4 3"/>`).join('') + `<line x1="34" y1="${Y(0)}" x2="${Wd - 6}" y2="${Y(0)}" stroke="var(--line)"/>` + [-1, 0, 1].map(v => `<text x="28" y="${Y(v) + 4}" text-anchor="end" font-size="11" fill="var(--muted)">${v}</text>`).join('');
  let worst = 0; for (let p = 2; p < N; p++){ if (!isPrime(p)) continue; const v = Number(tau(p)) / (2 * Math.pow(p, 5.5)); worst = Math.max(worst, Math.abs(v)); g += `<circle cx="${X(p).toFixed(1)}" cy="${Y(v).toFixed(1)}" r="3" fill="var(--s1)" data-tip="p = ${p}: ${v.toFixed(3)}"/>`; }
  $('dscat').innerHTML = `<svg viewBox="0 0 ${Wd} ${Hd}" role="img" aria-label="normalised tau">${g}</svg>`; $('dscat').dataset.worst = worst;
  $('degs').innerHTML = `<tr><th>degree i</th><th>sign</th><th>Weil II: |z| ≤</th><th>tower terms that may sit here</th></tr>` + [0, 1, 2, 3, 4].map(i => `<tr><td>${i}</td><td>${i % 2 ? '−' : '+'}</td><td>p<sup>${(10 + i) / 2}</sup></td><td class="no">${i % 2 ? (i === 3 ? 'p, and pγ₁, pγ₂ if |γ| ≤ p<sup>11/2</sup>' : 'p, and pγ if γ is small') : '1, and γ₁, γ₂ where |γ| is within the bound'}</td></tr>`).join(''); }
drawDeuring(); drawES(); drawTower(); drawDeligne();
'''


def axioms_two_sides():
    """`#print axioms` for the two sides separately (one environment cannot load both), merged into dag/viewer/tau.axioms.out."""
    out = N.P('dag', 'viewer', 'tau.axioms.out')
    parts = []
    for side, cited in (('grh', CITED_GRH), ('weil', CITED_WEIL)):
        T = []
        for f, names in cited:
            t = {x['s']: x for x in dec25view.theorems([W + f + '.lean'])}
            T += [t[n] for n in names]
        sf = N.P('dag', 'viewer', f'tau.{side}.axioms.out')
        if not os.path.exists(sf) and os.path.exists(out):
            shutil.copyfile(out, sf)  # lines whose module hash is unchanged are kept, so a cut-off run resumes
        dec25view.run_axioms(T, [W + f + '.lean' for f, _ in cited], sf)
        parts.append(sf)
    with open(out, 'w', encoding='utf-8') as h:
        h.write(''.join(open(sf, encoding='utf-8').read() for sf in parts))
    for sf in parts:
        os.remove(sf)


def main():
    need(TC, 'def TowerLefschetz (p : ℕ) [Fact p.Prime] : Prop :=', 'towerSum p n = ((p : ℤ) ^ n - 1) * (-1 - powSum (tau p) ((p : ℤ) ^ 11) n)',
         'if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else')
    need(DS, 'def DeuringCount (p : ℕ) [Fact p.Prime] : Prop :=', '((p : ℚ) - 1) / 2 * hurwitzH (4 * p - t ^ 2).toNat')
    need(ES12, 'def TowerShape (p : ℕ) [Fact p.Prime] : Prop :=')
    need(DEL, '(hT : RH.TowerCancellation.TowerLefschetz p) :', '|(RH.Rank16Holonomy.tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2)')
    if '--axioms' in sys.argv:
        axioms_two_sides()
        sys.argv.remove('--axioms')
    code = {'__DC__': N.block(DS, 'def DeuringCount'), '__TS__': N.block(TC, 'noncomputable def towerSum'), '__TL__': N.block(TC, 'def TowerLefschetz'),
            '__DEL__': N.statement(DEL, 'theorem ramanujan_tau_of_towerLefschetz')}
    N.build('tau', 'Ramanujan’s τ', CITED_GRH + CITED_WEIL, BODY, SCRIPT, [('count-s', 'Counting curves'), ('es-s', 'Eichler–Selberg'),
            ('tower-s', 'The tower'), ('deligne-s', 'Deligne’s bound'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
