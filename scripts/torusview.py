#!/usr/bin/env python3
"""scripts/torusview.py — write dag/viewer/torus.html: SU(2) lattice Yang–Mills on the torus and ζ, the Hecke-matched coupling,
and the holes placed by dilation and by dilation with rotation (tori on Hartnoll–Yang's table).

The Lean is Vendor/Whole/Dec22/YangMillsTheta/ (RH.YangMillsTheta) and Vendor/Whole/Dec22/HolePlacement/ (RH.HolePlacement,
RH.HoleRotation). The theorem list and each docstring are read from those files; each status is read from the axiom outputs
intake/raw/plans_2026-12-22/{yang_mills_theta/axioms.out, hole_placement/axioms.out, hole_placement/axioms_rotation.out}.
Numbers drawn on the page (Bessel ratios, τ(p) of Δ, a_p of 11a, shapes, table distances) are computed in the browser from the
definitions: pictures, not receipts. No library. Run from the repo root with /usr/bin/python3."""
import html, json, os, re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)

FILES = [
    'Vendor/Whole/Dec22/YangMillsTheta/ContinuumLimit.lean',
    'Vendor/Whole/Dec22/YangMillsTheta/AreaTransform.lean',
    'Vendor/Whole/Dec22/YangMillsTheta/LatticeZeta.lean',
    'Vendor/Whole/Dec22/YangMillsTheta/HeckeLimit.lean',
    'Vendor/Whole/Dec22/YangMillsTheta/SU3Torus.lean',
    'Vendor/Whole/Dec22/YangMillsTheta/EisensteinCount.lean',
    'Vendor/Whole/Dec22/HolePlacement/HolePlacement.lean',
    'Vendor/Whole/Dec22/HolePlacement/HoleRotation.lean',
]
AXIOMS = [
    'intake/raw/plans_2026-12-22/yang_mills_theta/axioms.out',
    'intake/raw/plans_2026-12-22/hole_placement/axioms.out',
    'intake/raw/plans_2026-12-22/hole_placement/axioms_rotation.out',
]

PAGES_NAV = ('<a href="overview.html">Overview</a><a href="graph.html#/live">Statement graph</a><a href="physics.html">The physics</a><a href="shtuka.html">Shtuka</a>'
             '<a href="kerr.html">Kerr</a><a href="holes.html">Holes</a><a href="loops.html">Loops</a><a href="tower.html">Tower</a>'
             '<a href="codes.html">Codes</a><a href="geometry.html">Geometry</a><a href="math.html">RH as mathematics</a>'
             '<a href="routes.html">Routes</a><a href="zeros.html">Zeros</a>')


def theorems():
    ax = {}
    for f in AXIOMS:
        for m in re.finditer(r"'(\S+)' depends on axioms: \[([^\]]*)\]", open(P(f), encoding='utf-8').read(), re.S):
            ax[m.group(1)] = [a.strip() for a in m.group(2).replace('\n', ' ').split(',') if a.strip()]
    out = []
    for f in FILES:
        s = open(P(f), encoding='utf-8').read()
        ns = re.search(r'^namespace (\S+)', s, re.M).group(1)
        mod = f[:-len('.lean')].replace('/', '.')
        for m in re.finditer(r"^theorem ([A-Za-z_0-9']+)", s, re.M):
            before = s[:m.start()].rstrip()
            doc = ''
            if before.endswith('-/') and '/--' in before:
                k = before.rindex('/--')
                if '-/' not in before[k:-2]:
                    doc = re.sub(r'\s+', ' ', before[k + 3:-2].strip())
            name = ns + '.' + m.group(1)
            out.append({'n': name, 's': m.group(1), 'm': mod, 'f': f, 'd': doc, 'ax': ax.get(name)})
    return out


HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Holes, tori and ζ</title>
__CSS__
<style>
.bx{cursor:pointer} .bx rect{fill:var(--panel);stroke:var(--line);stroke-width:1.2} .bx:hover rect{stroke:var(--accent);stroke-width:2}
.bx text{fill:var(--ink);font:13px var(--sans)} .bx text.s{fill:var(--muted);font-size:11px}
.bx.gauge rect{stroke:var(--matter)} .bx.hole rect{stroke:var(--photon)} .bx.zeta rect{stroke:var(--hi)}
.ar{stroke:var(--muted);stroke-width:1.4;fill:none} .al{fill:var(--muted);font:11px var(--sans)}
#tip{position:fixed;z-index:20;display:none;max-width:420px;background:var(--panel);border:1px solid var(--line);border-radius:8px;
  padding:8px 10px;font-size:13px;box-shadow:0 6px 24px rgba(0,0,0,.18);pointer-events:none}
#tip code,.st code{font-family:var(--mono);font-size:12px}
.ok{color:#2f7d4f} .bad{color:var(--hi)}
.st td,.st th{text-align:left;vertical-align:top} .st td:first-child,.st td:last-child,.st th:last-child{white-space:nowrap}
.ctl{display:flex;gap:10px;flex-wrap:wrap;align-items:center;margin:6px 0;font-size:13px}
input[type=range]{width:200px}
.reading{border-left:3px solid var(--photon);padding-left:10px}
</style>
</head>
<body>
<header>
  <h1>Holes, tori and ζ</h1>
  <nav class="sec"><a href="#chain">The chain</a><a href="#limit">Lattice to continuum</a><a href="#su3">SU(3)</a><a href="#bands">Holes as bands</a><a href="#torus">With rotation</a><a href="#table">The table</a><a href="#statements">Statements</a><a href="#open">Not proved</a></nav>
  <details><summary>Pages ▾</summary><nav>__NAV__</nav></details>
</header>
<div id="tip"></div>
<main>
<section id="chain"><h2>The chain</h2>
<div class="card">
  <p style="margin-top:0">Two lines of 22 December, each kernel-checked on the standard axioms. <b>Top:</b> the SU(2) lattice gauge theory on a
  torus, integrated over its links with Haar measure, has a continuum limit whose area transform is <span class="mono">Γ(s) ζ(2s)</span>; a
  coupling matched to a Hecke operator of degree <span class="mono">q + 1</span> reaches the same limit as <span class="mono">q → 1</span>.
  Top right, SU(3): its Casimir is the norm of the Eisenstein integers, and its torus gives the Dedekind zeta function of
  <span class="mono">ℚ(√−3)</span>, with and without a unit of flux (<a href="#su3">below</a>).
  <b>Bottom:</b> a prime's hole, its two horizons at radii <span class="mono">½</span> and <span class="mono">q/2</span>, placed in OpenAI's
  geometry: by dilation it is a band, by dilation and rotation a torus, a point of Hartnoll–Yang's table. Hover a box for its Lean
  statements; click it to list them.</p>
  <svg id="flow" viewBox="0 0 1000 540"></svg>
  <div class="legend"><span><i class="sw" style="background:var(--matter)"></i>gauge theory</span><span><i class="sw" style="background:var(--hi)"></i>ζ</span><span><i class="sw" style="background:var(--photon)"></i>holes</span></div>
</div></section>

<section id="limit"><h2>The lattice becomes the continuum</h2>
<div class="row">
  <div class="card grow"><canvas id="convcv" style="width:100%;display:block"></canvas>
    <div class="ctl"><label>lattice coupling β <input id="beta" type="range" min="0.7" max="3.6" step="0.01" value="1.5"></label><span class="mono" id="betaout"></span></div>
    <div class="legend"><span><i class="sw" style="background:var(--ink)"></i>continuum Z(t) = Σ e^(−k(k+2)t)</span><span><i class="sw" style="background:var(--matter)"></i>lattice Σ W_k(β)^A, A = 2βt plaquettes</span></div></div>
  <div class="card grow"><div class="kv" id="convkv"></div>
    <p class="note">The spin-<i>k</i>/2 weight is <span class="mono">W_k(β) = I_{k+1}(β)/I_1(β)</span>, computed here by the Bessel recursion. Lean proves
    <span class="mono">β(1 − W_k(β)) → k(k+2)/2</span> (<code>tendsto_weight</code>) and the limit of the lattice torus
    (<code>tendsto_torus</code>). Each coupling is matched to one degree: <span class="mono">W_1(β) = 2√q/(q + 1)</span>
    (<code>matched_weight</code>); as <span class="mono">β → ∞</span>, <span class="mono">q → 1</span> and <span class="mono">β (½ log q)² → 3</span>
    (<code>tendsto_matchedCoupling_mul_sq</code>). A prime <i>p</i> sets an area: the square lattice matched to <span class="mono">p^(1/N)</span>
    converges to the torus of area <span class="mono">(log p)²/24</span> (<code>tendsto_prime_torus</code>).</p></div>
</div></section>

<section id="su3"><h2>SU(3): the Eisenstein field</h2>
<div class="row">
  <div class="card grow"><canvas id="su3cv" style="width:100%;display:block;cursor:pointer"></canvas>
    <div class="ctl"><label>norm N <input id="su3n" type="number" min="1" max="57" value="7" style="width:70px;font:13px var(--mono)"></label>
      <span class="muted">click a point</span></div>
    <div class="legend"><span><i class="sw" style="background:var(--photon-bg);border:1px solid var(--photon)"></i>sector m ≥ 1, n ≥ 0</span>
      <span><i class="sw" style="background:var(--matter)"></i>3 ∤ N</span><span><i class="sw" style="background:var(--hi)"></i>3 ∣ N (λ divides)</span>
      <span>dashed: the circle of norm N</span></div>
    <p class="note">The points <span class="mono">m + nε</span> of <span class="mono">ℤ[ω]</span>, <span class="mono">ε = 1 + ω = e^(iπ/3)</span>, at their place in
    the plane: <span class="mono">|m + nε|² = m² + mn + n²</span> (<code>norm_pt</code>). The six units are the powers of ε (<code>unit_eq_eps_pow</code>),
    and multiplying by ε turns the plane by 60°, <span class="mono">(m, n) ↦ (−n, m + n)</span> (<code>pt_mul_eps</code>). So every nonzero point has
    exactly one turn in the shaded sector (<code>exists_rot</code>, <code>rot_unique</code>), and every ideal is principal (<code>three_pid</code>): the
    ideals of norm N are the sector's points on the circle of norm N (<code>card_ideals_eq</code>).</p></div>
  <div class="card grow"><div class="kv" id="su3kv"></div><div class="kv" id="su3pt" style="margin-top:8px"></div>
    <div style="overflow-x:auto;margin-top:8px"><table class="st" id="su3tab"></table></div>
    <p class="note">Counts computed in the browser, an illustration of the Lean statements, not a receipt.</p></div>
</div>
<div class="row">
  <div class="card grow"><h3 style="margin:0 0 6px;font-size:15px">The Casimir is a norm</h3>
    <p class="note" style="margin-top:0">For SU(2) the spin-<i>k</i>/2 weight is <span class="mono">e^(−k(k+2)t)</span> and <span class="mono">k(k + 2) + 1 = (k + 1)²</span>: the norms of
    <span class="mono">ℤ</span>, and the area transform is <span class="mono">Γ(s) ζ(2s)</span>. For SU(3) the irrep <span class="mono">(a, b)</span> has
    <span class="mono">C₂ + 1 = (m² + mn + n²)/3</span>, <span class="mono">m = a + 1</span>, <span class="mono">n = b + 1</span> (<code>casimir_shift</code>): the
    norms of the Eisenstein integers. The irreps are the sector's cone <span class="mono">m, n ≥ 1</span>; its edge
    <span class="mono">n = 0</span> holds the squares <span class="mono">m²</span> and carries <span class="mono">ζ(2s)</span> (<code>tsum_sec_eq</code>). The sector
    sums to the Dedekind zeta function of <span class="mono">ℚ(√−3)</span>, which is <span class="mono">ζ(s) L(s, χ₋₃)</span> by how each prime splits
    (<code>dedekindZeta_eq_leta0</code>). So the SU(3) torus's area transform is
    <span class="mono">Γ(s) 3^s (ζ(s) L(s, χ₋₃) − ζ(2s))</span> (<code>eisensteinCount</code>, <code>mellin_su3Torus_eq</code>), the record's photon-sector
    <code>Leta0</code> less the edge.</p></div>
  <div class="card grow"><h3 style="margin:0 0 6px;font-size:15px">The flux sees the prime 3</h3>
    <p class="note" style="margin-top:0">The centre of SU(3) is <span class="mono">ℤ/3</span>. One unit of its flux weighs the irrep <span class="mono">(a, b)</span> by
    <span class="mono">ω</span> to its triality <span class="mono">a + 2b</span>; an irrep and its conjugate together carry 2 when <span class="mono">3 ∣ N</span> and
    −1 otherwise, a weight of 1 or <span class="mono">−½</span> each (<code>omega_pair</code>). 3 is the prime that ramifies in <span class="mono">ℚ(√−3)</span>: <span class="mono">λ = 1 + ε</span> has
    norm 3, <span class="mono">(m + nε)λ = (m − n) + (m + 2n)ε</span>, and λ divides every point whose norm 3 divides (<code>exists_mul_lam</code>), so
    the ideals of norm 3M are λ times those of norm M (<code>card_ideals_three_mul</code>). The flux transform is
    <span class="mono">Γ(s) 3^s · ½[(3^(1−s) − 1) ζ(s) L(s, χ₋₃) + (1 − 3^(1−2s)) ζ(2s)]</span> (<code>twisted_eq</code>, <code>mellin_su3TorusTwisted_eq</code>).
    For SU(2) the <span class="mono">ℤ/2</span> flux gave the factor <span class="mono">1 − 2^(1−2s)</span> at 2 (<code>mellin_ymTorusTwisted</code>): in both,
    the flux of the centre <span class="mono">ℤ/N</span> acts at the prime N.</p></div>
</div></section>

<section id="bands"><h2>Holes as bands: dilation</h2>
<div class="row">
  <div class="card grow"><svg id="bandsvg" viewBox="0 0 640 300"></svg>
    <p class="note">Radii on a log scale. Each hole runs from its inner horizon <span class="mono">½</span> to its outer horizon <span class="mono">p/2</span>: a
    fundamental band for the dilation <span class="mono">r ↦ p r</span>, of log-length <span class="mono">log p</span> (<code>holeBand_fundamental</code>). Gluing the
    two horizons by the dilation closes it into a loop. The hole of 6 is the hole of 2 followed by the hole of 3 dilated by 2
    (<code>stackBand_fundamental</code>).</p></div>
  <div class="card grow"><h3 style="margin:0 0 6px;font-size:15px">Two primes do not fit on one line</h3>
    <table id="cftab"></table>
    <p class="note">Products <span class="mono">2^i 3^j</span> come as close to 1 as you like, so the dilations by 2 and 3 together carry every
    radius into any interval: a band of every positive log-length covers modulo both (<code>short_band_two_primes</code>). One line
    closes into a loop for one prime, never for two.</p></div>
</div></section>

<section id="torus"><h2>With rotation: a hole is a torus</h2>
<div class="card">
  <div class="ctl"><label>form <select id="form"><option value="delta">Ramanujan's Δ (q = p¹¹)</option><option value="e11">elliptic curve 11a (q = p)</option><option value="free">any angle</option></select></label>
    <label>prime <input id="tprime" type="number" min="2" max="400" value="5" style="width:70px;font:13px var(--mono)"></label>
    <label id="anglelab" style="display:none">θ/π <input id="angle" type="range" min="0" max="1" step="0.001" value="0.3"></label>
    <span class="mono" id="torusout"></span></div>
  <div class="row"><div class="grow"><canvas id="logcv" style="width:100%;display:block"></canvas>
    <p class="note">The hole in log coordinates, <span class="mono">w = log(2r)</span>: across, the radius from the inner horizon (left) to the
    outer (right); up, the angle. The photon's horizons are the two ends; matter's sit at the middle, turned by <span class="mono">±θ</span>.
    Gluing by the root <span class="mono">α = √q e^(−iθ)</span> (dilate by √q, rotate by θ) and by a full turn
    <span class="mono">2πi</span> makes the shaded cell a torus (<code>one_hole_torus</code>).</p></div>
    <div class="grow"><canvas id="taucv" style="width:100%;display:block"></canvas>
    <p class="note">Its shape <span class="mono">τ = θ/(2π) + i log q/(4π)</span> (<code>matter_shape</code>): the Satake angle is the twist. Dashed, the
    photon's torus, untwisted and twice as tall (<code>photon_shape</code>). The same root comes from one complex rapidity:
    <span class="mono">√q e^δ</span>, photon <span class="mono">δ</span> real, matter <span class="mono">δ = −iθ</span>, Wick-rotated (<code>root_quadratic</code>).</p></div></div>
</div></section>

<section id="table"><h2>The table: where the holes sit</h2>
<div class="row">
  <div class="card grow"><canvas id="tablecv" style="width:100%;display:block;cursor:crosshair"></canvas>
    <div class="ctl"><label>primes up to <input id="pmax" type="number" min="5" max="400" value="60" style="width:70px;font:13px var(--mono)"></label>
    <label><input id="show11" type="checkbox"> 11a too</label><button id="clear">clear selection</button></div>
    <div class="legend"><span><i class="sw" style="background:var(--matter)"></i>Δ at p</span><span><i class="sw" style="background:var(--photon)"></i>11a at p</span><span>click two holes for their distance; height on a log scale</span></div></div>
  <div class="card grow"><div class="kv" id="tablekv"></div>
    <p class="note">A full turn of the angle is <span class="mono">τ ↦ τ + 1</span>, the other root <span class="mono">τ ↦ −τ̄</span>
    (<code>shape_turn</code>, <code>shape_swap</code>): moves of <span class="mono">PGL₂(ℤ)</span>, whose quotient of the upper half-plane is the table
    <span class="mono">0 ≤ x ≤ ½, x² + y² ≥ 1</span> (<code>RH.BilliardBound.table</code>), where the Hecke wave lives. Two holes are at hyperbolic distance
    <span class="mono">cosh d = 1 + (4(θ_a − θ_b)² + (log a − log b)²)/(2 log a log b)</span> on the half-plane (<code>cosh_dist_holes</code>); the table
    distance, the least over the images of one hole, is computed here over matrices with entries up to 6. Two primes never share one torus
    (<code>no_common_torus</code>).</p></div>
</div></section>

<section id="statements"><h2>The statements</h2>
<div class="card"><p class="note" style="margin-top:0" id="stnote"></p><div style="overflow-x:auto"><table class="st" id="sttab"></table></div></div></section>

<section id="open"><h2>Not proved</h2>
<div class="card"><ul style="margin:0;padding-left:18px">
  <li>Four dimensions. The gauge theory here is two-dimensional, on a torus; nothing about the mass gap.</li>
  <li>The SU(3) lattice. The SU(3) torus is defined by its heat-kernel sum over irreps; the lattice measure and its continuum limit are in Lean for SU(2), for SO(3) as the mean of its two flux sectors (<code>tendsto_latticeSO3</code>), and for U(1) as a sum over charges (<code>lattice_light</code>), and not for SU(3). SU(N) for N ≥ 4 is not done.</li>
  <li>ζ from the prime tori alone. The area transform integrates over all areas, not over the areas <span class="mono">(log p)²/24</span>.</li>
  <li>The angle between two primes' directions in OpenAI's Euclidean placement: products of holes do not see it (<code>width_product_holes</code>); one
    bit shared by three horizons would fix it (<code>width_shared_bit</code>), and no arithmetic value of that cost is in the record.</li>
  <li>That a hole's distance is the distance between torus shapes is a choice; the metric is then forced. The quotient to the table is computed on
    this page, not in Lean.</li>
  <li class="reading">Reading, not theorem: the torus is how a rotating black hole closes in imaginary time (Euclidean BTZ), the dilation period as
    inverse temperature and the twist as angular potential. In the record: <code>RH.KerrComplexTime.rotation_periodic</code> (the Kerr boost is a
    rotation of period 2π/κ in complex time), <code>RH.GoldenWick</code>.</li>
</ul></div></section>
</main>
<script>
const DATA = __DATA__;
const $ = id => document.getElementById(id);
const css = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim();
const esc = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
const code = s => esc(s).replace(/\*\*([^*]+)\*\*/g, '<b>$1</b>').replace(/`([^`]+)`/g, '<code>$1</code>');
const TH = {}; DATA.thms.forEach(t => TH[t.n] = t);
const STD = ['propext', 'Classical.choice', 'Quot.sound'];
function stat(t) {
  if (!t) return '<span class="muted">earlier module, on the statement graph</span>';
  if (!t.ax) return '<span class="bad">no axiom line</span>';
  return t.ax.every(a => STD.includes(a)) ? '<span class="ok">✓ standard axioms</span>' : '<span class="bad">' + esc(t.ax.join(', ')) + '</span>';
}
function canvas(id, ratio) {
  const cv = $(id), W = cv.clientWidth, H = Math.round(W * ratio), d = window.devicePixelRatio || 1;
  cv.width = W * d; cv.height = H * d; cv.style.height = H + 'px';
  const c = cv.getContext('2d'); c.setTransform(d, 0, 0, d, 0, 0); return [c, W, H];
}

/* ---------- the chain ---------- */
const N = s => 'RH.YangMillsTheta.' + s, HP = s => 'RH.HolePlacement.' + s, HR = s => 'RH.HoleRotation.' + s;
const BOX = [
  {x: 10, y: 170, w: 180, h: 84, g: 'gauge', t: 'SU(2) lattice torus', s: ['Wilson weight, Haar measure', 'on every link'], L: ['RH.MigdalJoin.migdal_torus']},
  {x: 215, y: 170, w: 170, h: 84, g: 'gauge', t: 'Σₖ Wₖ(β)^A', s: ['Migdal: spins k/2,', 'A plaquettes'], L: ['RH.MigdalJoin.migdal_torus', N('weight_eq'), N('weight_rec')]},
  {x: 430, y: 170, w: 190, h: 84, g: 'gauge', t: 'Z(t) = Σ e^(−k(k+2)t)', s: ['the continuum torus', 'of area t'], L: [N('tendsto_weight'), N('tendsto_gap'), N('tendsto_torus'), N('tendsto_torus_twisted'), N('tendsto_square')]},
  {x: 660, y: 170, w: 150, h: 84, g: 'zeta', t: 'Γ(s) ζ(2s)', s: ['its area transform;', 'flux: × (1 − 2^(1−2s))'], L: [N('mellin_ymTorus'), N('mellin_ymTorusTwisted'), N('area_duality'), N('mellin_ymRenorm')]},
  {x: 840, y: 170, w: 150, h: 84, g: 'zeta', t: 'zeros on Re s = ¼', s: ['RH, stated on the', 'gauge theory'], L: [N('riemannHypothesis_iff_ymTorus'), N('ymTorus_zeros_on_line'), N('lattice_yangMills_zeta')]},
  {x: 215, y: 30, w: 230, h: 76, g: 'gauge', t: 'Hecke degree q + 1', s: ['coupling with W₁ = 2√q/(q + 1)'], L: [N('matched_weight'), N('hecke_ratio_le_weight'), N('tendsto_matchedCoupling_mul_sq')]},
  {x: 480, y: 30, w: 230, h: 76, g: 'gauge', t: 'a prime p', s: ['N × N lattice at degree p^(1/N)'], L: [N('tendsto_prime_torus'), N('hecke_gauge_zeta')]},
  {x: 745, y: 30, w: 245, h: 92, g: 'zeta', t: 'SU(3): Γ(s)3^s(ζL(χ₋₃) − ζ(2s))', s: ['Casimir = Eisenstein norm / 3;', 'ideals of ℤ[ω] = sector points;', 'flux: ½[(3¹⁻ˢ−1)ζL + (1−3¹⁻²ˢ)ζ(2s)]'], L: ['RH.SU3Torus.casimir_shift', 'RH.SU3Torus.mellin_su3Torus', 'RH.SU3Torus.mellin_su3TorusTwisted', 'RH.EisensteinCount.card_ideals_eq', 'RH.EisensteinCount.eisensteinCount', 'RH.EisensteinCount.mellin_su3Torus_eq', 'RH.EisensteinCount.card_ideals_three_mul', 'RH.EisensteinCount.twisted_eq', 'RH.EisensteinCount.mellin_su3TorusTwisted_eq']},
  {x: 10, y: 330, w: 200, h: 84, g: 'hole', t: 'the hole of q', s: ['horizons ½ and q/2', '(rung q + 1)'], L: [HP('holeBand_horizons'), HP('holeBand_logLength')]},
  {x: 255, y: 330, w: 210, h: 84, g: 'hole', t: 'a band, a loop', s: ['dilation r ↦ q r,', 'length log q; holes stack'], L: [HP('holeBand_fundamental'), HP('stackBand_fundamental'), HP('stackBand_logLength'), HP('width_product_holes'), HP('width_shared_bit')]},
  {x: 520, y: 330, w: 220, h: 84, g: 'hole', t: 'a torus', s: ['root √q e^δ, δ = −iθ;', 'τ = θ/2π + i log q/4π'], L: [HR('root_quadratic'), HR('photon_root'), HR('matter_root'), HR('one_hole_torus'), HR('matter_shape'), HR('photon_shape')]},
  {x: 790, y: 330, w: 200, h: 84, g: 'hole', t: 'a point on the table', s: ['hyperbolic distance', 'between holes'], L: [HR('shape_turn'), HR('shape_swap'), HR('shape_log_choice'), HR('cosh_dist_holes')]},
  {x: 255, y: 460, w: 210, h: 64, g: 'hole', t: 'two primes: dense', s: ['no loop carries both'], L: [HP('dense_two_primes'), HP('covers_two_primes'), HP('short_band_two_primes')]},
  {x: 520, y: 460, w: 220, h: 64, g: 'hole', t: 'two primes: two tori', s: ['no common torus'], L: [HR('periods_independent'), HR('no_common_torus')]},
];
const ARR = [
  [190, 212, 215, 212, ''], [385, 212, 430, 212, 'β → ∞'], [620, 212, 660, 212, ''], [810, 212, 840, 212, 'RH'],
  [330, 106, 410, 205, 'q → 1'], [595, 106, 525, 170, '(log p)²/24'], [800, 106, 735, 170, 'SU(3)'],
  [210, 372, 255, 372, 'dilate'], [465, 372, 520, 372, 'rotate'], [740, 372, 790, 372, ''],
  [360, 414, 360, 460, ''], [630, 414, 630, 460, ''],
];
function drawFlow() {
  let s = '<defs><marker id="ah" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0 0L10 5L0 10z" fill="' + css('--muted') + '"/></marker></defs>';
  s += '<text class="al" x="10" y="152">gauge theory to ζ</text><text class="al" x="10" y="312">holes placed in OpenAI\'s geometry</text>';
  ARR.forEach(([x1, y1, x2, y2, l]) => {
    s += `<line class="ar" x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" marker-end="url(#ah)"/>`;
    if (l) s += y1 === y2 ? `<text class="al" text-anchor="middle" x="${(x1 + x2) / 2}" y="${y1 - 8}">${esc(l)}</text>`
      : `<text class="al" x="${(x1 + x2) / 2 + 8}" y="${(y1 + y2) / 2}">${esc(l)}</text>`;
  });
  BOX.forEach((b, i) => {
    s += `<g class="bx ${b.g}" data-i="${i}"><rect x="${b.x}" y="${b.y}" width="${b.w}" height="${b.h}" rx="9"/>`;
    s += `<text x="${b.x + 10}" y="${b.y + 24}" style="font-weight:600">${esc(b.t)}</text>`;
    b.s.forEach((line, k) => s += `<text class="s" x="${b.x + 10}" y="${b.y + 44 + 15 * k}">${esc(line)}</text>`);
    s += '</g>';
  });
  $('flow').innerHTML = s;
  const tip = $('tip');
  $('flow').querySelectorAll('.bx').forEach(g => {
    const b = BOX[+g.dataset.i];
    g.addEventListener('mousemove', e => {
      tip.innerHTML = '<b>' + esc(b.t) + '</b><br>' + b.L.map(n => '<code>' + esc(n) + '</code> ' + stat(TH[n])).join('<br>');
      tip.style.display = 'block'; tip.style.left = Math.min(e.clientX + 14, innerWidth - 440) + 'px'; tip.style.top = (e.clientY + 14) + 'px';
    });
    g.addEventListener('mouseleave', () => tip.style.display = 'none');
    g.addEventListener('click', () => { filterStatements(b.L); location.hash = '#statements'; });
  });
}

/* ---------- lattice to continuum ---------- */
function besselW(b, K) {   // W_k(b) = I_{k+1}(b)/I_1(b), k < K, by the downward recursion I_{n-1} = I_{n+1} + (2n/b) I_n
  const n0 = K + 60 + Math.floor(6 * Math.sqrt(b)); let v = new Array(n0 + 2).fill(0); v[n0] = 1e-280;
  for (let n = n0; n > 1; n--) { v[n - 1] = v[n + 1] + 2 * n / b * v[n]; if (v[n - 1] > 1e200) v = v.map(x => x * 1e-200); }
  const out = []; for (let k = 0; k < K; k++) out.push(v[k + 1] / v[1]); return out;
}
const contZ = t => { let s = 0; for (let k = 0; k < 400; k++) { const e = Math.exp(-k * (k + 2) * t); s += e; if (e < 1e-16) break; } return s; };
function drawConv() {
  const [c, W, H] = canvas('convcv', 0.62), b = Math.pow(10, +$('beta').value), Wk = besselW(b, 200);
  const t0 = 0.02, t1 = 1.2, X = t => 44 + (W - 60) * (t - t0) / (t1 - t0), Y = z => H - 30 - (H - 50) * (z - 1) / 5.6;
  c.clearRect(0, 0, W, H); c.strokeStyle = css('--grid'); c.fillStyle = css('--muted'); c.font = '11px sans-serif'; c.lineWidth = 1;
  for (let z = 1; z <= 6.5; z += 1) { c.beginPath(); c.moveTo(44, Y(z)); c.lineTo(W - 16, Y(z)); c.stroke(); c.fillText(z.toFixed(0), 24, Y(z) + 4); }
  for (let t = 0.2; t <= 1.21; t += 0.2) { c.fillText(t.toFixed(1), X(t) - 8, H - 12); }
  c.fillText('area t', W - 50, H - 12);
  c.strokeStyle = css('--ink'); c.lineWidth = 2; c.beginPath();
  for (let i = 0; i <= 300; i++) { const t = t0 + (t1 - t0) * i / 300, y = Y(Math.min(6.6, contZ(t))); i ? c.lineTo(X(t), y) : c.moveTo(X(t), y); } c.stroke();
  c.strokeStyle = css('--matter'); c.lineWidth = 1.6; c.beginPath();
  for (let i = 0; i <= 300; i++) {
    const t = t0 + (t1 - t0) * i / 300, A = Math.max(1, Math.round(2 * b * t)); let z = 0;
    for (const w of Wk) { const e = Math.pow(w, A); z += e; if (e < 1e-16) break; }
    const y = Y(Math.min(6.6, z)); i ? c.lineTo(X(t), y) : c.moveTo(X(t), y);
  } c.stroke();
  const w1 = Wk[1], eta = Math.acosh(1 / w1), q = Math.exp(2 * eta);
  $('betaout').textContent = 'β = ' + b.toFixed(b < 10 ? 2 : 0);
  $('convkv').innerHTML = [['coupling β', b.toFixed(b < 10 ? 3 : 1)], ['W₁(β)', w1.toFixed(6)], ['β(1 − W₁)', (b * (1 - w1)).toFixed(5) + ' → 3/2'],
    ['matched degree q', q.toFixed(6) + ' (W₁ = 2√q/(q + 1))'], ['β (½ log q)²', (b * eta * eta).toFixed(5) + ' → 3'],
    ['Z(0.3): lattice / continuum', (() => { const A = Math.round(0.6 * b); let z = 0; for (const w of Wk) z += Math.pow(w, Math.max(1, A)); return z.toFixed(6) + ' / ' + contZ(0.3).toFixed(6); })()]]
    .map(([k, v]) => '<b>' + k + '</b><span class="mono">' + v + '</span>').join('');
}

/* ---------- SU(3): the Eisenstein lattice ---------- */
const eN = (m, n) => m * m + m * n + n * n;
const chi3 = d => d % 3 === 0 ? 0 : (d % 3 === 1 ? 1 : -1);
const rCount = N => { let c = 0; for (let d = 1; d <= N; d++) if (N % d === 0) c += chi3(d); return c; };
const isSq = N => Math.round(Math.sqrt(N)) ** 2 === N;
const inS = (m, n) => m >= 1 && n >= 0;
function secPts(N) { const o = []; for (let m = 1; m * m <= N; m++) for (let n = 0; eN(m, n) <= N; n++) if (eN(m, n) === N) o.push([m, n]); return o; }
const rot = ([x, y]) => [-y, x + y];
let SU3SEL = [2, 1], SU3V = null;
function drawSU3() {
  const [c, W, H] = canvas('su3cv', 0.82), N0 = Math.max(1, Math.min(57, +$('su3n').value || 1)), R = 8;
  const sc = Math.min(W, H) / (2 * R + 1.2), cx = W / 2, cy = H / 2;
  const X = (m, n) => cx + sc * (m + n / 2), Y = (m, n) => cy - sc * n * 0.8660254;
  SU3V = {X, Y, sc};
  c.clearRect(0, 0, W, H);
  const RR = sc * R * 1.04;
  c.fillStyle = css('--photon-bg'); c.beginPath(); c.moveTo(cx, cy); c.arc(cx, cy, RR, 0, -Math.PI / 3, true); c.closePath(); c.fill();
  c.strokeStyle = css('--edge'); c.setLineDash([3, 4]); c.lineWidth = 1;
  for (let k = 0; k < 6; k++) { const a = k * Math.PI / 3; c.beginPath(); c.moveTo(cx, cy); c.lineTo(cx + RR * Math.cos(a), cy - RR * Math.sin(a)); c.stroke(); }
  c.strokeStyle = css('--hi'); c.beginPath(); c.arc(cx, cy, sc * Math.sqrt(N0), 0, 7); c.stroke(); c.setLineDash([]);
  for (let m = -2 * R; m <= 2 * R; m++) for (let n = -2 * R; n <= 2 * R; n++) {
    const N = eN(m, n); if (N === 0 || N > R * R) continue;
    const sec = inS(m, n), edge = sec && n === 0, three = N % 3 === 0;
    c.globalAlpha = sec ? 1 : 0.35; c.fillStyle = three ? css('--hi') : css('--matter');
    c.beginPath(); c.arc(X(m, n), Y(m, n), sec ? 4.2 : 2.8, 0, 7); c.fill();
    if (edge) { c.strokeStyle = css('--ink'); c.lineWidth = 1.2; c.strokeRect(X(m, n) - 6, Y(m, n) - 6, 12, 12); }
    if (N === N0) { c.globalAlpha = 1; c.strokeStyle = css('--ink'); c.lineWidth = 1.6; c.beginPath(); c.arc(X(m, n), Y(m, n), 7, 0, 7); c.stroke(); }
  }
  c.globalAlpha = 1;
  if (SU3SEL) { const [m, n] = SU3SEL; c.strokeStyle = css('--accent'); c.lineWidth = 2.2; c.beginPath(); c.arc(X(m, n), Y(m, n), 9, 0, 7); c.stroke(); }
  c.fillStyle = css('--ink'); c.beginPath(); c.arc(cx, cy, 2, 0, 7); c.fill();
  c.fillStyle = css('--muted'); c.font = '11px sans-serif';
  c.fillText('edge n = 0: ζ(2s)', X(R - 2.6, 0), Y(0, 0) + 18);
  c.fillText('cone m, n ≥ 1: the irreps', cx + sc * 1.4, cy - sc * 7.6);
  // the count for N0
  const sp = secPts(N0), cone = sp.filter(([m, n]) => n >= 1), r = rCount(N0), sp3 = secPts(3 * N0);
  $('su3kv').innerHTML = [['norm N', N0], ['sector points (ideals of norm N)', sp.length + (sp.length ? ': ' + sp.map(([m, n]) => '(' + m + ', ' + n + ')').join(' ') : '')],
    ['Σ_{d∣N} χ₋₃(d)', r + (r === sp.length ? ' ✓' : ' ✗')],
    ['cone: irreps with C₂ + 1 = N/3', cone.length + (cone.length ? ': ' + cone.map(([m, n]) => '(' + (m - 1) + ', ' + (n - 1) + ')').join(' ') : '') + ' = Σχ − [N square] = ' + (r - (isSq(N0) ? 1 : 0))],
    ['ideals of norm 3N', sp3.length + (sp3.length === sp.length ? ' = ideals of norm N ✓' : ' ✗')]]
    .map(([k, v]) => '<b>' + k + '</b><span class="mono">' + v + '</span>').join('');
  // the selected point
  if (SU3SEL) {
    const [m, n] = SU3SEL, N = eN(m, n); let v = [m, n], k = 0; while (!inS(...v) && k < 6) { v = rot(v); k++; }
    const rows = [['point m + nε', '(' + m + ', ' + n + '), norm ' + N], ['turn into the sector', 'ε^' + k + ' → (' + v[0] + ', ' + v[1] + ')']];
    if (inS(m, n) && n >= 1) { const a = m - 1, b = n - 1, t = (a + 2 * b) % 3;
      rows.push(['SU(3) irrep (a, b)', '(' + a + ', ' + b + '), dimension ' + (a + 1) * (b + 1) * (a + b + 2) / 2]);
      rows.push(['Casimir C₂ = N/3 − 1', ((N - 3) / 3).toFixed(4).replace(/\.?0+$/, '')]);
      rows.push(['triality a + 2b mod 3; flux weight', t + '; ' + (N % 3 === 0 ? '1' : '−½')]); }
    else if (inS(m, n)) rows.push(['on the edge', 'norm m² = ' + N + ', a term of ζ(2s)']);
    if (N % 3 === 0) { const q = (m - n) / 3; rows.push(['3 ∣ N: λ divides it', '(' + m + ', ' + n + ') = λ·(' + (m - q) + ', ' + (-q) + ')']); }
    $('su3pt').innerHTML = rows.map(([k, v]) => '<b>' + k + '</b><span class="mono">' + v + '</span>').join('');
  }
  const tr = ['<tr><th>N</th><th>ideals</th><th>Σχ₋₃</th><th>irreps (a, b)</th><th>flux weight</th></tr>'];
  for (let N = 1; N <= 28; N++) { const p = secPts(N); if (!p.length) continue; const cn = p.filter(([m, n]) => n >= 1);
    tr.push(`<tr${N === N0 ? ' style="background:var(--soft)"' : ''}><td class="mono">${N}</td><td class="mono">${p.length}</td><td class="mono">${rCount(N)}</td><td class="mono">${cn.map(([m, n]) => '(' + (m - 1) + ',' + (n - 1) + ')').join(' ') || '—'}</td><td class="mono">${cn.length ? (N % 3 === 0 ? '1' : '−½') : ''}</td></tr>`); }
  $('su3tab').innerHTML = tr.join('');
}
$('su3cv').addEventListener('click', e => {
  const r = $('su3cv').getBoundingClientRect(), mx = e.clientX - r.left, my = e.clientY - r.top, {X, Y} = SU3V;
  let best = null, bd = 12;
  for (let m = -20; m <= 20; m++) for (let n = -20; n <= 20; n++) { const N = eN(m, n); if (!N || N > 64) continue;
    const d = Math.hypot(X(m, n) - mx, Y(m, n) - my); if (d < bd) { bd = d; best = [m, n]; } }
  if (best) { SU3SEL = best; $('su3n').value = eN(...best); drawSU3(); }
});
$('su3n').addEventListener('input', drawSU3);

/* ---------- holes as bands ---------- */
function drawBands() {
  const L = r => 40 + 560 * (Math.log(r) - Math.log(0.5)) / (Math.log(4.2) - Math.log(0.5));
  let s = `<line class="ar" x1="40" y1="250" x2="610" y2="250"/>`;
  [0.5, 1, 1.5, 2.5, 3, 3.5].forEach(r => s += `<line class="ar" x1="${L(r)}" y1="246" x2="${L(r)}" y2="254"/><text class="al" x="${L(r) - 8}" y="270">${r === 0.5 ? '½' : r}</text>`);
  s += `<text class="al" x="520" y="290">radius r (log scale)</text>`;
  [[2, 30], [3, 62], [5, 94], [7, 126]].forEach(([p, y]) => {
    s += `<rect x="${L(0.5)}" y="${y}" width="${L(p / 2) - L(0.5)}" height="20" rx="4" fill="${css('--photon-bg')}" stroke="${css('--photon')}"/>`;
    s += `<text class="al" x="${L(0.5) + 8}" y="${y + 14}">hole of ${p}: ½ to ${p === 2 ? 1 : p + '/2'}, length log ${p}</text>`;
  });
  s += `<rect x="${L(0.5)}" y="170" width="${L(1) - L(0.5)}" height="20" rx="4" fill="${css('--photon-bg')}" stroke="${css('--photon')}"/>`;
  s += `<rect x="${L(1)}" y="170" width="${L(3) - L(1)}" height="20" rx="4" fill="${css('--soft')}" stroke="${css('--matter')}"/>`;
  s += `<text class="al" x="${L(0.5) + 4}" y="164">hole of 2</text><text class="al" x="${L(1) + 6}" y="164">hole of 3, dilated by 2</text><text class="al" x="${L(3) + 6}" y="184">= hole of 6</text>`;
  s += `<line x1="${L(0.5)}" y1="20" x2="${L(0.5)}" y2="236" stroke="${css('--hi')}" stroke-dasharray="3 3"/><text class="al" x="${L(0.5) + 4}" y="226" style="fill:${css('--hi')}">every inner horizon: ½</text>`;
  $('bandsvg').innerHTML = s;
  // continued fraction of log 3 / log 2: the products 3^a / 2^b closest to 1
  const x = Math.log(3) / Math.log(2); let a = [], y = x;
  for (let i = 0; i < 9; i++) { const f = Math.floor(y); a.push(f); y = 1 / (y - f); }
  let h1 = 1, h0 = 0, k1 = 0, k0 = 1, rows = ['<tr><th>3^a / 2^b</th><th>value</th><th>|log|</th></tr>'];
  for (const ai of a) { const h = ai * h1 + h0, k = ai * k1 + k0; h0 = h1; h1 = h; k0 = k1; k1 = k; if (k < 2) continue;
    const lg = k * Math.log(3) - h * Math.log(2); rows.push(`<tr><td class="mono">3^${k} / 2^${h}</td><td class="mono">${Math.exp(lg).toFixed(6)}</td><td class="mono">${Math.abs(lg).toExponential(2)}</td></tr>`); }
  $('cftab').innerHTML = rows.join('');
}

/* ---------- arithmetic: tau(p) of Delta, a_p of 11a ---------- */
const NMAX = 401;
const TAU = (() => {   // Delta = q prod (1 - q^n)^24, coefficients by BigInt
  const P = new Array(NMAX).fill(0n); P[0] = 1n;
  for (let n = 1; n < NMAX; n++) for (let r = 0; r < 24; r++) for (let k = NMAX - 1; k >= n; k--) P[k] -= P[k - n];
  const t = new Array(NMAX + 1).fill(0n); for (let m = 1; m <= NMAX; m++) t[m] = P[m - 1]; return t;
})();
const isPrime = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
function a11(p) {   // y^2 + y = x^3 - x^2 - 10x - 20
  if (p === 11) return 1;
  let cnt = 0; for (let x = 0; x < p; x++) { const f = ((x * x % p * x - x * x - 10 * x - 20) % p + 3 * p * p) % p;
    for (let y = 0; y < p; y++) if ((y * y + y) % p === f) cnt++; }
  return p - cnt;
}
function hole(form, p, freeTh) {
  if (form === 'delta') { const q = Math.pow(p, 11), c = Number(TAU[p]) / (2 * Math.pow(p, 5.5)); return {q, lq: 11 * Math.log(p), th: Math.acos(Math.max(-1, Math.min(1, c)))}; }
  if (form === 'e11') { const c = a11(p) / (2 * Math.sqrt(p)); return {q: p, lq: Math.log(p), th: Math.acos(Math.max(-1, Math.min(1, c)))}; }
  return {q: p, lq: Math.log(p), th: freeTh};
}
const shape = h => ({x: h.th / (2 * Math.PI), y: h.lq / (4 * Math.PI)});

/* ---------- with rotation ---------- */
function drawTorus() {
  const form = $('form').value; $('anglelab').style.display = form === 'free' ? '' : 'none';
  let p = Math.max(2, Math.min(400, Math.round(+$('tprime').value))); while (!isPrime(p)) p++; $('tprime').value = p;
  const h = hole(form, p, Math.PI * +$('angle').value), sh = shape(h);
  $('torusout').textContent = `θ/π = ${(h.th / Math.PI).toFixed(4)}   log q = ${h.lq.toFixed(4)}   τ = ${sh.x.toFixed(4)} + ${sh.y.toFixed(4)} i`;
  // log coordinates: x = log(2r) in [0, log q], y = angle
  { const [c, W, H] = canvas('logcv', 0.75), m = 30, sc = Math.min((W - 2 * m) / (h.lq * 1.0), (H - 2 * m) / (2 * Math.PI + 0.6));
    const X = u => m + u * sc, Y = v => H / 2 - v * sc;
    c.clearRect(0, 0, W, H);
    c.strokeStyle = css('--grid'); c.lineWidth = 1; c.beginPath(); c.moveTo(X(0), Y(0)); c.lineTo(X(h.lq), Y(0)); c.stroke();
    c.beginPath(); c.moveTo(X(0), Y(-Math.PI)); c.lineTo(X(0), Y(Math.PI)); c.stroke();
    const a = [h.lq / 2, -h.th];   // log alpha
    c.fillStyle = css('--band'); c.strokeStyle = css('--photon'); c.lineWidth = 1.2; c.beginPath();
    c.moveTo(X(0), Y(-Math.PI)); c.lineTo(X(a[0]), Y(-Math.PI + a[1])); c.lineTo(X(a[0]), Y(Math.PI + a[1])); c.lineTo(X(0), Y(Math.PI)); c.closePath(); c.fill(); c.stroke();
    c.strokeStyle = css('--ink'); c.lineWidth = 1.6; c.beginPath(); c.moveTo(X(0), Y(0)); c.lineTo(X(a[0]), Y(a[1])); c.stroke();
    c.fillStyle = css('--photon'); [[0, 0], [h.lq, 0]].forEach(([u, v]) => { c.beginPath(); c.arc(X(u), Y(v), 5, 0, 7); c.fill(); });
    c.fillStyle = css('--matter'); [[h.lq / 2, h.th], [h.lq / 2, -h.th]].forEach(([u, v]) => { c.beginPath(); c.arc(X(u), Y(v), 5, 0, 7); c.fill(); });
    c.fillStyle = css('--muted'); c.font = '11px sans-serif';
    c.fillText('inner horizon ½', X(0) + 6, Y(0) - 8); c.fillText('outer q/2', X(h.lq) - 54, Y(0) + 14);
    c.fillText('log α', X(a[0] / 2) + 6, Y(a[1] / 2) + 16); c.fillText('2πi', X(0) + 4, Y(Math.PI) + 12);
    c.fillText('matter ±θ', X(h.lq / 2) + 7, Y(h.th) - 4); }
  // the shape in the tau plane
  { const [c, W, H] = canvas('taucv', 0.75), yph = 2 * sh.y, top = Math.max(1.3, 1.15 * yph), m = 30;
    const sc = Math.min((W - 2 * m) / 1.7, (H - 2 * m) / top), X = x => m + (x + 0.25) * sc, Y = y => H - m - y * sc;
    c.clearRect(0, 0, W, H); c.strokeStyle = css('--grid'); c.lineWidth = 1;
    c.beginPath(); c.moveTo(X(-0.25), Y(0)); c.lineTo(X(1.45), Y(0)); c.stroke(); c.beginPath(); c.moveTo(X(0), Y(0)); c.lineTo(X(0), Y(top)); c.stroke();
    c.setLineDash([5, 4]); c.strokeStyle = css('--photon'); c.strokeRect(X(0), Y(yph), sc, yph * sc); c.setLineDash([]);
    c.fillStyle = css('--band'); c.strokeStyle = css('--matter'); c.lineWidth = 1.6; c.beginPath();
    c.moveTo(X(0), Y(0)); c.lineTo(X(1), Y(0)); c.lineTo(X(1 + sh.x), Y(sh.y)); c.lineTo(X(sh.x), Y(sh.y)); c.closePath(); c.fill(); c.stroke();
    c.fillStyle = css('--matter'); c.beginPath(); c.arc(X(sh.x), Y(sh.y), 5, 0, 7); c.fill();
    c.fillStyle = css('--muted'); c.font = '11px sans-serif'; c.fillText('0', X(0) - 10, Y(0) + 12); c.fillText('1', X(1) - 3, Y(0) + 12);
    c.fillText('τ', X(sh.x) + 7, Y(sh.y) - 5); c.fillText('twist θ/2π = ' + sh.x.toFixed(3), X(0) + 4, Y(0) - 6);
    c.fillText('photon: i log q/2π', X(1) + 4, Y(yph) + 12); }
}

/* ---------- the table ---------- */
function reduce(z) {
  let x = z.x, y = z.y;
  for (let i = 0; i < 200; i++) { x -= Math.round(x); const r = x * x + y * y; if (r < 1 - 1e-12) { x = -x / r; y = y / r; } else break; }
  return {x: Math.abs(x), y};
}
const hd = (a, b) => Math.acosh(1 + ((a.x - b.x) ** 2 + (a.y - b.y) ** 2) / (2 * a.y * b.y));
const MATS = []; for (let a = -6; a <= 6; a++) for (let b = -6; b <= 6; b++) for (let c = -6; c <= 6; c++) for (let d = -6; d <= 6; d++) if (a * d - b * c === 1) MATS.push([a, b, c, d]);
function act([a, b, c, d], z) { const den = (c * z.x + d) ** 2 + (c * z.y) ** 2; return {x: ((a * z.x + b) * (c * z.x + d) + a * c * z.y * z.y) / den, y: z.y / den}; }
function tableDist(z0, w0) {
  const z = reduce(z0), w = reduce(w0); let best = {d: hd(z, w), u: w};
  for (const M of MATS) for (const v of [w, {x: -w.x, y: w.y}]) { const u = act(M, v), d = hd(z, u); if (d < best.d) best = {d, u}; }
  return {z, ...best};
}
let PTS = [], SEL = [];
function tablePoints() {
  const pm = Math.max(5, Math.min(400, +$('pmax').value)); PTS = [];
  for (let p = 2; p <= pm; p++) if (isPrime(p)) {
    const h = hole('delta', p); PTS.push({p, f: 'Δ', h, raw: shape(h), z: reduce(shape(h))});
    if ($('show11').checked && p !== 11) { const g = hole('e11', p); PTS.push({p, f: '11a', h: g, raw: shape(g), z: reduce(shape(g))}); }
  }
}
let TV = null;
function drawTable() {
  const [c, W, H] = canvas('tablecv', 0.95), y0 = 0.75, y1 = Math.max(4, ...PTS.map(q => q.z.y)) * 1.15;
  const X = x => 30 + (W - 50) * (x + 0.55) / 1.2, Y = y => H - 26 - (H - 46) * (Math.log(y) - Math.log(y0)) / (Math.log(y1) - Math.log(y0));
  TV = {X, Y};
  c.clearRect(0, 0, W, H);
  // the table 0 <= x <= 1/2, x^2 + y^2 >= 1, and its mirror
  c.fillStyle = css('--photon-bg'); c.beginPath(); c.moveTo(X(0), Y(1)); for (let i = 0; i <= 40; i++) { const x = 0.5 * i / 40; c.lineTo(X(x), Y(Math.sqrt(1 - x * x))); }
  c.lineTo(X(0.5), Y(y1)); c.lineTo(X(0), Y(y1)); c.closePath(); c.fill();
  c.strokeStyle = css('--edge'); c.lineWidth = 1; c.beginPath();
  for (let i = 0; i <= 80; i++) { const x = -0.5 + i / 80, y = Math.sqrt(1 - x * x); i ? c.lineTo(X(x), Y(y)) : c.moveTo(X(x), Y(y)); } c.stroke();
  [-0.5, 0, 0.5].forEach(x => { c.beginPath(); c.moveTo(X(x), Y(Math.sqrt(1 - x * x))); c.lineTo(X(x), Y(y1)); c.stroke(); });
  c.fillStyle = css('--muted'); c.font = '11px sans-serif'; [1, 2, 4, 8, 16].forEach(y => { if (y < y1) c.fillText('y = ' + y, 2, Y(y) + 4); });
  c.fillText('x = 0', X(0) - 14, H - 8); c.fillText('½', X(0.5) - 3, H - 8); c.fillText('−½', X(-0.5) - 6, H - 8);
  if (SEL.length === 2) {
    const r = tableDist(SEL[0].raw, SEL[1].raw); c.strokeStyle = css('--hi'); c.lineWidth = 2; c.beginPath();
    if (Math.abs(r.z.x - r.u.x) < 1e-9) { c.moveTo(X(r.z.x), Y(r.z.y)); c.lineTo(X(r.u.x), Y(r.u.y)); }
    else { const cx = (r.z.x ** 2 + r.z.y ** 2 - r.u.x ** 2 - r.u.y ** 2) / (2 * (r.z.x - r.u.x)), R = Math.hypot(r.z.x - cx, r.z.y);
      const a0 = Math.atan2(r.z.y, r.z.x - cx), a1 = Math.atan2(r.u.y, r.u.x - cx);
      for (let i = 0; i <= 80; i++) { const a = a0 + (a1 - a0) * i / 80, x = cx + R * Math.cos(a), y = R * Math.sin(a); i ? c.lineTo(X(x), Y(y)) : c.moveTo(X(x), Y(y)); } }
    c.stroke();
    const A = SEL[0], B = SEL[1], ch = 1 + (4 * (A.h.th - B.h.th) ** 2 + (A.h.lq - B.h.lq) ** 2) / (2 * A.h.lq * B.h.lq);
    $('tablekv').innerHTML = [['holes', A.f + ' at ' + A.p + ', ' + B.f + ' at ' + B.p], ['table distance', r.d.toFixed(4)],
      ['half-plane distance (cosh_dist_holes)', Math.acosh(ch).toFixed(4)], ['θ/π', (A.h.th / Math.PI).toFixed(4) + ', ' + (B.h.th / Math.PI).toFixed(4)]]
      .map(([k, v]) => '<b>' + k + '</b><span class="mono">' + v + '</span>').join('');
  } else $('tablekv').innerHTML = '<b>select</b><span>click two holes</span>';
  PTS.forEach(q => { const on = SEL.includes(q); c.fillStyle = q.f === 'Δ' ? css('--matter') : css('--photon');
    c.beginPath(); c.arc(X(q.z.x), Y(q.z.y), on ? 6 : 4, 0, 7); c.fill(); if (on) { c.strokeStyle = css('--ink'); c.stroke(); }
    if (q.p < 30 || on) { c.fillStyle = css('--muted'); c.fillText(q.p, X(q.z.x) + 6, Y(q.z.y) + 4); } });
}
$('tablecv').addEventListener('click', e => {
  const r = $('tablecv').getBoundingClientRect(), mx = e.clientX - r.left, my = e.clientY - r.top;
  let best = null, bd = 12; PTS.forEach(q => { const d = Math.hypot(TV.X(q.z.x) - mx, TV.Y(q.z.y) - my); if (d < bd) { bd = d; best = q; } });
  if (!best) return; SEL = SEL.length === 2 ? [best] : SEL.concat([best]); drawTable();
});

/* ---------- statements ---------- */
function filterStatements(L) {
  const rows = ['<tr><th>statement</th><th>what it says</th><th>status</th></tr>'];
  const list = L ? L.map(n => TH[n] || {n, d: '', ax: null, f: ''}) : DATA.thms;
  let mod = '';
  list.forEach(t => {
    if (!L && t.m !== mod) { mod = t.m; rows.push(`<tr><td colspan="3" class="muted" style="padding-top:12px"><a href="../../${esc(t.f)}">${esc(t.m)}</a></td></tr>`); }
    rows.push(`<tr><td><code>${esc(t.n.replace(/^RH\.\w+\./, ''))}</code></td><td>${code(t.d || '')}</td><td>${TH[t.n] ? stat(t) : stat(null)}</td></tr>`);
  });
  $('sttab').innerHTML = rows.join('');
  const ok = DATA.thms.filter(t => t.ax && t.ax.every(a => STD.includes(a))).length;
  $('stnote').innerHTML = (L ? 'Showing the statements of one box. <a href="#statements" id="showall">Show all</a>. ' : '') +
    `${DATA.thms.length} theorems in ${new Set(DATA.thms.map(t => t.m)).size} modules; ${ok} on the standard axioms, read from the axiom outputs.`;
  const sa = $('showall'); if (sa) sa.onclick = e => { e.preventDefault(); filterStatements(null); };
}

['form', 'tprime', 'angle'].forEach(id => $(id).addEventListener('input', drawTorus));
$('beta').addEventListener('input', drawConv);
$('pmax').addEventListener('change', () => { tablePoints(); SEL = []; drawTable(); });
$('show11').addEventListener('change', () => { tablePoints(); SEL = []; drawTable(); });
$('clear').onclick = () => { SEL = []; drawTable(); };
window.addEventListener('resize', () => { drawConv(); drawSU3(); drawTorus(); drawTable(); });
drawFlow(); drawConv(); drawSU3(); drawBands(); drawTorus(); tablePoints();
SEL = PTS.filter(q => q.f === 'Δ' && (q.p === 5 || q.p === 7)); drawTable(); filterStatements(null);
</script>
</body>
</html>
"""


def main():
    css = open(P('scripts', 'towerview.py'), encoding='utf-8').read()
    css = css[css.index('<style>'):css.index('</style>') + len('</style>')]
    thms = theorems()
    blob = json.dumps({'thms': thms}, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/')
    out = P('dag', 'viewer', 'torus.html')
    with open(out, 'w', encoding='utf-8') as f:
        f.write(HTML.replace('__CSS__', css).replace('__NAV__', PAGES_NAV).replace('__DATA__', blob))
    bad = [t['n'] for t in thms if not (t['ax'] is not None and set(t['ax']) <= {'propext', 'Classical.choice', 'Quot.sound'})]
    print(f'torus: {len(thms)} theorems, {len(thms) - len(bad)} on the standard axioms; not: {bad or "none"}; '
          f'wrote dag/viewer/torus.html ({os.path.getsize(out) // 1024} KB)')


if __name__ == '__main__':
    main()
