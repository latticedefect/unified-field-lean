#!/usr/bin/env python3
"""scripts/spherepackingview.py — write dag/viewer/spherepacking.html: the sphere-packing proof in the tree, what it holds and how it joins the rest.

Tom 2026-12-30: "you should make a page in the viewer as well covering the sphere packing and whats in there and how it connects". The proof is Math Inc's
Lean (Viazovska in dimension 8; Cohn, Kumar, Miller, Radchenko and Viazovska in 24), ported into Vendor/Whole/Dec14/LeechLattice/SP. The joins are the
session's of 30 December: HermiteJoin (joins 430, 439, 442) and LeechDesigns (join 460).

Every picture is computed in the page from data read out of the Lean files on every run: the Golay generator `golayLeech` (the 196560 minimal vectors are
built from it in the browser), the port's LP polynomial `f24` and its constant Gegenbauer coefficient, and the port's table of Δ² coefficients. Each picture
carries a check. The frame and the axiom check are scripts/notepage.py; `--axioms` rewrites dag/viewer/spherepacking.axioms.out.
Run from the repo root with /usr/bin/python3 (standard library only)."""
import json, re
import notepage as N
import dec25view
from dec25view import need, src

# Every file of the port opens `namespace SPPort  -- PORT: …`; the shared parser (dec25view.theorems) reads a namespace line only without a trailing
# comment, so it drops the prefix and `#print axioms` would name another constant (the root `LinearProgrammingBound` is OpenAI's). Put it back here.
_theorems = dec25view.theorems


def _theorems_sp(files=None):
    out = _theorems(files)
    for x in out:
        if x['f'].startswith('Vendor/Whole/Dec14/LeechLattice/SP/') and not x['n'].startswith('SPPort.'):
            x['n'] = 'SPPort.' + x['n']
    return out


dec25view.theorems = _theorems_sp

SP, HJ, LD = 'Dec14/LeechLattice/SP/', 'Dec30/HermiteJoin/', 'Dec30/LeechDesigns/'
CITED = [
    (SP + 'CohnElkies/LPBound', ['LinearProgrammingBound']),
    (SP + 'CohnElkies/EqualityCaseVanishing', ['tight_forces_of_sub_re_eq_zero']),
    (SP + 'Dim8/MainTheorem', ['MainTheorem']),
    (SP + 'Dim24/MainTheorem', ['SpherePackingConstant_eq_leech_density']),
    (SP + 'Dim24/Uniqueness/Rigidity/Classify/CE/Rigidity', ['leech_unique_optimal_periodic']),
    (SP + 'Dim24/Uniqueness/BS81/KissingUniqueness', ['kissing_configuration_unique_24_bs81']),
    (SP + 'Dim24/Uniqueness/BS81/LP/Thm13Certificate', ['isDelsarteDual24_f24']),
    (SP + 'Dim24/Uniqueness/BS81/Thm14/Design/FromSharpness', ['design11_of_optimal']),
    ('Dec24/PackingJoins/Viazovska', ['spherePackingConstant_eight']), ('Dec24/PackingJoins/LeechOptimal', ['spherePackingConstant_twentyFour']),
    ('Dec24/PackingJoins/KissingEight', ['kissingNumber_eight']), ('Dec24/PackingJoins/KissingTwentyFour', ['kissingNumber_twentyFour']),
    ('Dec24/PackingJoins/DesignsGegenbauer', ['isDesign_iff_isDesignDelsarte', 'e8_isDesign_iff']),
    (HJ + 'Hermite', ['hermite_eight', 'hermite_twentyFour', 'min_two_iff_leech', 'optimal_centers_lattice']),
    (HJ + 'E8Unique', ['e8_even', 'e8_extremal_iff', 'twin_extremal_four', 'e8_coldest_iff']),
    (HJ + 'Twin', ['twin_gap_four', 'twin_gap_twelve', 'twin_extremal_twelve', 'twinZ_leech_crossing']),
    (HJ + 'Cold', ['leech_coldest_iff']), (HJ + 'Throat', ['leech_throat_cold_iff']),
    (HJ + 'MellinBridge', ['twinZ_e8_eq_E4', 'e8_spectrum', 'twinZ_e8_crossing', 'twinZ_e8_mellin_zeta']),
    ('Nov17/LeechLock', ['leech_identity']),
    (LD + 'IsoTheta', ['exists_isoForm']), (LD + 'Venkov', ['leech_harmonic_eq_zero', 'leech_harmonic_twelve']),
    (LD + 'MinShell', ['minF_eq_leechShortest']), (LD + 'Count', ['re_sum_minF', 're_sum_shell_two']),
    (LD + 'Design', ['kiss_gegenbauerDesign', 'minQ_isDesign_iff']),
    (LD + 'Lehmer', ['isIsoDesign_twelve_iff', 'heckeT_two_eq', 'sub_eq_smul_deltaSq', 'd2_eq_eigen', 'lehmerDeltaSq_iff_eigen', 'd2_eq_coeffDeltaSq',
                     'lehmerDeltaSq_lt_fifty', 'not_isIsoDesign_twelve_lt_fifty']),
    ('Dec29/DimensionVelocity/LehmerDesigns', ['lehmerTau_iff_no_design']),
]

LL = 'Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean'
TAB = 'Vendor/Whole/Dec14/LeechLattice/SP/Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/DeltaHatSqTable.lean'
F24 = 'Vendor/Whole/Dec14/LeechLattice/SP/Dim24/Uniqueness/BS81/LP/F24.lean'
GC = 'Vendor/Whole/Dec14/LeechLattice/SP/Dim24/Uniqueness/BS81/LP/Gegenbauer24/F24Coefficients.lean'


def data():
    """golayLeech (12 rows of 24 bits), the port's table of 1728² [qᵐ] Δ² for m < 50, and the constant Gegenbauer coefficient of f24."""
    g = re.search(r'def golayLeech : Matrix \(Fin 12\) \(Fin 24\) \(ZMod 2\) :=\s*!!\[(.*?)\]', src(LL), re.S).group(1)
    G = [[int(x) for x in r.split(',')] for r in g.split(';')]
    assert len(G) == 12 and all(len(r) == 24 and set(r) <= {0, 1} for r in G)
    t = re.search(r'def deltaHatSqCoeffsZ_table : List ℤ :=[^\n]*\n\s*\[(.*?)\]', src(TAB), re.S).group(1)
    T = [x.strip() for x in t.split(',')]
    assert len(T) == 50 and all(re.fullmatch(r'-?\d+', x) for x in T)
    a = re.search(r'\|\s*0\s*=>\s*(\d+)\s*/\s*(\d+)', src(GC)).group(1, 2)
    return {'G': G, 'T': T, 'a0': [int(a[0]), int(a[1])]}


BODY = N.STORY + r'''
<style>.story sup{line-height:0} .ok-k{font-variant-numeric:tabular-nums}</style>
<section class="story" id="port">
  <h2>The proof that is in the tree</h2>
  <p>How densely can equal balls fill space? In three dimensions the answer is the greengrocer’s stack of oranges, Kepler’s guess of 1611, proved by Hales in 1998. In eight dimensions Maryna Viazovska proved in 2016 that the balls centred on the lattice E₈ are the densest, and within a week Cohn, Kumar, Miller, Radchenko and Viazovska proved the same for the Leech lattice in 24. Math Inc’s Lean proof of both theorems is ported into the tree, in <span class="mono">Vendor/Whole/Dec14/LeechLattice/SP</span>, and it compiles on our pin.</p>
  <p>Its shape is the one Cohn and Elkies found in 2003. A function on space whose values are at most 0 outside a ball of radius r, and whose Fourier transform is at least 0 everywhere, bounds the density of every packing with balls of radius r/2 ({{LinearProgrammingBound}}). The difficulty is to find a function for which the bound is reached. Viazovska built hers out of modular forms: Eisenstein series, Δ, and the theta functions of Jacobi. With that function the bound in dimension 8 is the density of E₈ ({{MainTheorem}}, {{spherePackingConstant_eight}}), and with its cousin in dimension 24 it is the density of Leech ({{SpherePackingConstant_eq_leech_density}}, {{spherePackingConstant_twentyFour}}).</p>
  <p>The port holds more than the two numbers. When the bound is reached, the function must vanish on every difference of two centres, and its transform must vanish on the dual lattice ({{tight_forces_of_sub_re_eq_zero}}, in every dimension). In dimension 24 that equality case, together with the theorem of Bannai and Sloane that the 196560 neighbours of a ball form one configuration only ({{kissing_configuration_unique_24_bs81}}), makes every periodic packing of the best density a scaled copy of Leech ({{leech_unique_optimal_periodic}}). The kissing numbers come with it: 240 in dimension 8 and 196560 in 24 ({{kissingNumber_eight}}, {{kissingNumber_twentyFour}}).</p>
  <p class="not"><b>Whose work.</b> The theorems are Viazovska’s, Cohn–Kumar–Miller–Radchenko–Viazovska’s, Cohn–Elkies’s and Bannai–Sloane’s; the Lean of the port is Math Inc’s. What this page adds is the joins: the places where the port meets the rest of the tree, each a theorem of 30 December 2026 compiled against both.</p>
</section>

<section class="story" id="sharp">
  <h2>Why 196560 is exact</h2>
  <p>The kissing number in 24 dimensions has a proof in one polynomial. Put the neighbours of a ball on the unit sphere. Two of them are at least 60° apart, so their inner product t is at most ½. Take</p>
  <p style="text-align:center" class="mono">f(t) = (t + 1)(t + ½)²(t + ¼)² t² (t − ¼)²(t − ½),</p>
  <p>the port’s <span class="mono">f24</span>. It is at most 0 on the interval from −1 to ½, and written in the Gegenbauer polynomials of the 23-sphere it has no negative coefficient ({{isDelsarteDual24_f24}}). Delsarte’s argument then bounds the number of points by f(1) divided by the constant coefficient a₀. Here f(1) = 2025/1024 and a₀ = 15/1490944, and the quotient is exactly 196560.</p>
  <p>Since the bound is reached, every inequality in the argument is an equality. Every inner product between two neighbours is a root of f: −1, −½, −¼, 0, ¼ or ½. And the Gegenbauer sums of the configuration vanish in degrees 1 to 10, which makes it a spherical 11-design in the port’s sense ({{design11_of_optimal}}). The picture builds the 196560 minimal vectors of Leech from the Golay code, as the tree’s Lean defines them, and counts the inner products with one of them. Choose another: the counts do not change.</p>
</section>
<div class="fig"><div class="controls"><button class="btn sm" id="ynew">another vector</button> <span class="muted" id="ysay"></span></div><div class="two"><div class="chart"><h4>The polynomial f on the inner products that can occur</h4><div class="cap">On a fourth-root scale, so that the double roots show: f ≤ 0 from −1 to ½, and its roots are marked</div><div id="c-lp"></div></div><div class="chart"><h4>The inner products with one minimal vector</h4><div class="cap">t = ⟨x, y⟩/32 over the other 196559, in the tree’s integer model √8 Λ</div><div id="c-ip"></div></div></div><div class="kv" id="lpkv" style="max-width:520px;margin-top:10px"></div></div>

<section class="story" id="lattice">
  <h2>Lattices fall out</h2>
  <p>The density theorems are about all packings. Read for lattices, they say something sharp about the shortest vector. Every lattice in ℝ⁸ with one point to each unit of volume has a nonzero vector of squared length at most 2, and every such lattice in ℝ²⁴ one of squared length at most 4 ({{hermite_eight}}, {{hermite_twentyFour}}). These are the Hermite constants γ₈ = 2 and γ₂₄ = 4.</p>
  <p>The bound is reached only once in each dimension. In ℝ²⁴ a lattice of covolume 1 with no vector shorter than 2 is Leech, up to isometry ({{min_two_iff_leech}}), from the port’s uniqueness. In ℝ⁸ the port has no uniqueness theorem, and the join supplies one: at the optimum Viazovska’s function vanishes on every lattice vector, and past √2 it vanishes only at even squared lengths, so the lattice is even ({{e8_even}}); Mordell’s theorem on even unimodular lattices in rank 8 then makes it E₈ ({{e8_extremal_iff}}).</p>
  <p>Nobody asked for a lattice. The centres of a periodic packing at the best density in 24 dimensions are a moved, turned and scaled copy of Leech ({{optimal_centers_lattice}}).</p>
</section>

<section class="story" id="temp">
  <h2>A temperature</h2>
  <p>A lattice L gives a partition function. Put a state at every vector x with energy ½‖x‖², weight it by e<sup>−πβ‖x‖²</sup> and sum: Ẑ<sub>L</sub>(β). This is the spinless partition function of the twin bootstrap problem at c = rank/2, read with L as the lattice of charges, and for an even unimodular lattice it obeys the crossing law Ẑ(1/β) = β<sup>c</sup> Ẑ(β), the theta function’s inversion. (The reading fixes the lattice, not one theory: theories with isometric charge lattices share Ẑ.) The lowest excited state sits at Δ = ½ min ‖x‖². Ask how high it can be. The density bounds answer: Δ ≤ 1 at c = 4 and Δ ≤ 2 at c = 12 ({{twin_gap_four}}, {{twin_gap_twelve}}), and only E₈ and Leech reach the bound ({{twin_extremal_four}}, {{twin_extremal_twelve}}).</p>
  <p>The same sum says which lattice is coldest. At low temperature, large β, Ẑ<sub>L</sub> − 1 is ruled by the shortest vectors. Every lattice of covolume 1 in ℝ²⁴ other than Leech has, from some β on, a larger sum than Leech, and Leech is the only lattice of which that cannot be said ({{leech_coldest_iff}}); E₈ in ℝ⁸ the same ({{e8_coldest_iff}}). The tree’s throat, the Gaussian sum with the dilation e<sup>2a</sup> + e<sup>2b</sup>, is this same Ẑ, so at large dilation the Leech throat lies below every other ({{leech_throat_cold_iff}}).</p>
  <p>Below, β<sup>c/2</sup> Ẑ(β) for E₈ (c = 4) and Leech (c = 12): the crossing law makes each curve symmetric about β = 1 ({{twinZ_e8_crossing}}, {{twinZ_leech_crossing}}). On the right, Ẑ − 1 at low temperature for Leech and for E₈³, the rank-24 lattice with roots: Leech lies below.</p>
</section>
<div class="fig two"><div class="chart"><h4>β<sup>c/2</sup> Ẑ(β), symmetric under β ↦ 1/β</h4><div class="cap">Blue: E₈, c = 4. Orange: Leech, c = 12. Logarithmic in both axes</div><div id="c-twin"></div></div><div class="chart"><h4>Ẑ(β) − 1 at low temperature</h4><div class="cap">Orange: Leech, first term 196560 e<sup>−4πβ</sup>. Grey: E₈³, first term 720 e<sup>−2πβ</sup>. Logarithmic in Ẑ − 1</div><div id="c-cold"></div></div></div>

<section class="story" id="rung">
  <h2>Rung 8</h2>
  <p>For E₈ the partition function is a single known modular form: Ẑ<sub>E₈</sub>(β) = E₄(iβ) ({{twinZ_e8_eq_E4}}), so the extremal theory at c = 4 has exactly 240 σ₃(n) states at Δ = n ({{e8_spectrum}}). Through the tree’s Mellin bridge of November (<span class="mono">RH.E8Absorption</span>), its Mellin transform in the inverse temperature is the ladder’s rung 8:</p>
  <p style="text-align:center">∫₀<sup>∞</sup> (Ẑ<sub>E₈</sub>(β) − 1) β<sup>w−1</sup> dβ = π<sup>−w</sup> Γ(w) · 240 · 2<sup>−w</sup> ζ(w) ζ(w − 3) for Re w &gt; 4 ({{twinZ_e8_mellin_zeta}}).</p>
  <p>The temperature of the theory and the ladder’s variable are Mellin partners, and the two zetas are the σ₃ of the degeneracies. For Leech the tree had the corresponding identity of L-functions already: ζ(s) ζ(s − 11) = L(Δ, s) + (691/65520) Z<sub>Leech</sub>(s) ({{leech_identity}}).</p>
  <p class="not"><b>What this is not.</b> No theorem relates this β to a Hawking temperature κ/2π. Rung 8 is both the line Re w = 2 of this Mellin variable and the Kerr hole of mass 8/4 on the ladder, because both are defined as D/4.</p>
</section>

<section class="story" id="designs">
  <h2>Designs</h2>
  <p>A finite set on a sphere is a t-design if the average of every polynomial of degree at most t over the set equals its average over the sphere. The 240 roots of E₈ are a 7-design and no better ({{e8_isDesign_iff}}). The 196560 minimal vectors of Leech are an 11-design and not a 12-design, in the tree’s moment form ({{minQ_isDesign_iff}}): the 11 comes from Bannai–Sloane’s vanishing Gegenbauer sums ({{kiss_gegenbauerDesign}}) through Delsarte’s equivalence ({{isDesign_iff_isDesignDelsarte}}), and the 12 fails because one sum does not vanish.</p>
  <p>That sum can be computed. Take a = (1, i, 0, …, 0). Its square is 0, so ℓ<sub>a</sub>(x) = x₀ + i x₁ raised to any power k is harmonic. Summed over the minimal vectors of √8 Λ, (x₀ + i x₁)<sup>k</sup> is 0 for k ≤ 11, and for k = 12 its real part is −9909043200, which is −37800 on Λ itself ({{re_sum_minF}}, {{re_sum_shell_two}}). The picture computes these sums for every k up to 16 and for any two coordinates you choose. The value at 12 is the same for every pair.</p>
  <p>Every shell of Leech behaves the same way. For an even unimodular lattice the theta series weighted by ℓ<sub>a</sub><sup>k</sup> is a modular form of weight n/2 + k ({{exists_isoForm}}). Leech has no vector of squared length 2, so for Leech that form vanishes to order 2 at the cusp. In degrees 1 to 11, and in 13, 14 and 15, there is no such form, and every shell sum vanishes ({{leech_harmonic_eq_zero}}). In degree 12 the only such form is Δ², so the sums over the shell S<sub>m</sub> are a single constant times d₂(m), the coefficient of q<sup>m</sup> in Δ² = q² − 48q³ + 1080q⁴ − … ({{leech_harmonic_twelve}}).</p>
</section>
<div class="fig"><div class="controls"><button class="btn sm" id="pnew">another pair of coordinates</button> <span class="muted" id="psay"></span></div><div class="two"><div class="chart"><h4>Σ (x<sub>i</sub> + i x<sub>j</sub>)<sup>k</sup> over the 196560 minimal vectors</h4><div class="cap">Real part, on a logarithmic scale; a grey tick is exactly 0. Orange: degree 12</div><div id="c-shell"></div></div><div class="card"><div class="kv" id="pkv"></div></div></div></div>

<section class="story" id="delta">
  <h2>Δ² and Lehmer’s question</h2>
  <p>So a shell S<sub>m</sub> of Leech kills every harmonic weight ℓ<sub>a</sub><sup>12</sup> exactly when d₂(m) = 0 ({{isIsoDesign_twelve_iff}}). This is the rank-24 form of a statement the tree has at rank 8: a shell of E₈ is an 8-design exactly when Ramanujan’s τ(n) = 0 ({{lehmerTau_iff_no_design}}), so Lehmer’s conjecture, τ(n) ≠ 0, says that no shell of E₈ is an 8-design. In both ranks the cusp form that measures the failure of the design is the one the lattice is forced into by its lack of short vectors: Δ at weight 4 + 8, Δ² at weight 12 + 12.</p>
  <p>At weight 24 the cusp forms make a space of dimension 2, spanned by two Hecke eigenforms f₊ and f₋ with a(2) = 540 ± 12√144169. The tree had them, characterised by the Hecke relation at 2; the join shows that each is an eigenform of the tree’s Hecke operator at 2 ({{heckeT_two_eq}}), and that their difference is a multiple of Δ²: f₊ − f₋ = 24√144169 · Δ² ({{sub_eq_smul_deltaSq}}, {{d2_eq_eigen}}). So a Leech shell is a 12-design exactly where the two eigenforms have the same coefficient, and the Lehmer-type statement for Δ², d₂(m) ≠ 0 for m ≥ 2, says that the two conjugate eigenforms of weight 24 share no coefficient past q ({{lehmerDeltaSq_iff_eigen}}).</p>
  <p>For m below 50 it is proved. Mathlib’s Δ is identified with the port’s coefficient sequence, so d₂(m) is the port’s coefficient of Δ² ({{d2_eq_coeffDeltaSq}}), and the port’s table, checked by the Lean kernel, has no zero from m = 2 to 49 ({{lehmerDeltaSq_lt_fifty}}). No shell S₂, …, S₄₉ of Leech is a 12-design ({{not_isIsoDesign_twelve_lt_fifty}}). The picture draws both eigenforms’ coefficients, divided by m<sup>11.5</sup>; the gap between them at m is 24√144169 |d₂(m)|/m<sup>11.5</sup>, and it never closes.</p>
</section>
<div class="fig"><div class="chart"><h4>The coefficients of the two eigenforms of weight 24, a(m)/m<sup>11.5</sup></h4><div class="cap">Blue: f₊. Orange: f₋. The grey bar between them is the coefficient of Δ². Shaded: m &lt; 50, where d₂(m) ≠ 0 is a theorem; beyond, computed here</div><div id="c-eigen"></div></div><div class="kv" id="ekv" style="max-width:640px;margin-top:10px"></div></div>

<section id="open-s">
  <h2>What is proved, and what is not</h2>
  <p class="not"><b>Proved</b>, in Lean, on the three standard axioms: every statement above that carries a theorem’s name, with the hypotheses of its file.</p>
  <ul class="open">
    <li><b>Lehmer for Δ²</b> past m = 49 is a named statement, <span class="mono">LehmerDeltaSq</span>, not a theorem.</li>
    <li><b>Isotropic and harmonic.</b> The shell statements are proved for the weights ℓ<sub>a</sub><sup>k</sup> with a isotropic. That these span the harmonic polynomials of degree k is classical but not in the tree, so for shells other than the minimal one the moment form of a design is not derived.</li>
    <li><b>Hecke at every prime.</b> f₊ and f₋ are eigenforms of T₂. That they are eigenforms of every T<sub>p</sub> needs T<sub>p</sub> T₂ = T₂ T<sub>p</sub>, which the tree does not prove; so the reading “a₊(p) = a₋(p) exactly when T<sub>p</sub> is scalar on the cusp forms of weight 24” is not stated.</li>
    <li><b>The Leech Mellin bridge</b>, the analogue of rung 8 for c = 12 in the temperature, is not built; the tree has the identity of L-functions instead.</li>
    <li><b>What the packing theorems cannot do.</b> The Cohn–Elkies bound is a ceiling on gaps: its dual says a light state must exist. Its tools are abelian, and U(1) passes every test it can pose, so it gives no input to the Yang–Mills mass gap.</li>
  </ul>
  <details class="card"><summary>The theorems on this page</summary><p class="note">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer. The words are the ones in the Lean files.</p><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + r'''
// the sphere-packing proof and its joins (scripts/spherepackingview.py)
const SPD = __DATA__;
const pop = w => { let c = 0; while (w){ c += w & 1; w >>>= 1; } return c; };
// ---------- the Golay code from golayLeech, and the 196560 minimal vectors of √8 Λ as RH.LeechLattice defines them ----------
const ROWS = SPD.G.map(r => r.reduce((m, b, i) => m | (b << i), 0)), CODE = [0]; ROWS.forEach(r => { const n = CODE.length; for (let i = 0; i < n; i++) CODE.push(CODE[i] ^ r); });
const NV = 196560, MVX = new Int8Array(NV * 24); let nv = 0;
for (let k = 0; k < 24; k++) for (const c of CODE){ const o = nv * 24; for (let i = 0; i < 24; i++){ const b = c >> i & 1; MVX[o + i] = i === k ? (b ? 3 : -3) : (b ? -1 : 1); } nv++; }   // oddVec
for (let i = 0; i < 24; i++) for (let j = i + 1; j < 24; j++) for (const si of [4, -4]) for (const sj of [4, -4]){ const o = nv * 24; MVX[o + i] = si; MVX[o + j] = sj; nv++; }   // fourVec
const OCT = CODE.filter(c => pop(c) === 8);
for (const c of OCT){ const P = []; for (let i = 0; i < 24; i++) if (c >> i & 1) P.push(i); for (let s = 0; s < 256; s++){ if (pop(s) % 2) continue; const o = nv * 24; P.forEach((i, k) => MVX[o + i] = s >> k & 1 ? -2 : 2); nv++; } }   // octVec
const dot = (a, b) => { let s = 0; for (let i = 0; i < 24; i++) s += MVX[a * 24 + i] * MVX[b * 24 + i]; return s; };

// ---------- the LP polynomial and the inner products ----------
const f24 = t => (t + 1) * (t + .5) ** 2 * (t + .25) ** 2 * t * t * (t - .25) ** 2 * (t - .5), ROOTS = [-1, -.5, -.25, 0, .25, .5];
const a0num = (() => { const n = 20000, h = 2 / n, w = t => (1 - t * t) ** 10.5; let A = 0, B = 0; for (let i = 0; i <= n; i++){ const t = -1 + i * h, c = i === 0 || i === n ? 1 : i % 2 ? 4 : 2; A += c * f24(t) * w(t); B += c * w(t); } return A / B; })();
let yi = 0;
function drawLP(){ const W = 460, H = 300, x0 = -1, x1 = .56, r4 = v => Math.sign(v) * Math.abs(v) ** .25, pts = []; for (let i = 0; i <= 600; i++){ const t = x0 + i * (x1 - x0) / 600; pts.push([t, r4(f24(t))]); }
  const lo = Math.min(...pts.map(p => p[1])) * 1.08, hi = Math.max(...pts.map(p => p[1])) * 1.08, Xs = t => 46 + (t - x0) / (x1 - x0) * (W - 62), Ys = v => 20 + (hi - v) / (hi - lo) * (H - 56);
  let s = `<g class="ax"><line x1="46" x2="${W - 16}" y1="${Ys(0)}" y2="${Ys(0)}"/><line x1="${Xs(.5)}" x2="${Xs(.5)}" y1="16" y2="${H - 36}" stroke-dasharray="4 4"/></g>` + [-1, -.5, 0, .5].map(t => txt(Xs(t), H - 16, num(t), 'text-anchor="middle"')).join('') + txt(Xs(.5) - 6, 30, 't = ½', 'text-anchor="end"') + `<path d="${line(pts, Xs, Ys)}" fill="none" stroke="var(--s1)" stroke-width="2.2"/>` + ROOTS.map(t => `<circle cx="${Xs(t)}" cy="${Ys(0)}" r="5" fill="var(--s2)" data-tip="root t = ${num(t)}"/>`).join('');
  svg('c-lp', W, H, 'the polynomial f24 on the interval from −1 to one half', s);
  const cnt = {}; for (let b = 0; b < NV; b++) if (b !== yi){ const t = dot(b, yi) / 32; cnt[t] = (cnt[t] || 0) + 1; } const ks = Object.keys(cnt).map(Number).sort((a, b) => a - b), mx = Math.max(...Object.values(cnt)), Xb = t => 50 + (t + 1) / 1.5 * (W - 90), Yb = n => H - 40 - Math.log10(n + 1) / Math.log10(mx + 1) * (H - 76);
  let q = `<g class="ax"><line x1="34" x2="${W - 16}" y1="${Yb(0)}" y2="${Yb(0)}"/></g>` + ks.map(t => `<rect x="${Xb(t) - 16}" y="${Yb(cnt[t])}" width="32" height="${Yb(0) - Yb(cnt[t])}" rx="3" fill="var(--s1)" data-tip="t = ${num(t)}: ${cnt[t]}"/>` + txt(Xb(t), Yb(cnt[t]) - 6, cnt[t].toLocaleString('en-US'), 'text-anchor="middle"') + txt(Xb(t), H - 16, num(t), 'text-anchor="middle"')).join('');
  svg('c-ip', W, H, 'the inner products of the minimal vectors with one of them', q);
  $('ysay').textContent = `y = (${Array.from(MVX.slice(yi * 24, yi * 24 + 24)).join(', ')})`;
  kv('lpkv', [['minimal vectors built', nv.toLocaleString('en-US')], ['f(1)', '2025/1024'], ['a₀ from the Lean', `${SPD.a0[0]}/${SPD.a0[1]}`], ['a₀ by quadrature here', a0num.toExponential(10)], ['f(1)/a₀', (2025 * SPD.a0[1] / (1024 * SPD.a0[0])).toLocaleString('en-US')]]);
  const want = {'-1': 1, '-0.5': 4600, '-0.25': 47104, '0': 93150, '0.25': 47104, '0.5': 4600};
  $('c-ip').dataset.ok = nv === NV && ks.length === 6 && ks.every(t => want[String(t)] === cnt[t]) && ks.every(t => ROOTS.includes(t));
  $('c-lp').dataset.ok = 2025 * SPD.a0[1] === 196560 * 1024 * SPD.a0[0] && Math.abs(a0num / (SPD.a0[0] / SPD.a0[1]) - 1) < 1e-7 && ROOTS.every(t => Math.abs(f24(t)) < 1e-15) && [...Array(200)].every((_, i) => f24(-1 + 1.5 * i / 199) <= 1e-18) && Math.abs(f24(1) - 2025 / 1024) < 1e-12; }
$('ynew').onclick = () => { yi = Math.floor(Math.random() * NV); drawLP(); };

// ---------- the q-series: σ, E₄, E₆, Δ, the Leech theta, Δ², the two eigenforms; exact, in BigInt ----------
const NN = 61, sig = k => { const s = Array(NN).fill(0n); for (let d = 1; d < NN; d++) for (let m = d; m < NN; m += d) s[m] += BigInt(d) ** BigInt(k); return s; }, S3 = sig(3), S5 = sig(5), S11 = sig(11);
const E4 = S3.map((x, n) => n ? 240n * x : 1n), E6 = S5.map((x, n) => n ? -504n * x : 1n), mulS = (a, b) => { const r = Array(NN).fill(0n); for (let i = 0; i < NN; i++) if (a[i]) for (let j = 0; i + j < NN; j++) r[i + j] += a[i] * b[j]; return r; };
const PR = Array(NN).fill(0n); PR[0] = 1n; for (let n = 1; n < NN; n++) for (let r = 0; r < 24; r++) for (let i = NN - 1; i >= n; i--) PR[i] -= PR[i - n];
const TAU = Array(NN).fill(0n); for (let i = 0; i + 1 < NN; i++) TAU[i + 1] = PR[i];
const E43 = mulS(mulS(E4, E4), E4), E62 = mulS(E6, E6), LEECH = S11.map((x, n) => n ? 65520n * (x - TAU[n]) / 691n : 1n), LEECHok = S11.every((x, n) => !n || (65520n * (x - TAU[n])) % 691n === 0n);
const D2 = mulS(TAU, TAU), G1 = mulS(TAU, E43), G2 = mulS(TAU, E62), R144 = Math.sqrt(144169), SP = 540 + 12 * R144, SM = 540 - 12 * R144;
const coefA = (s, m) => ((1032 + s) * Number(G1[m]) + (696 - s) * Number(G2[m])) / 1728;

// ---------- the partition functions ----------
const E8C = E4.map(Number), LC = LEECH.map(Number), E83 = E43.map(Number), Z = (C, b) => C.reduce((s, c, n) => s + c * Math.exp(-2 * Math.PI * n * b), 0);
function drawTwin(){ const W = 460, H = 320, L = Math.log10, bl = .25, bh = 4, Xs = b => 44 + (L(b) - L(bl)) / (L(bh) - L(bl)) * (W - 60), F = (C, c, b) => b ** (c / 2) * Z(C, b), top = 4.2, Ys = v => H - 36 - L(v) / top * (H - 60);
  const curve = (C, c) => { const p = []; for (let i = 0; i <= 200; i++){ const b = bl * (bh / bl) ** (i / 200); p.push([b, F(C, c, b)]); } return p; };
  let s = '<g class="ax">' + [1, 10, 100, 1000, 10000].map(v => `<line x1="44" x2="${W - 16}" y1="${Ys(v)}" y2="${Ys(v)}"/><text x="38" y="${Ys(v) + 4}" text-anchor="end">${v >= 1000 ? '10' + (v === 1000 ? '³' : '⁴') : v}</text>`).join('') + `<line x1="${Xs(1)}" x2="${Xs(1)}" y1="16" y2="${H - 36}" stroke-dasharray="4 4"/></g>` + [.25, .5, 1, 2, 4].map(b => txt(Xs(b), H - 16, num(b), 'text-anchor="middle"')).join('') + txt(W - 8, H - 32, 'β', 'text-anchor="end"');
  s += `<path d="${line(curve(E8C, 4), Xs, v => Ys(Math.min(v, 10 ** top)))}" fill="none" stroke="var(--s1)" stroke-width="2.2"/><path d="${line(curve(LC, 12), Xs, v => Ys(Math.min(v, 10 ** top)))}" fill="none" stroke="var(--s2)" stroke-width="2.2"/>`;
  svg('c-twin', W, H, 'beta to the c over 2 times the partition function, for E8 and Leech', s);
  const bs = [.3, .5, .8, 1.3, 2.2, 3.5]; $('c-twin').dataset.ok = bs.every(b => Math.abs(F(E8C, 4, b) / F(E8C, 4, 1 / b) - 1) < 1e-10 && Math.abs(F(LC, 12, b) / F(LC, 12, 1 / b) - 1) < 1e-10) && LEECHok && LEECH[1] === 0n && LEECH[2] === 196560n && LEECH[3] === 16773120n && NV === Number(LEECH[2]) && E4[1] === 240n;
  const V = 460, cl = .5, ch = 3, Xc = b => 44 + (b - cl) / (ch - cl) * (V - 60), lo = -13, hi = 4, Yc = v => 20 + (hi - L(v)) / (hi - lo) * (H - 56), cc = C => { const p = []; for (let i = 0; i <= 200; i++){ const b = cl + (ch - cl) * i / 200; p.push([b, Z(C, b) - 1]); } return p; };
  let q = '<g class="ax">' + [4, 0, -4, -8, -12].map(e => `<line x1="44" x2="${V - 16}" y1="${Yc(10 ** e)}" y2="${Yc(10 ** e)}"/><text x="38" y="${Yc(10 ** e) + 4}" text-anchor="end">10${e < 0 ? '⁻' : ''}${String(Math.abs(e)).split('').map(d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join('')}</text>`).join('') + '</g>' + [.5, 1, 1.5, 2, 2.5, 3].map(b => txt(Xc(b), H - 16, num(b), 'text-anchor="middle"')).join('') + txt(V - 8, H - 32, 'β', 'text-anchor="end"');
  q += `<path d="${line(cc(E83), Xc, Yc)}" fill="none" stroke="var(--muted)" stroke-width="2.2"/><path d="${line(cc(LC), Xc, Yc)}" fill="none" stroke="var(--s2)" stroke-width="2.2"/>`;
  svg('c-cold', V, H, 'the partition function minus one for Leech and for three copies of E8', q);
  $('c-cold').dataset.ok = [1, 1.5, 2, 3].every(b => Z(LC, b) < Z(E83, b)) && E43[1] === 720n && E43.every((e, n) => e - 720n * TAU[n] === LEECH[n]); }

// ---------- the isotropic sums on the minimal shell ----------
let pi = 0, pj = 1;
function drawShell(){ const cnt = new Map(); for (let b = 0; b < NV; b++){ const key = MVX[b * 24 + pi] * 16 + MVX[b * 24 + pj]; cnt.set(key, (cnt.get(key) || 0) + 1); }
  const sums = []; for (let k = 1; k <= 16; k++){ let re = 0n, im = 0n; for (const [key, n] of cnt){ const a = BigInt(Math.round(key / 16)), b = BigInt(key - Math.round(key / 16) * 16); let zr = 1n, zi = 0n; for (let e = 0; e < k; e++){ [zr, zi] = [zr * a - zi * b, zr * b + zi * a]; } re += BigInt(n) * zr; im += BigInt(n) * zi; } sums.push([re, im]); }
  const W = 460, H = 300, top = 16, Xs = k => 40 + (k - .5) / 16 * (W - 56), Ys = v => H - 36 - v / top * (H - 60);
  let s = '<g class="ax">' + [0, 4, 8, 12, 16].map(e => `<line x1="40" x2="${W - 16}" y1="${Ys(e)}" y2="${Ys(e)}"/><text x="34" y="${Ys(e) + 4}" text-anchor="end">10${String(e).split('').map(d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join('')}</text>`).join('') + '</g>';
  sums.forEach(([re], i) => { const k = i + 1, v = re === 0n ? 0 : Math.log10(Math.abs(Number(re))); s += re === 0n ? `<rect x="${Xs(k) - 9}" y="${Ys(0) - 2}" width="18" height="3" fill="var(--muted)" data-tip="k = ${k}: 0"/>` : `<rect x="${Xs(k) - 9}" y="${Ys(v)}" width="18" height="${Ys(0) - Ys(v)}" rx="2" fill="var(${k === 12 ? '--s2' : '--s1'})" data-tip="k = ${k}: ${re.toLocaleString('en-US')}"/>`; s += txt(Xs(k), H - 16, k, 'text-anchor="middle"'); });
  svg('c-shell', W, H, 'the isotropic power sums over the minimal vectors, degree 1 to 16', s);
  const r12 = sums[11][0]; $('psay').textContent = `coordinates ${pi} and ${pj}`;
  kv('pkv', [['degree 12, √8 Λ', r12.toLocaleString('en-US')], ['degree 12, Λ (÷ 8⁶)', (Number(r12) / 262144).toLocaleString('en-US')], ['degree 16, √8 Λ', sums[15][0].toLocaleString('en-US')], ['degrees 1–11, 13–15', sums.every(([re, im], i) => (i === 11 || i === 15) || (re === 0n && im === 0n)) ? 'all exactly 0' : 'not all 0']]);
  $('c-shell').dataset.ok = sums.every(([re, im], i) => (i === 11 || i === 15) || (re === 0n && im === 0n)) && r12 === -9909043200n && sums[11][1] === 0n && sums[15][0] !== 0n; }
$('pnew').onclick = () => { pi = Math.floor(Math.random() * 24); do pj = Math.floor(Math.random() * 24); while (pj === pi); drawShell(); };

// ---------- the two eigenforms and Δ² ----------
function drawEigen(){ const M = 60, W = 940, H = 340, Xs = m => 46 + (m - .5) / M * (W - 62), nrm = m => m ** 11.5, top = Math.ceil(Math.max(...[...Array(M)].map((_, i) => Math.max(Math.abs(coefA(SP, i + 1)), Math.abs(coefA(SM, i + 1))) / nrm(i + 1))) * 1.15), Ys = v => H / 2 - 8 - v / top * (H / 2 - 30);
  let s = `<rect x="${Xs(.5)}" y="16" width="${Xs(49.5) - Xs(.5)}" height="${H - 52}" fill="var(--s1)" fill-opacity=".05"/><g class="ax">` + [-top, -top / 2, 0, top / 2, top].map(v => `<line x1="46" x2="${W - 16}" y1="${Ys(v)}" y2="${Ys(v)}"/><text x="40" y="${Ys(v) + 4}" text-anchor="end">${num(v)}</text>`).join('') + '</g>' + [1, 10, 20, 30, 40, 50, 60].map(m => txt(Xs(m), H - 16, m, 'text-anchor="middle"')).join('');
  for (let m = 1; m <= M; m++){ const p = coefA(SP, m) / nrm(m), q = coefA(SM, m) / nrm(m), c = (v) => Math.max(-top, Math.min(top, v)); s += `<line x1="${Xs(m)}" x2="${Xs(m)}" y1="${Ys(c(p))}" y2="${Ys(c(q))}" stroke="var(--muted)" stroke-opacity=".55" stroke-width="3"/><circle cx="${Xs(m)}" cy="${Ys(c(p))}" r="3.6" fill="var(--s1)" data-tip="m = ${m}: a₊/m^11.5 = ${num(p, 3)}"/><circle cx="${Xs(m)}" cy="${Ys(c(q))}" r="3.6" fill="var(--s2)" data-tip="m = ${m}: a₋/m^11.5 = ${num(q, 3)}; d₂(${m}) = ${D2[m].toLocaleString('en-US')}"/>`; }
  svg('c-eigen', W, H, 'the coefficients of the two eigenforms of weight 24, normalised', s);
  const T = SPD.T.map(BigInt), tabOk = T.every((t, m) => t === 1728n * 1728n * D2[m]) && T.every((t, m) => m < 2 || t !== 0n), noZero = D2.every((d, m) => m < 2 || d !== 0n);
  kv('ekv', [['a(2) of f₊, f₋', `540 ± 12√144169 = ${num(SP, 3)}, ${num(SM, 3)}`], ['d₂(2), d₂(3), d₂(4)', `${D2[2]}, ${D2[3]}, ${D2[4]}`], ['1728² d₂(m) against the port’s table, m < 50', tabOk ? 'all 50 agree' : 'disagree'], [`d₂(m) ≠ 0 for 2 ≤ m ≤ ${NN - 1}`, noZero ? 'yes (m ≥ 50 computed here, not a theorem)' : 'no']]);
  $('c-eigen').dataset.ok = tabOk && D2[2] === 1n && D2[3] === -48n && D2[4] === 1080n && G1.every((g, m) => g - G2[m] === 1728n * D2[m]) && G1[1] === 1n && G2[1] === 1n && 1032n * G1[4] + 696n * G2[4] === 1728n * 12080128n && 1032n * G1[2] + 696n * G2[2] === 0n && Math.abs((SP - SM) - 24 * R144) < 1e-9 && E43.every((e, n) => e - E62[n] === 1728n * TAU[n]); }

drawLP(); drawTwin(); drawShell(); drawEigen();
'''


def main():
    need(F24, '(X + C 1) *\n    (X + C (1 / 2 : ℝ)) ^ 2 *\n      (X + C (1 / 4 : ℝ)) ^ 2 *\n        X ^ 2 *\n          (X - C (1 / 4 : ℝ)) ^ 2 *\n            (X - C (1 / 2 : ℝ))')
    need(LL, 'if i = p.1 then (if (p.2 ᵥ* golayLeech) i = 0 then -3 else 3) else (if (p.2 ᵥ* golayLeech) i = 0 then 1 else -1)',
         'Pi.single p.1.1 (if p.1.2.2.1 then 4 else -4) + Pi.single p.1.2.1 (if p.1.2.2.2 then 4 else -4)',
         'if (p.1.1 ᵥ* golayLeech) i = 0 then 0 else if p.1.2 i = 0 then 2 else -2')
    need('Vendor/Whole/Dec18/TurokCmHartnollMp/Weight24.lean', 'def aPlus : ℝ := 540 + 12 * √144169')
    N.build('spherepacking', 'Sphere packing: the proof in the tree and its joins', CITED, BODY, SCRIPT.replace('__DATA__', json.dumps(data(), separators=(',', ':'))),
            [('port', 'The proof'), ('sharp', '196560'), ('lattice', 'Lattices'), ('temp', 'A temperature'), ('rung', 'Rung 8'), ('designs', 'Designs'), ('delta', 'Δ² and Lehmer'),
             ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
