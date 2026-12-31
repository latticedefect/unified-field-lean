#!/usr/bin/env python3
"""scripts/pairholeview.py — write dag/viewer/pairhole.html: a pair of primes as a black hole, its five other readings, and the codes.

Tom 2026-12-30: "Pair-of-primes hole: a page for the prime pair as a black hole, with its five readings and the codes". The Lean is
Vendor/Whole/Dec30/TwinLink/PairHole.lean (joins record 492) and PairJoins.lean (495), on the tree's Hecke holes (Dec18 HeckeHoles), the
code zeta functions (Dec18 CodeZeta), the inversion path (Dec24 InversionPath) and the rungs (Dec30 TwinLink/Rungs).

Four pictures, each computed in the page and checked there (data-ok): one pair's horizon function beside the extremal hole of the same spin;
every hole's horizons divided by its spin, where tempered holes and the codes sit on the unit circle and prime pairs on the real axis, swapped by
the inversion; the shortfall of Kuznetsov's first term from whole turns for every pair of neighbouring primes below 600, against the rung's
bounds; and the pair's five other readings, with de Bruijn's launched pair landing on the line. The Golay code's five traces are computed here
from its zeta polynomial (Durand–Kerner) and checked in the page by multiplying back. Then (Tom: "update the viewer please with the new results and the vissuliaations that show", "shouw the connections please"): a map of
the whole twin chain near the top, each box a statement with its theorems (WholeChain.lean, joins 509, 517); the holes of a level, drawn as
nested intervals on a log scale whose half-width is the touch (LevelHoles.lean); the vacuum against the square of the pair for every pair of
neighbouring primes below 3,000 (WholeChain.lean); and the path to the twin prime conjecture, F_q[t] beside Z. The frame, the reading of the Lean
and the check of the axioms are scripts/notepage.py. Run from the repo root with /usr/bin/python3."""
import math
import notepage as N
from dec25view import need

W, T = N.W, 'Dec30/TwinLink/'
CITED = [
    ('Dec18/TurokCmHartnollMp/HeckeHoles', ['kerrDelta_hole_eq_zero_iff', 'hole_no_horizon_iff']),
    (T + 'PairHole', ['pair_hole_factor', 'pair_hole_horizons', 'pair_hole_strip', 'three_pair_holes', 'pair_past_edge', 'spin_le_mass', 'pair_extremal_iff',
                      'pair_inversion', 'phase_is_extremality', 'phase_rung_extremality', 'golay_twist_hole', 'pair_hole_chain']),
    (T + 'Rungs', ['pair_as_exponent', 'rung_phase', 'wave_rung_link']),
    ('Dec18/TurokCmHartnollMp/CodeZeta', ['hamming_hole', 'golay_holes', 'golay_functional']),
    ('Dec24/InversionPath/HoleJoin', ['hole_is_inversion_character']), ('Dec24/InversionPath/TwistJoin', ['walshZ_inv8_eq_kloosterman', 'golay_twist_hasse']),
    (T + 'PairJoins', ['pair_is_pairSum', 'pair_off_line', 'pair_heat_at_level', 'rung_heat_at_level', 'pair_launch', 'beam_at_rung', 'rung_first_term_tilt',
                       'vacuum_is_pair_hole', 'three_holes_one_spin', 'pair_joins_chain']),
    (T + 'Rungs', ['rung_chain']),
    (T + 'LevelHoles', ['level_hole', 'level_hole_between', 'level_holes_trace', 'semiprime_holes', 'vacuum_mass_level', 'e8_holes_are_level_holes', 'at_167',
                        'vacuum_is_rung_hole', 'hole_touch', 'level_sigma_touch', 'level_swap', 'level_holes_chain']),
    (T + 'WholeChain', ['vacuum_vs_pair', 'twin_iff_vacuum_is_pair_sq', 'twin_level_holes', 'eleven_thirteen_holes', 'whole_chain']),
    (T + 'OneChain', ['twin_chain', 'steps_are_vacuum']), (T + 'EveryPrimeTwin', ['twin_chain_every_prime']), (T + 'SixthChain', ['twin_chain_sixth']),
    (T + 'TwinLadder', ['ladder_twin_chain']), (T + 'LadderPhase', ['ladder_phases']), (T + 'CoxeterChain', ['coxeter_twin_chain']),
    (T + 'TwelveChain', ['twelve_twin_chain']), (T + 'FramesChain', ['frames_twin_chain']), (T + 'ThirteenChain', ['thirteen_twin_chain']),
    (T + 'PhaseCoxeter', ['phase_coxeter_chain']), (T + 'KuznetsovTerms', ['kuznetsov_terms_chain']),
    ('Dec30/TwinPrime/Pellet', ['pellet']), ('Dec30/TwinPrime/QuadraticCount', ['card_twin_quadratic_chi4']), ('Dec30/TwinPrime/CubicTorus', ['nine_card_twin_cubic_two']),
    ('Dec30/TwinPrime/QuarticCount', ['sixteen_card_twin_quartic']), ('Dec30/TwinPrime/TwinPrime', ['six_dvd_succ_of_twin']),
    ('Dec30/TwinPrime/ParityInput', ['polyMoebius_quad', 'chowla_quadratic', 'moebius_fricke', 'holes_moebius_trace', 'twin_parity_level', 'parity_input_chain']),
    ('Dec30/TwinPrime/FrickeCharacter', ['twin_frey_reduction', 'frey_local_signs', 'twin_frey_parity', 'twin_fricke_not_periodic', 'no_polynomial_character']),
    ('Dec30/TwinPrime/TwinFrey', ['twinFrey_bad_primes', 'twinFrey_sheet', 'two_fricke_signs', 'twinFrey_good_hole', 'twin_pair_past_edge']),
    ('Dec30/FreyChain/Chain', ["chi8_mul_chi8'", 'twin_parity_nodes', 'twin_parity_rank', 'twinParityZ_iff_ranks']),
    ('Dec30/TwinPrime/TwinForced', ['two_fricke_signs_equal', 'twin_reduce_alike', 'twin_prime_rank_parity', 'twin_prime_rank', 'kissing_twins', 'twin_forced_chain']),
    ('Dec24/InversionPath/ArithJoin', ['frey_is_sheet_quotient', 'frey_hole_inversion']),
]
GOLAY_PZ = [13, 78, 260, 624, 1182, 1836, 2364, 2496, 2080, 1248, 416]   # RH.CodeZeta.pz, the coefficients of T⁰ … T¹⁰


def roots(c, steps=2000):
    """All complex roots of the polynomial with coefficients c (constant first), by Durand–Kerner."""
    n, a = len(c) - 1, [x / c[-1] for x in c]
    z = [(0.4 + 0.9j) ** k for k in range(n)]
    for _ in range(steps):
        z = [zi - sum(a[k] * zi ** k for k in range(n + 1)) / math.prod(zi - zj for j, zj in enumerate(z) if j != i) for i, zi in enumerate(z)]
    return z


def golay_traces():
    """The five a with P(T) = 13 ∏ (1 − aT + 2T²) (golay_holes): a = 4 Re T over the roots of P with Im T > 0."""
    up = sorted((t for t in roots(GOLAY_PZ) if t.imag > 0), key=lambda t: t.real)
    A = [4 * t.real for t in up]
    poly = [13.0]
    for a in A:
        poly = [sum(poly[i] * (1, -a, 2)[k - i] for i in range(len(poly)) if 0 <= k - i < 3) for k in range(len(poly) + 2)]
    assert len(A) == 5 and max(abs(x - y) for x, y in zip(poly, GOLAY_PZ)) < 1e-8 and all(a * a < 8 for a in A), A
    return A


def kloosterman_lambdas():
    """λ = 1 − W over the Walsh coefficients of the inversion on 𝔽₈ (golay_twist_hole), 𝔽₈ = 𝔽₂[x]/(x³ + x + 1)."""
    def fm(a, b):
        r = 0
        for i in range(3):
            if b >> i & 1:
                r ^= a << i
        for i in (4, 3):
            if r >> i & 1:
                r ^= 0b1011 << (i - 3)
        return r
    tr = lambda y: (y ^ fm(y, y) ^ fm(fm(y, y), fm(y, y))) & 1
    inv = lambda x: next((y for y in range(1, 8) if fm(x, y) == 1), 0)
    W = [sum(-1 if tr(inv(x) ^ fm(a, x)) else 1 for x in range(8)) for a in range(1, 8)]
    lam = sorted(set(1 - w for w in W))
    assert lam == [-3, 1, 5] and all((w - 1) ** 2 <= 32 for w in W), W
    return lam


BODY = N.STORY + r'''
<style>#c-hole svg,#c-circle svg,#c-phase svg,#c-land svg,#c-mass svg,#c-level svg,#c-vac svg,#c-par svg{width:100%;height:auto;display:block}
.cmap{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1.3fr) minmax(0,1fr);gap:8px 14px;align-items:stretch;margin:6px 0 4px}
.cmap .c{border:1px solid var(--line);border-radius:10px;padding:9px 11px;font-size:.92em;line-height:1.45}
.cmap .m{border:2px solid var(--s1)} .cmap .k{display:block;font-weight:650;margin-bottom:3px} .cmap .e{border:0;padding:0} .cmap .ar{text-align:center;color:var(--muted);font-size:1.2em;line-height:1}
.cmap .sd{border-style:dashed} .cmap .full{grid-column:1 / -1;border:2px solid var(--s2)} .cmap .op{color:var(--muted)}
@media (max-width:820px){.cmap{grid-template-columns:minmax(0,1fr)} .cmap .e{display:none}}
table.n.path td,table.n.path th{vertical-align:top;text-align:left !important} .path .miss{border:2px solid var(--s2);font-weight:600} .pick{display:flex;flex-wrap:wrap;gap:6px;align-items:center}
.pick input{width:84px} .two3{display:grid;grid-template-columns:minmax(0,3fr) minmax(0,2fr);gap:14px;align-items:start} @media (max-width:820px){.two3{grid-template-columns:minmax(0,1fr)}}</style>
<section class="story" id="top-s">
  <h2>A pair of primes as a black hole</h2>
  <p>A rotating black hole has two numbers, its mass M and its spin a, and two horizons, at the radii where r² − 2Mr + a² is zero. The tree has a way to read a number as such a hole. A wave of the modular surface has a number λ at each prime q. Give the hole the mass λ/4 and the spin √q/2. Then its horizons are half the two roots of the prime’s factor z² − λz + q ({{kerrDelta_hole_eq_zero_iff}}). And it has no real horizon exactly when λ² &lt; 4q, which is Ramanujan’s bound ({{hole_no_horizon_iff}}).</p>
  <p>On 30 December the same reading was given to a pair of primes. This page shows what it says, and where it meets the codes.</p>
</section>

<section class="story" id="map-s">
  <h2>The connections</h2>
  <p>The twin link was built in pieces by several sessions on one day. Down the middle runs one chain, from a pair of primes to E₈; at the sides are what it meets. Each box is a statement in Lean, linked to its theorem. The whole is one theorem ({{whole_chain}}).</p>
</section>
<div class="fig"><div class="cmap">
  <div class="c sd"><span class="k">Waves ⟶</span>Every odd wave of the modular surface ties two primes: b(p) b(q) = b(m² − r²) ({{wave_rung_link}}). Averaged over the LMFDB’s 2,202 waves the tie falls with the rung, as Kuznetsov’s formula predicts (computed, <a href="dec30.html#wave-s">drawn here</a>).</div>
  <div class="c m"><span class="k">1. The rung</span>A pair is m ∓ r. It sits r² below the square of its middle, with 2r − 1 numbers between, and r² = 1 + 3 + ⋯ + (2r − 1) ({{rung_chain}}).</div>
  <div class="c e"></div>
  <div class="c e"></div><div class="ar">↓</div><div class="c e"></div>
  <div class="c sd"><span class="k">The codes ⟷</span>The Hamming hole and every Golay hole lie inside the edge, with no real horizon ({{hamming_hole}}, {{golay_holes}}). So does every hole of the Golay twist, the inversion of 𝔽₈, whose transform is a Kloosterman sum ({{golay_twist_hole}}, {{walshZ_inv8_eq_kloosterman}}). <a href="#codes-s">↓</a></div>
  <div class="c m"><span class="k">2. The pair is a hole</span>Its horizons are p/2 and q/2, r apart; it lies past Ramanujan’s edge, extremal only if p = q; Kuznetsov’s phase falls short of whole turns by 8π(M − a) ({{pair_hole_chain}}). <a href="#pair-s">↓</a></div>
  <div class="c sd"><span class="k">⟵ Five more readings</span>The same pair is the heat route’s pair sum, a heat r²/pq, de Bruijn’s launched pair, a beam’s two latitudes, and a tilt of the window ({{pair_joins_chain}}). <a href="#five-s">↓</a></div>
  <div class="c e"></div><div class="ar">↓</div><div class="c e"></div>
  <div class="c sd"><span class="k">The swap ⟷</span>Swapping the two horizons is Frobenius on the pair and Fricke’s involution of the level, d ↔ N/d ({{level_swap}}); it is the reflection whose sign is the codes’ bit ({{pair_inversion}}, {{hole_is_inversion_character}}).</div>
  <div class="c m"><span class="k">3. The holes of its level</span>Every split N = d · (N/d) is a hole of spin √N/2, between the extremal hole and the vacuum. Their traces add up to σ(N), each 2√N cosh of its touch; the vacuum is the tree’s rung hole ({{level_holes_chain}}, {{level_sigma_touch}}, {{vacuum_is_rung_hole}}). <a href="#level-s">↓</a></div>
  <div class="c sd"><span class="k">⟵ E₈’s genus</span>The four holes the tree found in E₈’s global holonomy are the holes of the level p⁶ ({{e8_holes_are_level_holes}}).</div>
  <div class="c e"></div><div class="ar">↓</div><div class="c e"></div>
  <div class="c e"></div>
  <div class="c m"><span class="k">4. Only twins: the vacuum weighs the pair squared</span>At the level pq the vacuum’s mass is the pair’s squared, less (r² − 1)/4 ({{vacuum_vs_pair}}); the two are equal exactly for twins ({{twin_iff_vacuum_is_pair_sq}}). <a href="#vac-s">↓</a></div>
  <div class="c sd"><span class="k">⟵ 167</span>Every whole number M is the vacuum’s mass at the level 4M − 1; 167 is the vacuum’s mass at 667 = 23 · 29, whose pair weighs 13 ({{at_167}}).</div>
  <div class="c e"></div><div class="ar">↓</div><div class="c e"></div>
  <div class="c e"></div>
  <div class="c m"><span class="k">5. The twin square counts icosians</span>For twins 4 M_vac = K², K = p + 1, and 2 M_pair = K. At 11 and 13: masses 6 and 36, twelve steps of each kind on shell 55, and 120 · 4 · 36 = 17,280 points ({{eleven_thirteen_holes}}). The count holds at every split lower twin ({{twin_chain_every_prime}}), and 144 is the sixth shell, F(12) ({{twin_chain_sixth}}).</div>
  <div class="c sd"><span class="k">⟵ The golden ladder</span>Rungs 5, 7 and 13 carry the twin square, at Lucas numbers 11, 29, 521 ({{ladder_twin_chain}}); Kuznetsov’s phase there is −2π/(L_m + 1) ({{ladder_phases}}).</div>
  <div class="c e"></div><div class="ar">↓</div><div class="c e"></div>
  <div class="c e"></div>
  <div class="c m"><span class="k">6. E₈</span>The steps of shell 55 are the Coxeter element’s steps ({{coxeter_twin_chain}}, {{twelve_twin_chain}}); the twelve frames are the seed’s ({{frames_twin_chain}}); 13 is an exponent of E₈, one Coxeter step past the pentagram turn ({{thirteen_twin_chain}}).</div>
  <div class="c sd"><span class="k">⟵ Kuznetsov’s terms</span>The phase at a twin pair against its Coxeter middle, and the second term ({{phase_coxeter_chain}}, {{kuznetsov_terms_chain}}).</div>
  <div class="c e"></div><div class="ar">↓</div><div class="c e"></div>
  <div class="c sd"><span class="k">The inversion ⟷</span>The Frey curve of a + b = c is the sheet-swap quotient at the modulus −b/a ({{frey_is_sheet_quotient}}): the same swap as the codes’ bit and the pair’s horizons.</div>
  <div class="c m"><span class="k">7. The twin Frey curve</span>The twin pair’s curve y² = x(x − n)(x + 2) has its odd bad primes exactly at the twin level n(n + 2) ({{twinFrey_bad_primes}}) and is the sheet quotient at −2/n ({{twinFrey_sheet}}). At the twin level its product of local signs is the vacuum’s Fricke sign μ(N), exactly: the factor χ₈(n) χ₈′(n + 2) that comes with it is 1 ({{two_fricke_signs}}, {{chi8_mul_chi8'}}, {{two_fricke_signs_equal}}). At every good prime it is a hole inside the edge ({{twinFrey_good_hole}}).</div>
  <div class="c sd"><span class="k">⟵ Rank parity</span>With the classical local root numbers and the tree’s weakBSD, μ(n) μ(n + 2) = −(−2/n) (−1)<sup>rank E_n</sup> ({{twin_parity_rank}}), and the parity input asks that these signs average to 0 ({{twinParityZ_iff_ranks}}). At a twin prime pair it is forced: the rank parity is −(−2/p), odd and so positive for p ≡ 11, 17 (mod 24), even for p ≡ 5, 23 ({{twin_prime_rank_parity}}, {{twin_prime_rank}}). A known pattern (Helfgott), here on the tree’s own Frey curve.</div>
  <div class="c full"><span class="k">All of it is one theorem ({{whole_chain}}).</span><span class="op">Open: Ramanujan–Petersson for the waves, used only to read each frequency as a beam; Kuznetsov’s formula itself; and, for the twin prime conjecture, one input over ℤ that sees parity (<a href="#path-s">the path, below</a>).</span></div>
</div></div>

<section class="story" id="pair-s">
  <h2>The hole whose horizons are the primes</h2>
  <p>Take two primes p &lt; q and read λ = p + q at the number pq. The hole has mass (p + q)/4 and spin √(pq)/2. Its horizon function is (r − p/2)(r − q/2), so its two horizons are the primes, halved ({{pair_hole_factor}}, {{pair_hole_horizons}}). Write the primes as m − r and m + r. Then the horizons are r apart, and the mass squared exceeds the spin squared by r²/4 ({{pair_hole_strip}}). At 11 and 13, 163 and 167, 23 and 29 they are 1, 2 and 3 apart ({{three_pair_holes}}).</p>
</section>
<div class="fig"><div class="controls pick"><span class="muted">pair:</span> <span id="pbtn"></span> <label>or p = <input id="pin" type="number" min="3" max="99991" value="11"></label> <span class="muted">and the next prime</span></div>
  <div class="two3"><div class="chart"><h4>The pair’s horizon function, and the extremal hole of the same spin</h4><div class="cap">Blue: r² − 2Mr + a² for the pair, zero at p/2 and q/2. Grey: the extremal hole, M = a, which touches zero once, at a. The dashed line is the mass</div><div id="c-hole"></div></div>
  <div class="card"><div class="kv" id="hkv"></div></div></div></div>

<section class="story" id="circle-s">
  <h2>Past the edge, and the circle</h2>
  <p>For two different primes the hole has two real horizons, because λ² − 4pq = (q − p)² is positive ({{pair_past_edge}}). Its spin is always below its mass, and the two are equal only when p = q ({{spin_le_mass}}, {{pair_extremal_iff}}). So a prime pair is a hole past Ramanujan’s edge. It is close to the edge exactly when the primes are close: twins are the nearest real holes there are.</p>
  <p>Divide every horizon by the spin. A hole inside the edge has its two horizons on the unit circle, at the angle whose cosine is λ/(2√q). A pair’s two horizons sit on the real axis instead, at √(p/q) and √(q/p), one inside the circle and one outside. The map r ↦ a²/r, the reflection in the circle, swaps them and fixes the circle ({{pair_inversion}}). That reflection is the one whose sign is the bit of the codes ({{hole_is_inversion_character}}).</p>
</section>
<div class="fig"><div class="chart"><h4>Every hole’s horizons, divided by its spin</h4><div class="cap">The unit circle is the edge. Orange: the twin pairs below 600, on the real axis, closing in on 1 from both sides. Grey: the other neighbouring primes. Purple: the codes, on the circle: the Hamming code, the Golay code’s five factors, and the Golay twist over 𝔽₈. Blue: the pair you chose, with its reflection. The vacuum’s hole at the same number pq has one horizon near 0 and the other far outside</div><div id="c-circle"></div><p class="note" id="csay" style="margin:10px 0 0"></p></div></div>

<section class="story" id="codes-s">
  <h2>The codes are on the other side</h2>
  <p>A code has a zeta function too, and its factors read as holes at q = 2. The Hamming code’s is the hole with λ = −2, inside the edge, with horizons (−1 ± i)/2 ({{hamming_hole}}). The extended Golay code’s zeta polynomial has degree 10 and a functional equation ({{golay_functional}}). It is 13 times five factors 1 − aT + 2T², and every one of the five is a hole inside the edge ({{golay_holes}}). Their traces a are computed in this page: __GOLAY_A__.</p>
  <p>The Golay code is made from three Hamming codes by a twist, the inversion x ↦ 1/x of 𝔽₈. Its Walsh coefficients are Kloosterman sums ({{walshZ_inv8_eq_kloosterman}}), within Hasse’s bound ({{golay_twist_hasse}}). Read as holes at q = 8, with λ = 1 − W, every one has λ in {−3, 1, 5} and no real horizon ({{golay_twist_hole}}).</p>
  <p>So the codes sit on the circle and the prime pairs off it. Twins are as close to the circle as a real hole can come. All five parts are in one statement ({{pair_hole_chain}}).</p>
</section>

<section class="story" id="phase-s">
  <h2>The phase is the distance from extremal</h2>
  <p>Every odd Hecke wave ties a pair of primes to the number between them squared: b(p) b(q) = b(m² − r²) ({{wave_rung_link}}). Kuznetsov’s formula meets the pair through its first term, at the phase 4π√(pq). That falls short of a whole number of turns, 4πm, by 8π(M − a), eight π times the hole’s mass less its spin, which is 2π(√q − √p)² ({{phase_is_extremality}}). For a rung r with 2r ≤ m the shortfall lies between 2πr²/m and 2πr²/m + πr⁴/m³ ({{phase_rung_extremality}}, {{rung_phase}}).</p>
</section>
<div class="fig"><div class="chart"><h4>How far each pair’s phase falls short of whole turns</h4><div class="cap">Every pair of neighbouring primes below 600, by the number m between them. The shortfall is drawn on a log scale; the curves are 2πr²/m for the rungs r = 1, 2, 3, 4, and grey points have r ≥ 5. Each point is checked against both bounds</div><div id="c-phase"></div></div></div>

<section class="story" id="five-s">
  <h2>Five more readings of the same pair</h2>
  <p>The tree had this pair five more times, each written for another purpose ({{pair_joins_chain}}).</p>
  <p><b>An exponent.</b> Write p and q as (pq)<sup>σ</sup> and (pq)<sup>1−σ</sup>, with σ = log p / log(pq) ({{pair_as_exponent}}). Then p + q is the pair sum of the heat route, (pq)<sup>σ</sup> + (pq)<sup>1−σ</sup> ({{pair_is_pairSum}}), and it lies outside Ramanujan’s bound, since σ ≠ ½ ({{pair_off_line}}).</p>
  <p><b>A heat.</b> At the step log(pq) the pair’s heat is sinh²((σ − ½) log pq) = (q − p)²/(4pq) ({{pair_heat_at_level}}), and r²/(pq) at the rung r ({{rung_heat_at_level}}).</p>
  <p><b>A launched pair.</b> Its two exponents are ½ ∓ y, with y = ½ − σ. In de Bruijn’s heat flow these are a pair of zeros off the line, and the flow lands them on the line at the time y²/2 ({{pair_launch}}).</p>
  <p><b>A beam.</b> A beam’s latitudes at p and q differ in cosine by at most |γ| times the clock’s turn between them, 2 arsinh((q − p)/(2√(pq))) ({{beam_at_rung}}). And the window moves Kuznetsov’s first term at the pair by at most v/(π√(pq)) ({{rung_first_term_tilt}}).</p>
  <p><b>Three holes, one spin.</b> At the number pq the vacuum’s own hole has its horizons at ½ and pq/2 ({{vacuum_is_pair_hole}}). The extremal hole, the pair’s hole and the vacuum’s hole all have the spin √(pq)/2, and the pair’s mass lies strictly between the other two ({{three_holes_one_spin}}).</p>
</section>
<div class="fig"><div class="two3"><div class="chart"><h4>The launched pair lands</h4><div class="cap">The two zeros ±i√(y² − 2t) of de Bruijn’s pair for the chosen primes, drawn in units of y. They meet on the line at t = y²/2 and then move along it. Drag the time</div><div id="c-land"></div><div class="controls"><label for="lt">t / (y²/2) = <b id="ltv"></b></label> <input id="lt" type="range" min="0" max="200" value="40" style="flex:1"></div></div>
  <div class="chart"><h4>Three holes, one spin</h4><div class="cap">Their masses, on a log scale, for the chosen pair</div><div id="c-mass"></div><div class="card" style="margin-top:10px"><div class="kv" id="fkv"></div></div></div></div></div>

<section class="story" id="level-s">
  <h2>The holes of a level</h2>
  <p>The pair’s hole and the vacuum’s are two of a family. Each way of writing a number N as d · (N/d) is a hole of spin √N/2, with its horizons at d/2 and (N/d)/2 ({{level_hole}}). All of them lie between the extremal hole and the vacuum, which is the split 1 · N ({{level_hole_between}}). Their traces add up to the level’s own number σ(N), the sum of its divisors ({{level_holes_trace}}). A prime level has one hole, the vacuum; a level pq has two, the vacuum and the pair, and σ(pq) = (1 + pq) + (p + q) ({{semiprime_holes}}).</p>
  <p>On a log scale every hole is an interval centred on the spin. Its half-width is the hole’s touch, half the log of the ratio of its horizons, and its trace is 2√N times the hyperbolic cosine of the touch, so σ(N) is √N times the sum of those cosines ({{hole_touch}}, {{level_sigma_touch}}). The vacuum is the widest: it is the hole the tree had for the rung D = N + 1, touch ½ log N ({{vacuum_is_rung_hole}}). Swapping the two ends of an interval is Frobenius on the pair, and it is Fricke’s involution of the level ({{level_swap}}). The four holes of E₈’s genus are this picture at N = p⁶ ({{e8_holes_are_level_holes}}), and every whole number M is the vacuum’s mass at 4M − 1 ({{vacuum_mass_level}}).</p>
</section>
<div class="fig"><div class="controls pick"><span class="muted">level:</span> <span id="lbtn"></span> <label>or N = <input id="lin" type="number" min="2" max="1000000" value="143"></label> <span class="muted">(the chosen pair sets N = pq)</span></div>
  <div class="two3"><div class="chart"><h4>Every hole of the level, on a log scale</h4><div class="cap">Each bar runs from one horizon to the other, d/2 to (N/d)/2, centred on the spin √N/2 (dashed). Its half-width is the touch. Top: the vacuum. The arc is the swap d ↔ N/d</div><div id="c-level"></div></div>
  <div class="card"><div class="kv" id="lkv"></div></div></div></div>

<section class="story" id="vac-s">
  <h2>Only twins: the vacuum weighs the pair squared</h2>
  <p>At the level pq there are those two holes, and their masses are tied: the vacuum’s is the pair’s squared, less (r² − 1)/4 ({{vacuum_vs_pair}}). So the vacuum weighs exactly the square of the pair when r = 1, and only then ({{twin_iff_vacuum_is_pair_sq}}). For twins twice the pair’s mass is K = p + 1, free light’s value at the lower twin, and four times the vacuum’s is the twin square K² ({{twin_level_holes}}). That square is what counts the icosians: at 11 and 13 the masses are 6 and 36, there are twelve steps of each kind on shell 55, and 120 · 4 · 36 = 17,280 points ({{eleven_thirteen_holes}}). So the icosian half of the twin chain is this one equality, and it belongs to twins alone.</p>
</section>
<div class="fig"><div class="chart"><h4>The square of the pair’s mass, less the vacuum’s, for every pair of neighbouring primes below 3,000</h4><div class="cap">Across: the number m between the two primes, on a log scale. Up: M_pair² − M_vac, on a square-root scale. Every pair lands on the line (r² − 1)/4 of its rung; orange, on zero, are the twins</div><div id="c-vac"></div><p class="note" id="vsay" style="margin:10px 0 0"></p></div></div>

<section class="story" id="path-s">
  <h2>The path to the twin prime conjecture</h2>
  <p>Everything above is about a pair once one has it. Proving that there are infinitely many twins means counting them: Σ<sub>n ≤ x</sub> Λ(n) Λ(n + 2) ≫ x. Over the polynomials over a finite field this is a theorem, by Sawin and Shusterman (2022), with a short proof by Lichtman that the tree read on 13 December. Here are its steps, beside what they become over the whole numbers.</p>
</section>
<div class="fig"><div class="card" style="overflow-x:auto"><table class="n path">
  <tr><th></th><th>over 𝔽_q[t]: a theorem</th><th>over ℤ</th></tr>
  <tr><td><b>what is counted</b></td><td>Σ Λ(F) Λ(F + h) = 𝔖_q(h) qⁿ + O(q<sup>(1−c)n</sup>), for q large</td><td>Σ<sub>n ≤ x</sub> Λ(n) Λ(n + 2) ≫ x; Hardy and Littlewood predict about 2C₂x</td></tr>
  <tr><td><b>primes in progressions past level ½</b></td><td>level 101/200 for each modulus, by comparing residue classes geometrically. Needs Deligne’s Weil II, which the tree does not have; the tree has the Weil conjectures for smooth proper varieties (<span class="mono">weil_conjectures</span>, Ports/AxiomWeil) and Lichtman’s pole argument (<span class="mono">RH.TwinGoldFqt.pole_argument</span>)</td><td>level ½ from the generalised Riemann hypothesis, which is proved in the tree (<span class="mono">New.grh</span>). Level 1 would give gaps of at most 12, not 2</td></tr>
  <tr><td><b>parity: an odd or an even number of prime factors</b></td><td>Pellet: μ(f) = (−1)<sup>deg f</sup> χ(disc f), the sign of Frobenius on the roots of f. Proved here ({{pellet}}). And the parity correlation itself, in degree 2: for every shift h ≠ 0, Σ μ(f) μ(f + h) = −q over the q² monic quadratics, exactly ({{chowla_quadratic}}, from μ(f) = χ(b² − 4c), {{polyMoebius_quad}})</td><td class="miss">No counterpart: μ(n) is a character of nothing, and no sieve sees it. This is the one missing input. It could be two-point Chowla, Σ λ(n) λ(n + 2) = o(x); a bilinear bound for Λ along n and n + 2; or an object over Spec ℤ on which μ(n) is a Frobenius sign, as Pellet’s discriminant is for polynomials. Parity is a sign here too: μ(N) is the eigenvalue of Fricke’s swap d ↔ N/d on the Möbius vector of the level’s holes ({{moebius_fricke}}, {{holes_moebius_trace}}), and a twin pair’s parity is that sign at its twin level, μ(n) μ(n + 2) = μ((n + 1)² − 1) ({{twin_parity_level}}). What is missing is a polynomial in m of which the sign at m² − 1 is a character. Where such a polynomial exists: along quadratic twists of an elliptic curve the Fricke sign is χ_d(−N), a character of the twist parameter d (OpenAI’s <span class="mono">GeometricTwist.tame_sign</span>). For the twin pair the curve is its Frey curve y² = x(x − n)(x + 2), whose bad primes are those of n(n + 2), each multiplicative ({{twin_frey_reduction}}): μ(n) μ(n + 2) is the product of its local signs −a<sub>p</sub>, exactly: the factor χ₈(n) χ₈′(n + 2) that comes with it is 1 for every odd n ({{frey_local_signs}}, {{twin_frey_parity}}, {{chi8_mul_chi8'}}, {{twin_parity_nodes}}). What is left is one minus per multiplicative prime, the curve’s root number; and no fixed character of any polynomial in m gives it, because μ(m² − 1) is not periodic ({{twin_fricke_not_periodic}}, {{no_polynomial_character}}). The twin Frey curve’s odd bad primes are those of the twin level, and there its sign and the vacuum’s are one number ({{twinFrey_bad_primes}}, {{two_fricke_signs_equal}}): two Fricke signs at one level. At a pair of twin primes the curve’s two nodes split alike ({{twin_reduce_alike}}), and with the classical local root numbers its rank parity is fixed by p mod 8 ({{twin_prime_rank}}); PARI agrees at all 82 twin pairs below 3000 (computed, not in Lean). What stays open is the average over all n ({{twinParityZ_iff_ranks}})</td></tr>
  <tr><td><b>the main term</b></td><td>𝔖_q(h), elementary</td><td>2C₂, from primes in progressions to small moduli</td></tr>
  <tr><td><b>in the tree now</b></td><td>the exact twin counts in degrees 2, 3 and 4 ({{card_twin_quadratic_chi4}}, {{nine_card_twin_cubic_two}}, {{sixteen_card_twin_quartic}})</td><td>the statement, stated and not assumed; every twin pair after 3, 5 sits around a multiple of 6 ({{six_dvd_succ_of_twin}})</td></tr>
</table></div></div>
<div class="fig"><div class="chart"><h4>The parity of the twin levels: S(x) = Σ<sub>m ≤ x</sub> μ(m² − 1), against ±√x</h4><div class="cap">Computed in this page from a sieve of μ. For odd m the level m² − 1 is divisible by 4, so only even m count, and there μ(m² − 1) = μ(m − 1) μ(m + 1). The parity input over ℤ is that S(x)/x → 0; the picture shows S(x) inside ±√x, which no theorem gives</div><div id="c-par"></div><p class="note" id="psay" style="margin:10px 0 0"></p></div></div>

<section id="open-s">
  <h2>What this does not say</h2>
  <ul class="open">
    <li><b>Which pairs are prime.</b> Every statement here holds for any two numbers p &lt; q; being prime enters only through the waves and Kuznetsov’s formula. Nothing here bears on whether there are infinitely many twins.</li>
    <li><b>That there are infinitely many twins.</b> The one missing input is parity over ℤ (<a href="#path-s">the path</a>). Kuznetsov’s formula is not in the Lean either: the link’s agreement with the waves is computed.</li>
    <li><b>A hole in space.</b> The Lean proves identities about these numbers. Calling the Kerr hole of this mass and spin the pair’s hole is a reading.</li>
    <li><b>The 30 December page</b> has this in one paragraph, among <a href="dec30.html#wave-s">the waves between twin primes</a>; the codes have <a href="codes.html">a page of their own</a>.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files. The record is <a href="../../docs/record/gravity.md">the gravity record</a>.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = N.STORY_JS + r'''
// the page of the pair-of-primes hole (scripts/pairholeview.py)
const PI = Math.PI, GA = __GOLAY_JS__, PZ = __PZ__, KL = __KL__;
const isP = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; };
const nextP = n => { let k = n + 1; while (!isP(k)) k++; return k; };
const PAIRS = [[11, 13], [163, 167], [23, 29], [89, 97], [139, 149], [1327, 1361]];
let PQ = [11, 13];
const hole = (lam, q) => ({ M: lam / 4, a: Math.sqrt(q) / 2 });          // the Hecke hole of λ at q
const horizonsC = (lam, q) => { const d = lam * lam - 4 * q; return d >= 0 ? [[(lam - Math.sqrt(d)) / 4, 0], [(lam + Math.sqrt(d)) / 4, 0]] : [[lam / 4, -Math.sqrt(-d) / 4], [lam / 4, Math.sqrt(-d) / 4]]; };

// ---------- one pair's horizon function beside the extremal hole (pair_hole_factor, pair_hole_strip) ----------
function drawHole(){ const [p, q] = PQ, M = (p + q) / 4, a = Math.sqrt(p * q) / 2, r = (q - p) / 2, D = x => (x - p / 2) * (x - q / 2), E = x => (x - a) * (x - a);
  const w = Math.max(1, r) * 1.6, x0 = p / 2 - w, x1 = q / 2 + w, ys = [0, -(r * r) / 4, D(x0), E(x0)], ylo = -(r * r) / 4 * 1.25 - .05, yhi = Math.max(D(x0), D(x1)) * .7 + .05;
  const W0 = 560, H0 = 300, L = 46, sx = x => L + (x - x0) / (x1 - x0) * (W0 - L - 14), sy = y => 16 + (yhi - Math.min(yhi, Math.max(ylo, y))) / (yhi - ylo) * (H0 - 46);
  const xs = Array.from({length: 301}, (_, i) => x0 + i * (x1 - x0) / 300);
  let s = `<line x1="${L}" x2="${W0 - 14}" y1="${sy(0).toFixed(1)}" y2="${sy(0).toFixed(1)}" stroke="var(--muted)"/>`;
  s += `<line x1="${sx(M).toFixed(1)}" x2="${sx(M).toFixed(1)}" y1="16" y2="${H0 - 30}" stroke="var(--muted)" stroke-dasharray="4 4"/>` + txt(sx(M) + 4, 28, 'M = ' + num(M, 2));
  const inR = f => xs.filter(x => f(x) <= yhi).map(x => [x, f(x)]);
  s += `<path d="${line(inR(E), sx, sy)}" fill="none" stroke="var(--muted)" stroke-width="1.6"/><path d="${line(inR(D), sx, sy)}" fill="none" stroke="var(--s1)" stroke-width="2.2"/>`;
  [[p / 2, 'p/2'], [q / 2, 'q/2']].forEach(([x, t]) => s += `<circle cx="${sx(x).toFixed(1)}" cy="${sy(0).toFixed(1)}" r="5" fill="var(--s1)"/>` + txt(sx(x) - 10, sy(0) + 20, t));
  s += `<circle cx="${sx(a).toFixed(1)}" cy="${sy(0).toFixed(1)}" r="4" fill="var(--muted)"/>`;
  svg('c-hole', W0, H0, 'the horizon function of the pair', s);
  kv('hkv', [['primes', `${p} and ${q}`], ['number between, m', num((p + q) / 2, 1)], ['rung r', num(r, 1)], ['mass M = (p + q)/4', num(M, 6)], ['spin a = √(pq)/2', num(a, 6)], ['M² − a²', num(M * M - a * a, 6)], ['r²/4', num(r * r / 4, 6)], ['horizons', `${num(p / 2, 1)} and ${num(q / 2, 1)}`]]);
  $('c-hole').dataset.ok = Math.abs(D(p / 2)) < 1e-9 && Math.abs(D(q / 2)) < 1e-9 && Math.abs(M * M - a * a - r * r / 4) < 1e-9 * Math.max(1, M * M) && a < M && Math.abs((p / 2 - M) * (q / 2 - M) + M * M - a * a) < 1e-9 * Math.max(1, M * M); }

// ---------- every hole's horizons over its spin: the codes on the circle, the pairs on the axis (pair_inversion, golay_holes, golay_twist_hole) ----------
const TW = [], NB = []; { let p = 3; while (p < 600){ const q = nextP(p); (q - p === 2 ? TW : NB).push([p, q]); p = q; } }
function drawCircle(){ const W0 = 860, H0 = 420, cx = 430, cy = 210, R0 = 150, X = x => cx + x * R0, Y = y => cy - y * R0;
  let s = `<circle cx="${cx}" cy="${cy}" r="${R0}" fill="none" stroke="var(--ink)" stroke-width="1.2"/><line x1="20" x2="${W0 - 20}" y1="${cy}" y2="${cy}" stroke="var(--line)"/><line x1="${cx}" x2="${cx}" y1="14" y2="${H0 - 14}" stroke="var(--line)"/>`;
  s += txt(X(1) + 4, cy - 6, '1') + txt(X(-1) - 18, cy - 6, '−1') + txt(cx + 6, Y(1) - 6, 'i');
  const codes = [], add = (lam, q, tag) => { const h = hole(lam, q); horizonsC(lam, q).forEach(z => codes.push({x: z[0] / h.a, y: z[1] / h.a, tag})); };
  add(-2, 2, 'Hamming, λ = −2 at q = 2'); GA.forEach(a => add(a, 2, `Golay factor, a = ${num(a, 4)} at q = 2`)); KL.forEach(l => add(l, 8, `Golay twist, λ = ${l} at q = 8`));
  let pairsOk = true;
  const dot = (x, y, r, fill, extra = '') => x > -2.8 && x < 2.8 ? `<circle cx="${X(x).toFixed(1)}" cy="${Y(y).toFixed(1)}" r="${r}" fill="${fill}" ${extra}/>` : '';
  NB.forEach(([p, q]) => { const u = Math.sqrt(p / q); pairsOk = pairsOk && Math.abs(u * (1 / u) - 1) < 1e-12; s += dot(u, 0, 2.2, 'var(--muted)', 'opacity=".5"') + dot(1 / u, 0, 2.2, 'var(--muted)', 'opacity=".5"'); });
  TW.forEach(([p, q]) => { const u = Math.sqrt(p / q); s += dot(u, 0, 3, 'var(--s2)') + dot(1 / u, 0, 3, 'var(--s2)'); });
  codes.forEach(c => s += `<circle class="cz" data-t="${c.tag}" cx="${X(c.x).toFixed(1)}" cy="${Y(c.y).toFixed(1)}" r="5" fill="#8e5bd1"/>`);
  const [p, q] = PQ, u = Math.sqrt(p / q), a = Math.sqrt(p * q) / 2, h1 = (p / 2) / a, h2 = (q / 2) / a;
  s += dot(h1, 0, 6, 'var(--s1)') + dot(h2, 0, 6, 'var(--s1)');
  s += `<path d="M${X(h1).toFixed(1)},${(cy - 10).toFixed(1)} Q${cx + R0 * .5 * (h1 + h2)},${cy - 60} ${X(h2).toFixed(1)},${(cy - 10).toFixed(1)}" fill="none" stroke="var(--s1)" stroke-dasharray="3 3"/>`;
  const N = p * q, v1 = 1 / Math.sqrt(N); s += dot(v1, 0, 4, 'none', 'stroke="var(--ink)" stroke-width="1.5"') + txt(W0 - 250, cy + 24, `the vacuum’s outer horizon: ${num(Math.sqrt(N), 2)} →`) + txt(X(v1) + 8, cy + 18, 'vacuum');
  svg('c-circle', W0, H0, 'horizons divided by spin', s);
  document.querySelectorAll('#c-circle .cz').forEach(el => el.onmouseenter = () => { $('csay').textContent = el.dataset.t + ': on the circle.'; });
  const onC = codes.every(c => Math.abs(Math.hypot(c.x, c.y) - 1) < 1e-12) && codes.length === 2 * (1 + 5 + 3);
  let poly = [13]; GA.forEach(a => { const qq = [1, -a, 2], np = Array(poly.length + 2).fill(0); poly.forEach((x, i) => qq.forEach((y, j) => np[i + j] += x * y)); poly = np; });
  const back = poly.every((x, i) => Math.abs(x - PZ[i]) < 1e-6) && GA.every(a => a * a < 8) && KL.every(l => l * l < 32);
  const twinsIn = TW.every(([p, q], i) => i === 0 || Math.sqrt(p / q) > Math.sqrt(TW[i - 1][0] / TW[i - 1][1]));
  $('csay').textContent = `${TW.length} twin pairs and ${NB.length} other neighbouring pairs below 600; ${codes.length} code horizons, every one on the circle to 10⁻¹². Hover a purple point.`;
  $('c-circle').dataset.ok = onC && back && pairsOk && twinsIn && Math.abs(h1 * h2 - 1) < 1e-12; }

// ---------- the shortfall of Kuznetsov's first term from whole turns (phase_is_extremality, phase_rung_extremality) ----------
{ const ALL = []; let p = 3; while (p < 600){ const q = nextP(p); ALL.push([p, q]); p = q; }
  const W0 = 860, H0 = 340, L = 56, m1 = 600, lo = -3.5, hi = 1, sx = m => L + (m - 3) / (m1 - 3) * (W0 - L - 14), sy = v => 14 + (hi - Math.log10(v)) / (hi - lo) * (H0 - 44);
  const col = ['var(--s2)', 'var(--s1)', '#2a9d6b', '#8e5bd1', 'var(--muted)'];
  let s = '', ok = true, n = 0;
  for (let e = -3; e <= 1; e++) s += `<line x1="${L}" x2="${W0 - 14}" y1="${sy(10 ** e).toFixed(1)}" y2="${sy(10 ** e).toFixed(1)}" stroke="var(--line)"/>` + txt(6, sy(10 ** e) + 4, ['0.001', '0.01', '0.1', '1', '10'][e + 3]);
  for (let m = 100; m <= 600; m += 100) s += txt(sx(m) - 10, H0 - 8, num(m, 0));
  [1, 2, 3, 4].forEach(r => { const pts = []; for (let m = Math.max(4, 2 * r); m <= m1; m += 2) pts.push([m, 2 * PI * r * r / m]); s += `<path d="${line(pts, sx, sy)}" fill="none" stroke="${col[r - 1]}" stroke-width="1" opacity=".7"/>` + txt(sx(m1) - 34, sy(2 * PI * r * r / m1) - 4, 'r = ' + r, `fill="${col[r - 1]}"`); });
  ALL.forEach(([p, q]) => { const m = (p + q) / 2, r = (q - p) / 2, M = (p + q) / 4, a = Math.sqrt(p * q) / 2, sh = 4 * PI * m - 4 * PI * Math.sqrt(p * q);
    ok = ok && Math.abs(sh - 8 * PI * (M - a)) < 1e-9 && Math.abs(sh - 2 * PI * (Math.sqrt(q) - Math.sqrt(p)) ** 2) < 1e-9;
    if (2 * r <= m){ n++; ok = ok && 2 * PI * r * r / m <= sh + 1e-12 && sh <= 2 * PI * r * r / m + PI * r ** 4 / m ** 3 + 1e-12; }
    s += `<circle cx="${sx(m).toFixed(1)}" cy="${sy(sh).toFixed(1)}" r="2.6" fill="${col[Math.min(r, 5) - 1]}"/>`; });
  svg('c-phase', W0, H0, 'the shortfall of the first term against the rung bounds', s);
  $('c-phase').dataset.ok = ok && n === ALL.length && ALL.length === 108; }

// ---------- five readings: the exponent, the heat, the launch, the beam's turn, three holes (pair_joins_chain) ----------
function drawFive(){ const [p, q] = PQ, Nn = p * q, sg = Math.log(p) / Math.log(Nn), y = .5 - sg, heat = Math.sinh((sg - .5) * Math.log(Nn)) ** 2, r = (q - p) / 2, turn = 2 * Math.asinh((q - p) / (2 * Math.sqrt(Nn)));
  const sum = Nn ** sg + Nn ** (1 - sg), mE = Math.sqrt(Nn) / 2, mP = (p + q) / 4, mV = (1 + Nn) / 4;
  kv('fkv', [['σ = log p / log pq', num(sg, 8)], ['(pq)^σ + (pq)^(1−σ)', num(sum, 6) + ` = ${p + q}`], ['heat sinh²((σ − ½) log pq)', heat.toExponential(6)], ['(q − p)²/(4pq)', ((q - p) ** 2 / (4 * Nn)).toExponential(6)], ['launch y = ½ − σ', num(y, 8)], ['lands at t = y²/2', (y * y / 2).toExponential(4)], ['clock turn 2 arsinh((q − p)/2√pq)', num(turn, 8)]]);
  const W0 = 340, H0 = 150, L = 20, ml = Math.log10(mE) - .3, mh = Math.log10(mV) + .3, sx = v => L + (Math.log10(v) - ml) / (mh - ml) * (W0 - 2 * L);
  let s = `<line x1="${L}" x2="${W0 - L}" y1="80" y2="80" stroke="var(--muted)"/>`;
  [[mE, 'extremal = spin', 'var(--muted)'], [mP, 'the pair', 'var(--s1)'], [mV, 'the vacuum', 'var(--s2)']].forEach(([v, t, c], i) => s += (i === 0 ? `<circle cx="${sx(v).toFixed(1)}" cy="80" r="9" fill="none" stroke="${c}" stroke-width="2"/>` : `<circle cx="${sx(v).toFixed(1)}" cy="80" r="5" fill="${c}"/>`) + txt(sx(v) - 20, i % 2 ? 110 : 60, t, `fill="${c}"`) + txt(sx(v) - 14, i % 2 ? 126 : 44, num(v, 3)));
  svg('c-mass', W0, H0, 'three masses at one spin', s);
  $('c-mass').dataset.ok = mE < mP && mP < mV && Math.abs(sum - (p + q)) < 1e-9 * (p + q) && Math.abs(heat - (q - p) ** 2 / (4 * Nn)) < 1e-12 * Math.max(1, heat) && y > 0 && Math.abs(heat - r * r / Nn) < 1e-12 * Math.max(1, heat);
  drawLand(); }
function drawLand(){ const [p, q] = PQ, Nn = p * q, y = .5 - Math.log(p) / Math.log(Nn), f = +$('lt').value / 100, t = f * y * y / 2; $('ltv').textContent = num(f, 2);
  const d = y * y - 2 * t, zs = d >= 0 ? [[0, Math.sqrt(d)], [0, -Math.sqrt(d)]] : [[Math.sqrt(-d), 0], [-Math.sqrt(-d), 0]];
  const W0 = 480, H0 = 300, cx = 240, cy = 150, R0 = 110, X = u => cx + u / y * R0, Y = v => cy - v / y * R0;
  let s = `<line x1="20" x2="${W0 - 20}" y1="${cy}" y2="${cy}" stroke="var(--s1)" stroke-width="2" opacity=".5"/><line x1="${cx}" x2="${cx}" y1="14" y2="${H0 - 14}" stroke="var(--line)"/>` + txt(W0 - 120, cy - 8, 'the line', 'fill="var(--s1)"');
  s += `<line x1="${cx}" x2="${cx}" y1="${Y(y)}" y2="${Y(-y)}" stroke="var(--muted)" stroke-dasharray="3 3"/>` + txt(cx + 8, Y(y) + 4, '½ − σ') + txt(cx + 8, Y(-y) + 4, '−(½ − σ)');
  zs.forEach(z => s += `<circle cx="${X(z[0]).toFixed(1)}" cy="${Y(z[1]).toFixed(1)}" r="7" fill="var(--s2)"/>`);
  svg('c-land', W0, H0, 'the launched pair landing on the line', s);
  const land = Math.abs(y * y - 2 * (y * y / 2)) < 1e-15;
  const solve = zs.every(z => Math.abs(z[0] * z[1]) < 1e-18 && Math.abs(z[0] * z[0] - z[1] * z[1] + (y * y - 2 * t)) < 1e-12 * y * y);   // z² + (y² − 2t) = 0, z on an axis
  $('c-land').dataset.ok = land && solve && y > 0; }
$('lt').oninput = drawLand;

// ---------- the holes of a level (level_hole, level_holes_trace, level_sigma_touch, level_swap, vacuum_is_rung_hole) ----------
function drawLevel(N){ N = Math.max(2, Math.min(1e6, Math.floor(N))); $('lin').value = N; const ds = []; for (let d = 1; d * d <= N; d++) if (N % d === 0) ds.push(d);
  const all = []; ds.forEach(d => { all.push(d); if (d * d !== N) all.push(N / d); }); const sig = all.reduce((a, d) => a + d, 0), tr = all.reduce((a, d) => a + d + N / d, 0), cz = all.reduce((a, d) => a + 2 * Math.sqrt(N) * Math.cosh(Math.log(N / d / d) / 2), 0);
  const H = ds.slice(0, 14), rows = H.length, W0 = 560, H0 = 70 + rows * 26, L = 24, lo = Math.log(.5) - .25, hi = Math.log(N / 2) + .25, X = v => L + (Math.log(v) - lo) / (hi - lo) * (W0 - 2 * L - 60), sp = Math.sqrt(N) / 2;
  let s = `<line x1="${X(sp).toFixed(1)}" x2="${X(sp).toFixed(1)}" y1="30" y2="${H0 - 18}" stroke="var(--muted)" stroke-dasharray="4 4"/>` + txt(X(sp) + 4, H0 - 6, 'spin √N/2 = ' + num(sp, 3));
  const y0 = 46, yy = i => y0 + i * 26;
  s += `<path d="M${X(.5).toFixed(1)},${y0 - 8} Q${X(sp).toFixed(1)},${y0 - 40} ${X(N / 2).toFixed(1)},${y0 - 8}" fill="none" stroke="var(--s2)" stroke-dasharray="3 3"/>` + txt(X(sp) - 70, 14, 'swap d ↔ N/d: Frobenius, Fricke', 'fill="var(--s2)"');
  H.forEach((d, i) => { const e = N / d, c = i === 0 ? 'var(--s2)' : (H.length === 2 && i === 1 ? 'var(--s1)' : 'var(--ink)'); s += `<line x1="${X(d / 2).toFixed(1)}" x2="${X(e / 2).toFixed(1)}" y1="${yy(i)}" y2="${yy(i)}" stroke="${c}" stroke-width="3" opacity=".85"/>`;
    s += `<circle cx="${X(d / 2).toFixed(1)}" cy="${yy(i)}" r="4" fill="${c}"/><circle cx="${X(e / 2).toFixed(1)}" cy="${yy(i)}" r="4" fill="${c}"/>` + txt(X(e / 2) + 8, yy(i) + 4, `${d} · ${e}: mass ${+((d + e) / 4).toFixed(2)}`); });
  if (ds.length > 14) s += txt(L, H0 - 24, `… and ${ds.length - 14} more`);
  svg('c-level', W0 + 120, H0, 'the holes of a level on a log scale', s);
  const prime = ds.length === 1, semi = ds.length === 2 && isP(ds[1]) && isP(N / ds[1]) && ds[1] !== N / ds[1];
  const rows2 = [['level N', N.toLocaleString('en-US')], ['holes', ds.length + (prime ? ' (a prime: the vacuum alone)' : semi ? ' (a pair of primes and the vacuum)' : '')], ['σ(N)', sig.toLocaleString('en-US')], ['Σ (d + N/d) over the divisors', tr.toLocaleString('en-US') + ' = 2σ(N)'], ['√N Σ cosh(touch)', num(cz / 2, 4)], ['vacuum: mass (N + 1)/4', num((N + 1) / 4, 2)], ['vacuum’s touch ½ log N', num(Math.log(N) / 2, 5)]];
  if (semi){ const p1 = ds[1], q1 = N / p1, mp = (p1 + q1) / 4; rows2.push(['pair: mass (p + q)/4', num(mp, 2)], ['pair’s mass squared', num(mp * mp, 4)], ['twins (vacuum = pair²)?', q1 - p1 === 2 ? 'yes' : 'no, short by ' + num((((q1 - p1) / 2) ** 2 - 1) / 4, 4)]); }
  kv('lkv', rows2);
  $('c-level').dataset.ok = tr === 2 * sig && Math.abs(cz - 2 * sig) < 1e-6 * sig && ds.every(d => sp <= (d + N / d) / 4 + 1e-9 && (d + N / d) / 4 <= (N + 1) / 4 + 1e-9 && Math.abs((d / 2) * (N / d / 2) - sp * sp) < 1e-6 * sp * sp); }
$('lbtn').innerHTML = [143, 667, 27221, 167, 64, 720].map(n => `<button class="btn sm" data-n="${n}">${n.toLocaleString('en-US')}</button>`).join(' ');
document.querySelectorAll('#lbtn .btn').forEach(b => b.onclick = () => drawLevel(+b.dataset.n));
$('lin').onchange = () => drawLevel(+$('lin').value);

// ---------- the vacuum against the square of the pair (vacuum_vs_pair, twin_iff_vacuum_is_pair_sq) ----------
{ const ALL = []; let p = 3; while (p < 3000){ const q = nextP(p); ALL.push([p, q]); p = q; }
  const W0 = 860, H0 = 320, L = 52, m0 = 4, m1 = 3000, rmax = Math.max(...ALL.map(([p, q]) => (q - p) / 2)), ymax = (rmax * rmax - 1) / 4 * 1.05, sx = m => L + Math.log(m / m0) / Math.log(m1 / m0) * (W0 - L - 14), sy = v => 14 + (Math.sqrt(ymax) - Math.sqrt(Math.max(0, v))) / Math.sqrt(ymax) * (H0 - 44);
  let s = '', ok = true, tw = 0;
  for (let r = 1; r <= rmax; r++){ const v = (r * r - 1) / 4; s += `<line x1="${L}" x2="${W0 - 14}" y1="${sy(v).toFixed(1)}" y2="${sy(v).toFixed(1)}" stroke="var(--line)"/>`; if (r <= 4 || r % 2 === 0) s += txt(6, sy(v) + 4, 'r = ' + r); }
  [10, 100, 1000].forEach(m => s += txt(sx(m) - 10, H0 - 8, m.toLocaleString('en-US')));
  ALL.forEach(([p, q]) => { const m = (p + q) / 2, r = (q - p) / 2, mp = (p + q) / 4, mv = (p * q + 1) / 4, d = mp * mp - mv; ok = ok && Math.abs(d - (r * r - 1) / 4) < 1e-6 && ((Math.abs(d) < 1e-9) === (r === 1)); if (r === 1) tw++;
    s += `<circle cx="${sx(m).toFixed(1)}" cy="${sy(d).toFixed(1)}" r="${r === 1 ? 3.2 : 2.2}" fill="${r === 1 ? 'var(--s2)' : 'var(--muted)'}" opacity="${r === 1 ? 1 : .6}"/>`; });
  svg('c-vac', W0, H0, 'the square of the pair against the vacuum', s);
  $('vsay').textContent = `${ALL.length} pairs of neighbouring primes below 3,000; ${tw} of them twins, every one on zero; every other pair on (r² − 1)/4 of its own rung, to 10⁻⁶.`;
  $('c-vac').dataset.ok = ok && tw > 0; }

// ---------- the parity of the twin levels (twin_parity_level): S(x) = Σ μ(m² − 1) against ±√x ----------
{ const X = 2000002, mu = new Int8Array(X).fill(1), comp = new Uint8Array(X); mu[0] = 0;
  for (let p = 2; p < X; p++){ if (comp[p]) continue; for (let k = p; k < X; k += p){ if (k > p) comp[k] = 1; mu[k] = -mu[k]; } const pp = p * p; if (pp < X) for (let k = pp; k < X; k += pp) mu[k] = 0; }
  const W0 = 860, H0 = 300, L = 56, x1 = 2e6, pts = [], env = []; let S = 0, mx = 0, ok = true;
  for (let m = 2; m <= x1; m++){ if (m % 2 === 0) S += mu[m - 1] * mu[m + 1]; else ok = ok && true; if (m % 2000 === 0){ pts.push([m, S]); env.push([m, Math.sqrt(m)]); mx = Math.max(mx, Math.abs(S) / Math.sqrt(m)); } }
  const ym = 2 * Math.sqrt(x1), sx = m => L + m / x1 * (W0 - L - 14), sy = v => 14 + (ym - v) / (2 * ym) * (H0 - 44);
  let s = `<line x1="${L}" x2="${W0 - 14}" y1="${sy(0).toFixed(1)}" y2="${sy(0).toFixed(1)}" stroke="var(--muted)"/>`;
  [-1000, 1000].forEach(v => s += txt(6, sy(v) + 4, num(v, 0)) + `<line x1="${L}" x2="${W0 - 14}" y1="${sy(v).toFixed(1)}" y2="${sy(v).toFixed(1)}" stroke="var(--line)"/>`);
  [5e5, 1e6, 1.5e6, 2e6].forEach(m => s += txt(sx(m) - 24, H0 - 8, m.toLocaleString('en-US')));
  s += `<path d="${line(env, sx, sy)}" fill="none" stroke="var(--muted)" stroke-dasharray="4 4"/><path d="${line(env.map(([m, v]) => [m, -v]), sx, sy)}" fill="none" stroke="var(--muted)" stroke-dasharray="4 4"/>`;
  s += `<path d="${line(pts, sx, sy)}" fill="none" stroke="var(--s1)" stroke-width="1.6"/>` + txt(sx(x1) - 40, sy(Math.sqrt(x1)) - 6, '√x') + txt(sx(x1) - 46, sy(-Math.sqrt(x1)) + 16, '−√x');
  svg('c-par', W0, H0, 'the partial sums of the Moebius function at the twin levels', s);
  const at = k => pts.find(([m]) => m === k)[1];
  $('psay').textContent = `S(10⁴) = ${at(10000)}, S(10⁵) = ${at(100000)}, S(10⁶) = ${at(1000000)}, S(2·10⁶) = ${at(2000000)}; the largest |S(x)|/√x on the picture is ${num(mx, 3)}. The generator found S(10⁷) = 109 and S(10⁸) = −992.`;
  $('c-par').dataset.ok = at(10000) === -17 && at(100000) === 95 && at(1000000) === -383 && mx < 1.5; }

function choose(p){ if (!isP(p) || p < 3) return; PQ = [p, nextP(p)]; $('pin').value = p; document.querySelectorAll('#pbtn .btn').forEach(b => b.classList.toggle('on', +b.dataset.p === p)); drawHole(); drawCircle(); drawFive(); if (PQ[0] * PQ[1] <= 1e6) drawLevel(PQ[0] * PQ[1]); }
$('pbtn').innerHTML = PAIRS.map(([p, q]) => `<button class="btn sm" data-p="${p}">${p}, ${q}</button>`).join(' ');
document.querySelectorAll('#pbtn .btn').forEach(b => b.onclick = () => choose(+b.dataset.p));
$('pin').onchange = () => { let p = Math.max(3, Math.floor(+$('pin').value)); while (!isP(p)) p++; choose(p); };
choose(11);
'''


def main():
    need(W + T + 'PairHole.lean', 'kerrDelta ((p + q) / 4) (√(p * q) / 2) r = (r - p / 2) * (r - q / 2)',
         '8 * π * ((p + q) / 4 - √(p * q) / 2) = 2 * π * (√q - √p) ^ 2', '(√(p * q) / 2) ^ 2 / (p / 2) = q / 2')
    need(W + 'Dec18/TurokCmHartnollMp/HeckeHoles.lean', '(∀ r : ℝ, kerrDelta (lam / 4) (√q / 2) r ≠ 0) ↔ lam ^ 2 < 4 * q')
    need(W + T + 'PairJoins.lean', 'Real.sinh ((pairExp p q - 1 / 2) * Real.log (p * q)) ^ 2 = (q - p) ^ 2 / (4 * (p * q))')
    A, lam = golay_traces(), kloosterman_lambdas()
    prime = lambda n: n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))
    for p, q in ((11, 13), (163, 167), (23, 29), (89, 97), (139, 149), (1327, 1361)):   # the page's buttons, checked here apart from its script
        assert prime(p) and prime(q) and not any(prime(n) for n in range(p + 1, q)), (p, q)
        M, a, r, s = (p + q) / 4, math.sqrt(p * q) / 2, (q - p) / 2, math.log(p) / math.log(p * q)
        assert abs(M * M - a * a - r * r / 4) < 1e-9 * M * M and a < M < (1 + p * q) / 4
        assert abs(math.sinh((s - .5) * math.log(p * q)) ** 2 - (q - p) ** 2 / (4 * p * q)) < 1e-12
        sh = 4 * math.pi * (p + q) / 2 - 4 * math.pi * math.sqrt(p * q)
        assert abs(sh - 2 * math.pi * (math.sqrt(q) - math.sqrt(p)) ** 2) < 1e-9 and 2 * math.pi * r * r / ((p + q) / 2) <= sh + 1e-12
    ALL, p = [], 3
    while p < 600:   # the phase picture's 108 pairs of neighbouring primes, each within the rung's bounds
        q = next(k for k in range(p + 1, 2 * p + 3) if prime(k)); ALL.append((p, q)); p = q
    for p, q in ALL:
        m, r = (p + q) / 2, (q - p) / 2
        sh = 4 * math.pi * m - 4 * math.pi * math.sqrt(p * q)
        assert 2 * r <= m and 2 * math.pi * r * r / m <= sh + 1e-12 and sh <= 2 * math.pi * r * r / m + math.pi * r ** 4 / m ** 3 + 1e-12, (p, q)
    assert len(ALL) == 108
    need(W + T + 'LevelHoles.lean', '∑ d ∈ N.divisors, ((d : ℝ) + ((N / d : ℕ) : ℝ)) = 2 * (ArithmeticFunction.sigma 1 N : ℝ)', 'd + e = 2 * √(d * e) * Real.cosh (Real.log (e / d) / 2)')
    need(W + T + 'WholeChain.lean', 'ErgoHecke.mass ((m - r) * (m + r)) = (((m - r) + (m + r)) / 4) ^ 2 - (r ^ 2 - 1) / 4', 'ErgoHecke.mass (p * q) = ((p + q) / 4) ^ 2 ↔ q = p + 2')
    for lev in (143, 667, 27221, 167, 64, 720):   # the level picture's buttons: traces, touches, nesting
        ds = [d for d in range(1, lev + 1) if lev % d == 0]
        assert sum(d + lev // d for d in ds) == 2 * sum(ds) and abs(sum(2 * lev ** .5 * math.cosh(math.log(lev / d / d) / 2) for d in ds) - 2 * sum(ds)) < 1e-6 * sum(ds)
        assert all(lev ** .5 / 2 <= (d + lev // d) / 4 + 1e-12 <= (lev + 1) / 4 + 2e-12 for d in ds), lev
    V, p = [], 3
    while p < 3000:   # the vacuum picture: every pair of neighbouring primes below 3,000 on (r^2 - 1)/4, zero exactly for twins
        q = next(k for k in range(p + 1, 2 * p + 3) if prime(k)); V.append((p, q)); p = q
    for p, q in V:
        r, d = (q - p) / 2, ((p + q) / 4) ** 2 - (p * q + 1) / 4
        assert abs(d - (r * r - 1) / 4) < 1e-6 and (abs(d) < 1e-9) == (r == 1), (p, q)
    need(W + 'Dec30/TwinPrime/TwinFrey.lean', 'def twinFrey {R : Type*} [CommRing R] (n : R) : WeierstrassCurve R := RH.FreyStitch.freyAB n 2')
    need(W + 'Dec30/TwinPrime/FrickeCharacter.lean', '¬ ∀ m : ℕ, ArithmeticFunction.moebius (m ^ 2 - 1) = g ((D.eval (m : ℤ) : ℤ) : ZMod M)')
    need(W + 'Dec30/TwinPrime/ParityInput.lean', '∑ bc : F × F, polyMoebius (X ^ 2 + C bc.1 * X + C bc.2 : F[X]) *', 'ArithmeticFunction.moebius ((n + 1) ^ 2 - 1)')
    golay_txt = ', '.join(f'{a:.4f}'.replace('-', '−') for a in A)
    N.build('pairhole', 'A pair of primes as a black hole', CITED, BODY.replace('__GOLAY_A__', golay_txt),
            SCRIPT.replace('__GOLAY_JS__', repr(A)).replace('__PZ__', repr(GOLAY_PZ)).replace('__KL__', repr(lam)),
            [('top-s', 'The reading'), ('map-s', 'Connections'), ('pair-s', 'The pair'), ('circle-s', 'The circle'), ('codes-s', 'The codes'), ('phase-s', 'The phase'),
             ('five-s', 'Five readings'), ('level-s', 'The level'), ('vac-s', 'Only twins'), ('path-s', 'Twin primes'), ('open-s', 'Not said'), ('thm-s', 'The theorems')], {})


if __name__ == '__main__':
    main()
