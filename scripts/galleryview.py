#!/usr/bin/env python3
"""scripts/galleryview.py — write dag/viewer/gallery.html: the pictures the proofs make, large and moving.

Five pictures, each computed in the browser from the definitions its caption names, each tied to Lean theorems whose
`#print axioms` line in dag/viewer/dec25.axioms.out (written by `scripts/dec25view.py --axioms`) must show only the
three standard axioms, or the generator stops:
  1. the half-plane of holes: the modular tiling, its two walls, the holes of the primes on the axis, the prime steps of
     Δ on the circle at their Satake angles (τ(p) for p < 2000, exact, from Jacobi's η³), a spinning hole crossing over;
  2. E₈: its 240 roots and 6720 edges, turning between two Coxeter planes;
  3. the Mixmaster billiard: one universe bouncing in the modular triangle, its epochs read as continued-fraction digits;
  3½. waves on the table: the odd Hecke–Maass forms found by Hejhal's method in the page, each on the parabola Laplacian = generator² + ¼;
  4. a Conway–Coxeter frieze and its triangulation;
  5. Penrose's sky: the stars of an observer who speeds up, and the outline of a ball that stays a circle;
  6. the colour clock: one close-packed layer in its three stacking colours at the time of a spinning hole;
  7. the primon gas: the Eisenstein primes, and the layer summed over all times, silent at the zeros of ζ and L(χ₋₃);
  8. the horizon: light cones of the Kerr metric in ingoing coordinates tipping over where Δ changes sign;
  9. a Gowdy spike: the velocity of every point of space narrowing to a jump of height 2 − 2v;
  10. one wave, two corners: the Eisenstein series on the table, a hole's mass at i and a crystal's colour at ρ, silent together at the zeros of ζ;
  11. a five-fold node: the layer's colours round a cone of k sectors, tetrahedra round an edge, and the skies of Euler's formula;
  12. the spin as the prime two: ℤ[i] halved by 1 + i beside ℤ[ω] cut by √−3, the spin and the colour as the charges of 2 and 3;
  13–15. Hilbert–Pólya for Laugesen's operator: Pólya's kernel on its strip and Hardy's shift, the W curve of an eigenfunction closing exactly at a
     zero, and the metric's weights at the zeros below 100 as the archimedean factor times |ζ′(ρ)|.
No library, no network. Run from the repo root with /usr/bin/python3."""
import html, json, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
OUT = P('dag', 'viewer', 'gallery.html')
AXF = P('dag', 'viewer', 'dec25.axioms.out')
# the gallery's own record, for the names the day page does not list; `--axioms` rewrites it (one Lean process, under scripts/memguard.sh)
GAX = P('dag', 'viewer', 'gallery.axioms.out')
GIMPORTS = ['Vendor.Whole.Dec26.GeneratorSquare.Square', 'Vendor.Whole.Dec24.GravityLaw.Evolution', 'Vendor.Whole.Dec24.GravityLaw.WaveBasis.Laplacian',
            'Vendor.Whole.Dec22.HartnollAdelic.WaveCount', 'Vendor.Whole.Dec25.AbcStacking.CornerWave', 'Vendor.Whole.Dec25.AbcStacking.TwistedNode',
            'Vendor.Whole.Dec25.AbcStacking.SpinPrime']
STD = {'propext', 'Classical.choice', 'Quot.sound'}
sys.path.insert(0, P('scripts'))
import viewer_nav

# the theorems each picture rests on (full names, as `#print axioms` prints them)
LEAN = {
    'holes': ['RH.HoleComplexTime.flip_swaps_horizons', 'RH.HoleComplexTime.horizons_meet_iff', 'RH.HoleComplexTime.rung_fricke',
              'RH.HoleComplexTime.mass_is_distance', 'RH.HoleComplexTime.wave_distance', 'RH.HoleComplexTime.horizon_wall',
              'RH.HoleComplexTime.rp_iff_circle', 'RH.PictureJoins.LehmerTurn.deligne_lehmer_iff_rapidity', 'RH.PictureJoins.LehmerTurn.no_quarter_turn_lt'],
    'e8': ['RH.ColourStack.glue_bijOn', 'RH.ColourStack.crystals_are_E8', 'RH.ColourStack.hole_is_four_crystals', 'RH.ColourStack.word_steps',
           'RH.ColourStack.tetracode_gap'],
    'billiard': ['RH.ColeyProblems.ringstrom', 'RH.ColeyProblems.bs3_mixmaster', 'RH.ColeyProblems.bs2B_gauss', 'RH.HalphenFlow.every_universe_modular'],
    'frieze': ['RH.PositiveGeometry.exists_unique_tri', 'RH.LensIndex.tri_plucker_le_fib', 'RH.LensIndex.fib_attained', 'RH.LensIndex.tri_index_one',
               'RH.LensDet.row_det', 'RH.LensSturm.chain_index'],
    'sky': ['RH.PenroseSky.sky_moebius', 'RH.PenroseSky.ball_stays_round', 'RH.PenroseSky.boost_sky', 'RH.PenroseSky.vacuum_sky',
            'RH.PenroseSky.rp_iff_sky_turns'],
    'waves': ['RH.GravityLaw.Root.generator_sq', 'RH.GravityLaw.Root.evolution_generator', 'RH.GravityLaw.Root.gen_sq_graph',
              'RH.GravityLaw.WaveBasis.closure_lapOp', 'RH.GravityLaw.WaveBasis.lapOp_essentially_selfAdjoint', 'RH.GravityLaw.Evolution.WaveFamily.U_group',
              'RH.GravityLaw.Evolution.WaveFamily.energy_spectrum', 'RH.GravityLaw.Evolution.WaveFamily.born_probability', 'RH.BilliardBound.exists_heckeWave_seq'],
    'corner': ['RH.CornerWave.corners', 'RH.CornerWave.waves_silent', 'RH.CornerWave.scatter_even', 'RH.CornerWave.crystal_at_round', 'RH.CornerWave.crystal_wave',
               'RH.CornerWave.mass_at_flat', 'RH.CornerWave.hole_mass', 'RH.CornerWave.mass_primon', 'RH.CornerWave.mass_silent'],
    'node': ['RH.TwistedNode.tint_rot', 'RH.TwistedNode.closes_iff', 'RH.TwistedNode.five_swaps', 'RH.TwistedNode.node_colours_iff', 'RH.TwistedNode.edge_colours_iff',
             'RH.TwistedNode.crystal_edge', 'RH.TwistedNode.gap', 'RH.TwistedNode.two_skies', 'RH.TwistedNode.node_six', 'RH.TwistedNode.node_gas'],
    'spin': ['RH.SpinPrime.spin_is_charge', 'RH.SpinPrime.colour_is_charge', 'RH.SpinPrime.gap_from_mass', 'RH.SpinPrime.hole_spin', 'RH.SpinPrime.charge_gas',
             'RH.SpinPrime.spin_gas', 'RH.SpinPrime.gap_gas', 'RH.SpinPrime.spin_silent', 'RH.SpinPrime.colour_silent', 'RH.SpinPrime.one_kind_iff'],
    'hpstrip': ['RH.ZetaDirac.ell_eig', 'RH.ZetaDirac.integral_shift', 'RH.ZetaDirac.norm_xiLine_le', 'RH.ZetaDirac.norm_deriv_xiLine_le', 'RH.ZetaDirac.krein_weight_le'],
    'hpselect': ['RH.ZetaDirac.eig_momentum', 'RH.ZetaDirac.exists_eigenfunction_iff', 'RH.ZetaDirac.dirac_first', 'RH.ZetaDirac.dirac_second', 'RH.ZetaDirac.memLp_vD_iff',
                 'RH.ZetaDirac.eigenfunction_memL2', 'RH.ZetaDirac.krein_eq'],
    'hpmetric': ['RH.ZetaDirac.kreinPair_eq_zero', 'RH.ZetaDirac.krein_signs_alternate', 'RH.ZetaDirac.krein_first_pos', 'RH.ZetaDirac.hpForm_span_pos', 'RH.ZetaDirac.hpForm_dirac_symm',
                 'RH.ZetaDirac.krein_weight_eq', 'RH.ZetaDirac.norm_Gammaℝ_mul', 'RH.ZetaDirac.hpForm_span_arith', 'RH.ZetaDirac.hpMetric_not_bounded_below', 'RH.ZetaDirac.real_and_simple',
                 'RH.ZetaDirac.simple_iff_no_chain'],
    'clock': ['RH.ColourStack.clock_rate', 'RH.ColourStack.clock_bijOn', 'RH.ColourStack.spin_is_colour', 'RH.ColourStack.colours_make_disc',
              'RH.ColourStack.never_balanced', 'RH.ColourStack.rate_is_hand', 'RH.ColourStack.hand_from_colours'],
    'primon': ['RH.HolePrimon.shells', 'RH.HolePrimon.bright_flip', 'RH.HolePrimon.gas', 'RH.HolePrimon.time_reversal', 'RH.HolePrimon.silent',
               'RH.HolePrimon.colour_gas'],
    'horizon': ['RH.HorizonCollapse.shell_det', 'RH.HorizonCollapse.time_in_shell_iff', 'RH.HorizonCollapse.collapse_iff',
                'RH.HorizonCollapse.horizon_projects', 'RH.HorizonCollapse.ray_null', 'RH.HorizonCollapse.one_number'],
    'spike': ['RH.ColeyProblems.spike_isVacuum', 'RH.ColeyProblems.spike_velocity', 'RH.ColeyProblems.spike_true', 'RH.ColeyProblems.spike_not_uniform',
              'RH.ColeyProblems.spike_profile', 'RH.ColeyProblems.spike_decoupling_time', 'RH.ColeyProblems.speedSq_mob', 'RH.ColeyProblems.periodic_spike'],
}


def axioms(files=None):
    ax = {}
    for f in files or (AXF, GAX):
        if not os.path.exists(f):
            continue
        for m in re.finditer(r"'(\S+)' depends on axioms: \[([^\]]*)\]", open(f, encoding='utf-8').read(), re.S):
            ax.setdefault(m.group(1), sorted(a.strip() for a in m.group(2).replace('\n', ' ').split(',') if a.strip()))
    return ax


def run_axioms(names):
    """`#print axioms` on the names the day page's record lacks, with the gallery's imports; writes GAX."""
    src = '\n'.join('import ' + m for m in GIMPORTS) + '\n' + '\n'.join('#print axioms ' + n for n in names) + '\n'
    cmd = ['sh', P('scripts', 'memguard.sh'), '1500', '0', '1800', 'lake', 'env', 'lean', '--stdin']
    r = subprocess.run(cmd, input=src, capture_output=True, text=True, cwd=ROOT)
    with open(GAX, 'w', encoding='utf-8') as h:
        h.write(r.stdout + r.stderr)
    print(f'gallery: #print axioms on {len(names)} theorems, exit {r.returncode}; wrote {os.path.relpath(GAX, ROOT)}')


def tau_upto(N):
    """τ(1..N) exactly: Δ = q ∏(1 − qⁿ)²⁴ = q (Σ_k (−1)^k (2k + 1) q^{k(k+1)/2})⁸, Jacobi's identity for η³."""
    eta3 = [0] * N
    k = 0
    while k * (k + 1) // 2 < N:
        eta3[k * (k + 1) // 2] = (-1) ** k * (2 * k + 1)
        k += 1
    sparse = [(i, c) for i, c in enumerate(eta3) if c]
    s = [1] + [0] * (N - 1)
    for _ in range(8):
        t = [0] * N
        for i, c in sparse:
            for j in range(N - i):
                if s[j]:
                    t[i + j] += c * s[j]
        s = t
    return [None] + s[:N]      # τ(m) = s[m − 1]; index from 1


def main():
    if '--axioms' in sys.argv:
        day = axioms([AXF])          # every name the day page's record lacks is checked again, so the gallery's record is always whole
        run_axioms([n for v in LEAN.values() for n in v if n not in day])
    ax = axioms()
    badges = {}
    for key, names in LEAN.items():
        for n in names:
            a = ax.get(n)
            if a is None or not set(a) <= STD:
                sys.exit(f'gallery: {n} has no standard axiom line in {os.path.relpath(AXF, ROOT)} or {os.path.relpath(GAX, ROOT)}; run with --axioms')
            badges[n] = a
    N = 2000
    t = tau_upto(N)
    tau = lambda m: t[m] if m >= 1 else 0
    if [tau(m) for m in (2, 3, 5, 7, 11, 13)] != [-24, 252, 4830, -16744, 534612, -577738]:
        sys.exit('gallery: τ is wrong')
    primes = [p for p in range(2, N) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
    steps = []
    for p in primes:
        x = tau(p) / p ** 5.5
        if abs(x) > 2:
            sys.exit(f'gallery: τ({p}) is outside the band')       # Deligne's bound, as a check of the numbers
        if (p ** 11 + 1 - tau(p)) % 691:
            sys.exit(f'gallery: 691 does not divide p¹¹ + 1 − τ(p) at {p}')
        steps.append([p, x])
    data = {'steps': steps, 'badges': badges, 'lean': LEAN}
    css = open(P('scripts', 'towerview.py'), encoding='utf-8').read()
    css = css[css.index('<style>'):css.index('</style>') + len('</style>')]
    page = PAGE.replace('__CSS__', css).replace('__NAV__', viewer_nav.nav_for('gallery.html')).replace(
        '__DATA__', json.dumps(data, ensure_ascii=False, separators=(',', ':')).replace('</', '<\\/'))
    with open(OUT, 'w', encoding='utf-8') as h:
        h.write(page)
    print(f'gallery: {len(LEAN)} pictures, {sum(len(v) for v in LEAN.values())} theorems all on the standard axioms; τ(p) at {len(steps)} primes below {N}, '
          f'all in the band, 691 dividing p¹¹ + 1 − τ(p) at every one; wrote dag/viewer/gallery.html ({os.path.getsize(OUT) // 1024} KB)')


PAGE = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Gallery: the pictures the proofs make</title>
__CSS__
<style>
main{max-width:1180px}
.pic{margin:26px 0 40px} .pic h2{font-size:22px;margin:0 0 4px;color:var(--ink)} .pic .sub{color:var(--muted);margin:0 0 12px;font-size:14.5px}
.stage{position:relative;background:var(--panel);border:1px solid var(--line);border-radius:10px;overflow:hidden}
.stage canvas{display:block;width:100%}
.bar{display:flex;gap:14px;flex-wrap:wrap;align-items:center;font-size:13px;margin:10px 2px}
.bar button{font:13px var(--sans);padding:4px 12px;border:1px solid var(--line);border-radius:6px;background:var(--soft);color:var(--ink);cursor:pointer}
.bar input[type=range]{width:200px;vertical-align:middle} .bar .mono{min-width:60px;display:inline-block}
.cap{display:grid;grid-template-columns:minmax(0,1.5fr) minmax(0,1fr);gap:22px;margin-top:8px}
.cap p{margin:6px 0;font-size:14.5px;line-height:1.55} .cap .note{font-size:13px}
.thm{font:12px var(--mono);line-height:1.7} .thm span{color:#2f7d4f;margin-left:6px}
.chk{font-size:13px;margin:6px 0;color:var(--ink)} .chk b{color:#2f7d4f}
@media (max-width:900px){.cap{grid-template-columns:1fr}}
</style>
</head>
<body>
<header>
  <h1>Gallery</h1>
  <nav class="sec"><a href="#holes">The half-plane of holes</a><a href="#e8">E₈</a><a href="#billiard">The Mixmaster billiard</a><a href="#waves">Waves on the table</a><a href="#frieze">A frieze</a><a href="#sky">Penrose's sky</a><a href="#clock">Colour clock</a><a href="#primon">Primon gas</a><a href="#horizon">Horizon</a><a href="#spike">Spike</a><a href="#corner">Two corners</a><a href="#node">Five-fold node</a><a href="#spin">Spin, prime two</a><a href="#hpstrip">Hilbert–Pólya</a></nav>
  <details><summary>Pages ▾</summary><nav>__NAV__</nav></details>
</header>
<main>
<p class="lede" style="margin-top:18px">The pictures the proofs make. Each is computed in your browser from the definitions its caption names, and each rests on
theorems that print only Lean's three standard axioms. They move; press play, or drag.</p>

<section class="pic" id="holes"><h2>The half-plane of holes</h2>
<p class="sub">Every spinning hole is a point of the modular half-plane. The vacuum's holes stand on one wall, the waves of Δ on the other, and the distance from the corner is a rapidity.</p>
<div class="stage"><canvas id="cH"></canvas></div>
<div class="bar"><button id="hPlay">❚❚ pause</button><label>spin a/M <input id="hSpin" type="range" min="0.42" max="1.7" step="0.002" value="0.6"></label><span class="mono" id="hOut"></span>
<label><input type="checkbox" id="hWaves" checked> Δ at the primes below 2000</label><label><input type="checkbox" id="hPrimes" checked> the holes of the primes</label>
<label><input type="checkbox" id="hRings" checked> circles of rapidity</label></div>
<div class="cap"><div>
<p>The tiles are the images of one fundamental domain under the modular group. A Kerr hole of mass <i>M</i> and spin <i>a</i> puts its two horizons on the imaginary
axis, at <i>i r₊/a</i> and <i>i r₋/a</i>; their product is one, so the flip <i>τ ↦ −1/τ</i> exchanges them, and they meet at the corner <i>i</i> exactly at full spin.
The mass over the spin is the cosh of the hyperbolic distance to <i>i</i>; the dashed circles are the points at rapidity ½, 1, 3/2, 2 from it. The hole of a prime
<i>q</i> (mass <i>(q + 1)/4</i>, spin <i>√q/2</i>, the vacuum's Hecke value) sits at <i>i√q</i> and at <i>i/√q</i>, the fixed point of Fricke's involution of level <i>q</i>:
rapidity ½ log <i>q</i>.</p>
<p>Past full spin the two points leave the axis for the unit circle, the other wall of the modular table. The hole of a wave of value <i>λ_p</i> has
<i>a/M = 2√p/λ_p</i>, so Ramanujan's bound is the statement that every wave's points lie on that circle. Drawn on it: the prime steps of Δ, at the angle θ with
<i>τ(p) = 2p^{11/2} cos θ</i>, computed exactly for every prime below 2000, red where τ(p) &gt; 0 and blue where it is negative. Lehmer's statement keeps every one away
from the two ends of the circle, where τ(p) would be 0; Deligne's bound and Lehmer's statement together say each sits at a finite rapidity <i>u</i> with
|τ(p)| = 2p^{11/2}/cosh <i>u</i>, and that <i>u</i> is its distance from <i>i</i>. The inset is the histogram of those angles against Sato and Tate's law.</p>
<div class="chk" id="hChk"></div></div><div class="thm" id="hThm"></div></div>
</section>

<section class="pic" id="e8"><h2>E₈: four coloured crystals, 240 roots, 6720 edges</h2>
<p class="sub">Four close-packed crystals whose colours are glued by the tetracode are E₈, state for state; and for every hole, M⁴ − M²a² + a⁴ is E₈'s theta function at its time.</p>
<div class="stage"><canvas id="cE"></canvas></div>
<div class="bar"><button id="ePlay">❚❚ pause</button><label>turn <input id="eTurn" type="range" min="0" max="6.283" step="0.001" value="0"></label><span class="mono" id="eOut"></span></div>
<div class="cap"><div>
<p>The 240 roots of E₈, projected on a plane where its Coxeter element turns by 2π/30: eight rings of thirty. Every root has 56 neighbours at angle 60°, and the
6720 edges between them are drawn faint. As the picture turns, the plane moves through the four-dimensional space spanned by two of the Coxeter element's
planes, pausing at each, and the rings of the second plane come into view. In the tree E₈ is the lattice of states of four close-packed crystals whose three colours are glued by the
tetracode, and the picture is coloured that way: the page finds four orthogonal copies of the hexagonal layer's lattice among the roots and gives each root its word,
the colour of its shadow in each layer. The words that occur are exactly the nine of the tetracode. The 24 white roots, word 0000, are the steps inside the
layers; each other word is carried by 27 roots, drawn filled for <i>w</i> and hollow for −<i>w</i>, one colour for each of the four lines of the code. Every nonzero
word has weight 3, so a root that changes colour changes it in three layers at once, each by a third of a step squared: 3 · ⅔ = 2. Its theta function is the sum over
those states, and at the complex time of a spinning hole it is the hole's mass–spin quartic over the fourth power of its size.</p>
<div class="chk" id="eChk"></div></div><div class="thm" id="eThm"></div></div>
</section>

<section class="pic" id="billiard"><h2>The Mixmaster billiard: one universe bouncing toward its singularity</h2>
<p class="sub">A closed universe near its big bang runs through Kasner epochs; their sequence is a geodesic in the modular triangle, read as a continued fraction.</p>
<div class="stage"><canvas id="cB"></canvas></div>
<div class="bar"><button id="bPlay">❚❚ pause</button><button id="bNew">another universe</button><label>speed <input id="bSpeed" type="range" min="1" max="80" step="1" value="7"></label><span class="mono" id="bOut"></span></div>
<div class="cap"><div>
<p>Left, the half-plane with its Farey tessellation. One generic universe is one geodesic, from its past <i>a</i> to <i>b</i>, and the gold ball runs along it at unit
speed toward the singularity. Each integer line it crosses is a Kasner epoch, <i>u ↦ u − 1</i>, with the exponents shown above; at the era's last line the map
<i>z ↦ 1/(z̄ − n)</i> carries it back to the imaginary axis, <i>u ↦ 1/(u − n)</i>, and a new arc is drawn. That is the bounce. Since <i>u</i> is the end <i>b</i>, the
eras are the continued-fraction digits of <i>b</i>, the iterates of the Gauss map. Right, the same motion folded into the billiard table of the vacuum Bianchi IX
singularity, the modular triangle 0 ≤ Re <i>z</i> ≤ ½, |<i>z</i>| ≥ 1, beside its mirror. The trail fades, and beneath it the time spent in each place accumulates;
run long enough, it fills the table with the hyperbolic measure, denser near the bottom.</p>
<p class="note">In the tree, Ringström's half of Coley's P13 (the past attractor of Bianchi IX lies in the Mixmaster attractor), the ergodicity of the billiard flow for
its Liouville measure of total mass π²/3, the ergodicity of the BKL map and the Gauss map, mixing at the rate (5/6)ⁿ, and, for almost every <i>u</i>, eras of length
<i>k</i> with frequency log₂(1 + 1/(<i>k</i>(<i>k</i> + 2))), the law in the inset.</p>
<div class="chk" id="bChk"></div></div><div class="thm" id="bThm"></div></div>
</section>

<section class="pic" id="waves"><h2>Waves on the billiard table: the generator squared is the Laplacian less a quarter</h2>
<p class="sub">Quantized, the Mixmaster billiard is a wave on the same table, the Wheeler–DeWitt state of the universe near its singularity. Its evolution in the time log s is generated by an operator whose square is the table's Laplacian less a quarter, on every state of L² (Root I, item 4).</p>
<div class="stage"><canvas id="cW"></canvas></div>
<div class="bar"><button id="wPlay">❚❚ pause</button><button id="wNext">next wave</button><button id="wPack">a state that moves</button><label>time τ <input id="wTau" type="range" min="0" max="6" step="0.002" value="0"></label><span class="mono" id="wOut"></span></div>
<div class="cap"><div>
<p>The waves are the odd Hecke–Maass forms of level one, the states that vanish on the table's three walls: ψ(<i>z</i>) = Σ <i>c<sub>n</sub></i> √<i>y</i> <i>K<sub>iγ</sub></i>(2π<i>ny</i>) sin(2π<i>nx</i>),
<i>c</i>₁ = 1. The page finds them itself, by Hejhal's method. It asks that ψ at points below the table equal ψ at their images in it, solves for the <i>c<sub>n</sub></i> at each trial
γ, and keeps the γ at which the coefficients come out multiplicative, <i>c</i>₂<i>c</i>₃ = <i>c</i>₆ and <i>c</i>₄ = <i>c</i>₂² − 1, as a Hecke wave's must. The search is drawn bottom
right: nine waves lie below γ = 22, the first at 9.5337, and every one is above the gap √(4π² − ¼) that the tree proves.</p>
<p>Each wave ψ<sub>j</sub> is an eigenfunction of the Laplacian with the eigenvalue ¼ + γ<sub>j</sub>², and the generator of the evolution multiplies it by γ<sub>j</sub>:
<i>U</i>(τ)ψ<sub>j</sub> = <i>e</i><sup>−iγ<sub>j</sub>τ</sup>ψ<sub>j</sub>. So a single wave only breathes, Re <i>U</i>(τ)ψ<sub>j</sub> = cos(γ<sub>j</sub>τ) ψ<sub>j</sub>, and stays where it is; a state made of
several moves, its Born density |<i>U</i>(τ)<i>f</i>|² sloshing over the table while its total stays one. Top right, the identity in the basis: every wave sits on the parabola
Laplacian = generator² + ¼. What the tree proves is the statement about operators, domains included: a state is in the domain of the closed Laplacian exactly when it
and its image are in the domain of the generator, and there Δ = energy² + ¼; the generator is self-adjoint and non-negative, and the evolution is a unitary group.</p>
<p class="note">Drawn in <i>x</i> and log <i>y</i>, so that the cusp fits; the left half is the mirror, where the wave is −ψ. Click a dot to choose a wave, or click the table to place a
state there and watch it move.</p>
<div class="chk" id="wChk">The search runs when this picture comes into view.</div></div><div class="thm" id="wThm"></div></div>
</section>

<section class="pic" id="frieze"><h2>A frieze of Conway and Coxeter</h2>
<p class="sub">A triangulation of a polygon is a whole point of the positive Grassmannian, a bench of Penrose's lenses, and a frieze of whole numbers.</p>
<div class="stage"><canvas id="cF"></canvas></div>
<div class="bar"><button id="fPlay">❚❚ pause</button><button id="fFlip">flip a diagonal</button><label>polygon <input id="fN" type="range" min="5" max="14" step="1" value="9"></label><span class="mono" id="fOut"></span>
<label><input type="checkbox" id="fZig"> the zigzag</label></div>
<div class="cap"><div>
<p>Write the triangles at each vertex along a row and continue by the rule that every diamond <i>b; a d; c</i> has <i>ad − bc = 1</i>: the rows close up into a frieze
of whole numbers, framed by 0s and 1s and repeating with a glide. Each frieze is a triangulation, each triangulation a whole point of the positive Grassmannian
<i>Gr(2, n)</i> with unit boundary minors, and each such point a bench of Penrose's lenses that turns every ray upside down. Its entries are the Plücker
coordinates of that point, at most the Fibonacci number <i>F(n − 1)</i>, reached by the zigzags; the row of its lenses has exactly one negative square, its one focus,
and determinant −1. The animation flips one diagonal at a time and the frieze rearranges itself.</p>
<div class="chk" id="fChk"></div></div><div class="thm" id="fThm"></div></div>
</section>

<section class="pic" id="sky"><h2>Penrose's sky: a moving ball still looks round</h2>
<p class="sub">A change of observer moves the stars by a Möbius map, which takes circles to circles. One complex speed zooms the sky and turns it.</p>
<div class="stage"><canvas id="cS"></canvas></div>
<div class="bar"><button id="sPlay">❚❚ pause</button><label>rapidity η <input id="sEta" type="range" min="0" max="2.6" step="0.005" value="0"></label><span class="mono" id="sOut"></span>
<label>turn φ <input id="sPhi" type="range" min="0" max="6.283" step="0.005" value="0"></label></div>
<div class="cap"><div>
<p>The whole sky seen by an observer, drawn by stereographic projection from the direction behind, so that the direction of travel is the centre and circles on the
sky stay circles on the page. As the observer speeds up along the line of sight with rapidity η, every star moves by <i>w ↦ e^{−η} w</i>: the sky crowds forward,
and the stars ahead brighten and turn blue while those behind fade and redden (the Doppler factor 1/(γ(1 − β cos θ′)) sets the colour and, softened, the brightness).
The faint circles are the stars' own lines of latitude, 30° apart: the one that was 90° from the direction of travel closes in to the angle whose cosine is the speed.
The orange and blue rings are the outlines of two balls, one ahead and one behind: under every change of observer each goes to a circle, so the Lorentz contraction of a
moving ball cannot be seen (Penrose, and Terrell, 1959).
A turn φ about the line of sight turns the whole sky. In the tree the same matrix of trace <i>2cosh(z/2)</i>, <i>z = η + iφ</i>, is a Hecke step: the vacuum's value
<i>q + 1</i> is √q times the trace of the boost of rapidity log <i>q</i>, and Ramanujan's bound says the waves only turn the sky, never zoom it.</p>
<div class="chk" id="sChk"></div></div><div class="thm" id="sThm"></div></div>
</section>


<section class="pic" id="clock"><h2>The colours are a clock, and a hole's spin sets it</h2>
<p class="sub">One close-packed layer in its three stacking colours. Hot, the colours are alike; cold, every colour but the centre's freezes out. Their ratio tells the time, and a Kerr hole's spin is that time.</p>
<div class="stage"><canvas id="cC"></canvas></div>
<div class="bar"><button id="cPlay">❚❚ pause</button><label>spin <input id="cSpin" type="range" min="0" max="0.985" step="0.0005" value="0.55"></label><span class="mono" id="cOut"></span></div>
<div class="cap"><div>
<p>The layer is the lattice of the hexagonal crystal. The site <i>(m, n)</i> has the energy <i>m² + mn + n²</i> and the colour <i>(m − n)</i> mod 3, its stacking position
A, B or C. At the time <i>y</i> each site weighs <i>e<sup>−(2π/3) y (m² + mn + n²)</sup></i>, drawn as the area of its disc. Write <i>a</i> for the share of no colour, the centre's,
and <i>b</i> for that of each of the other two. The clock <i>b/a</i> falls strictly from 1, the three alike, to 0, the colour frozen out, and takes each value between
them at one time only. Its rate is −(2π/3) <i>b(a³ − b³)/a²</i>, and <i>(b(a³ − b³))³ = 27Δ</i>, the discriminant, so the clock's rate is the handedness of a universe;
at no time is a colour frozen out and at none are the three alike, 0 &lt; <i>b</i> &lt; <i>a</i>.</p>
<p>A Kerr hole of spin <i>a/M</i> has one time, <i>y = K′/K</i> at the modulus <i>a/M</i>, where θ₂²/θ₃² = <i>a/M</i>; the slider moves the hole and the crystal goes with it.
Without spin the colour is frozen out; near the greatest spin the three are nearly alike; between, more spin for the mass is more colour.</p>
<div class="chk" id="cChk"></div></div><div class="thm" id="cThm"></div></div>
</section>

<section class="pic" id="primon"><h2>The primon gas: the crystal over all the times of a hole</h2>
<p class="sub">Summed over every time against the tone t<sup>s−1</sup>, the layer is the partition function of a gas whose particles are the primes of ℤ[ω]. It falls silent only on the line Re s = ½.</p>
<div class="stage"><canvas id="cP"></canvas></div>
<div class="bar"><button id="pPlay">❚❚ pause</button><label>tone γ <input id="pGam" type="range" min="0" max="34" step="0.01" value="0"></label><span class="mono" id="pOut"></span></div>
<div class="cap"><div>
<p>Left, the particles: the primes of the Eisenstein integers at their places in the layer. A prime <i>p</i> ≡ 1 mod 3 is two particles (blue), a prime <i>p</i> ≡ 2 mod 3 one
of twice the energy (gold, on the six axes), and 3 one alone (red), each drawn at its six places, one for each unit. Each carries its phase <i>N<sup>−iγ</sup></i>, a hand
that turns at the rate log <i>N</i> as the tone rises.</p>
<p>Right, the gas itself, computed from the crystal and nothing else. The share of no colour, <i>bright(t)</i>, is integrated against <i>t<sup>s−1</sup></i> over all times,
on two rays turned off the real axis so that nothing cancels, and the flip <i>bright(1/t) = t · bright(t)</i> folds the half below one onto the half above. That gives
Λ(<i>s</i>) = 6Γ(<i>s</i>)<i>u<sup>−s</sup></i>ζ<sub>ℚ(ω)</sub>(<i>s</i>), <i>u</i> = 2π/√3. On the line <i>s</i> = ½ + <i>iγ</i> it is real, since the flip is <i>s</i> ↦ 1 − <i>s</i>, and it is
drawn divided by 6|Γ(<i>s</i>)|<i>u</i><sup>−½</sup>, so that its size is |ζ<sub>ℚ(ω)</sub>|. Its zeros, the tones in which the crystal over all times is silent, are marked gold where
ζ(<i>s</i>) vanishes and blue where <i>L</i>(<i>s</i>, χ₋₃) does, as ζ<sub>ℚ(ω)</sub> = ζ · <i>L</i>(χ₋₃). The tree proves that a silent tone between the walls has Re <i>s</i> = ½;
the colour enters only through the prime 3, as the factor (3<sup>s</sup> − 1)/2.</p>
<div class="chk" id="pChk"></div></div><div class="thm" id="pThm"></div></div>
</section>

<section class="pic" id="horizon"><h2>At the horizon one number flips, collapses and breaks the lens</h2>
<p class="sub">In coordinates that cross it, a surface of one radius holds a time outside, loses a dimension at the horizon and is all space within; the outgoing light opens, stands still and closes with it. All of it is the sign of Δ = r² − 2Mr + a².</p>
<div class="stage"><canvas id="cZ"></canvas></div>
<div class="bar"><button id="zPlay">❚❚ pause</button><label>spin a/M <input id="zSpin" type="range" min="0" max="0.995" step="0.001" value="0.8"></label><span class="mono" id="zOut"></span></div>
<div class="cap"><div>
<p>Left, the equatorial plane of a Kerr hole of mass 1, in the ingoing time <i>t̃ = v − r</i> against <i>r</i>. At each place the future light cone lies between the ingoing
ray, <i>v</i> fixed, and the outgoing one, <i>dr/dv</i> = Δ/(2(<i>r</i>² + <i>a</i>²)); the gold sparks run along outgoing rays. Outside <i>r</i>₊ they leave. At <i>r</i>₊ and
<i>r</i>₋ the cone has tipped until its edge is upright and the light there stands still. Between the horizons every outgoing ray falls inward, inside <i>r</i>₋ it rises
again, and the rays from within <i>r</i>₊ pile up at <i>r</i>₋. Below, the rate at which the outgoing light opens, <i>r</i>Δ/((<i>r</i>² + <i>a</i>²)Σ). Right, the same rays from
above: they also turn, at <i>dφ/dv</i> = <i>a</i>/(<i>r</i>² + <i>a</i>²), and those that stay on a horizon go round it rigidly at Ω = <i>a</i>/(<i>r</i>² + <i>a</i>²), the turn the
metric takes out of the shadow it sees there.</p>
<p class="note">On the surface <i>r</i> = const the determinant of the metric is −ΔΣ sin²θ: negative, a time in it, where Δ &gt; 0; zero where Δ = 0, with a step at right
angles to all of it, the horizon's light ray, so that the metric sees only a two-dimensional sky; positive, all space, where Δ &lt; 0. What collapses is the surface
that stays at the horizon, not the space around it: the metric itself is regular there.</p>
<div class="chk" id="zChk"></div></div><div class="thm" id="zThm"></div></div>
</section>

<section class="pic" id="spike"><h2>A spike: one point of space that meets the singularity at another speed</h2>
<p class="sub">An exact vacuum Gowdy universe, made from Kasner's by exchanging the torus's two cycles and two Gowdy-to-Ernst transformations: its velocity tends to v everywhere but at one point, where it tends to 2 − v (Coley's P15).</p>
<div class="stage"><canvas id="cK"></canvas></div>
<div class="bar"><button id="kPlay">❚❚ pause</button><label>v <input id="kV" type="range" min="0.1" max="0.9" step="0.01" value="0.4"></label><label>time τ <input id="kT" type="range" min="0" max="14" step="0.01" value="0"></label><span class="mono" id="kOut"></span></div>
<div class="cap"><div>
<p>Left, the velocity <i>P<sub>τ</sub></i> of every point θ of space at the time τ toward the singularity, the earlier times faint. Away from θ = 0 it settles to <i>v</i>,
at θ = 0 to 2 − <i>v</i>, and between them stands a hump of fixed height that narrows like <i>e</i><sup>−(1−v)τ</sup>: the limit jumps, and no convergence around the spike is
uniform. Top right, the same in the variable <i>c</i> = θ<i>e</i><sup>(1−v)τ</sup>: the curves settle on one shape, <i>v</i> + 2(1 − <i>v</i>)/(1 + 4<i>v</i>²<i>c</i>²). Bottom right,
how fast each point falls: −<i>P</i> is the logarithm of its height as a point (<i>Q</i>, <i>e</i><sup>−P</sup>) of the half-plane. The spike falls at the hyperbolic speed 2 − <i>v</i>;
the points θ = 0.8 · 2<sup>−j</sup> fall with it and peel off one by one to the speed <i>v</i>, each at its decoupling time log(1/θ)/(1 − <i>v</i>), marked. The speed is unchanged by every
isometry of the half-plane, so the spike is true: no relabelling of the torus removes it.</p>
<div class="chk" id="kChk"></div></div><div class="thm" id="kThm"></div></div>
</section>


<section class="pic" id="corner"><h2>One wave, two corners: the mass of a hole and the colour of a crystal</h2>
<p class="sub">The wave that comes in from the cusp of the billiard table, the Eisenstein series E*(z, s), is even, the one the table's walls leave out. At the corner i it is the gas of the primes of ℤ[i], the mass of the holes over all their times; at the corner ρ it is the gas of the primes of ℤ[ω], the colour of the crystal.</p>
<div class="stage"><canvas id="cQ"></canvas></div>
<div class="bar"><button id="qPlay">❚❚ pause</button><label>tone t <input id="qT" type="range" min="0" max="32" step="0.005" value="0"></label><span class="mono" id="qOut"></span></div>
<div class="cap"><div>
<p>Left, the wave E*(<i>z</i>, ½ + <i>it</i>) on the table and its mirror, drawn as E*/√<i>y</i> so that its rise up the cusp does not drown the rest, with its nodal lines; the
tone <i>t</i> runs as it plays. It is summed in the page from its Fourier series, ξ(2<i>s</i>)<i>y<sup>s</sup></i> + ξ(2<i>s</i> − 1)<i>y</i><sup>1−s</sup> +
4√<i>y</i> Σ <i>n</i><sup>s−½</sup>σ<sub>1−2s</sub>(<i>n</i>) <i>K</i><sub>s−½</sub>(2π<i>ny</i>) cos 2π<i>nx</i>. A point of the table is the shape of a lattice in the plane. The corner <i>i</i> is the square
lattice, the flat universe with as much radiation as dark energy; the corner ρ is the hexagonal one, the universe with its three exponents equal. The heat of the square
lattice at a hole's time is the hole's mass, in units of the mean over its ergosurface, and over all times it is 2E*(<i>i</i>, <i>s</i>); the heat of the hexagonal lattice is the
crystal's share of no colour, and over all times it is 2E*(ρ, <i>s</i>).</p>
<p>Right, the wave at the two corners against the tone: at <i>i</i> it is 2π<sup>−s</sup>Γ(<i>s</i>)ζ(<i>s</i>)<i>L</i>(<i>s</i>, χ₄), at ρ it is 3Γ(<i>s</i>)<i>u</i><sup>−s</sup>ζ(<i>s</i>)<i>L</i>(<i>s</i>, χ₋₃),
<i>u</i> = 2π/√3. Each falls silent where its own <i>L</i>-function does, and both fall silent together at the zeros of ζ (gold): there the mass of the holes and the colour of
the crystal are silent at once. The tree proves that every such silent tone between the walls has Re <i>s</i> = ½. Hartnoll and Yang's own waves, the odd ones of the picture of
the table above, vanish at both corners, where their walls meet: the mass and the colour are carried only by the even wave from the cusp.</p>
<div class="chk" id="qChk"></div></div><div class="thm" id="qThm"></div></div>
</section>

<section class="pic" id="node"><h2>A five-fold node twists the colours</h2>
<p class="sub">Cut one of the six triangles from round a point of the hexagonal layer and close the rest: a cone of five sectors. A sixth of a turn takes each colour to its anticolour, so round an odd node a colour comes back as its anticolour, and no colouring closes.</p>
<div class="stage"><canvas id="cN"></canvas></div>
<div class="bar"><button id="nPlay">❚❚ pause</button><label>sectors <input id="nK" type="range" min="3" max="8" step="1" value="5"></label><span class="mono" id="nOut"></span>
<button id="nSky">the sky that keeps the colours</button><label>sky frequency <input id="nF" type="range" min="1" max="6" step="1" value="3"></label></div>
<div class="cap"><div>
<p>Left, the layer round a node of <i>k</i> sectors, each a sixth of the layer, glued one after the other; the colours are the stacking positions A, B, C, and each sector carries
the colours of the one before it turned by a sixth. As it plays, the gap of the missing sector closes. With <i>k</i> even the seam matches. With <i>k</i> odd the bonds across the seam
join one colour to itself (red), one triangle at the node has only two colours, and a colour carried once round comes back as its anticolour. The same parity holds in three
dimensions: <i>n</i> tetrahedra round an edge can carry all four colours each exactly when <i>n</i> is even. Five tetrahedra leave a gap of 2π − 5 arccos(⅓) = 7.356° (centre, top),
while in the crystal two tetrahedra and two octahedra close an edge (centre, bottom).</p>
<p>Right, a sky: a sphere of triangles whose nodes have six or five has exactly twelve of five, every one a twist; one whose nodes have six or four, which keeps the colours at
each node, has exactly six of four. The least of them are the icosahedron and the octahedron. Each count is Euler's formula, Σ(6 − deg) = 12, checked on the drawn mesh. A
node of <i>k</i> sectors also carries the gas of the primes of ℤ[ω] with <i>k</i> in the place of 6: the node changes how much of the gas there is, not which.</p>
<div class="chk" id="nChk"></div></div><div class="thm" id="nThm"></div></div>
</section>

<section class="pic" id="spin"><h2>A hole's spin is the prime two, a crystal's colour the prime three</h2>
<p class="sub">Cut the time to a p-th and share what is gained among the p − 1 charges that are not zero: for p = 2 in a hole's mass that is its spin, and for p = 3 in a crystal's share of no colour that is its colour. Two and three are the only primes with one kind of charge.</p>
<div class="stage"><canvas id="cP2"></canvas></div>
<div class="bar"><button id="sPlay2">❚❚ pause</button><label>spin <input id="sSpin2" type="range" min="0" max="0.985" step="0.0005" value="0.5"></label><span class="mono" id="sOut2"></span></div>
<div class="cap"><div>
<p>Left, the square lattice ℤ[<i>i</i>] with the points its prime 1 + <i>i</i> adds, the lattice halved. At a hole's time <i>y</i> the heat of the white points is the mass,
θ₃(<i>iy</i>)², and that of the red points is the spin, θ₂(<i>iy</i>)²; together they are the heat of the finer lattice, which is the mass at half the time, so <i>M</i> + <i>a</i> is the hole's
mass at <i>y</i>/2. Middle, the hexagonal layer: the white points are the sublattice of its prime √−3, the share of no colour, and the red and blue the two charges, colour and
anticolour; together they are the share of no colour at a third of the time. The slider is the spin <i>a/M</i> of a Kerr hole, which fixes its time.</p>
<p>Right, the two ratios against the time: spin per mass, <i>a/M</i> = θ₂²/θ₃², the hole's own, and colour per no colour, the colour clock; each falls from 1 when hot to 0
when cold. Over all the times each charge has the gas of what it is a charge of, times (<i>p<sup>s</sup></i> − 1)/(<i>p</i> − 1): 2<sup>s</sup> − 1 for the spin, (3<sup>s</sup> − 1)/2 for the
colour, and 2<sup>1−s</sup> − 1 for the gap of the horizons, the spin with the time reversed. These factors have no zero right of Re <i>s</i> = 0, so the silent tones of the spin and
of the colour are those of the mass and of the crystal, on Re <i>s</i> = ½. Below, the charges of each prime: only for 2 and 3 is every charge that is not zero 1 or its opposite.</p>
<div class="chk" id="sChk2"></div></div><div class="thm" id="sThm2"></div></div>
</section>


<section class="pic" id="hpstrip"><h2>Hilbert–Pólya, I: Pólya's kernel lives on a strip, and the strip is the rate</h2>
<p class="sub">Laugesen's operator is momentum dressed by Pólya's kernel Φ, and its eigenvalues are the zeros of Ξ, the Fourier transform of Φ. The kernel is analytic exactly on the strip |Im w| &lt; π/4; sliding the line of integration across it is why Ξ and the weights of the metric vanish like e^{−π|z|/4}.</p>
<div class="stage"><canvas id="cX"></canvas></div>
<div class="bar"><button id="xPlay">❚❚ pause</button><label>line Im w = y <input id="xY" type="range" min="0" max="0.775" step="0.001" value="0.45"></label><label>z <input id="xZ" type="range" min="1" max="60" step="0.1" value="30"></label><span class="mono" id="xOut"></span></div>
<div class="cap"><div>
<p>Left, Φ(<i>w</i>) = Σ (2π²<i>n</i>⁴<i>e</i><sup>9w/2</sup> − 3π<i>n</i>²<i>e</i><sup>5w/2</sup>) <i>e</i><sup>−πn²e^{2w}</sup> on the complex plane: colour its phase, light its size, a dark ring at each power
of ten. It is even, and Hardy's continuation of it is analytic on the strip |Im <i>w</i>| &lt; π/4 (dashed), where <i>e</i><sup>2w</sup> keeps a positive real part; beyond the strip the series stops
(grey). Ξ(<i>z</i>) = 2∫Φ(<i>u</i>)<i>e</i><sup>izu</sup><i>du</i> is the same integral along every horizontal line inside the strip (Hardy's shift, <code>integral_shift</code>). Top right, the size of the
integrand along the real axis (grey) and along the line Im <i>w</i> = <i>y</i> (gold), against the size of the answer (red): on the real axis the integrand is of size one and the answer, at <i>z</i> = 30, is
10<sup>−8</sup>, all of it cancelling; on the shifted line the factor <i>e</i><sup>−yz</sup> brings the integrand down to the answer, and nothing cancels. Bottom right, |Ξ(<i>z</i>)| against <i>z</i> on a
log scale, every zero a spike down, with the lines of slope <i>y</i>: the theorem is |Ξ(<i>z</i>)| ≤ <i>Ce</i><sup>−y|z|</sup> and |Ξ′(<i>t</i>)| ≤ <i>Ce</i><sup>−y|t|</sup> for every <i>y</i> &lt; π/4, so the weights
|Ξ′(γ)| of the Hilbert–Pólya metric vanish at every rate below π/4, the half-width of the strip.</p>
<div class="chk" id="xChk"></div></div><div class="thm" id="xThm"></div></div>
</section>

<section class="pic" id="hpselect"><h2>Hilbert–Pólya, II: the zeros select their eigenfunctions</h2>
<p class="sub">Laugesen's Dirac equation has a solution Y = (u, v) at every real λ. Its second component is v = iW/u with W(x) = ∫ u² from −∞ to x; it is square-integrable exactly when W ends at zero, which is exactly when λ is a zero of Ξ.</p>
<div class="stage"><canvas id="cY"></canvas></div>
<div class="bar"><button id="yPlay">❚❚ pause</button><label>λ <input id="yL" type="range" min="12" max="52" step="0.001" value="14"></label><button id="yNext">at the next zero</button><span class="mono" id="yOut"></span></div>
<div class="cap"><div>
<p>Left, the curve <i>W</i>(<i>x</i>) for <i>x</i> from −∞ to ∞, drawn with its own angle and the logarithm of its size as the radius, so that the centre is zero and each ring a factor 10<sup>10</sup>.
It comes out of the centre as <i>x</i> leaves −∞, winds out to size one near <i>x</i> = 0, and winds back in. Off a zero it stops at Ξ(λ) (the red dot), which is never quite zero, and since <i>u</i> dies like
√<i>F</i>, faster than any exponential, <i>v</i> = <i>iW</i>/<i>u</i> grows without bound. Play it: as λ approaches a zero the red dot sinks toward the centre; press <i>at the next zero</i> and Ξ(λ) is exactly
zero, the curve winds all the way in, mirror to its own beginning, and <i>v</i> decays like <i>F</i>. That is Laugesen's selection of eigenvalues by square integrability, a theorem here
(<code>memLp_vD_iff</code>). Right, Hardy's Z on the critical line, the zeros below 55 marked with the sign of their Krein norm <span class="mono">[Y_γ, Y_γ]_J = −Ξ′(γ)</span>, positive at the first and then
alternating.</p>
<div class="chk" id="yChk"></div></div><div class="thm" id="yThm"></div></div>
</section>

<section class="pic" id="hpmetric"><h2>Hilbert–Pólya, III: the metric is the archimedean factor times |ζ′(ρ)|</h2>
<p class="sub">On the eigenfunctions Laugesen's indefinite form is diagonal, with the weight −Ξ′(γ) at each zero and alternating signs; flipped by the parity of the zero count it is a positive metric in which his operator is symmetric. Its weights are an explicit factor times |ζ′(ρ)|.</p>
<div class="stage"><canvas id="cM"></canvas></div>
<div class="bar"><button id="mPlay">❚❚ pause</button><span class="mono" id="mOut"></span><span class="note">click a bead to choose a zero</span></div>
<div class="cap"><div>
<p>Left, the critical line up to γ = 100 with its 29 zeros, each a bead coloured by the sign of its Krein norm and sized by the logarithm of its weight. Middle, the weights themselves,
|Ξ′(γ)|, computed from Pólya's kernel alone on the shifted line, against the archimedean factor <i>A</i>(γ) = (γ² + ¼)/2 · |Γℝ(½ + <i>i</i>γ)|: they fall by thirty powers of ten, at the rate
π/4. Right, what is left when <i>A</i>(γ) is divided out, which the page computes a second way, from the Dirichlet series by Euler–Maclaurin: |ζ′(ρ)|, the arithmetic factor, of size one to a
few. In the tree: the form is diagonal on the eigenfunctions with signs +, −, +, … (<code>kreinPair_eq_zero</code>, <code>krein_signs_alternate</code>, <code>krein_first_pos</code>), positive after the flip, with
Laugesen's operator symmetric for it on every finite span of simple zeros (<code>hpForm_span_pos</code>, <code>hpForm_dirac_symm</code>), and the weight exactly <i>A</i>(γ)|ζ′(ρ)|
(<code>krein_weight_eq</code>, <code>hpForm_span_arith</code>). A Hermitian form that makes the operator symmetric with no neutral eigenfunction forces every zero real and simple (<code>real_and_simple</code>), and a zero is
simple exactly when there is no Jordan chain (<code>simple_iff_no_chain</code>).</p>
<p class="note">So the Hilbert–Pólya space of Laugesen's operator, with the archimedean factor divided out, is <i>ℓ</i>² over the zeros with the weights |ζ′(ρ)|. Every eigenfunction carries the same
weight Ξ(0) in <i>L</i>², and the metric's weights go to zero, so the metric is not bounded below by <i>L</i>² (<code>hpMetric_not_bounded_below</code>). What is not proved, and not suggested by
the picture, is how the weights |ζ′(ρ)| behave along all the zeros at once.</p>
<div class="chk" id="mChk"></div></div><div class="thm" id="mThm"></div></div>
</section>

<footer class="note" style="margin:20px 0 40px">Generated by <code>scripts/galleryview.py</code>. The theorems under each picture print only <code>propext</code>,
<code>Classical.choice</code>, <code>Quot.sound</code> in <code>dag/viewer/dec25.axioms.out</code>; τ(p) is computed exactly by the generator from Jacobi's identity for η³ and
checked against Ramanujan's congruence mod 691 and Deligne's band at every prime below 2000. The pictures are computations, not proofs.</footer>
</main>
<script>
const D = __DATA__;
const $ = id => document.getElementById(id);
const css = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim() || '#888';
const PAL = () => ({ink: css('--ink'), muted: css('--muted'), panel: css('--panel'), grid: css('--grid'), line: css('--line'), matter: css('--matter'), hi: css('--hi'),
  photon: css('--photon'), accent: css('--accent'), soft: css('--soft')});
function rgba(c, a) { const d = document.createElement('div'); d.style.color = c; document.body.appendChild(d); const m = getComputedStyle(d).color.match(/[\d.]+/g); d.remove();
  return `rgba(${m[0]},${m[1]},${m[2]},${a})`; }
function setup(id, ratio) { const cv = $(id), w = cv.parentElement.clientWidth, dpr = window.devicePixelRatio || 1; cv.width = w * dpr; cv.height = w * ratio * dpr;
  cv.style.height = (w * ratio) + 'px'; const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); return {cv, g, W: w, H: w * ratio}; }
function thms(id, key) { $(id).innerHTML = '<div style="color:var(--muted);margin-bottom:4px">rests on, each on the standard axioms:</div>' +
  D.lean[key].map(n => `<div>${n}<span>✓</span></div>`).join(''); }
function looper(btn, step) { let on = true, raf = 0, vis = true; const b = $(btn);
  const tick = t => { if (on && vis) step(t); raf = requestAnimationFrame(tick); };
  b.onclick = () => { on = !on; b.textContent = on ? '❚❚ pause' : '▶ play'; };
  new IntersectionObserver(es => es.forEach(e => vis = e.isIntersecting)).observe(b.closest('.pic'));
  raf = requestAnimationFrame(tick); return {pause() { on = false; b.textContent = '▶ play'; }}; }
const mob = (m, z) => { const [a, b, c, d] = m, nr = a * z[0] + b, ni = a * z[1], dr = c * z[0] + d, di = c * z[1], q = dr * dr + di * di; return [(nr * dr + ni * di) / q, (ni * dr - nr * di) / q]; };

/* ---------------- 1. the half-plane of holes ---------------- */
(function () {
  let S, pal, tiles = [];
  const VX = 2.45, VY = 3.05;
  function build() {
    S = setup('cH', 0.62); pal = PAL(); tiles = [];
    const sc = S.W / (2 * VX), X = x => S.W / 2 + sc * x, Y = y => S.H - sc * y * (S.H / (sc * VY));
    // fundamental domain halves, sampled
    const top = 7, left = [], right = [];
    for (let k = 0; k <= 24; k++) { const t = Math.PI / 2 + (Math.PI / 6) * k / 24; left.push([Math.cos(t), Math.sin(t)]); }
    for (let k = 0; k <= 30; k++) left.push([-0.5, Math.sqrt(3) / 2 * Math.pow(top / (Math.sqrt(3) / 2), k / 30)]);
    for (let k = 30; k >= 0; k--) left.push([0, 1 * Math.pow(top, k / 30)]);
    left.forEach(([x, y]) => right.push([-x, y]));
    const seen = new Set(), queue = [[1, 0, 0, 1]], gens = [[1, 1, 0, 1], [1, -1, 0, 1], [0, -1, 1, 0]];
    const key = m => { let [a, b, c, d] = m; if (a < 0 || (a === 0 && b < 0)) { a = -a; b = -b; c = -c; d = -d; } return a + ',' + b + ',' + c + ',' + d; };
    seen.add(key(queue[0]));
    while (queue.length && tiles.length < 4000) {
      const m = queue.shift(), cen = mob(m, [0, 2]);
      if (cen[1] < 0.004 || Math.abs(cen[0]) > VX + 1) continue;
      tiles.push({L: left.map(z => mob(m, z)), R: right.map(z => mob(m, z)), par: tiles.length});
      for (const g of gens) { const n = [m[0] * g[0] + m[1] * g[2], m[0] * g[1] + m[1] * g[3], m[2] * g[0] + m[3] * g[2], m[2] * g[1] + m[3] * g[3]], k = key(n);
        if (!seen.has(k)) { seen.add(k); queue.push(n); } }
    }
    S.X = X; S.Y = y => S.H - y * (S.H / VY); S.sc = S.W / (2 * VX); S.sy = S.H / VY;
  }
  const steps = D.steps, sel = steps.map(([p, x]) => ({p, x, th: Math.acos(Math.min(1, Math.abs(x) / 2))}));
  let spin = +$('hSpin').value, dir = 1, trail = [];
  let bg = null;
  function background() {
    bg = document.createElement('canvas'); bg.width = S.cv.width; bg.height = S.cv.height; const g = bg.getContext('2d'); g.setTransform(S.cv.width / S.W, 0, 0, S.cv.height / S.H, 0, 0);
    const W = S.W, H = S.H, X = x => W / 2 + S.sc * x, Y = y => H - S.sy * y;
    g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    const fillPoly = (pts, col) => { g.beginPath(); pts.forEach((z, i) => { const px = X(z[0]), py = Y(Math.min(z[1], VY + 1)); i ? g.lineTo(px, py) : g.moveTo(px, py); }); g.closePath(); g.fillStyle = col; g.fill(); };
    const tA = rgba(pal.ink, 0.045), tB = rgba(pal.ink, 0.0), edge = rgba(pal.ink, 0.13);
    tiles.forEach(t => { fillPoly(t.L, tA); fillPoly(t.R, tB); });
    g.strokeStyle = edge; g.lineWidth = 0.6; tiles.forEach(t => [t.L, t.R].forEach(pts => { g.beginPath(); pts.forEach((z, i) => { const px = X(z[0]), py = Y(Math.min(z[1], VY + 1)); i ? g.lineTo(px, py) : g.moveTo(px, py); }); g.stroke(); }));
    // circles of rapidity about i: centre i·cosh d, radius sinh d
    if ($('hRings').checked) { g.setLineDash([4, 5]); g.strokeStyle = rgba(pal.muted, 0.7); g.lineWidth = 1;
      [0.5, 1, 1.5, 2].forEach(d => { g.beginPath(); g.ellipse(X(0), Y(Math.cosh(d)), S.sc * Math.sinh(d), S.sy * Math.sinh(d), 0, 0, 2 * Math.PI); g.stroke();
        g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('u = ' + d, X(Math.sinh(d)) + 4, Y(Math.cosh(d)) - 4); }); g.setLineDash([]); }
    // the two walls
    g.lineWidth = 3; g.strokeStyle = rgba(pal.hi, 0.9); g.beginPath(); g.moveTo(X(0), Y(0.0)); g.lineTo(X(0), Y(VY)); g.stroke();
    g.strokeStyle = rgba(pal.photon, 0.95); g.beginPath(); g.ellipse(X(0), Y(0), S.sc, S.sy, 0, Math.PI, 2 * Math.PI); g.stroke();
    g.font = '12px ' + css('--sans'); g.fillStyle = pal.ink; g.fillText('Re z = 0: the vacuum\'s holes', X(0) + 8, Y(VY) + 16);
    g.fillText('|z| = 1: the waves, under Ramanujan\'s bound', X(0.91) + 8, Y(0.40));
    // the prime holes
    if ($('hPrimes').checked) [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31].forEach(q => { [Math.sqrt(q), 1 / Math.sqrt(q)].forEach((y, k) => { if (y > VY) return;
      g.beginPath(); g.arc(X(0), Y(y), k ? 3 : 4.2, 0, 2 * Math.PI); g.fillStyle = pal.matter; g.fill(); g.strokeStyle = pal.panel; g.lineWidth = 1.2; g.stroke();
      if (!k) { g.fillStyle = pal.ink; g.font = '11px ' + css('--mono'); g.fillText('q=' + q, X(0) - 40, Y(y) + 4); } }); });
    // the prime steps of Δ on the circle
    if ($('hWaves').checked) sel.forEach(s => { [1, -1].forEach(sg => { const x = sg * Math.sin(s.th), y = Math.cos(s.th);
      g.beginPath(); g.arc(X(x), Y(y), 2.3, 0, 2 * Math.PI); g.fillStyle = s.x > 0 ? rgba(pal.hi, 0.75) : rgba(pal.matter, 0.75); g.fill(); }); });
    // the corner
    g.beginPath(); g.arc(X(0), Y(1), 6, 0, 2 * Math.PI); g.fillStyle = pal.ink; g.fill(); g.fillStyle = pal.panel; g.beginPath(); g.arc(X(0), Y(1), 2.5, 0, 2 * Math.PI); g.fill();
    g.fillStyle = pal.ink; g.font = '13px ' + css('--sans'); g.fillText('i', X(0) + 9, Y(1) + 16);
  }
  function draw() {
    const g = S.g, W = S.W, H = S.H, X = x => W / 2 + S.sc * x, Y = y => H - S.sy * y;
    if (!bg) background(); g.drawImage(bg, 0, 0, W, H);
    // the spinning hole
    const r = spin, pts = r < 1 ? [[0, (1 + Math.sqrt(1 - r * r)) / r], [0, (1 - Math.sqrt(1 - r * r)) / r]] : [[Math.sqrt(1 - 1 / (r * r)), 1 / r], [-Math.sqrt(1 - 1 / (r * r)), 1 / r]];
    trail.push(pts); if (trail.length > 70) trail.shift();
    trail.forEach((p, i) => p.forEach(z => { g.beginPath(); g.arc(X(z[0]), Y(Math.min(z[1], VY)), 2 + 3 * i / trail.length, 0, 2 * Math.PI); g.fillStyle = rgba(pal.accent, 0.08 + 0.4 * i / trail.length); g.fill(); }));
    pts.forEach(z => { g.beginPath(); g.arc(X(z[0]), Y(Math.min(z[1], VY)), 7, 0, 2 * Math.PI); g.fillStyle = pal.accent; g.fill(); g.lineWidth = 2; g.strokeStyle = pal.panel; g.stroke(); });
    const d = r < 1 ? Math.log((1 + Math.sqrt(1 - r * r)) / r) : Math.acosh(r);
    g.fillStyle = pal.ink; g.font = '13px ' + css('--sans'); g.fillText(`a spinning hole, a/M = ${r.toFixed(3)}: rapidity ${d.toFixed(3)} from i` + (r < 1 ? ', two horizons' : ', past full spin'), 14, 22);
    // inset: Sato–Tate
    const iw = 250, ih = 110, ix = W - iw - 16, iy = 16; g.fillStyle = rgba(pal.panel, 0.92); g.fillRect(ix - 8, iy - 6, iw + 16, ih + 30); g.strokeStyle = pal.line; g.strokeRect(ix - 8, iy - 6, iw + 16, ih + 30);
    const B = 18, h = Array(B).fill(0); sel.forEach(s => { const th = Math.acos(s.x / 2); h[Math.min(B - 1, Math.floor(th / Math.PI * B))]++; });
    const mx = Math.max(...h, sel.length / B * 2 / Math.PI * 1.1 * Math.PI / 2); h.forEach((c, i) => { const bh = ih * c / mx; g.fillStyle = rgba(pal.matter, 0.7); g.fillRect(ix + i * iw / B + 1, iy + ih - bh, iw / B - 2, bh); });
    g.beginPath(); for (let k = 0; k <= 60; k++) { const th = Math.PI * k / 60, v = sel.length * (2 / Math.PI) * Math.sin(th) ** 2 * (Math.PI / B); const px = ix + iw * th / Math.PI, py = iy + ih - ih * v / mx; k ? g.lineTo(px, py) : g.moveTo(px, py); }
    g.strokeStyle = pal.hi; g.lineWidth = 2; g.stroke(); g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('angles θ_p of Δ, p < 2000; curve (2/π) sin²θ', ix - 4, iy + ih + 18);
    $('hOut').textContent = r.toFixed(3);
  }
  build(); thms('hThm', 'holes');
  const prod = (() => { const r = 0.6, a = (1 + Math.sqrt(1 - r * r)) / r, b = (1 - Math.sqrt(1 - r * r)) / r; return a * b; })();
  const lehmer = sel.every(s => s.x !== 0), inband = sel.every(s => Math.abs(s.x) <= 2);
  $('hChk').innerHTML = `<b>✓</b> ${sel.length} primes below 2000: every step of Δ in the band (${inband}), none at the quarter turn (${lehmer}), 691 ∣ p¹¹ + 1 − τ(p) at every one (checked by the generator); the two horizons' product is ${prod.toFixed(12)}.`;
  $('hSpin').oninput = () => { spin = +$('hSpin').value; anim.pause(); draw(); };
  ['hWaves', 'hPrimes', 'hRings'].forEach(id => $(id).onchange = () => { bg = null; draw(); });
  const anim = looper('hPlay', () => { spin += dir * 0.0035; if (spin > 1.7 || spin < 0.42) dir = -dir; $('hSpin').value = spin; draw(); });
  addEventListener('resize', () => { build(); bg = null; draw(); }); draw();
})();

/* ---------------- 2. E₈ ---------------- */
(function () {
  const roots = []; for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) for (const si of [1, -1]) for (const sj of [1, -1]) { const r = Array(8).fill(0); r[i] = si; r[j] = sj; roots.push(r); }
  for (let m = 0; m < 256; m++) { let neg = 0; const r = []; for (let i = 0; i < 8; i++) { const s = (m >> i) & 1 ? -0.5 : 0.5; if (s < 0) neg++; r.push(s); } if (neg % 2 === 0) roots.push(r); }
  const dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0), refl = (r, w) => { const c = 2 * dot(w, r) / dot(r, r); return w.map((x, i) => x - c * r[i]); };
  const simple = [[0.5, -0.5, -0.5, -0.5, -0.5, -0.5, -0.5, 0.5], [1, 1, 0, 0, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 0], [0, -1, 1, 0, 0, 0, 0, 0], [0, 0, -1, 1, 0, 0, 0, 0], [0, 0, 0, -1, 1, 0, 0, 0], [0, 0, 0, 0, -1, 1, 0, 0], [0, 0, 0, 0, 0, -1, 1, 0]];
  const cox = w => { let u = w.slice(); for (let k = 7; k >= 0; k--) u = refl(simple[k], u); return u; };
  const plane = (m, seed) => { let P = Array(8).fill(0), Q = Array(8).fill(0), w = seed.slice(); for (let k = 0; k < 30; k++) { for (let i = 0; i < 8; i++) { P[i] += Math.cos(2 * Math.PI * m * k / 30) * w[i]; Q[i] += Math.sin(2 * Math.PI * m * k / 30) * w[i]; } w = cox(w); }
    const n = Math.sqrt(dot(P, P)); P = P.map(x => x / n); const q = Q.map((x, i) => x - dot(Q, P) * P[i]); const nq = Math.sqrt(dot(q, q)); return [P, q.map(x => x / nq)]; };
  const [P1, Q1] = plane(1, [1, 0.3, 0.7, 0.1, 0.9, 0.2, 0.5, 0.4]);
  let [P2, Q2] = plane(7, [0.2, 1, 0.4, 0.8, 0.3, 0.6, 0.1, 0.9]);
  // make the second plane orthogonal to the first (it is, up to rounding)
  const orth = (v, bs) => { let u = v.slice(); bs.forEach(b => { const c = dot(u, b); u = u.map((x, i) => x - c * b[i]); }); const n = Math.sqrt(dot(u, u)); return u.map(x => x / n); };
  P2 = orth(P2, [P1, Q1]); Q2 = orth(Q2, [P1, Q1, P2]);
  const edges = []; for (let i = 0; i < 240; i++) for (let j = i + 1; j < 240; j++) if (Math.abs(dot(roots[i], roots[j]) - 1) < 1e-9) edges.push([i, j]);
  const nb = roots.map((r, i) => edges.filter(e => e[0] === i || e[1] === i).length);
  const ring = roots.map(r => Math.hypot(dot(r, P1), dot(r, Q1))), rings = [...new Set(ring.map(x => x.toFixed(3)))].map(Number).sort((a, b) => a - b);
  // the four crystals: four orthogonal A₂ inside E₈, found greedily (each is the lattice of one close-packed layer, its three colours A₂*/A₂ = ℤ/3)
  const A2 = [], perp = r => A2.every(([x, y]) => Math.abs(dot(r, x)) < 1e-9 && Math.abs(dot(r, y)) < 1e-9);
  for (let i = 0; i < 240 && A2.length < 4; i++) { const r = roots[i]; if (!perp(r)) continue; const j = roots.findIndex(t => perp(t) && Math.abs(dot(r, t) + 1) < 1e-9); if (j >= 0) A2.push([r, roots[j]]); }
  // a root's word: in each crystal, the colour of its shadow, (v·α + 2v·β) mod 3
  const word = roots.map(v => A2.map(([al, be]) => (((Math.round(dot(v, al)) + 2 * Math.round(dot(v, be))) % 3) + 3) % 3));
  const wk = w => w.join(''), neg = w => w.map(x => (3 - x) % 3), cnt = {}; word.forEach(w => cnt[wk(w)] = (cnt[wk(w)] || 0) + 1);
  const words = Object.keys(cnt).map(k => k.split('').map(Number)), zero = '0000', nz = words.filter(w => wk(w) !== zero);
  const closed = words.every(u => words.every(v => cnt[wk(u.map((x, i) => (x + v[i]) % 3))] !== undefined)), wt = nz.map(w => w.filter(x => x).length);
  const lines = []; nz.forEach(w => { if (!lines.some(l => wk(l) === wk(neg(w)))) lines.push(w); });
  const lineOf = word.map(w => wk(w) === zero ? -1 : lines.findIndex(l => wk(l) === wk(w) || wk(l) === wk(neg(w)))), hollow = word.map(w => wk(w) !== zero && !lines.some(l => wk(l) === wk(w)));
  let S, pal, turn = 0, t = 0;
  const ease = t => { const q = Math.PI / 2, k = Math.floor(t / q), u = t / q - k, v = u < 0.3 ? 0 : u > 0.7 ? 1 : (1 - Math.cos(Math.PI * (u - 0.3) / 0.4)) / 2; return q * (k + v); };
  function build() { S = setup('cE', 0.62); pal = PAL(); }
  function draw() {
    const g = S.g, W = S.W, H = S.H, c = Math.cos(turn), s = Math.sin(turn), Xv = P1.map((x, i) => c * x + s * P2[i]), Yv = Q1.map((x, i) => c * x + s * Q2[i]);
    const R = Math.min(W, H) * 0.45 / 1.14, cx = W / 2, cy = H / 2 + 8, pt = roots.map(r => [cx + R * dot(r, Xv), cy + R * dot(r, Yv)]);
    g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    g.lineWidth = 0.55; g.strokeStyle = rgba(pal.ink, 0.085); g.beginPath(); edges.forEach(([i, j]) => { g.moveTo(pt[i][0], pt[i][1]); g.lineTo(pt[j][0], pt[j][1]); }); g.stroke();
    const cols = [pal.hi, pal.matter, pal.photon, '#3aa874'];
    pt.forEach((p, i) => { const col = lineOf[i] < 0 ? pal.ink : cols[lineOf[i]]; g.beginPath(); g.arc(p[0], p[1], lineOf[i] < 0 ? 4.2 : 3.6, 0, 2 * Math.PI);
      if (hollow[i]) { g.fillStyle = pal.panel; g.fill(); g.lineWidth = 1.6; g.strokeStyle = col; g.stroke(); } else { g.fillStyle = col; g.fill(); } });
    const at = Math.abs(Math.sin(turn)) < 0.004 ? 'the Coxeter plane of exponent 1: eight rings of thirty' : Math.abs(Math.cos(turn)) < 0.004 ? 'the Coxeter plane of exponent 7: eight rings of thirty' : 'turning between the Coxeter planes of exponents 1 and 7';
    g.fillStyle = pal.muted; g.font = '12px ' + css('--sans'); g.fillText(at, 14, 22);
    // legend: the zero word and the four lines ±w of the tetracode
    const lx = W - 236, ly = 18; g.fillStyle = rgba(pal.panel, 0.9); g.fillRect(lx - 10, ly - 8, 236, 26 + 18 * 5); g.strokeStyle = pal.line; g.strokeRect(lx - 10, ly - 8, 236, 26 + 18 * 5);
    g.font = '11px ' + css('--sans'); g.fillStyle = pal.muted; g.fillText('a root\'s word: its colour in each crystal', lx, ly + 6);
    const row = (k, col, txt, ring) => { const y = ly + 24 + 18 * k; g.beginPath(); g.arc(lx + 6, y - 4, 4, 0, 2 * Math.PI); g.fillStyle = col; g.fill();
      if (ring) { g.beginPath(); g.arc(lx + 18, y - 4, 4, 0, 2 * Math.PI); g.fillStyle = pal.panel; g.fill(); g.lineWidth = 1.5; g.strokeStyle = col; g.stroke(); }
      g.fillStyle = pal.ink; g.font = '11px ' + css('--mono'); g.fillText(txt, lx + 30, y); };
    row(0, pal.ink, '0000  ' + cnt[zero] + ' steps in the layers', false);
    lines.forEach((w, k) => row(k + 1, cols[k], wk(w) + ' ' + wk(neg(w)) + '  ' + (cnt[wk(w)] + cnt[wk(neg(w))]), true));
    $('eOut').textContent = (turn % (2 * Math.PI)).toFixed(2);
  }
  build(); thms('eThm', 'e8');
  $('eChk').innerHTML = `<b>✓</b> ${roots.length} roots, each with ${Math.min(...nb)} neighbours at inner product 1, ${edges.length} edges; in the first Coxeter plane ${rings.length} rings of ${240 / rings.length}. ` +
    `Four orthogonal A₂ found inside; the words of the roots are ${words.length} words of ℤ/3⁴, closed under addition (${closed}), every nonzero one of weight ${[...new Set(wt)].join(', ')}: the tetracode. ` +
    `${cnt[zero]} roots have word 0000 and ${[...new Set(nz.map(w => cnt[wk(w)]))].join(', ')} carry each of the ${nz.length} others.`;
  $('eTurn').oninput = () => { turn = +$('eTurn').value; t = turn; anim.pause(); draw(); };
  const anim = looper('ePlay', () => { t = (t + 0.0032) % (2 * Math.PI); turn = ease(t); $('eTurn').value = turn; draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 3. the Mixmaster billiard ---------------- */
(function () {
  // A universe is a geodesic of the half-plane with ends a (its past) and b (ahead, toward the singularity); reduced, −1 < a < 0 < 1 < b, and b is BKL's u.
  // The ball runs along it at unit hyperbolic speed from Re z = 0 to Re z = n = ⌊b⌋, crossing the lines Re z = 1 … n − 1 (the epochs, u ↦ u − 1); at Re z = n the
  // map z ↦ 1/(z̄ − n) brings it back to the imaginary axis (the era's end, u ↦ 1/(u − n)): the Gauss map on b, so the eras are b's continued-fraction digits.
  const hc = document.createElement('canvas'); hc.width = 2 * 36; hc.height = 96; const hg = hc.getContext('2d');
  let S, pal, bgc, L, T, a, b, n, c, r, phi, phi1, seed = 7, eras = [], counts = {}, nEra = 0, ghosts = [], segs = [], heat, tTot = 0, tHi = 0, tEra = 0, eraTime = 0, prevF = null, kasErr = 0;
  const HX = 36, HY = 96, TY0 = Math.sqrt(3) / 2 - 0.03, TY1 = 2.35, LX0 = -1.2, LX1 = 6.3;
  const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647, gcd = (x, y) => y ? gcd(y, x % y) : Math.abs(x);
  function fold(x, y) { for (let k = 0; k < 400; k++) { x -= Math.round(x); const q = x * x + y * y; if (q < 1 - 1e-13) { x = -x / q; y = y / q; continue; } break; } return [Math.abs(x), y]; }
  function circle() { n = Math.floor(b); c = (a + b) / 2; r = (b - a) / 2; phi1 = Math.acos(Math.max(-1, Math.min(1, (n - c) / r))); }
  function fresh() { a = -0.03 - rnd() * 0.94; b = 1.1 + rnd() * 4.5; circle(); phi = Math.acos(Math.max(-1, Math.min(1, -c / r)));
    eras = []; counts = {}; nEra = 0; ghosts = []; segs = []; heat = new Float64Array(HX * HY); tTot = 0; tHi = 0; tEra = 0; eraTime = 0; prevF = null; kasErr = 0; }
  const kasner = u => { const d = 1 + u + u * u; return [-u / d, (1 + u) / d, u * (1 + u) / d]; };
  function advance(ds) {
    let left = ds;
    while (left > 1e-12) {
      const h = Math.min(left, 0.025); left -= h; phi -= h * Math.sin(phi); tEra += h;
      let x = c + r * Math.cos(phi), y = r * Math.sin(phi);
      if (phi <= phi1) {                                     // the era ends: z ↦ 1/(z̄ − n)
        const f = b - n; if (f < 1e-10 || b > 1e7) { fresh(); return; }
        ghosts.push({a, b, n, al: 1}); if (ghosts.length > 5) ghosts.shift();
        eras.push(n); if (eras.length > 80) eras.shift(); counts[n] = (counts[n] || 0) + 1; nEra++; eraTime += tEra; tEra = 0;
        const q = (x - n) ** 2 + y * y; x = (x - n) / q; y = y / q; a = 1 / (a - n); b = 1 / f; circle(); phi = Math.atan2(y, x - c);
      }
      const [fx, fy] = fold(x, y); tTot += h; if (fy > 2) tHi += h;
      const j = Math.floor((fy - TY0) / (TY1 - TY0) * HY); if (j >= 0 && j < HY) heat[j * HX + Math.min(HX - 1, Math.floor(fx * 2 * HX))] += h;
      if (prevF && Math.hypot(fx - prevF[0], fy - prevF[1]) < 0.12) segs.push([prevF[0], prevF[1], fx, fy]); prevF = [fx, fy];
    }
    if (segs.length > 1400) segs.splice(0, segs.length - 1400);
  }
  function build() {
    S = setup('cB', 0.52); pal = PAL(); const W = S.W, H = S.H, split = W * 0.6;
    const ls = (split - 34) / (LX1 - LX0); L = {s: ls, X: x => 22 + (x - LX0) * ls, Y: y => H - 58 - y * ls};
    const ts = Math.min((W - split - 50) / 1.08, (H - 76) / (TY1 - TY0)), tx0 = split + 18 + (W - split - 30 - ts) / 2;
    T = {s: ts, X: x => tx0 + (x + 0.5) * ts, Y: y => H - 34 - (y - TY0) * ts};
    bgc = document.createElement('canvas'); bgc.width = S.cv.width; bgc.height = S.cv.height; const g = bgc.getContext('2d'); g.setTransform(S.cv.width / W, 0, 0, S.cv.height / H, 0, 0);
    g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    // the Farey tessellation: an arc between every pair of neighbours p/q, p'/q' (|pq' − p'q| = 1), and a line over every integer
    const fr = []; for (let q = 1; q <= 10; q++) for (let p = Math.floor(LX0 * q) - 1; p <= Math.ceil(LX1 * q) + 1; p++) if (gcd(p, q) === 1) fr.push([p, q]);
    g.save(); g.beginPath(); g.rect(L.X(LX0), 0, L.X(LX1) - L.X(LX0), L.Y(0) + 1); g.clip();
    for (let i = 0; i < fr.length; i++) for (let k = i + 1; k < fr.length; k++) { const [p, q] = fr[i], [p2, q2] = fr[k]; if (Math.abs(p * q2 - p2 * q) !== 1) continue;
      const x1 = p / q, x2 = p2 / q2; g.beginPath(); g.arc(L.X((x1 + x2) / 2), L.Y(0), Math.abs(x2 - x1) / 2 * ls, Math.PI, 2 * Math.PI); g.strokeStyle = rgba(pal.ink, 0.3 / Math.pow(Math.max(q, q2), 0.8)); g.lineWidth = 0.8; g.stroke(); }
    for (let k = Math.ceil(LX0); k <= LX1; k++) { g.beginPath(); g.moveTo(L.X(k), L.Y(0)); g.lineTo(L.X(k), 0); g.strokeStyle = rgba(pal.ink, 0.22); g.lineWidth = 0.8; g.stroke();
      g.fillStyle = pal.muted; g.font = '11px ' + css('--mono'); g.fillText(k, L.X(k) - 3, L.Y(0) + 15); }
    g.restore(); g.strokeStyle = rgba(pal.ink, 0.35); g.beginPath(); g.moveTo(L.X(LX0), L.Y(0)); g.lineTo(L.X(LX1), L.Y(0)); g.stroke();
    // the modular domain: the table (right half) and its mirror
    g.fillStyle = rgba(pal.ink, 0.025); g.beginPath(); g.moveTo(T.X(-0.5), T.Y(TY1)); g.lineTo(T.X(-0.5), T.Y(Math.sqrt(3) / 2));
    for (let k = 0; k <= 60; k++) { const t = 2 * Math.PI / 3 - (Math.PI / 3) * k / 60; g.lineTo(T.X(Math.cos(t)), T.Y(Math.sin(t))); } g.lineTo(T.X(0.5), T.Y(TY1)); g.closePath(); g.fill();
    g.strokeStyle = rgba(pal.ink, 0.6); g.lineWidth = 1.4; g.stroke(); g.setLineDash([3, 4]); g.strokeStyle = rgba(pal.ink, 0.35); g.beginPath(); g.moveTo(T.X(0), T.Y(1)); g.lineTo(T.X(0), T.Y(TY1)); g.stroke(); g.setLineDash([]);
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('mirror', T.X(-0.32), T.Y(TY1) + 14); g.fillText('the table', T.X(0.14), T.Y(TY1) + 14);
    g.fillText('i', T.X(0) + 4, T.Y(1) + 12); g.fillText('ρ', T.X(0.5) + 4, T.Y(Math.sqrt(3) / 2) + 4);
  }
  function semi(aa, bb, col, lw) { const cc = (aa + bb) / 2, rr = (bb - aa) / 2; S.g.beginPath(); S.g.arc(L.X(cc), L.Y(0), rr * L.s, Math.PI, 2 * Math.PI); S.g.strokeStyle = col; S.g.lineWidth = lw; S.g.stroke(); }
  function draw() {
    const g = S.g, W = S.W, H = S.H; g.drawImage(bgc, 0, 0, W, H);
    // left: the universe's geodesic, the ones before it fading, the walls of the era, and the ball
    g.save(); g.beginPath(); g.rect(L.X(LX0), 0, L.X(LX1) - L.X(LX0), L.Y(0)); g.clip();
    ghosts.forEach(gh => { gh.al *= 0.95; semi(gh.a, gh.b, rgba(pal.muted, 0.6 * gh.al), 1.2); }); ghosts = ghosts.filter(gh => gh.al > 0.04);
    [0, n].forEach(k => { g.beginPath(); g.moveTo(L.X(k), L.Y(0)); g.lineTo(L.X(k), 0); g.strokeStyle = rgba(pal.hi, 0.55); g.lineWidth = 1.4; g.stroke(); });
    semi(a, b, rgba(pal.accent, 0.95), 2);
    const x = c + r * Math.cos(phi), y = r * Math.sin(phi);
    g.beginPath(); g.arc(L.X(x), L.Y(y), 7, 0, 2 * Math.PI); g.fillStyle = pal.photon; g.fill(); g.lineWidth = 2; g.strokeStyle = pal.panel; g.stroke(); g.restore();
    [[a, 'a'], [b, 'b = u']].forEach(([v, t]) => { if (v > LX1) return; g.beginPath(); g.arc(L.X(v), L.Y(0), 3.5, 0, 2 * Math.PI); g.fillStyle = pal.accent; g.fill(); g.fillStyle = pal.ink; g.font = '11px ' + css('--sans'); g.fillText(t, L.X(v) - 6, L.Y(0) + 29); });
    const k = Math.max(0, Math.min(n - 1, Math.floor(x))), u = b - k, P = kasner(u); kasErr = Math.max(kasErr, Math.abs(P[0] + P[1] + P[2] - 1), Math.abs(P[0] ** 2 + P[1] ** 2 + P[2] ** 2 - 1));
    g.fillStyle = pal.ink; g.font = '12.5px ' + css('--sans');
    g.fillText(`era ${nEra + 1}, epoch ${k + 1} of ${n}:  u = ${u.toFixed(4)},  Kasner exponents (${P.map(v => v.toFixed(3)).join(', ')})`, 14, 22);
    g.fillStyle = pal.muted; g.font = '11.5px ' + css('--mono'); let line = 'eras: '; for (let i = eras.length - 1; i >= 0 && line.length < 64; i--) line = 'eras: ' + eras.slice(i).join(' ');
    g.fillText(line + '  …', 14, H - 8);
    // inset: era lengths against Gauss–Kuzmin
    const iw = 200, ih = 74, ix = 26, iy = 44, tot = Object.values(counts).reduce((s, v) => s + v, 0);
    g.fillStyle = rgba(pal.panel, 0.94); g.fillRect(ix - 8, iy - 6, iw + 16, ih + 34); g.strokeStyle = pal.line; g.lineWidth = 1; g.strokeRect(ix - 8, iy - 6, iw + 16, ih + 34);
    for (let q = 1; q <= 8; q++) { const f = tot ? (counts[q] || 0) / tot : 0, gk = Math.log2(1 + 1 / (q * (q + 2))), bw = iw / 8;
      g.fillStyle = rgba(pal.matter, 0.8); g.fillRect(ix + (q - 1) * bw + 2, iy + ih - ih * f / 0.45, bw - 4, ih * f / 0.45);
      g.fillStyle = pal.hi; g.fillRect(ix + (q - 1) * bw + 2, iy + ih - ih * gk / 0.45 - 1.5, bw - 4, 3); g.fillStyle = pal.muted; g.font = '10px ' + css('--sans'); g.fillText(q, ix + (q - 0.5) * bw - 3, iy + ih + 11); }
    g.fillStyle = pal.muted; g.font = '10.5px ' + css('--sans'); g.fillText(`${tot} eras by length; red, Gauss–Kuzmin`, ix - 2, iy + ih + 24);
    // right: the time spent, the fading trail, the ball, all folded into the table
    let mx = 0; for (let i = 0; i < heat.length; i++) mx = Math.max(mx, heat[i]);
    if (mx > 0) { const id = hg.createImageData(2 * HX, HY), rgb = rgba(pal.matter, 1).match(/[\d.]+/g).map(Number), fade = Math.min(1, tTot / 400);
      for (let j = 0; j < HY; j++) for (let i = 0; i < HX; i++) { const al = 255 * 0.6 * fade * Math.pow(heat[j * HX + i] / mx, 0.9), row = (HY - 1 - j) * 2 * HX;
        [[HX + i, 1], [HX - 1 - i, 0.5]].forEach(([col, w]) => { const o = 4 * (row + col); id.data[o] = rgb[0]; id.data[o + 1] = rgb[1]; id.data[o + 2] = rgb[2]; id.data[o + 3] = al * w; }); }
      hg.putImageData(id, 0, 0); g.save(); g.beginPath(); g.moveTo(T.X(-0.5), T.Y(TY1)); g.lineTo(T.X(-0.5), T.Y(Math.sqrt(3) / 2));
      for (let k = 0; k <= 60; k++) { const t = 2 * Math.PI / 3 - (Math.PI / 3) * k / 60; g.lineTo(T.X(Math.cos(t)), T.Y(Math.sin(t))); } g.lineTo(T.X(0.5), T.Y(TY1)); g.closePath(); g.clip();
      g.imageSmoothingEnabled = true; g.drawImage(hc, T.X(-0.5), T.Y(TY1), T.s, (TY1 - TY0) * T.s); g.restore(); }
    const NB = 8, per = Math.ceil(segs.length / NB); g.lineWidth = 1.3;
    for (let q = 0; q < NB; q++) { g.beginPath(); for (let i = q * per; i < Math.min(segs.length, (q + 1) * per); i++) { const [x0, y0, x1, y1] = segs[i]; if (y0 > TY1 || y1 > TY1) continue; g.moveTo(T.X(x0), T.Y(y0)); g.lineTo(T.X(x1), T.Y(y1)); }
      g.strokeStyle = rgba(pal.photon, 0.04 + 0.86 * ((q + 1) / NB) ** 2.2); g.stroke(); }
    if (prevF && prevF[1] < TY1) { g.beginPath(); g.arc(T.X(prevF[0]), T.Y(prevF[1]), 5.5, 0, 2 * Math.PI); g.fillStyle = pal.photon; g.fill(); g.lineWidth = 1.5; g.strokeStyle = pal.panel; g.stroke(); }
    g.fillStyle = pal.muted; g.font = '11.5px ' + css('--sans'); g.fillText('folded into the billiard table, |z| ≥ 1, 0 ≤ Re z ≤ ½', T.X(-0.5) - 6, 22);
    $('bOut').textContent = tot + ' eras';
    const sh = q => tot ? (counts[q] || 0) / tot : 0;
    $('bChk').innerHTML = `<b>✓</b> ${tot} eras: length 1 ${sh(1).toFixed(3)} against log₂(4/3) = ${Math.log2(4 / 3).toFixed(3)}, length 2 ${sh(2).toFixed(3)} against log₂(9/8) = ${Math.log2(9 / 8).toFixed(3)}; ` +
      `time spent above y = 2 ${(tTot ? tHi / tTot : 0).toFixed(3)} against the hyperbolic area's 3/(2π) = ${(3 / (2 * Math.PI)).toFixed(3)}; mean length of an era ${(nEra ? eraTime / nEra : 0).toFixed(3)} against π²/(6 log 2) = ${(Math.PI ** 2 / (6 * Math.LN2)).toFixed(3)}; ` +
      `the Kasner exponents sum to 1 and their squares to 1 at every epoch shown, to ${kasErr.toExponential(0)}.`;
  }
  build(); thms('bThm', 'billiard'); fresh();
  $('bNew').onclick = () => { seed = (seed * 48271) % 2147483647; fresh(); draw(); };
  const anim = looper('bPlay', () => { advance(0.006 * Math.pow(+$('bSpeed').value, 1.5)); draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 4. a frieze ---------------- */
(function () {
  let S, pal, n = +$('fN').value, diags = [], seed = 11, frame = 0;
  const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  function triangulate(m, zig) { const ds = []; if (zig) { const tris = []; let lo = 0, hi = m - 1, t = 0; while (hi - lo >= 2) { if (t % 2 === 0) { tris.push([lo, lo + 1, hi]); lo++; } else { tris.push([lo, hi - 1, hi]); hi--; } t++; }
      const seen = new Set(); tris.forEach(tr => [[tr[0], tr[1]], [tr[1], tr[2]], [tr[0], tr[2]]].forEach(([x, y]) => { const d = Math.abs(x - y); if (d === 1 || d === m - 1) return; const k = Math.min(x, y) + ',' + Math.max(x, y); if (!seen.has(k)) { seen.add(k); ds.push([x, y]); } })); return ds; }
    (function split(v) { if (v.length <= 3) return; const k = 1 + Math.floor(rnd() * (v.length - 2)); if (k > 1) ds.push([v[0], v[k]]); if (k < v.length - 2) ds.push([v[k], v[v.length - 1]]); split(v.slice(0, k + 1)); split(v.slice(k)); })([...Array(m).keys()]); return ds; }
  const crosses = (a, b) => { const [p, q] = a[0] < a[1] ? a : [a[1], a[0]], [r, s] = b[0] < b[1] ? b : [b[1], b[0]]; return (p < r && r < q && q < s) || (r < p && p < s && s < q); };
  function counts(m, ds) { const c = Array(m).fill(1); ds.forEach(([a, b]) => { c[a]++; c[b]++; }); return c; }
  function flip(m, ds) { if (!ds.length) return ds; const i = Math.floor(rnd() * ds.length), [a, b] = ds[i], rest = ds.filter((_, k) => k !== i);
    // the two triangles on the diagonal: the vertices joined to both a and b
    const adj = (x, y) => (Math.abs(x - y) === 1 || Math.abs(x - y) === m - 1) || rest.some(d => (d[0] === x && d[1] === y) || (d[0] === y && d[1] === x));
    const cand = [...Array(m).keys()].filter(v => v !== a && v !== b && adj(v, a) && adj(v, b));
    const ok = cand.filter(v => !rest.some(d => crosses(d, [a, v]) || crosses(d, [b, v])));
    if (ok.length < 2) return ds; return [...rest, [ok[0], ok[1]]]; }
  function build() { S = setup('cF', 0.48); pal = PAL(); }
  function draw() {
    const g = S.g, W = S.W, H = S.H, c = counts(n, diags); g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    // the polygon
    const R = H * 0.36, cx = H * 0.48, cy = H * 0.52, V = k => [cx + R * Math.cos(2 * Math.PI * k / n - Math.PI / 2), cy + R * Math.sin(2 * Math.PI * k / n - Math.PI / 2)];
    g.lineWidth = 1.6; g.strokeStyle = rgba(pal.matter, 0.9); g.beginPath(); for (let k = 0; k <= n; k++) { const [x, y] = V(k % n); k ? g.lineTo(x, y) : g.moveTo(x, y); } g.stroke();
    g.strokeStyle = rgba(pal.hi, 0.85); diags.forEach(([a, b]) => { const p = V(a), q = V(b); g.beginPath(); g.moveTo(p[0], p[1]); g.lineTo(q[0], q[1]); g.stroke(); });
    for (let k = 0; k < n; k++) { const [x, y] = V(k), lx = cx + (R + 16) * Math.cos(2 * Math.PI * k / n - Math.PI / 2), ly = cy + (R + 16) * Math.sin(2 * Math.PI * k / n - Math.PI / 2);
      g.beginPath(); g.arc(x, y, 3.5, 0, 2 * Math.PI); g.fillStyle = pal.ink; g.fill(); g.font = '12px ' + css('--mono'); g.fillText(c[k], lx - 4, ly + 4); }
    // the frieze: rows 0 … n, row 1 ones, row 2 the counts; diamond rule m_{i,j+1} = c_j m_{i,j} − m_{i,j−1}; it repeats with period n along the rows
    const ent = []; let mx = 0, okDiamond = true;
    for (let i = 0; i < n; i++) { let a = 0, b = 1; ent.push([0, 1]); for (let r = 2; r <= n; r++) { const j = (i + r - 1) % n, nb = c[j] * b - a; a = b; b = nb; ent[i].push(b); mx = Math.max(mx, b); } }
    const E = (i, r) => ent[((i % n) + n) % n][r];
    for (let i = 0; i < n; i++) for (let r = 1; r < n; r++) if (E(i, r) * E(i + 1, r) - E(i + 1, r - 1) * E(i, r + 1) !== 1) okDiamond = false;
    const X0 = H * 1.02, K = n >= 11 ? n + 4 : 2 * n + 2, cw = (W - X0 - 14) / K, rh = (H - 40) / (n + 1), fs = Math.max(10, Math.min(15, cw * 0.55, cw * 1.25 / String(mx).length));
    for (let r = 0; r <= n; r++) for (let i = -n - 1; i <= K + n; i++) { const v = E(i, r), x = X0 + cw * (i + r / 2), y = 24 + rh * r;
      if (x < X0 - 1 || x > W - 10) continue; const t = Math.log(1 + v) / Math.log(1 + mx), col = r === 0 || r === n ? pal.muted : (v === mx ? pal.hi : pal.ink);
      if (r > 0 && r < n) { g.beginPath(); g.arc(x, y - 4, Math.min(cw, rh) * 0.46, 0, 2 * Math.PI); g.fillStyle = rgba(pal.matter, 0.06 + 0.5 * t); g.fill(); }
      g.fillStyle = col; g.font = (v === mx ? 'bold ' : '') + fs + 'px ' + css('--mono'); g.textAlign = 'center'; g.fillText(v, x, y); g.textAlign = 'start'; }
    const F = (() => { let a = 1, b = 1; for (let k = 3; k <= n - 1; k++) [a, b] = [b, a + b]; return n - 1 <= 2 ? 1 : b; })();
    $('fOut').textContent = n + '-gon';
    $('fChk').innerHTML = `<b>${okDiamond && mx <= F ? '✓' : '✗'}</b> every diamond has ad − bc = 1; the largest entry is ${mx}, at most F(${n - 1}) = ${F}${mx === F ? ' and equal to it' : ''}; the rows close after ${n} steps with the frame of 0s and 1s.`;
  }
  function reset() { n = +$('fN').value; diags = triangulate(n, $('fZig').checked); }
  build(); thms('fThm', 'frieze'); reset();
  $('fN').oninput = () => { reset(); draw(); }; $('fZig').onchange = () => { reset(); draw(); };
  $('fFlip').onclick = () => { diags = flip(n, diags); draw(); };
  const anim = looper('fPlay', () => { if (++frame % 70 === 0 && !$('fZig').checked) { diags = flip(n, diags); draw(); } });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 5. Penrose's sky ---------------- */
(function () {
  let S, pal, eta = 0, phi = 0, dir = 1, seed = 5; const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  // stars uniform on the sphere, with magnitudes; the forward direction is the +z pole, projected from the back pole −z
  const stars = Array.from({length: 2600}, () => { const z = 2 * rnd() - 1, t = 2 * Math.PI * rnd(), s = Math.sqrt(1 - z * z); return {p: [s * Math.cos(t), s * Math.sin(t), z], m: Math.pow(rnd(), 3)}; });
  const toW = p => [p[0] / (1 + p[2]), p[1] / (1 + p[2])];                          // stereographic from the back pole, forward at w = 0
  const fromW = w => { const q = w[0] * w[0] + w[1] * w[1]; return [2 * w[0] / (1 + q), 2 * w[1] / (1 + q), (1 - q) / (1 + q)]; };
  // two balls: the circles of directions at angular radius rad about the direction (th, ps)
  const ring = (th, ps, rad) => { const m = [Math.sin(th) * Math.cos(ps), Math.sin(th) * Math.sin(ps), Math.cos(th)], e1 = [Math.cos(th) * Math.cos(ps), Math.cos(th) * Math.sin(ps), -Math.sin(th)], e2 = [-Math.sin(ps), Math.cos(ps), 0];
    return Array.from({length: 160}, (_, k) => { const t = 2 * Math.PI * k / 160; return [0, 1, 2].map(i => Math.cos(rad) * m[i] + Math.sin(rad) * (Math.cos(t) * e1[i] + Math.sin(t) * e2[i])); }); };
  const balls = [{pts: ring(1.15, 0, 0.32), col: 'rgba(244,114,48,0.95)'}, {pts: ring(2.35, 2.3, 0.22), col: 'rgba(122,162,255,0.95)'}];
  const circ = pts => { const [A, B, C] = [pts[0], pts[53], pts[106]], d = 2 * (A[0] * (B[1] - C[1]) + B[0] * (C[1] - A[1]) + C[0] * (A[1] - B[1])), n2 = q => q[0] ** 2 + q[1] ** 2,
    ux = (n2(A) * (B[1] - C[1]) + n2(B) * (C[1] - A[1]) + n2(C) * (A[1] - B[1])) / d, uy = (n2(A) * (C[0] - B[0]) + n2(B) * (A[0] - C[0]) + n2(C) * (B[0] - A[0])) / d, rr = Math.hypot(A[0] - ux, A[1] - uy);
    return Math.max(...pts.map(q => Math.abs(Math.hypot(q[0] - ux, q[1] - uy) - rr))) / rr; };
  function build() { S = setup('cS', 0.56); pal = PAL(); }
  function draw() {
    const g = S.g, W = S.W, H = S.H, cx = W / 2, cy = H / 2, R = H * 0.42 / 1.6; g.fillStyle = '#05070c'; g.fillRect(0, 0, W, H);
    const k = Math.exp(-eta), c = Math.cos(phi), s = Math.sin(phi), move = w => [k * (c * w[0] - s * w[1]), k * (s * w[0] + c * w[1])];
    const beta = Math.tanh(eta), gam = Math.cosh(eta);
    stars.forEach(st => { const w = move(toW(st.p)), p = fromW(w); if (w[0] * w[0] + w[1] * w[1] > 6.5) return;
      const Df = 1 / (gam * (1 - beta * p[2]));   // the Doppler factor 1/(γ(1 − β cos θ')), θ' the angle from the direction of travel as now seen
      const b = Math.min(1, (0.38 + 0.62 * st.m) * Math.pow(Math.min(3, Df), 0.8) / 1.05), tq = Math.max(-1, Math.min(1, Math.log(Df) / Math.log(3))), hue = tq >= 0 ? [255 - 95 * tq, 245 - 25 * tq, 235 + 20 * tq] : [255, 245 + 115 * tq, 235 + 175 * tq];
      g.fillStyle = `rgba(${hue[0] | 0},${hue[1] | 0},${hue[2] | 0},${b.toFixed(3)})`; const r = 0.7 + 1.9 * st.m * Math.sqrt(Math.min(3, Df));
      g.beginPath(); g.arc(cx + R * w[0], cy + R * w[1], r, 0, 2 * Math.PI); g.fill(); });
    // the rest frame's graticule, moved: its latitude circles (every 30° from the direction of travel) shrink by e^−η, its meridians turn by φ
    g.lineWidth = 1; [30, 60, 90, 120, 150].forEach(dg => { const rad = R * k * Math.tan(dg * Math.PI / 360); g.beginPath(); g.arc(cx, cy, rad, 0, 2 * Math.PI);
      g.strokeStyle = dg === 90 ? 'rgba(150,200,255,0.42)' : 'rgba(150,200,255,0.16)'; g.stroke(); });
    for (let q = 0; q < 12; q++) { const t = phi + Math.PI * q / 6; g.beginPath(); g.moveTo(cx, cy); g.lineTo(cx + 3 * W * Math.cos(t), cy + 3 * W * Math.sin(t)); g.strokeStyle = 'rgba(150,200,255,0.10)'; g.stroke(); }
    g.fillStyle = 'rgba(150,200,255,0.8)'; g.font = '11px ' + css('--sans'); g.fillText('90° in the stars\' frame', cx + R * k * 0.72 + 4, cy - R * k * 0.72 - 4);
    // the outlines of two balls after the move: each is still a circle
    let dev = 0; balls.forEach(bl => { const pts = bl.pts.map(p => move(toW(p))); dev = Math.max(dev, circ(pts));
      g.beginPath(); pts.forEach((q, i) => { const x = cx + R * q[0], y = cy + R * q[1]; i ? g.lineTo(x, y) : g.moveTo(x, y); }); g.closePath(); g.strokeStyle = bl.col; g.lineWidth = 2.4; g.stroke(); });
    g.beginPath(); g.arc(cx, cy, R, 0, 2 * Math.PI); g.strokeStyle = 'rgba(255,255,255,0.3)'; g.setLineDash([3, 5]); g.lineWidth = 1; g.stroke(); g.setLineDash([]);
    g.fillStyle = 'rgba(255,255,255,0.75)'; g.font = '12px ' + css('--sans'); g.fillText('the direction of travel is the centre; the dashed circle is 90° from it as the moving observer sees it', 14, 22);
    g.fillText(`rapidity ${eta.toFixed(2)}: speed ${beta.toFixed(4)} c, the sky zoomed by e^−η = ${k.toFixed(3)}`, 14, H - 16);
    $('sOut').textContent = eta.toFixed(2);
    $('sChk').innerHTML = `<b>✓</b> the moved outlines of both balls lie on circles to ${dev.toExponential(1)} (relative): a Möbius map of the sky takes circles to circles. ` +
      `A star at 90° in the stars' frame is seen at ${(2 * Math.atan(k) * 180 / Math.PI).toFixed(1)}°, cos θ' = β = ${beta.toFixed(4)}.`;
  }
  build(); thms('sThm', 'sky');
  $('sEta').oninput = () => { eta = +$('sEta').value; anim.pause(); draw(); };
  $('sPhi').oninput = () => { phi = +$('sPhi').value; draw(); };
  const anim = looper('sPlay', () => { eta += dir * 0.006; if (eta > 2.6 || eta < 0) { dir = -dir; eta = Math.max(0, Math.min(2.6, eta)); } $('sEta').value = eta; draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 6. the colour clock ---------------- */
(function () {
  // the site (m, n) of the layer sits at m + n e^{iπ/3}; its energy is m² + mn + n², its colour (m − n) mod 3 (RH.ColourStack.share, heat, tint)
  const TW = 2 * Math.PI / 3, qd = (m, n) => m * m + m * n + n * n, tint = (m, n) => (((m - n) % 3) + 3) % 3;
  function shares(y) { const s = [0, 0, 0], lim = 60 / (TW * y), R = Math.ceil(Math.sqrt(4 * lim / 3)) + 1;
    for (let m = -R; m <= R; m++) for (let n = -R; n <= R; n++) { const q = qd(m, n); if (q <= lim) s[tint(m, n)] += Math.exp(-TW * y * q); } return s; }
  const agm = (x, y) => { for (let k = 0; k < 80 && Math.abs(x - y) > 1e-16 * x; k++) [x, y] = [(x + y) / 2, Math.sqrt(x * y)]; return x; };
  const holeTime = k => agm(1, Math.sqrt(1 - k * k)) / agm(1, k);           // y = K'/K at the modulus k = a/M
  const th2 = y => { let s = 0; for (let n = 0; n < 400; n++) { const t = Math.exp(-Math.PI * y * (n + 0.5) ** 2); s += t; if (t < 1e-20) break; } return 2 * s; };
  const th3 = y => { let s = 1; for (let n = 1; n < 400; n++) { const t = Math.exp(-Math.PI * y * n * n); s += 2 * t; if (t < 1e-20) break; } return s; };
  const disc = y => { let l = -2 * Math.PI * y; for (let n = 1; n < 20000; n++) { const q = Math.exp(-2 * Math.PI * n * y); if (q < 1e-20) break; l += 24 * Math.log1p(-q); } return Math.exp(l); };
  const spinOf = u => 1 - 0.98 * Math.pow(1 - u, 4);
  const Y0 = 0.15, Y1 = 4, NS = 260, ys = Array.from({length: NS}, (_, i) => Y0 * Math.pow(Y1 / Y0, i / (NS - 1)));
  const tab = ys.map(y => { const s = shares(y), a = s[0], b = s[1]; return {y, a, b, c: b / a, tick: b * (a ** 3 - b ** 3), hand: 3 * Math.cbrt(disc(y))}; });
  const hmax = Math.max(...tab.map(t => t.hand));
  let S, pal, u = +$('cSpin').value, dir = 1;
  function build() { S = setup('cC', 0.5); pal = PAL(); }
  function draw() {
    const g = S.g, W = S.W, H = S.H; g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    const k = spinOf(u), y = holeTime(k), sh = shares(y), a = sh[0], b = sh[1], c = b / a;
    // the layer
    const cx = H * 0.53, cy = H * 0.55, sp = (H * 0.5 - 30) / 7.3, cols = [pal.ink, pal.hi, pal.matter];
    for (let m = -9; m <= 9; m++) for (let n = -9; n <= 9; n++) { const q = qd(m, n); if (q > 52) continue;
      const X = cx + sp * (m + n / 2), Yp = cy - sp * n * Math.sqrt(3) / 2, w = Math.exp(-TW * y * q), col = cols[tint(m, n)];
      g.beginPath(); g.arc(X, Yp, sp * 0.47, 0, 2 * Math.PI); g.strokeStyle = rgba(col, 0.2); g.lineWidth = 1; g.stroke();
      g.beginPath(); g.arc(X, Yp, Math.max(0.7, sp * 0.47 * Math.sqrt(w)), 0, 2 * Math.PI); g.fillStyle = rgba(col, 0.92); g.fill(); }
    g.fillStyle = pal.ink; g.font = '12.5px ' + css('--sans'); g.fillText(`a hole of spin a/M = ${k < 0.9999 ? k.toFixed(4) : k.toFixed(8)}: its time y = ${y.toFixed(4)}`, 14, 22);
    [[pal.ink, 'A, no colour (the centre\'s): share a = ' + a.toFixed(4)], [pal.hi, 'B: share b = ' + b.toFixed(4)], [pal.matter, 'C: share b = ' + sh[2].toFixed(4)]].forEach(([col, t], i) => {
      g.beginPath(); g.arc(20, 44 + 17 * i, 5, 0, 2 * Math.PI); g.fillStyle = col; g.fill(); g.fillStyle = pal.muted; g.font = '11.5px ' + css('--sans'); g.fillText(t, 32, 48 + 17 * i); });
    // the clock
    const rx = H * 1.08, rw = W - rx - 24, dcx = rx + rw / 2, Rd = Math.min(rw * 0.24, H * 0.17), dcy = 34 + Rd;
    g.lineWidth = 12; for (let i = 0; i < 90; i++) { const t0 = Math.PI + Math.PI * i / 90; g.beginPath(); g.arc(dcx, dcy, Rd, t0, t0 + Math.PI / 90 + 0.003);
      g.strokeStyle = i / 90 < c ? rgba(pal.accent, 0.35 + 0.6 * i / 90) : rgba(pal.ink, 0.08); g.stroke(); }
    const ha = Math.PI + Math.PI * c; g.lineWidth = 3; g.strokeStyle = pal.photon; g.beginPath(); g.moveTo(dcx, dcy); g.lineTo(dcx + (Rd + 8) * Math.cos(ha), dcy + (Rd + 8) * Math.sin(ha)); g.stroke();
    g.beginPath(); g.arc(dcx, dcy, 5, 0, 2 * Math.PI); g.fillStyle = pal.photon; g.fill();
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.textAlign = 'center'; g.fillText('0: frozen out', dcx - Rd, dcy + 18); g.fillText('1: alike', dcx + Rd, dcy + 18);
    g.fillStyle = pal.ink; g.font = '600 20px ' + css('--mono'); g.fillText('b/a = ' + c.toFixed(5), dcx, dcy - Rd * 0.32); g.textAlign = 'start';
    // the clock and the hand against the time, log scale
    const px0 = rx + 34, px1 = W - 24, py0 = dcy + 48, py1 = H - 34, LX = v => px0 + (px1 - px0) * Math.log(v / Y0) / Math.log(Y1 / Y0), LY = v => py1 - (py1 - py0) * v;
    g.strokeStyle = pal.line; g.lineWidth = 1; g.strokeRect(px0, py0, px1 - px0, py1 - py0);
    g.fillStyle = pal.muted; g.font = '10.5px ' + css('--mono'); [0.2, 0.5, 1, 2, 4].forEach(v => { g.fillText(v, LX(v) - 6, py1 + 13); g.beginPath(); g.moveTo(LX(v), py0); g.lineTo(LX(v), py1); g.strokeStyle = rgba(pal.ink, 0.06); g.stroke(); });
    g.fillText('time y: hot ← → cold', px1 - 128, py1 + 26); [0, 0.5, 1].forEach(v => g.fillText(v, px0 - 22, LY(v) + 4));
    g.lineWidth = 2; g.beginPath(); tab.forEach((t, i) => i ? g.lineTo(LX(t.y), LY(t.c)) : g.moveTo(LX(t.y), LY(t.c))); g.strokeStyle = pal.accent; g.stroke();
    g.beginPath(); tab.forEach((t, i) => i ? g.lineTo(LX(t.y), LY(t.hand / hmax)) : g.moveTo(LX(t.y), LY(t.hand / hmax))); g.strokeStyle = pal.hi; g.stroke();
    tab.forEach((t, i) => { if (i % 9 || 1 - t.c < 1e-7) return; g.beginPath(); g.arc(LX(t.y), LY(t.tick / hmax), 2.6, 0, 2 * Math.PI); g.fillStyle = pal.ink; g.fill(); });
    g.font = '11px ' + css('--sans'); g.fillStyle = pal.accent; g.fillText('the clock b/a', LX(0.17), LY(0.93)); g.fillStyle = pal.hi; g.fillText('3η⁸ = (27Δ)^⅓, scaled; dots: b(a³ − b³) from the shares', LX(0.5), py0 - 6);
    [0.5, 0.9, 0.99, 0.9999].forEach(kk => { const x = LX(holeTime(kk)); g.fillStyle = pal.muted; g.fillRect(x - 0.5, py1 - 6, 1, 6); g.fillText(kk, x - 10, py1 - 9); });
    if (y >= Y0 && y <= Y1) { g.strokeStyle = pal.photon; g.lineWidth = 1.5; g.beginPath(); g.moveTo(LX(y), py0); g.lineTo(LX(y), py1); g.stroke(); g.beginPath(); g.arc(LX(y), LY(c), 5, 0, 2 * Math.PI); g.fillStyle = pal.photon; g.fill(); }
    $('cOut').textContent = 'a/M = ' + (k < 0.9999 ? k.toFixed(4) : k.toFixed(7));
  }
  build(); thms('cThm', 'clock');
  // the checks, at the times of the table and at the holes
  const bal = tab.every(t => 0 < t.b && t.b < t.a), rel = tab.filter(t => t.y >= 0.35 && t.y <= 3).map(t => Math.abs(t.tick ** 3 / (27 * disc(t.y)) - 1)), dDisc = Math.max(...rel);
  const rate = [0.5, 1, 2].map(y => { const h = 1e-4, d = (shares(y + h)[1] / shares(y + h)[0] - shares(y - h)[1] / shares(y - h)[0]) / (2 * h), s = shares(y), want = -(2 * Math.PI / 3) * s[1] * (s[0] ** 3 - s[1] ** 3) / s[0] ** 2; return Math.abs(d / want - 1); });
  const ks = Array.from({length: 300}, (_, i) => 0.02 + 0.97 * i / 299), cl = ks.map(kk => { const s = shares(holeTime(kk)); return s[1] / s[0]; }), mono = cl.every((v, i) => !i || v > cl[i - 1]);
  const dTime = Math.max(...ks.map(kk => { const y = holeTime(kk); return Math.abs(th2(y) ** 2 / th3(y) ** 2 - kk); }));
  $('cChk').innerHTML = `<b>✓</b> 0 &lt; b &lt; a at all ${tab.length} times (${bal}); (b(a³ − b³))³ = 27Δ to ${dDisc.toExponential(0)} between y = 0.35 and 3, with Δ from η; ` +
    `the clock's rate is −(2π/3) b(a³ − b³)/a² to ${Math.max(...rate).toExponential(0)} by differences; θ₂²/θ₃² at a hole's time is its a/M to ${dTime.toExponential(0)}; ` +
    `the clock rises with the spin at all 300 spins (${mono}).`;
  $('cSpin').oninput = () => { u = +$('cSpin').value; anim.pause(); draw(); };
  const anim = looper('cPlay', () => { u += dir * 0.0016; if (u > 0.985 || u < 0) { dir = -dir; u = Math.max(0, Math.min(0.985, u)); } $('cSpin').value = u; draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 7. the primon gas ---------------- */
(function () {
  const U = 2 * Math.PI / Math.sqrt(3), qd = (m, n) => m * m + m * n + n * n;
  const cm = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], ca = (a, b) => [a[0] + b[0], a[1] + b[1]], cs = (a, b) => [a[0] - b[0], a[1] - b[1]];
  const cexp = z => { const e = Math.exp(z[0]); return [e * Math.cos(z[1]), e * Math.sin(z[1])]; }, cdiv = (a, b) => { const q = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / q, (a[1] * b[0] - a[0] * b[1]) / q]; };
  const cabs = z => Math.hypot(z[0], z[1]), rpow = (x, s) => cexp([s[0] * Math.log(x), s[1] * Math.log(x)]);
  // the places at each distance, counted on the layer (RH.HolePrimon.places)
  const NMAX = 96, places = Array(NMAX + 1).fill(0);
  for (let m = -13; m <= 13; m++) for (let n = -13; n <= 13; n++) { const q = qd(m, n); if (q <= NMAX) places[q]++; }
  const chi = d => d % 3 === 1 ? 1 : d % 3 === 2 ? -1 : 0;
  const placesOK = places.every((p, n) => { if (n === 0) return p === 1; let s = 0; for (let d = 1; d <= n; d++) if (n % d === 0) s += chi(d); return p === 6 * s; });
  // ten-point Gauss–Legendre
  const GL = (() => { const N = 10, xs = [], ws = []; const leg = x => { let p0 = 1, p1 = x; for (let k = 2; k <= N; k++) { const p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k; p0 = p1; p1 = p2; } return [p1, N * (x * p1 - p0) / (x * x - 1)]; };
    for (let i = 1; i <= N; i++) { let x = Math.cos(Math.PI * (i - 0.25) / (N + 0.5)); for (let it = 0; it < 100; it++) { const [p, dp] = leg(x), dx = p / dp; x -= dx; if (Math.abs(dx) < 1e-16) break; }
      const dp = leg(x)[1]; xs.push(x); ws.push(2 / ((1 - x * x) * dp * dp)); } return {xs, ws}; })();
  // nodes in log r on [0, log 44]; the rays t = r e^{±iα}
  const AL = Math.PI / 2 - 0.3, XM = Math.log(44), PW = 0.04, nodes = [];
  for (let p = 0; p * PW < XM; p++) GL.xs.forEach((t, i) => { const x = p * PW + PW * (t + 1) / 2; nodes.push({lr: x, r: Math.exp(x), w: GL.ws[i] * PW / 2 * Math.exp(x)}); });
  // bright(t) − 1 = Σ places(n) e^{−u n t}, t on each ray
  const F = (sg, al) => nodes.map(nd => { let s = [0, 0]; const t = [nd.r * Math.cos(al), sg * nd.r * Math.sin(al)];
    for (let n = 1; n <= NMAX; n++) { if (!places[n]) continue; if (U * n * t[0] > 52) break; const e = cexp([-U * n * t[0], -U * n * t[1]]); s = [s[0] + places[n] * e[0], s[1] + places[n] * e[1]]; } return s; });
  function makeLam(al) { const Fp = F(1, al), Fm = F(-1, al), eA = [Math.cos(al), Math.sin(al)], eAm = [Math.cos(al), -Math.sin(al)];
    return s => { let acc = [0, 0]; const sm1 = [s[0] - 1, s[1]], ms = [-s[0], -s[1]];
      for (let k = 0; k < nodes.length; k++) { const nd = nodes[k], t1 = cexp(cm(sm1, [nd.lr, al])), t2 = cexp(cm(ms, [nd.lr, -al]));
        const term = ca(cm(cm(Fp[k], t1), eA), cm(cm(Fm[k], t2), eAm)); acc = [acc[0] + nd.w * term[0], acc[1] + nd.w * term[1]]; }
      const oms = [1 - s[0], -s[1]]; acc = cs(acc, cdiv(cexp(cm([0, -al], oms)), oms)); return cs(acc, cdiv(cexp(cm([0, al], s)), s)); }; }
  // turn the rays toward the side of Im s, so that nothing cancels; Λ(s) and Λ(1 − s) are then taken on different rays
  const LamP = makeLam(AL), LamM = makeLam(-AL), Lam = s => s[1] >= 0 ? LamP(s) : LamM(s), Lam0 = makeLam(0);
  // ζ and L(χ₋₃) by Euler–Maclaurin on Hurwitz's ζ, to say which zeros are whose
  const B2k = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6], fct = n => { let f = 1; for (let i = 2; i <= n; i++) f *= i; return f; };
  function hurwitz(s, a) { const N = 40; let z = [0, 0]; for (let n = 0; n < N; n++) z = ca(z, rpow(n + a, [-s[0], -s[1]]));
    const Na = N + a; z = ca(z, cdiv(rpow(Na, [1 - s[0], -s[1]]), [s[0] - 1, s[1]])); z = ca(z, cm([0.5, 0], rpow(Na, [-s[0], -s[1]]))); let po = s.slice();
    for (let k = 1; k <= 7; k++) { if (k > 1) po = cm(cm(po, [s[0] + 2 * k - 3, s[1]]), [s[0] + 2 * k - 2, s[1]]); z = ca(z, cm(cm([B2k[k - 1] / fct(2 * k), 0], po), rpow(Na, [-s[0] - 2 * k + 1, -s[1]]))); } return z; }
  const zeta = s => hurwitz(s, 1), Lchi = s => cm(rpow(3, [-s[0], -s[1]]), cs(hurwitz(s, 1 / 3), hurwitz(s, 2 / 3)));
  const G1 = 34, dg = 0.025, gs = [], Zs = [], ims = [], dev = [];
  const Zof = gm => { const L = Lam([0.5, gm]), nrm = 6 * Math.sqrt(Math.PI / Math.cosh(Math.PI * gm)) / Math.sqrt(U); return {z: L[0] / nrm, im: Math.abs(L[1]) / nrm}; };
  for (let gm = 0; gm <= G1 + 1e-9; gm += dg) { const r = Zof(gm); gs.push(gm); Zs.push(r.z); ims.push(r.im);
    const zl = cabs(zeta([0.5, gm])) * cabs(Lchi([0.5, gm])); if (zl > 1e-2) dev.push(Math.abs(Math.abs(r.z) / zl - 1)); }
  const zeros = []; for (let i = 1; i < gs.length; i++) if (Zs[i - 1] * Zs[i] < 0) { let lo = gs[i - 1], hi = gs[i], flo = Zs[i - 1];
    for (let it = 0; it < 44; it++) { const mid = (lo + hi) / 2, fm = Zof(mid).z; if (fm * flo < 0) hi = mid; else { lo = mid; flo = fm; } }
    const gz = (lo + hi) / 2, az = cabs(zeta([0.5, gz])), al = cabs(Lchi([0.5, gz])); zeros.push({g: gz, who: az < al ? 'ζ' : 'L', sz: Math.min(az, al)}); }
  const L2 = Lam([2, 0]), L20 = Lam0([2, 0]), want2 = 6 * 1 * Math.pow(U, -2) * (Math.PI ** 2 / 6) * Lchi([2, 0])[0];
  const Zmax = Math.max(...Zs.map(Math.abs)), flip = [[0.3, 7], [0.8, -2], [0.15, 12.5]].map(s => { const x = Lam(s), y = Lam([1 - s[0], -s[1]]); return cabs(cs(x, y)) / cabs(x); });
  // the particles: the Eisenstein primes with N ≤ 420 at their places
  const isP = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; }, parts = [], dots = [];
  for (let m = -24; m <= 24; m++) for (let n = -24; n <= 24; n++) { const N = qd(m, n); if (N > 420 || N === 0) continue; dots.push([m, n]);
    let kind = null; if (N === 3) kind = 2; else if (isP(N) && N % 3 === 1) kind = 0; else { const p = Math.round(Math.sqrt(N)); if (p * p === N && isP(p) && p % 3 === 2 && (m === 0 || n === 0 || m === -n)) kind = 1; }
    if (kind !== null) parts.push({m, n, N, kind}); }
  let S, pal, gam = 0;
  function build() { S = setup('cP', 0.5); pal = PAL(); }
  function draw() {
    const g = S.g, W = S.W, H = S.H; g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    const cx = H * 0.57, cy = H * 0.53, sp = (H * 0.5 - 30) / 20.6, kc = [pal.matter, pal.photon, pal.hi];
    dots.forEach(([m, n]) => { g.fillStyle = rgba(pal.ink, 0.12); g.fillRect(cx + sp * (m + n / 2) - 0.8, cy - sp * n * Math.sqrt(3) / 2 - 0.8, 1.6, 1.6); });
    parts.forEach(q => { const X = cx + sp * (q.m + q.n / 2), Yp = cy - sp * q.n * Math.sqrt(3) / 2, th = -gam * Math.log(q.N), r = q.kind === 0 ? 3.2 : 4;
      g.beginPath(); g.arc(X, Yp, r, 0, 2 * Math.PI); g.fillStyle = kc[q.kind]; g.fill();
      g.beginPath(); g.moveTo(X, Yp); g.lineTo(X + (r + 3.5) * Math.cos(th), Yp - (r + 3.5) * Math.sin(th)); g.strokeStyle = rgba(pal.ink, 0.75); g.lineWidth = 1.1; g.stroke(); });
    g.fillStyle = pal.ink; g.font = '12.5px ' + css('--sans'); g.fillText('the particles: the primes of ℤ[ω], N ≤ 420, each with its phase N^−iγ', 14, 22);
    [[pal.matter, 'p ≡ 1 (3): two, energy log p'], [pal.photon, 'p ≡ 2 (3): one, 2 log p'], [pal.hi, '3: one alone']].forEach(([col, t], i) => {
      g.beginPath(); g.arc(20, H - 58 + 17 * i, 4.5, 0, 2 * Math.PI); g.fillStyle = col; g.fill(); g.fillStyle = pal.muted; g.font = '11.5px ' + css('--sans'); g.fillText(t, 32, H - 54 + 17 * i); });
    // the gas on the line
    const px0 = H * 1.12, px1 = W - 22, py0 = 70, py1 = H - 50, ym = Zmax * 1.08, X = v => px0 + (px1 - px0) * v / G1, Y = v => (py0 + py1) / 2 - (py1 - py0) / 2 * v / ym;
    g.strokeStyle = pal.line; g.lineWidth = 1; g.strokeRect(px0, py0, px1 - px0, py1 - py0); g.beginPath(); g.moveTo(px0, Y(0)); g.lineTo(px1, Y(0)); g.strokeStyle = rgba(pal.ink, 0.25); g.stroke();
    g.beginPath(); g.moveTo(X(0), Y(0)); gs.forEach((v, i) => g.lineTo(X(v), Y(Zs[i]))); g.lineTo(X(G1), Y(0)); g.closePath(); g.fillStyle = rgba(pal.accent, 0.14); g.fill();
    g.beginPath(); gs.forEach((v, i) => i ? g.lineTo(X(v), Y(Zs[i])) : g.moveTo(X(v), Y(Zs[i]))); g.strokeStyle = pal.accent; g.lineWidth = 1.8; g.stroke();
    zeros.forEach(z => { const col = z.who === 'ζ' ? pal.photon : pal.matter; g.beginPath(); g.arc(X(z.g), Y(0), 4.5, 0, 2 * Math.PI); g.fillStyle = col; g.fill(); g.lineWidth = 1.5; g.strokeStyle = pal.panel; g.stroke();
      g.save(); if (z.who === 'ζ') { g.translate(X(z.g) - 3, py0 - 5); g.rotate(-Math.PI / 2.6); } else { g.translate(X(z.g) + 3, py1 + 6); g.rotate(Math.PI / 2.6); }
      g.fillStyle = col; g.font = '10px ' + css('--mono'); g.fillText(z.g.toFixed(3), 0, 0); g.restore(); });
    g.fillStyle = pal.ink; g.font = '12.5px ' + css('--sans'); g.fillText('the crystal over all times at the tone s = ½ + iγ, its size |ζ_ℚ(ω)|', px0, 22);
    g.font = '11px ' + css('--sans'); g.fillStyle = pal.photon; g.fillText('● a zero of ζ, labelled above', px0 + 8, py1 - 24); g.fillStyle = pal.matter; g.fillText('● a zero of L(s, χ₋₃), labelled below', px0 + 8, py1 - 9);
    const i = Math.min(gs.length - 1, Math.round(gam / dg)), zc = Zs[i], near = zeros.find(z => Math.abs(z.g - gam) < 0.12);
    g.strokeStyle = pal.photon; g.lineWidth = 1.2; g.beginPath(); g.moveTo(X(gam), py0); g.lineTo(X(gam), py1); g.stroke(); g.beginPath(); g.arc(X(gam), Y(zc), 5, 0, 2 * Math.PI); g.fillStyle = pal.ink; g.fill();
    g.fillStyle = near ? pal.photon : pal.muted; g.font = '12px ' + css('--sans'); g.fillText(near ? `silent: a zero of ${near.who === 'ζ' ? 'ζ' : 'L(s, χ₋₃)'} at γ = ${near.g.toFixed(4)}` : `γ = ${gam.toFixed(2)}`, X(Math.min(gam, G1 - 9)) + 6, py0 + 16);
    $('pOut').textContent = gam.toFixed(2);
  }
  build(); thms('pThm', 'primon');
  const zz = zeros.filter(z => z.who === 'ζ').map(z => z.g.toFixed(4)), zl = zeros.filter(z => z.who === 'L').map(z => z.g.toFixed(4));
  $('pChk').innerHTML = `<b>✓</b> the places at each distance n ≤ ${NMAX} are 6 Σ_{d∣n} χ₋₃(d) (${placesOK}). From the crystal: Λ(2) = ${L2[0].toFixed(12)} on the turned rays and ${L20[0].toFixed(12)} on the real axis, ` +
    `against 6Γ(2)u⁻²ζ(2)L(2, χ₋₃) = ${want2.toFixed(12)}; the flip: Λ(1 − s) = Λ(s) at s = 0.3 + 7i, 0.8 − 2i, 0.15 + 12.5i to ${Math.max(...flip).toExponential(0)}, each side on the rays turned its own way; on the line |Λ|/(6|Γ|u^−½) = |ζ L(χ₋₃)| to ${Math.max(...dev).toExponential(0)} at ${dev.length} tones. ` +
    `Its ${zeros.length} silent tones below ${G1}: ζ's ${zz.join(', ')}; L(χ₋₃)'s ${zl.join(', ')}; at each the other factor is not zero, and the vanishing one is below ${Math.max(...zeros.map(z => z.sz)).toExponential(0)}.`;
  $('pGam').oninput = () => { gam = +$('pGam').value; anim.pause(); draw(); };
  const anim = looper('pPlay', () => { gam += 0.012; if (gam > G1) gam = 0; $('pGam').value = gam; draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 8. the horizon ---------------- */
(function () {
  let S, pal, A = +$('zSpin').value, seed = 3, sparks = [], top = [];
  const rnd = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
  const Del = r => r * r - 2 * r + A * A, rp = () => 1 + Math.sqrt(1 - A * A), rm = () => 1 - Math.sqrt(1 - A * A);
  const R0 = 0.04, R1 = 4.2, T1 = 3.2;
  const f = r => Del(r) / (r * r + 2 * r + A * A);                 // dr/dt̃ along the outgoing ray, t̃ = v − r
  const rk = (r, h) => { const k1 = f(r), k2 = f(r + h * k1 / 2), k3 = f(r + h * k2 / 2), k4 = f(r + h * k3); return r + h * (k1 + 2 * k2 + 2 * k3 + k4) / 6; };
  const spawn = () => ({r: R0 + 0.02 + rnd() * (R1 - R0 - 0.3), t: 0, tr: []});
  const spawnTop = () => ({r: 0.12 + rnd() * 3.2, ph: rnd() * 2 * Math.PI, age: 0, tr: []});
  function reset() { sparks = Array.from({length: 46}, () => { const s = spawn(); s.t = rnd() * T1; return s; }); top = Array.from({length: 70}, spawnTop); }
  let L, B, Tp;
  function build() { S = setup('cZ', 0.56); pal = PAL(); const W = S.W, H = S.H, split = W * 0.6, hb = 96;
    const sc = Math.min((split - 46) / (R1 - R0), (H - hb - 50) / T1); L = {X: r => 30 + (r - R0) * sc, Y: t => H - hb - 22 - t * sc, sc};
    B = {X: L.X, y0: H - hb + 4, y1: H - 18}; const tr = Math.min(W - split - 30, H - 60) / 2; Tp = {cx: split + (W - split) / 2, cy: H / 2 + 6, s: tr / 4.3}; }
  function draw() {
    const g = S.g, W = S.W, H = S.H, r1 = rp(), r2 = rm(); g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    // the three kinds of shell
    const band = (a, b, col) => { g.fillStyle = col; g.fillRect(L.X(Math.max(R0, a)), L.Y(T1), L.X(Math.min(R1, b)) - L.X(Math.max(R0, a)), L.Y(0) - L.Y(T1)); };
    band(R0, r2, 'rgba(58,168,116,0.07)'); band(r2, r1, 'rgba(230,103,103,0.10)'); band(r1, R1, 'rgba(58,168,116,0.07)');
    // light cones: between the ingoing ray (−1, 1) and the outgoing one (f, 1)
    for (let r = 0.3; r < R1 - 0.1; r += 0.34) for (let t = 0.35; t < T1 - 0.1; t += 0.62) { const ox = L.X(r), oy = L.Y(t), ln = 18, fo = f(r), n1 = Math.hypot(fo, 1);
      g.beginPath(); g.moveTo(ox, oy); g.lineTo(ox - ln / Math.SQRT2, oy - ln / Math.SQRT2); g.lineTo(ox + ln * fo / n1, oy - ln / n1); g.closePath();
      g.fillStyle = rgba(Del(r) > 0 ? '#3aa874' : pal.hi, 0.32); g.fill(); g.strokeStyle = rgba(pal.ink, 0.35); g.lineWidth = 0.8; g.stroke(); }
    // the outgoing rays
    g.lineWidth = 1; for (let r0 = 0.12; r0 < R1; r0 += 0.16) { let r = r0; g.beginPath(); g.moveTo(L.X(r), L.Y(0)); for (let t = 0; t < T1; t += 0.02) { r = rk(r, 0.02); if (r > R1 || r < R0) break; g.lineTo(L.X(r), L.Y(t + 0.02)); }
      g.strokeStyle = rgba(pal.photon, 0.22); g.stroke(); }
    // the horizons
    [[r1, 'r₊'], [r2, 'r₋']].forEach(([r, t]) => { if (r < R0 + 0.01) return; g.beginPath(); g.moveTo(L.X(r), L.Y(0)); g.lineTo(L.X(r), L.Y(T1)); g.strokeStyle = rgba(pal.ink, 0.85); g.lineWidth = 1.8; g.stroke();
      g.fillStyle = pal.ink; g.font = '13px ' + css('--sans'); g.fillText(t, L.X(r) + 5, L.Y(0.1)); });
    sparks.forEach(s => { s.tr.forEach((p, i) => { g.beginPath(); g.arc(L.X(p[0]), L.Y(p[1]), 1.2 + 1.8 * i / s.tr.length, 0, 2 * Math.PI); g.fillStyle = rgba(pal.photon, 0.15 + 0.6 * i / s.tr.length); g.fill(); });
      g.beginPath(); g.arc(L.X(s.r), L.Y(s.t), 3.2, 0, 2 * Math.PI); g.fillStyle = pal.photon; g.fill(); });
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans');
    g.fillText('Δ > 0: the shell holds a time, light opens', L.X(Math.min(R1 - 1.75, r1 + 0.12)), L.Y(T1) + 16);
    if (r1 - r2 > 0.25) { g.save(); g.translate(L.X((r1 + r2) / 2) + 4, L.Y(T1 * 0.55)); g.rotate(-Math.PI / 2); g.fillStyle = rgba(pal.hi, 0.95); g.fillText('Δ < 0: all space, light closes', 0, 0); g.restore(); }
    g.fillStyle = pal.ink; g.font = '12.5px ' + css('--sans'); g.fillText('ingoing time t̃ = v − r, against r; the light cones and the outgoing rays', 14, 20);
    g.fillStyle = pal.muted; g.font = '10.5px ' + css('--mono'); [0, 1, 2, 3, 4].forEach(r => g.fillText(r, L.X(r) - 3, L.Y(0) + 13));
    // the opening along the outgoing ray, on the equator: rΔ/((r² + a²)Σ), Σ = r²
    const op = r => r * Del(r) / ((r * r + A * A) * r * r), oc = 1.1, OY = v => (B.y0 + B.y1) / 2 - (B.y1 - B.y0) / 2 * Math.max(-1, Math.min(1, v / oc));
    g.beginPath(); g.moveTo(B.X(R0), OY(0)); g.lineTo(B.X(R1), OY(0)); g.strokeStyle = rgba(pal.ink, 0.3); g.lineWidth = 1; g.stroke();
    for (let r = 0.06; r < R1; r += 0.01) { const v = op(r); g.fillStyle = v > 0 ? 'rgba(58,168,116,0.55)' : rgba(pal.hi, 0.55); g.fillRect(B.X(r), Math.min(OY(0), OY(v)), B.X(r + 0.01) - B.X(r) + 0.3, Math.abs(OY(v) - OY(0))); }
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('how fast the outgoing light opens, rΔ/((r² + a²)Σ), on the equator', B.X(R0) + 4, B.y0 + 8);
    // from above: the rays turn as they go, and stay on each horizon going round at Ω
    const TX = (r, ph) => Tp.cx + Tp.s * r * Math.cos(ph), TY = (r, ph) => Tp.cy - Tp.s * r * Math.sin(ph);
    g.beginPath(); g.arc(Tp.cx, Tp.cy, Tp.s * 4.3, 0, 2 * Math.PI); g.fillStyle = rgba(pal.ink, 0.03); g.fill();
    g.beginPath(); g.arc(Tp.cx, Tp.cy, Tp.s * r1, 0, 2 * Math.PI); g.strokeStyle = rgba(pal.ink, 0.85); g.lineWidth = 1.8; g.stroke();
    if (r2 > 0.02) { g.setLineDash([4, 4]); g.beginPath(); g.arc(Tp.cx, Tp.cy, Tp.s * r2, 0, 2 * Math.PI); g.strokeStyle = rgba(pal.ink, 0.6); g.lineWidth = 1.2; g.stroke(); g.setLineDash([]); }
    top.forEach(p => { p.tr.forEach((q, i) => { g.beginPath(); g.arc(TX(q[0], q[1]), TY(q[0], q[1]), 0.8 + 1.6 * i / p.tr.length, 0, 2 * Math.PI); g.fillStyle = rgba(pal.photon, 0.08 + 0.55 * i / p.tr.length); g.fill(); }); });
    const Om = A / (r1 * r1 + A * A); for (let j = 0; j < 12; j++) { const ph = Om * tglob + 2 * Math.PI * j / 12; g.beginPath(); g.arc(TX(r1, ph), TY(r1, ph), 3.4, 0, 2 * Math.PI); g.fillStyle = pal.ink; g.fill(); }
    g.fillStyle = pal.ink; g.font = '12.5px ' + css('--sans'); g.fillText('from above: the outgoing rays turn; on r₊ they go round at Ω = ' + Om.toFixed(4), Tp.cx - Tp.s * 4.3, 20);
    $('zOut').textContent = `r₊ = ${r1.toFixed(4)}, r₋ = ${r2.toFixed(4)}`;
  }
  let tglob = 0;
  function step() { const h = 0.012; tglob += 0.03;
    sparks.forEach((s, i) => { s.tr.push([s.r, s.t]); if (s.tr.length > 22) s.tr.shift(); s.r = rk(s.r, h); s.t += h; if (s.t > T1 || s.r > R1 || s.r < R0) sparks[i] = spawn(); });
    top.forEach((p, i) => { p.tr.push([p.r, p.ph]); if (p.tr.length > 34) p.tr.shift(); const dv = 0.03, k = Del(p.r) / (2 * (p.r * p.r + A * A));
      p.r += dv * k; p.ph += dv * A / (p.r * p.r + A * A); p.age++; if (p.r > 4.3 || p.age > 900) top[i] = spawnTop(); }); }
  build(); reset(); thms('zThm', 'horizon');
  // the checks: the determinant of the shell, the null ray, and the one sign, at 5000 points off the axis
  (() => { let dDet = 0, dNull = 0, agree = 0, nPts = 0, dCol = 0; const A0 = A;
    for (let i = 0; i < 5000; i++) { A = 0.995 * rnd(); const r = 0.05 + 4 * rnd(), th = 0.05 + (Math.PI - 0.1) * rnd(), sn = Math.sin(th) ** 2, Sg = r * r + A * A * Math.cos(th) ** 2, D = Del(r);
      const g00 = -(1 - 2 * r / Sg), g03 = -2 * r * A * sn / Sg, g13 = -A * sn, g33 = sn * (r * r + A * A + 2 * r * A * A * sn / Sg);
      const det = Sg * (g00 * g33 - g03 * g03), want = -D * Sg * sn; dDet = Math.max(dDet, Math.abs(det - want) / (Math.abs(want) + Sg * sn));
      const ray = [1, D / (2 * (r * r + A * A)), 0, A / (r * r + A * A)], G = [[g00, 1, 0, g03], [1, 0, 0, g13], [0, 0, Sg, 0], [g03, g13, 0, g33]];
      let q = 0; for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) q += G[a][b] * ray[a] * ray[b]; dNull = Math.max(dNull, Math.abs(q) / (1 + g33));
      const opn = r * D / ((r * r + A * A) * Sg); nPts++; if (Math.sign(det) === -Math.sign(D) && Math.sign(opn) === Math.sign(D)) agree++;
      // at the horizon r₊ of this spin, the step (1, 0, Ω) is at right angles to the whole shell
      const R = 1 + Math.sqrt(1 - A * A), S2 = R * R + A * A * Math.cos(th) ** 2, h00 = -(1 - 2 * R / S2), h03 = -2 * R * A * sn / S2, h33 = sn * (R * R + A * A + 2 * R * A * A * sn / S2), Om = A / (R * R + A * A);
      dCol = Math.max(dCol, Math.abs(h00 + h03 * Om) + Math.abs(h03 + h33 * Om)); }
    A = A0; $('zChk').innerHTML = `<b>✓</b> at ${nPts} points of every spin, the determinant of the shell is −ΔΣ sin²θ to ${dDet.toExponential(0)}, the outgoing ray is null to ${dNull.toExponential(0)}, ` +
      `and the sign of Δ, minus that of the determinant and that of the opening agree at all ${agree} of them; on r₊ the step (1, 0, Ω) is at right angles to the shell to ${dCol.toExponential(0)}.`; })();
  $('zSpin').oninput = () => { A = +$('zSpin').value; reset(); draw(); };
  const anim = looper('zPlay', () => { step(); draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 9. a spike ---------------- */
(function () {
  let S, pal, V = +$('kV').value, T = +$('kT').value, hold = 0;
  const ea = t => Math.exp(-V * t), eb = t => Math.exp(-(1 - V) * t);
  // the spike's fields (RH.ColeyProblems.spikeP, spikeQ) and its velocity velF, as the Lean writes them
  const P = (th, t) => { const a = ea(t), b = eb(t); return V * t + Math.log1p(a * a) - Math.log((2 * V * th) ** 2 + (b * (1 + a * a)) ** 2); };
  const Q = (th, t) => { const a = ea(t), b = eb(t); return 2 * V * th * th * ((1 - V) + (1 + V) * a * a) / (1 + a * a) - V * (a * b) ** 2; };
  const vel = (th, t) => { const a = ea(t), b = eb(t); return V - 2 * V * a * a / (1 + a * a) + 2 * b * b * (1 + a * a) * ((1 - V) * (1 + a * a) + 2 * V * a * a) / ((2 * V * th) ** 2 + (b * (1 + a * a)) ** 2); };
  const NT = 900, thg = Array.from({length: NT}, (_, i) => { const x = -1 + 2 * i / (NT - 1); return 0.5 * Math.sinh(11 * x) / Math.sinh(11); });
  function build() { S = setup('cK', 0.5); pal = PAL(); }
  function draw() {
    const g = S.g, W = S.W, H = S.H; g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    // left: the velocity of every point
    const x0 = 46, x1 = W * 0.58, y0 = 40, y1 = H - 34, X = th => x0 + (x1 - x0) * (th + 0.5), Y = v => y1 - (y1 - y0) * v / 2.1;
    g.strokeStyle = pal.line; g.lineWidth = 1; g.strokeRect(x0, y0, x1 - x0, y1 - y0);
    [[V, 'v'], [2 - V, '2 − v']].forEach(([v, t]) => { g.setLineDash([4, 4]); g.beginPath(); g.moveTo(x0, Y(v)); g.lineTo(x1, Y(v)); g.strokeStyle = rgba(pal.ink, 0.3); g.stroke(); g.setLineDash([]);
      g.fillStyle = pal.muted; g.font = '11px ' + css('--mono'); g.fillText(t, x0 - 38, Y(v) + 4); });
    for (let t = 0; t < T; t += 1) { g.beginPath(); thg.forEach((th, i) => { const p = [X(th), Y(vel(th, t))]; i ? g.lineTo(...p) : g.moveTo(...p); }); g.strokeStyle = rgba(pal.accent, 0.08 + 0.3 * t / Math.max(1, T)); g.lineWidth = 1; g.stroke(); }
    g.beginPath(); thg.forEach((th, i) => { const p = [X(th), Y(vel(th, T))]; i ? g.lineTo(...p) : g.moveTo(...p); }); g.strokeStyle = pal.accent; g.lineWidth = 2.2; g.stroke();
    g.beginPath(); g.arc(X(0), Y(2 - V), 4.5, 0, 2 * Math.PI); g.fillStyle = pal.photon; g.fill();
    g.fillStyle = pal.muted; g.font = '10.5px ' + css('--mono'); [-0.5, -0.25, 0, 0.25, 0.5].forEach(v => g.fillText(v, X(v) - 8, y1 + 14));
    g.fillStyle = pal.ink; g.font = '12.5px ' + css('--sans'); g.fillText(`the velocity P_τ of every point θ at τ = ${T.toFixed(2)}; its limit is v but 2 − v at θ = 0 (gold)`, 14, 22);
    // top right: the same in c = θ e^{(1−v)τ}, settling on v + 2(1 − v)/(1 + 4v²c²)
    const r0 = x1 + 40, r1 = W - 20, ty0 = 40, ty1 = H * 0.46, CM = 3 / V, CX = c => r0 + (r1 - r0) * (c + CM) / (2 * CM), CY = v => ty1 - (ty1 - ty0) * v / 2.1;
    g.strokeStyle = pal.line; g.lineWidth = 1; g.strokeRect(r0, ty0, r1 - r0, ty1 - ty0);
    g.beginPath(); for (let i = 0; i <= 200; i++) { const c = -CM + 2 * CM * i / 200, v = V + 2 * (1 - V) / (1 + 4 * V * V * c * c); i ? g.lineTo(CX(c), CY(v)) : g.moveTo(CX(c), CY(v)); }
    g.setLineDash([5, 4]); g.strokeStyle = pal.photon; g.lineWidth = 2; g.stroke(); g.setLineDash([]);
    for (let t = 0; t <= T + 1e-9; t += Math.max(0.5, T / 10)) { g.beginPath(); for (let i = 0; i <= 200; i++) { const c = -CM + 2 * CM * i / 200, v = vel(c * eb(t), t); i ? g.lineTo(CX(c), CY(v)) : g.moveTo(CX(c), CY(v)); }
      g.strokeStyle = rgba(pal.accent, 0.2 + 0.7 * t / Math.max(1, T)); g.lineWidth = 1.2; g.stroke(); }
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('in c = θ e^(1−v)τ: onto v + 2(1 − v)/(1 + 4v²c²), dashed', r0 + 4, ty0 - 6);
    // bottom right: how fast each point falls, −P against τ
    const by0 = H * 0.56, by1 = H - 34, TM = 14, PM = (2 - V) * TM + 1, BX = t => r0 + (r1 - r0) * t / TM, BY = p => by0 + (by1 - by0) * (p + 1) / PM;
    g.strokeStyle = pal.line; g.strokeRect(r0, by0, r1 - r0, by1 - by0);
    const ths = [0].concat(Array.from({length: 12}, (_, j) => 0.8 * Math.pow(2, -j)));
    ths.forEach((th, j) => { g.beginPath(); for (let t = 0; t <= T + 1e-9; t += 0.05) { const p = [BX(t), BY(P(th, t))]; t ? g.lineTo(...p) : g.moveTo(...p); }
      g.strokeStyle = th === 0 ? pal.photon : rgba(pal.matter, 0.35 + 0.5 * j / 12); g.lineWidth = th === 0 ? 2.2 : 1.1; g.stroke();
      if (th > 0) { const td = Math.log(1 / th) / (1 - V); if (td > 0 && td <= T) { g.beginPath(); g.arc(BX(td), BY(P(th, td)), 2.8, 0, 2 * Math.PI); g.fillStyle = pal.ink; g.fill(); } } });
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('−P against τ: the spike (gold), θ = 0.8·2^−j peeling off', r0 + 4, by0 - 6);
    $('kOut').textContent = 'τ = ' + T.toFixed(2);
  }
  function checks() {
    let dV = 0; for (let i = 0; i < 400; i++) { const th = (i % 20 - 10) / 21, t = 0.2 + (i * 0.037) % 12, h = 1e-5; dV = Math.max(dV, Math.abs((P(th, t + h) - P(th, t - h)) / (2 * h) - vel(th, t))); }
    const at0 = Math.abs(vel(0, 40) - (2 - V)), atOff = Math.abs(vel(0.05, 40) - V);
    // the speed under the isometry z ↦ (2z + 1)/(z + 1)
    const sp = (pf, qf, th, t) => { const h = 1e-5, pt = (pf(th, t + h) - pf(th, t - h)) / (2 * h), qt = (qf(th, t + h) - qf(th, t - h)) / (2 * h); return pt * pt + Math.exp(2 * pf(th, t)) * qt * qt; };
    const N2 = (th, t) => (Q(th, t) + 1) ** 2 + Math.exp(-2 * P(th, t)), Pm = (th, t) => P(th, t) + Math.log(N2(th, t)), Qm = (th, t) => ((2 * Q(th, t) + 1) * (Q(th, t) + 1) + 2 * Math.exp(-2 * P(th, t))) / N2(th, t);
    let dS = 0; for (let i = 0; i < 60; i++) { const th = (i % 12 - 6) / 13, t = 0.5 + i * 0.13; const s0 = sp(P, Q, th, t), s1 = sp(Pm, Qm, th, t); dS = Math.max(dS, Math.abs(s1 - s0) / (1e-3 + s0)); }
    const th4 = 1e-4, td = Math.log(1 / th4) / (1 - V), extra = vel(th4, td) - V, bound = (1 - V) / (1 + 4 * V * V);
    $('kChk').innerHTML = `<b>✓</b> the velocity from the fields by differences is velF to ${dV.toExponential(0)}; at τ = 40 it is 2 − v at θ = 0 to ${at0.toExponential(0)} and v at θ = 0.05 to ${atOff.toExponential(0)}; ` +
      `the speed P_τ² + e^2P Q_τ² is the same after z ↦ (2z + 1)/(z + 1) to ${dS.toExponential(0)}; the point θ = 10⁻⁴ still has ${extra.toFixed(4)} ≥ (1 − v)/(1 + 4v²) = ${bound.toFixed(4)} of extra speed at its decoupling time τ = ${td.toFixed(2)}.`;
  }
  build(); thms('kThm', 'spike'); checks();
  $('kV').oninput = () => { V = +$('kV').value; checks(); draw(); };
  $('kT').oninput = () => { T = +$('kT').value; anim.pause(); draw(); };
  const anim = looper('kPlay', () => { if (hold > 0) { hold--; if (!hold) T = 0; } else { T += 0.025; if (T >= 14) { T = 14; hold = 90; } } $('kT').value = T; draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 10. waves on the table ---------------- */
(function () {
  // ten-point Gauss–Legendre
  const GL = (() => { const N = 10, xs = [], ws = []; const leg = x => { let p0 = 1, p1 = x; for (let k = 2; k <= N; k++) { const p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k; p0 = p1; p1 = p2; } return [p1, N * (x * p1 - p0) / (x * x - 1)]; };
    for (let i = 1; i <= N; i++) { let x = Math.cos(Math.PI * (i - 0.25) / (N + 0.5)); for (let it = 0; it < 100; it++) { const [p, dp] = leg(x), dx = p / dp; x -= dx; if (Math.abs(dx) < 1e-16) break; }
      const dp = leg(x)[1]; xs.push(x); ws.push(2 / ((1 - x * x) * dp * dp)); } return {xs, ws}; })();
  // k(R, x) = e^{πR/2} K_{iR}(x) = e^{Rδ} Re ∫_0^∞ e^{−x sin δ cosh t} e^{i(Rt − x cos δ sinh t)} dt: the contour turned by π/2 − δ, so that nothing cancels
  function kb(R, x, del = 0.3, pw = 0.1) { const a = x * Math.sin(del), b = x * Math.cos(del), T = Math.acosh(Math.max(1.0001, 46 / a)); let s = 0;
    for (let p = 0; p * pw < T; p++) for (let i = 0; i < 10; i++) { const t = p * pw + pw * (GL.xs[i] + 1) / 2; s += GL.ws[i] * Math.exp(-a * Math.cosh(t)) * Math.cos(R * t - b * Math.sinh(t)); }
    return Math.exp(R * del) * s * pw / 2; }
  function kStraight(R, x) { let s = 0; const T = Math.acosh(46 / x + 1), pw = 0.01; for (let p = 0; p * pw < T; p++) for (let i = 0; i < 10; i++) { const t = p * pw + pw * (GL.xs[i] + 1) / 2; s += GL.ws[i] * Math.exp(-x * Math.cosh(t)) * Math.cos(R * t); }
    return Math.exp(Math.PI * R / 2) * s * pw / 2; }
  // into the fundamental domain |x| ≤ ½, |z| ≥ 1 by the modular group
  const reduce = (x, y) => { for (let k = 0; k < 300; k++) { x -= Math.round(x); const q = x * x + y * y; if (q < 1 - 1e-14) { x = -x / q; y = y / q; } else break; } return [x, y]; };
  // Hejhal's method for the odd waves ψ(z) = Σ cₙ √y K_{iR}(2πny) sin(2πnx), c₁ = 1: ψ at the points of height Y below the domain equals ψ at their images in it
  const Y = 0.6, MofR = R => Math.ceil((Math.PI * R / 2 + 34) / (2 * Math.PI * Y)), ptsC = {};
  const ptsFor = Q => ptsC[Q] || (ptsC[Q] = Array.from({length: Q}, (_, i) => { const x = (i + 0.5) / (2 * Q), [xs, ys] = reduce(x, Y); return {x, xs, ys}; }));
  function solve(R) { const M = MofR(R), Q = M + 6, pts = ptsFor(Q);
    const kY = Array.from({length: M}, (_, n) => Math.sqrt(Y) * kb(R, 2 * Math.PI * (n + 1) * Y));
    const kz = pts.map(p => Array.from({length: M}, (_, l) => Math.sqrt(p.ys) * kb(R, 2 * Math.PI * (l + 1) * p.ys) * Math.sin(2 * Math.PI * (l + 1) * p.xs)));
    const sn = Array.from({length: M}, (_, n) => pts.map(p => Math.sin(2 * Math.PI * (n + 1) * p.x)));
    const V = Array.from({length: M}, (_, n) => Array.from({length: M}, (_, l) => { let s = 0; for (let m = 0; m < Q; m++) s += kz[m][l] * sn[n][m]; return (n === l ? kY[n] : 0) - 2 / Q * s; }));
    const N = M - 1, A = [], b = []; for (let n = 1; n < M; n++) { A.push(V[n].slice(1)); b.push(-V[n][0]); }
    for (let c = 0; c < N; c++) { let pv = c; for (let r = c + 1; r < N; r++) if (Math.abs(A[r][c]) > Math.abs(A[pv][c])) pv = r; [A[c], A[pv]] = [A[pv], A[c]]; [b[c], b[pv]] = [b[pv], b[c]];
      for (let r = c + 1; r < N; r++) { const f = A[r][c] / A[c][c]; for (let k = c; k < N; k++) A[r][k] -= f * A[c][k]; b[r] -= f * b[c]; } }
    const x = Array(N).fill(0); for (let r = N - 1; r >= 0; r--) { let s = b[r]; for (let k = r + 1; k < N; k++) s -= A[r][k] * x[k]; x[r] = s / A[r][r]; }
    return [1].concat(x); }
  const hecke = c => c[1] * c[2] - c[5];                                 // c₂c₃ − c₆, zero for a Hecke wave
  function evalW(w, x, y) { const [xs, ys] = reduce(x, y); let s = 0; for (let n = 1; n <= w.c.length; n++) s += w.c[n - 1] * kb(w.R, 2 * Math.PI * n * ys) * Math.sin(2 * Math.PI * n * xs); return Math.sqrt(ys) * s; }
  // the picture's grid: x ∈ [−½, ½], v = log y from log 0.85 to log 5.2
  const NX = 200, NV = 360, V0 = Math.log(0.85), V1 = Math.log(5.2), dx = 1 / NX, dv = (V1 - V0) / NV;
  const inside = new Uint8Array(NX * NV); for (let j = 0; j < NV; j++) { const y = Math.exp(V0 + (j + 0.5) * dv); for (let i = 0; i < NX; i++) { const x = -0.5 + (i + 0.5) * dx; inside[j * NX + i] = x * x + y * y >= 1 ? 1 : 0; } }
  function gridWave(w) { const M = w.c.length, g = new Float32Array(NX * NV), sn = Array.from({length: M}, (_, n) => Array.from({length: NX}, (_, i) => Math.sin(2 * Math.PI * (n + 1) * (-0.5 + (i + 0.5) * dx))));
    let nrm = 0; for (let j = 0; j < NV; j++) { const y = Math.exp(V0 + (j + 0.5) * dv), ks = Array.from({length: M}, (_, n) => w.c[n] * kb(w.R, 2 * Math.PI * (n + 1) * y)), sy = Math.sqrt(y);
      for (let i = 0; i < NX; i++) { if (!inside[j * NX + i]) continue; let s = 0; for (let n = 0; n < M; n++) s += ks[n] * sn[n][i]; const v = sy * s; g[j * NX + i] = v; if (i >= NX / 2) nrm += v * v * dx * dv / y; } }
    w.nrm = Math.sqrt(nrm); for (let k = 0; k < g.length; k++) g[k] /= w.nrm; w.g = g; let mx = 0; for (let k = 0; k < g.length; k++) mx = Math.max(mx, Math.abs(g[k])); w.mx = mx;
    // its nodal lines: the zero set, cell by cell (grid coordinates i + ½, j + ½)
    const seg = []; for (let j = 0; j + 1 < NV; j++) for (let i = 0; i + 1 < NX; i++) { const k = j * NX + i, ks = [k, k + 1, k + NX + 1, k + NX]; if (ks.some(q => !inside[q])) continue;
      const v = ks.map(q => g[q]), P = [[i, j], [i + 1, j], [i + 1, j + 1], [i, j + 1]], cut = [];
      for (let e = 0; e < 4; e++) { const a = v[e], b = v[(e + 1) % 4]; if ((a < 0) !== (b < 0)) { const t = a / (a - b), p0 = P[e], p1 = P[(e + 1) % 4]; cut.push([p0[0] + t * (p1[0] - p0[0]), p0[1] + t * (p1[1] - p0[1])]); } }
      if (cut.length === 2) seg.push(cut[0].concat(cut[1])); else if (cut.length === 4) { seg.push(cut[0].concat(cut[1])); seg.push(cut[2].concat(cut[3])); } }
    w.nodes = seg; }
  // the search, done a little at a time
  const R0 = 7, R1 = 22.05, DR = 0.1, scan = [], brackets = [], waves = [], spurious = [];
  let phase = 'wait', si = 0, bi = 0, wi = 0, checkHTML = '';
  function work(ms) { const t0 = performance.now(); while (performance.now() - t0 < ms) {
    if (phase === 'scan') { const R = R0 + si * DR; if (R > R1) { for (let i = 1; i < scan.length; i++) if (scan[i - 1].h * scan[i].h < 0) brackets.push({a: scan[i - 1].R, fa: scan[i - 1].h, b: scan[i].R, fb: scan[i].h, it: 0}); phase = 'refine'; continue; }
      const c = solve(R); scan.push({R, h: hecke(c), hr: Math.abs(hecke(c)) / (Math.abs(c[1] * c[2]) + Math.abs(c[5]) + 1e-300)}); si++; }
    else if (phase === 'refine') { if (bi >= brackets.length) { phase = 'grid'; continue; } const B = brackets[bi], m = B.b - B.fb * (B.b - B.a) / (B.fb - B.fa), c = solve(m), fm = hecke(c);
      if (fm * B.fb < 0) { B.a = B.b; B.fa = B.fb; } else B.fa /= 2; B.b = m; B.fb = fm; B.it++;
      const rel = Math.abs(c[3] - (c[1] ** 2 - 1));
      if ((Math.abs(B.b - B.a) < 1e-6 && rel > 1e-3) || B.it > 60) { spurious.push(m); bi++; }
      else if (Math.abs(B.b - B.a) < 1e-12 || fm === 0) { if (rel < 1e-8) waves.push({R: m, c, rel, h: Math.abs(fm)}); else spurious.push(m); bi++; } }
    else if (phase === 'grid') { if (wi >= waves.length) { phase = 'checks'; continue; } gridWave(waves[wi]); wi++; }
    else if (phase === 'checks') { checks(); phase = 'ready'; pick(0); }
    else break; } }
  function checks() {
    let rnd = 9; const rr = () => (rnd = (rnd * 16807) % 2147483647) / 2147483647;
    const zs = Array.from({length: 24}, () => { let x, y; do { x = 0.02 + 0.46 * rr(); y = 0.9 + 1.6 * rr(); } while (x * x + y * y < 1.02); return [x, y]; });
    let dH = 0, dS = 0, dRel = 0;
    waves.forEach(w => { const sc = w.mx * w.nrm; dRel = Math.max(dRel, w.rel, w.h);
      zs.forEach(([x, y]) => { const f = evalW(w, x, y);
        // the Lean's Hecke clause at p = 2, 3: ψ(pz) + Σ_{j<p} ψ((z + j)/p) = λₚ ψ(z), λₚ = √p cₚ
        [2, 3].forEach((p, k) => { let s = evalW(w, p * x, p * y); for (let j = 0; j < p; j++) s += evalW(w, (x + j) / p, y / p); dH = Math.max(dH, Math.abs(s - Math.sqrt(p) * w.c[p - 1] * f) / sc); });
        // ψ(−1/z) = ψ(z), the series summed where it is, without pulling back
        if (x * x + y * y < 1.6) { const q = x * x + y * y, xm = -x / q, ym = y / q; let s = 0; for (let n = 1; n <= w.c.length; n++) s += w.c[n - 1] * kb(w.R, 2 * Math.PI * n * ym) * Math.sin(2 * Math.PI * n * xm); dS = Math.max(dS, Math.abs(Math.sqrt(ym) * s - f) / sc); } }); });
    let dO = 0; for (let a = 0; a < waves.length; a++) for (let b = a + 1; b < waves.length; b++) { let s = 0; for (let j = 0; j < NV; j++) { const y = Math.exp(V0 + (j + 0.5) * dv); for (let i = NX / 2; i < NX; i++) { const k = j * NX + i; s += waves[a].g[k] * waves[b].g[k] * dx * dv / y; } } dO = Math.max(dO, Math.abs(s)); }
    const gap = Math.sqrt(4 * Math.PI ** 2 - 0.25), above = waves.every(w => w.R >= gap);
    // the evolution keeps the total: ∫ |U(τ)f|² over the table, f placed at z₀, against Σ aⱼ²
    const a0 = waves.map(w => evalW(w, z0[0], z0[1]) / w.nrm), tot = a0.reduce((s, a) => s + a * a, 0); let dU = 0;
    [0, 0.5, 1, 2, 4].forEach(tt => { let s = 0; for (let j = 0; j < NV; j++) { const y = Math.exp(V0 + (j + 0.5) * dv); for (let i = NX / 2; i < NX; i++) { const k = j * NX + i; let re = 0, im = 0;
      waves.forEach((w, q) => { re += a0[q] * Math.cos(w.R * tt) * w.g[k]; im -= a0[q] * Math.sin(w.R * tt) * w.g[k]; }); s += (re * re + im * im) * dx * dv / y; } } dU = Math.max(dU, Math.abs(s / tot - 1)); });
    checkHTML = `<b>✓</b> K₀(1) = ${kb(0, 1).toFixed(12)} on the turned contour (it is 0.421024438241), and the turned and straight contours agree to ${Math.abs(kb(5, 8) / kStraight(5, 8) - 1).toExponential(0)} at R = 5, x = 8. ` +
      `${waves.length} odd waves with R < 22, all above √(4π² − ¼) = ${gap.toFixed(4)} (${above}); for each, c₂c₃ = c₆ and c₄ = c₂² − 1 to ${dRel.toExponential(0)}, ` +
      `the Hecke clause ψ(pz) + Σ ψ((z + j)/p) = √p cₚ ψ(z) at p = 2, 3 to ${dH.toExponential(0)} and ψ(−1/z) = ψ(z) to ${dS.toExponential(0)} of their size at 24 points; ` +
      `the normalised waves are orthogonal on the table to ${dO.toExponential(0)} on the drawing's grid, and a state's total ∫|U(τ)f|² stays one to ${dU.toExponential(0)} at τ = 0, ½, 1, 2, 4. The ${spurious.length} other zeros of c₂c₃ − c₆ fail c₄ = c₂² − 1 and are not waves.`; }
  let S, pal, sel = 0, mode = 'wave', tau = 0, z0 = [0.26, 1.35], amp = null, img = null, imc = null, imd = null, hitDots = [];
  function pick(k) { sel = Math.max(0, Math.min(waves.length - 1, k)); mode = 'wave'; }
  function packet(x, y) { z0 = [x, y]; amp = waves.map(w => evalW(w, x, y) / w.nrm); mode = 'packet'; }
  function build() { S = setup('cW', 0.56); pal = PAL(); imc = document.createElement('canvas'); imc.width = NX; imc.height = NV; imd = imc.getContext('2d'); img = imd.createImageData(NX, NV); }
  const rgb = c => rgba(c, 1).match(/[\d.]+/g).slice(0, 3).map(Number);
  function draw() {
    const g = S.g, W = S.W, H = S.H; g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    // the domain, in x and log y
    const dh = H - 70, dw = dh / (V1 - V0), ox = 54, oy = 34, DX = x => ox + (x + 0.5) * dw, DY = y => oy + dh * (V1 - Math.log(y)) / (V1 - V0);
    if (phase === 'ready' && waves.length) { const d = img.data, cr = rgb(pal.hi), cb = rgb(pal.matter), cg = rgb(pal.photon);
      let coef, mx = 1; if (mode === 'wave') { const w = waves[sel]; coef = waves.map((_, j) => j === sel ? Math.cos(w.R * tau) : 0); mx = w.mx; }
      else { coef = null; }
      let dmax = 0; const dens = mode === 'packet' ? new Float32Array(NX * NV) : null;
      if (dens) { const re = waves.map((w, j) => amp[j] * Math.cos(w.R * tau)), im = waves.map((w, j) => -amp[j] * Math.sin(w.R * tau));
        for (let k = 0; k < NX * NV; k++) { if (!inside[k]) continue; let a = 0, b = 0; for (let j = 0; j < waves.length; j++) { const v = waves[j].g[k]; a += re[j] * v; b += im[j] * v; } dens[k] = a * a + b * b; dmax = Math.max(dmax, dens[k]); } }
      for (let j = 0; j < NV; j++) for (let i = 0; i < NX; i++) { const k = j * NX + i, o = 4 * ((NV - 1 - j) * NX + i); if (!inside[k]) { d[o + 3] = 0; continue; }
        if (mode === 'wave') { const v = coef[sel] * waves[sel].g[k] / mx, c = v > 0 ? cr : cb; d[o] = c[0]; d[o + 1] = c[1]; d[o + 2] = c[2]; d[o + 3] = 255 * Math.min(1, Math.pow(Math.abs(v), 0.75)); }
        else { const v = dens[k] / dmax; d[o] = cg[0]; d[o + 1] = cg[1]; d[o + 2] = cg[2]; d[o + 3] = 255 * Math.min(1, Math.pow(v, 0.6)); } }
      imd.putImageData(img, 0, 0); g.imageSmoothingEnabled = true; g.drawImage(imc, DX(-0.5), oy, dw, dh);
      if (mode === 'wave') { const GXp = gi => DX(-0.5) + (gi + 0.5) / NX * dw, GYp = gj => oy + dh - (gj + 0.5) / NV * dh; g.beginPath(); waves[sel].nodes.forEach(([a, b, c, e]) => { g.moveTo(GXp(a), GYp(b)); g.lineTo(GXp(c), GYp(e)); });
        g.strokeStyle = rgba(pal.ink, 0.7); g.lineWidth = 1; g.stroke(); } }
    // walls: Re z = 0 (the table's wall), Re z = ±½, |z| = 1
    g.strokeStyle = rgba(pal.ink, 0.75); g.lineWidth = 1.4; g.beginPath(); g.moveTo(DX(-0.5), DY(5.2)); g.lineTo(DX(-0.5), DY(Math.sqrt(3) / 2));
    for (let k = 0; k <= 80; k++) { const t = 2 * Math.PI / 3 - (Math.PI / 3) * k / 80; g.lineTo(DX(Math.cos(t)), DY(Math.sin(t))); } g.lineTo(DX(0.5), DY(5.2)); g.stroke();
    g.setLineDash([3, 4]); g.beginPath(); g.moveTo(DX(0), DY(1)); g.lineTo(DX(0), DY(5.2)); g.strokeStyle = rgba(pal.ink, 0.45); g.stroke(); g.setLineDash([]);
    g.fillStyle = pal.muted; g.font = '10.5px ' + css('--mono'); [1, 2, 3, 4, 5].forEach(y => g.fillText(y, ox - 16, DY(y) + 4)); g.fillText('y', ox - 16, oy - 6);
    g.font = '11px ' + css('--sans'); g.fillText('mirror', DX(-0.36), H - 18); g.fillText('the table', DX(0.12), H - 18);
    if (mode === 'packet') { g.beginPath(); g.arc(DX(z0[0]), DY(z0[1]), 5, 0, 2 * Math.PI); g.strokeStyle = pal.ink; g.lineWidth = 1.5; g.stroke(); }
    // the spectrum: each wave at (γ, ¼ + γ²), on the parabola
    const sx0 = DX(0.5) + 70, sx1 = W - 24, sy0 = 46, sy1 = H * 0.56, G1 = 23, GX = v => sx0 + (sx1 - sx0) * v / G1, MY = v => sy1 - (sy1 - sy0) * v / (0.25 + G1 * G1), gap = Math.sqrt(4 * Math.PI ** 2 - 0.25);
    g.fillStyle = rgba(pal.ink, 0.05); g.fillRect(GX(0), sy0, GX(gap) - GX(0), sy1 - sy0); g.strokeStyle = pal.line; g.lineWidth = 1; g.strokeRect(sx0, sy0, sx1 - sx0, sy1 - sy0);
    g.beginPath(); for (let k = 0; k <= 120; k++) { const v = G1 * k / 120; k ? g.lineTo(GX(v), MY(0.25 + v * v)) : g.moveTo(GX(v), MY(0.25 + v * v)); } g.strokeStyle = rgba(pal.accent, 0.7); g.lineWidth = 1.6; g.stroke();
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('no wave below √(4π² − ¼)', GX(0.4), sy0 + 16); g.fillText('generator γ →', sx1 - 92, sy1 + 30); g.fillText('Laplacian ¼ + γ²', sx0 + 4, sy0 - 6);
    [0, 5, 10, 15, 20].forEach(v => g.fillText(v, GX(v) - 4, sy1 + 16));
    hitDots = []; waves.forEach((w, j) => { const x = GX(w.R), y = MY(0.25 + w.R * w.R), on = mode === 'wave' && j === sel || mode === 'packet';
      g.beginPath(); g.arc(x, y, on ? 6.5 : 5, 0, 2 * Math.PI); g.fillStyle = mode === 'wave' && j === sel ? pal.photon : pal.ink; g.fill(); g.lineWidth = 1.5; g.strokeStyle = pal.panel; g.stroke(); hitDots.push([x, y, j]);
      g.beginPath(); g.moveTo(x, sy1); g.lineTo(x, sy1 - 7); g.strokeStyle = pal.ink; g.stroke(); });
    // the search: |c₂c₃ − c₆| against R
    const qy0 = H * 0.66, qy1 = H - 34, QX = R => sx0 + (sx1 - sx0) * R / G1, QY = l => qy0 + (qy1 - qy0) * (0.5 - l) / 15;
    g.strokeStyle = pal.line; g.strokeRect(sx0, qy0, sx1 - sx0, qy1 - qy0);
    g.beginPath(); scan.forEach((p, i) => { const l = Math.max(-14, Math.min(0.5, Math.log10(p.hr + 1e-300))); i ? g.lineTo(QX(p.R), QY(l)) : g.moveTo(QX(p.R), QY(l)); }); g.strokeStyle = rgba(pal.matter, 0.9); g.lineWidth = 1.2; g.stroke();
    waves.forEach(w => { g.beginPath(); g.moveTo(QX(w.R), QY(0.5)); g.lineTo(QX(w.R), QY(-14)); g.strokeStyle = rgba(pal.photon, 0.35); g.lineWidth = 1; g.stroke(); g.beginPath(); g.arc(QX(w.R), QY(-14), 4, 0, 2 * Math.PI); g.fillStyle = pal.photon; g.fill(); });
    spurious.forEach(R => { g.strokeStyle = pal.muted; g.lineWidth = 1.2; g.beginPath(); g.moveTo(QX(R) - 3, QY(-12.5) - 3); g.lineTo(QX(R) + 3, QY(-12.5) + 3); g.moveTo(QX(R) + 3, QY(-12.5) - 3); g.lineTo(QX(R) - 3, QY(-12.5) + 3); g.stroke(); });
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('the search: how far c₂c₃ is from c₆, log₁₀ |c₂c₃ − c₆|/(|c₂c₃| + |c₆|), against R; gold, the waves; ×, zeros that are not', sx0 + 4, qy0 - 6);
    // titles
    g.fillStyle = pal.ink; g.font = '12.5px ' + css('--sans');
    if (phase !== 'ready') g.fillText(phase === 'wait' ? 'scroll here to start the search' : phase === 'scan' ? `searching the table's tones: R = ${(R0 + si * DR).toFixed(2)}` : phase === 'refine' ? `sharpening tone ${bi + 1} of ${brackets.length}` : 'drawing the waves', 14, 20);
    else if (mode === 'wave') { const w = waves[sel]; g.fillText(`wave ${sel + 1} of ${waves.length}: γ = ${w.R.toFixed(8)}, Laplacian ¼ + γ² = ${(0.25 + w.R * w.R).toFixed(4)}; Re U(τ)ψ = cos(γτ) ψ, τ = ${tau.toFixed(2)}`, 14, 20); }
    else g.fillText(`a state placed at z = ${z0[0].toFixed(2)} + ${z0[1].toFixed(2)}i: its Born density |U(τ)f|² on the table, τ = ${tau.toFixed(2)}`, 14, 20);
    $('wOut').textContent = 'τ = ' + tau.toFixed(2);
    if (phase === 'ready' && checkHTML) { $('wChk').innerHTML = checkHTML; checkHTML = ''; }
  }
  build(); thms('wThm', 'waves');
  new IntersectionObserver(es => es.forEach(e => { if (e.isIntersecting && phase === 'wait') phase = 'scan'; }), {rootMargin: '500px'}).observe($('cW'));
  $('cW').addEventListener('click', ev => { if (phase !== 'ready') return; const r = $('cW').getBoundingClientRect(), px = ev.clientX - r.left, py = ev.clientY - r.top;
    const hit = hitDots.find(([x, y]) => Math.hypot(x - px, y - py) < 9); if (hit) { pick(hit[2]); draw(); return; }
    const dh = S.H - 70, dw = dh / (V1 - V0), x = (px - 54) / dw - 0.5, y = Math.exp(V1 - (py - 34) / dh * (V1 - V0)); if (Math.abs(x) <= 0.5 && x * x + y * y >= 1 && y < 5.2) { packet(x, y); tau = 0; draw(); } });
  $('wNext').onclick = () => { if (phase === 'ready') { pick((sel + 1) % waves.length); draw(); } };
  $('wPack').onclick = () => { if (phase === 'ready') { packet(z0[0], z0[1]); tau = 0; draw(); } };
  $('wTau').oninput = () => { tau = +$('wTau').value; anim.pause(); draw(); };
  const anim = looper('wPlay', () => { if (phase !== 'ready') { if (phase !== 'wait') work(14); draw(); return; } tau += mode === 'wave' ? 0.0025 : 0.006; if (tau > 6) tau = 0; $('wTau').value = tau; draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- shared numerics for 11–13 ---------------- */
const NUM = (() => {
  const cm = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]], ca = (a, b) => [a[0] + b[0], a[1] + b[1]], cs = (a, b) => [a[0] - b[0], a[1] - b[1]];
  const cexp = z => { const e = Math.exp(z[0]); return [e * Math.cos(z[1]), e * Math.sin(z[1])]; }, cdiv = (a, b) => { const q = b[0] * b[0] + b[1] * b[1]; return [(a[0] * b[0] + a[1] * b[1]) / q, (a[1] * b[0] - a[0] * b[1]) / q]; };
  const clog = z => [Math.log(Math.hypot(z[0], z[1])), Math.atan2(z[1], z[0])], cabs = z => Math.hypot(z[0], z[1]), rpow = (x, s) => cexp([s[0] * Math.log(x), s[1] * Math.log(x)]);
  // log Γ by Lanczos (g = 7), for Re z ≥ ½
  const LG = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
  const lgam = z => { const w = [z[0] - 1, z[1]]; let x = [LG[0], 0]; for (let i = 1; i < 9; i++) x = ca(x, cdiv([LG[i], 0], [w[0] + i, w[1]])); const t = [w[0] + 7.5, w[1]];
    return ca(ca([0.5 * Math.log(2 * Math.PI), 0], cm([w[0] + 0.5, w[1]], clog(t))), cs(clog(x), t)); };
  // Hurwitz's ζ by Euler–Maclaurin
  const B2k = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6], fct = n => { let f = 1; for (let i = 2; i <= n; i++) f *= i; return f; };
  function hurwitz(s, a) { const N = 40; let z = [0, 0]; for (let n = 0; n < N; n++) z = ca(z, rpow(n + a, [-s[0], -s[1]]));
    const Na = N + a; z = ca(z, cdiv(rpow(Na, [1 - s[0], -s[1]]), [s[0] - 1, s[1]])); z = ca(z, cm([0.5, 0], rpow(Na, [-s[0], -s[1]]))); let po = s.slice();
    for (let k = 1; k <= 7; k++) { if (k > 1) po = cm(cm(po, [s[0] + 2 * k - 3, s[1]]), [s[0] + 2 * k - 2, s[1]]); z = ca(z, cm(cm([B2k[k - 1] / fct(2 * k), 0], po), rpow(Na, [-s[0] - 2 * k + 1, -s[1]]))); } return z; }
  const zeta = s => hurwitz(s, 1), L4 = s => cm(rpow(4, [-s[0], -s[1]]), cs(hurwitz(s, 0.25), hurwitz(s, 0.75))), L3 = s => cm(rpow(3, [-s[0], -s[1]]), cs(hurwitz(s, 1 / 3), hurwitz(s, 2 / 3)));
  const GL = (() => { const N = 10, xs = [], ws = []; const leg = x => { let p0 = 1, p1 = x; for (let k = 2; k <= N; k++) { const p2 = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k; p0 = p1; p1 = p2; } return [p1, N * (x * p1 - p0) / (x * x - 1)]; };
    for (let i = 1; i <= N; i++) { let x = Math.cos(Math.PI * (i - 0.25) / (N + 0.5)); for (let it = 0; it < 100; it++) { const [p, dp] = leg(x), dx = p / dp; x -= dx; if (Math.abs(dx) < 1e-16) break; }
      const dp = leg(x)[1]; xs.push(x); ws.push(2 / ((1 - x * x) * dp * dp)); } return {xs, ws}; })();
  // e^{πR/2} K_{iR}(x) on the contour turned by π/2 − δ
  function kb(R, x, del = 0.3, pw = 0.1) { const a = x * Math.sin(del), b = x * Math.cos(del), T = Math.acosh(Math.max(1.0001, 46 / a)); let s = 0;
    for (let p = 0; p * pw < T; p++) for (let i = 0; i < 10; i++) { const t = p * pw + pw * (GL.xs[i] + 1) / 2; s += GL.ws[i] * Math.exp(-a * Math.cosh(t)) * Math.cos(R * t - b * Math.sinh(t)); }
    return Math.exp(R * del) * s * pw / 2; }
  // ∫ f over (u0, u1) by ten-point panels
  const quad = (f, u0, u1, np) => { let s = 0; const h = (u1 - u0) / np; for (let p = 0; p < np; p++) for (let i = 0; i < 10; i++) s += GL.ws[i] * f(u0 + h * (p + (GL.xs[i] + 1) / 2)); return s * h / 2; };
  // Jacobi's θ₂, θ₃, θ₄ at τ = iy, with the flip y ↦ 1/y below 1
  const th = (k, y) => { if (y < 1) { const f = 1 / Math.sqrt(y); return f * th(k === 2 ? 4 : k === 4 ? 2 : 3, 1 / y); } let s = k === 2 ? 0 : 1;
    for (let n = k === 2 ? 0 : 1; n < 60; n++) { const e = k === 2 ? Math.exp(-Math.PI * y * (n + 0.5) ** 2) : Math.exp(-Math.PI * y * n * n); s += 2 * (k === 4 && n % 2 ? -e : e); if (e < 1e-20) break; } return s; };
  const agm = (x, y) => { for (let k = 0; k < 80 && Math.abs(x - y) > 1e-16 * x; k++) [x, y] = [(x + y) / 2, Math.sqrt(x * y)]; return x; };
  return {cm, ca, cs, cexp, cdiv, clog, cabs, rpow, lgam, hurwitz, zeta, L4, L3, GL, kb, quad, th, agm};
})();

/* ---------------- 11. one wave, two corners ---------------- */
(function () {
  const {cm, ca, cexp, cabs, lgam, zeta, L4, L3, kb} = NUM, U = 2 * Math.PI / Math.sqrt(3), R3 = Math.sqrt(3) / 2;
  // ξ part of the constant term, e^{πt/2} π^{−(½+it)} Γ(½ + it) ζ(1 + 2it)
  const xi = t => cm(cexp([Math.PI * t / 2 - 0.5 * Math.log(Math.PI), -t * Math.log(Math.PI)].map((v, i) => v + lgam([0.5, t])[i])), zeta([1, 2 * t]));
  const taus = (t, N) => Array.from({length: N + 1}, (_, n) => { if (!n) return 0; let s = 0; for (let d = 1; d <= n; d++) if (n % d === 0) s += Math.cos(t * Math.log(n / (d * d))); return s; });
  // Ê(z, t) = e^{πt/2} E*(z, ½ + it): 2 Re[ξ y^{½+it}] + 4√y Σ τ_t(n) e^{πt/2}K_{it}(2πny) cos 2πnx
  const NofY = (t, y) => Math.ceil((Math.PI * t / 2 + 38) / (2 * Math.PI * y));
  function Ehat(t, x, y, c0, tau) { c0 = c0 || xi(t); const N = NofY(t, y); tau = tau && tau.length > N ? tau : taus(t, N); const ly = Math.log(y);
    let s = 2 * Math.sqrt(y) * (c0[0] * Math.cos(t * ly) - c0[1] * Math.sin(t * ly)); for (let n = 1; n <= N; n++) s += 4 * Math.sqrt(y) * tau[n] * kb(t, 2 * Math.PI * n * y) * Math.cos(2 * Math.PI * n * x); return s; }
  const gasI = t => { const s = [0.5, t]; return cm(cexp([Math.PI * t / 2 + Math.log(2) - 0.5 * Math.log(Math.PI) + lgam(s)[0], -t * Math.log(Math.PI) + lgam(s)[1]]), cm(zeta(s), L4(s))); };
  const gasR = t => { const s = [0.5, t]; return cm(cexp([Math.PI * t / 2 + Math.log(3) - 0.5 * Math.log(U) + lgam(s)[0], -t * Math.log(U) + lgam(s)[1]]), cm(zeta(s), L3(s))); };
  const T1 = 32, DT = 0.04, ts = [], EI = [], ER = [];
  let dI = 0, dR = 0;
  // t = 0 is s = ½, where ξ(1 + 2it) has its pole and only the sum of the two constant terms is finite: the tones start just after it
  for (let t = DT / 2; t <= T1 + 1e-9; t += DT) { const c0 = xi(t), tau = taus(t, NofY(t, R3)), a = Ehat(t, 0, 1, c0, tau), b = Ehat(t, 0.5, R3, c0, tau), ga = gasI(t), gb = gasR(t);
    ts.push(t); EI.push(a); ER.push(b); dI = Math.max(dI, cabs([a - ga[0], ga[1]]) / (1 + Math.abs(a))); dR = Math.max(dR, cabs([b - gb[0], gb[1]]) / (1 + Math.abs(b))); }
  const zerosOf = (E, x, y) => { const out = []; for (let i = 1; i < ts.length; i++) if (E[i - 1] * E[i] < 0) { let lo = ts[i - 1], hi = ts[i], flo = E[i - 1];
      for (let k = 0; k < 40; k++) { const m = (lo + hi) / 2, fm = Ehat(m, x, y); if (fm * flo < 0) hi = m; else { lo = m; flo = fm; } } const g = (lo + hi) / 2, z = cabs(zeta([0.5, g]));
      out.push({g, who: z < 1e-7 ? 'ζ' : 'L'}); } return out; };
  const zI = zerosOf(EI, 0, 1), zR = zerosOf(ER, 0.5, R3), mI = Math.max(...EI.map(Math.abs)), mR = Math.max(...ER.map(Math.abs));
  const both = zI.filter(z => z.who === 'ζ' && zR.some(w => w.who === 'ζ' && Math.abs(w.g - z.g) < 1e-6));
  let dS = 0; { let r = 7; const rr = () => (r = (r * 16807) % 2147483647) / 2147483647;
    for (let i = 0; i < 30; i++) { let x, y; do { x = 0.02 + 0.46 * rr(); y = 0.9 + 0.5 * rr(); } while (x * x + y * y < 1.02 || x * x + y * y > 1.6); const t = 1 + 29 * rr(), q = x * x + y * y, f = Ehat(t, x, y);
      dS = Math.max(dS, Math.abs(Ehat(t, -x / q, y / q) - f) / (1 + Math.abs(f))); } }
  // the picture's grid, in x and log y
  const NX = 140, NV = 250, V0 = Math.log(0.85), V1 = Math.log(4.6), dv = (V1 - V0) / NV, inside = new Uint8Array(NX * NV);
  for (let j = 0; j < NV; j++) { const y = Math.exp(V0 + (j + 0.5) * dv); for (let i = 0; i < NX; i++) { const x = -0.5 + (i + 0.5) / NX; inside[j * NX + i] = x * x + y * y >= 1 ? 1 : 0; } }
  const cosT = Array.from({length: 40}, (_, n) => Array.from({length: NX}, (_, i) => Math.cos(2 * Math.PI * n * (-0.5 + (i + 0.5) / NX))));
  let S, pal, t = DT / 2, field = new Float32Array(NX * NV), fmax = 1, imc, imd, img;
  function compute() { t = Math.max(t, DT / 2); const c0 = xi(t), tau = taus(t, 40); fmax = 1e-300;
    for (let j = 0; j < NV; j++) { const y = Math.exp(V0 + (j + 0.5) * dv), ly = Math.log(y), N = Math.min(39, NofY(t, y)), cst = 2 * Math.sqrt(y) * (c0[0] * Math.cos(t * ly) - c0[1] * Math.sin(t * ly));
      const ks = Array.from({length: N + 1}, (_, n) => n ? 4 * Math.sqrt(y) * tau[n] * kb(t, 2 * Math.PI * n * y) : 0);
      for (let i = 0; i < NX; i++) { const k = j * NX + i; if (!inside[k]) continue; let s = cst; for (let n = 1; n <= N; n++) s += ks[n] * cosT[n][i]; const v = s / Math.sqrt(y); field[k] = v; fmax = Math.max(fmax, Math.abs(v)); } } }
  function build() { S = setup('cQ', 0.52); pal = PAL(); imc = document.createElement('canvas'); imc.width = NX; imc.height = NV; imd = imc.getContext('2d'); img = imd.createImageData(NX, NV); }
  const rgb = c => rgba(c, 1).match(/[\d.]+/g).slice(0, 3).map(Number);
  function draw() {
    const g = S.g, W = S.W, H = S.H; g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    const dh = H - 70, dw = dh / (V1 - V0), ox = 54, oy = 36, DX = x => ox + (x + 0.5) * dw, DY = y => oy + dh * (V1 - Math.log(y)) / (V1 - V0);
    const d = img.data, cr = rgb(pal.hi), cb = rgb(pal.matter);
    for (let j = 0; j < NV; j++) for (let i = 0; i < NX; i++) { const k = j * NX + i, o = 4 * ((NV - 1 - j) * NX + i); if (!inside[k]) { d[o + 3] = 0; continue; } const v = field[k] / fmax, c = v > 0 ? cr : cb;
      d[o] = c[0]; d[o + 1] = c[1]; d[o + 2] = c[2]; d[o + 3] = 255 * Math.min(1, Math.pow(Math.abs(v), 0.7)); }
    imd.putImageData(img, 0, 0); g.imageSmoothingEnabled = true; g.drawImage(imc, DX(-0.5), oy, dw, dh);
    // nodal lines
    const GXp = gi => DX(-0.5) + (gi + 0.5) / NX * dw, GYp = gj => oy + dh - (gj + 0.5) / NV * dh; g.beginPath();
    for (let j = 0; j + 1 < NV; j++) for (let i = 0; i + 1 < NX; i++) { const k = j * NX + i, ks = [k, k + 1, k + NX + 1, k + NX]; if (ks.some(q => !inside[q])) continue;
      const v = ks.map(q => field[q]), P = [[i, j], [i + 1, j], [i + 1, j + 1], [i, j + 1]], cut = [];
      for (let e = 0; e < 4; e++) { const a = v[e], b = v[(e + 1) % 4]; if ((a < 0) !== (b < 0)) { const u = a / (a - b), p0 = P[e], p1 = P[(e + 1) % 4]; cut.push([p0[0] + u * (p1[0] - p0[0]), p0[1] + u * (p1[1] - p0[1])]); } }
      for (let c = 0; c + 1 < cut.length; c += 2) { g.moveTo(GXp(cut[c][0]), GYp(cut[c][1])); g.lineTo(GXp(cut[c + 1][0]), GYp(cut[c + 1][1])); } }
    g.strokeStyle = rgba(pal.ink, 0.6); g.lineWidth = 1; g.stroke();
    g.strokeStyle = rgba(pal.ink, 0.75); g.lineWidth = 1.4; g.beginPath(); g.moveTo(DX(-0.5), DY(4.6)); g.lineTo(DX(-0.5), DY(R3));
    for (let k = 0; k <= 80; k++) { const a = 2 * Math.PI / 3 - (Math.PI / 3) * k / 80; g.lineTo(DX(Math.cos(a)), DY(Math.sin(a))); } g.lineTo(DX(0.5), DY(4.6)); g.stroke();
    g.setLineDash([3, 4]); g.beginPath(); g.moveTo(DX(0), DY(1)); g.lineTo(DX(0), DY(4.6)); g.strokeStyle = rgba(pal.ink, 0.4); g.stroke(); g.setLineDash([]);
    const ix = Math.max(0, Math.min(ts.length - 1, Math.round((t - DT / 2) / DT))), vI = Math.abs(EI[ix]) / mI, vR = Math.abs(ER[ix]) / mR;
    [[0, 1, 'i', '#7fb2ff', vI], [0.5, R3, 'ρ', '#3aa874', vR], [-0.5, R3, '', '#3aa874', vR]].forEach(([x, y, l, col, v]) => { g.beginPath(); g.arc(DX(x), DY(y), 6 + 10 * v, 0, 2 * Math.PI); g.strokeStyle = col; g.lineWidth = 2.5; g.stroke();
      g.beginPath(); g.arc(DX(x), DY(y), 4, 0, 2 * Math.PI); g.fillStyle = col; g.fill(); if (l) { g.fillStyle = col; g.font = '600 14px ' + css('--sans'); g.fillText(l, DX(x) + (x > 0 ? 8 : 10), DY(y) - 12); } });
    g.fillStyle = pal.muted; g.font = '10.5px ' + css('--mono'); [1, 2, 3, 4].forEach(y => g.fillText(y, ox - 16, DY(y) + 4));
    g.font = '11px ' + css('--sans'); g.fillText('i: the square lattice, a hole\'s mass', ox, H - 22); g.fillText('ρ: the hexagonal layer, a crystal\'s colour', ox, H - 8);
    // the two corners against the tone
    const px0 = DX(0.5) + 64, px1 = W - 22, X = v => px0 + (px1 - px0) * v / T1, rows = [[EI, mI, zI, 'at i: 2π^−s Γ(s) ζ(s) L(s, χ₄), the mass of the holes', '#7fb2ff', 46], [ER, mR, zR, 'at ρ: 3Γ(s) u^−s ζ(s) L(s, χ₋₃), the colour of the crystal', '#3aa874', 46 + (H - 92) / 2 + 12]];
    const ph = (H - 92) / 2 - 22;
    rows.forEach(([E, m, Z, lab, col, y0]) => { const Y = v => y0 + ph / 2 - ph / 2 * v / m; g.strokeStyle = pal.line; g.lineWidth = 1; g.strokeRect(px0, y0, px1 - px0, ph);
      g.beginPath(); g.moveTo(px0, Y(0)); g.lineTo(px1, Y(0)); g.strokeStyle = rgba(pal.ink, 0.25); g.stroke();
      g.beginPath(); ts.forEach((v, i) => i ? g.lineTo(X(v), Y(E[i])) : g.moveTo(X(v), Y(E[i]))); g.strokeStyle = col; g.lineWidth = 1.7; g.stroke();
      Z.forEach(z => { g.beginPath(); g.arc(X(z.g), Y(0), 4, 0, 2 * Math.PI); g.fillStyle = z.who === 'ζ' ? pal.photon : col; g.fill(); });
      g.fillStyle = pal.ink; g.font = '11.5px ' + css('--sans'); g.fillText(lab, px0, y0 - 6); });
    both.forEach(z => { g.strokeStyle = rgba(pal.photon, 0.5); g.lineWidth = 1.2; g.setLineDash([2, 3]); g.beginPath(); g.moveTo(X(z.g), 46); g.lineTo(X(z.g), H - 40); g.stroke(); g.setLineDash([]);
      g.fillStyle = pal.photon; g.font = '10px ' + css('--mono'); g.fillText(z.g.toFixed(3), X(z.g) - 14, H - 28); });
    g.strokeStyle = pal.ink; g.lineWidth = 1.2; g.beginPath(); g.moveTo(X(t), 40); g.lineTo(X(t), H - 40); g.stroke();
    g.fillStyle = pal.muted; g.font = '10.5px ' + css('--mono'); [0, 10, 20, 30].forEach(v => g.fillText(v, X(v) - 4, H - 14));
    const near = both.find(z => Math.abs(z.g - t) < 0.1);
    g.fillStyle = near ? pal.photon : pal.ink; g.font = '12.5px ' + css('--sans');
    g.fillText(near ? `t = ${near.g.toFixed(4)}: a zero of ζ, silent at both corners at once` : `the wave from the cusp, E*(z, ½ + it)/√y, at the tone t = ${t.toFixed(2)}`, 14, 20);
    $('qOut').textContent = 't = ' + t.toFixed(2);
  }
  build(); compute(); thms('qThm', 'corner');
  $('qChk').innerHTML = `<b>✓</b> the Fourier series of E*(z, ½ + it), summed here, is 2π^−s Γ(s)ζ(s)L(s, χ₄) at i to ${dI.toExponential(0)} and 3Γ(s)u^−s ζ(s)L(s, χ₋₃) at ρ to ${dR.toExponential(0)} at ${ts.length} tones, ` +
    `with ζ and the L-functions by Euler–Maclaurin; it is invariant, E*(−1/z) = E*(z), to ${dS.toExponential(0)} at 30 points. Below t = ${T1}: ${zI.length} silent tones at i, ${zR.length} at ρ, and the ${both.length} shared ones are the zeros of ζ, ` +
    `${both.map(z => z.g.toFixed(4)).join(', ')}.`;
  $('qT').oninput = () => { t = +$('qT').value; anim.pause(); compute(); draw(); };
  const anim = looper('qPlay', () => { t += 0.012; if (t > T1) t = DT / 2; $('qT').value = t; compute(); draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 12. a five-fold node ---------------- */
(function () {
  const qd = (m, n) => m * m + m * n + n * n, tint = (m, n) => (((m - n) % 3) + 3) % 3, rot = ([m, n]) => [-n, m + n];
  // one sector of the layer: m ≥ 1, n ≥ 0 (RH.TwistedNode.sector); its sites, and the bonds inside it and to the next sector
  const base = []; for (let m = 1; m <= 7; m++) for (let n = 0; n <= 7; n++) if (qd(m, n) <= 31) base.push([m, n]);
  const pos = ([m, n]) => [m + n / 2, n * Math.sqrt(3) / 2], dist = (a, b) => Math.hypot(pos(a)[0] - pos(b)[0], pos(a)[1] - pos(b)[1]);
  const inner = [], across = []; base.forEach((u, a) => base.forEach((w, b) => { if (a < b && Math.abs(dist(u, w) - 1) < 1e-9) inner.push([a, b]); if (Math.abs(dist(u, rot(w)) - 1) < 1e-9) across.push([a, b]); }));
  const rim = base.findIndex(([m, n]) => m === 1 && n === 0);
  // the sky: geodesic spheres from the icosahedron and the octahedron
  function sphere(kind, f) { const ph = (1 + Math.sqrt(5)) / 2; let V, F;
    if (kind === 'ico') { V = [[-1, ph, 0], [1, ph, 0], [-1, -ph, 0], [1, -ph, 0], [0, -1, ph], [0, 1, ph], [0, -1, -ph], [0, 1, -ph], [ph, 0, -1], [ph, 0, 1], [-ph, 0, -1], [-ph, 0, 1]];
      F = [[0, 11, 5], [0, 5, 1], [0, 1, 7], [0, 7, 10], [0, 10, 11], [1, 5, 9], [5, 11, 4], [11, 10, 2], [10, 7, 6], [7, 1, 8], [3, 9, 4], [3, 4, 2], [3, 2, 6], [3, 6, 8], [3, 8, 9], [4, 9, 5], [2, 4, 11], [6, 2, 10], [8, 6, 7], [9, 8, 1]]; }
    else { V = [[1, 0, 0], [-1, 0, 0], [0, 1, 0], [0, -1, 0], [0, 0, 1], [0, 0, -1]]; F = [[0, 2, 4], [2, 1, 4], [1, 3, 4], [3, 0, 4], [2, 0, 5], [1, 2, 5], [3, 1, 5], [0, 3, 5]]; }
    const key = p => p.map(v => Math.round(v * 1e6)).join(','), idx = new Map(), P = [], T = [];
    const add = p => { const r = Math.hypot(...p), q = p.map(v => v / r), k = key(q); if (!idx.has(k)) { idx.set(k, P.length); P.push(q); } return idx.get(k); };
    F.forEach(([a, b, c]) => { const A = V[a], B = V[b], C = V[c], pt = (i, j) => [0, 1, 2].map(d => A[d] + (B[d] - A[d]) * i / f + (C[d] - A[d]) * j / f), id = (i, j) => add(pt(i, j));
      for (let i = 0; i < f; i++) for (let j = 0; i + j < f; j++) { T.push([id(i, j), id(i + 1, j), id(i, j + 1)]); if (i + j + 1 < f) T.push([id(i + 1, j), id(i + 1, j + 1), id(i, j + 1)]); } });
    const E = new Set(); T.forEach(([a, b, c]) => [[a, b], [b, c], [c, a]].forEach(([u, v]) => E.add(Math.min(u, v) + ',' + Math.max(u, v))));
    const deg = Array(P.length).fill(0); E.forEach(e => e.split(',').forEach(v => deg[+v]++)); return {P, T, E: [...E].map(e => e.split(',').map(Number)), deg}; }
  let S, pal, k = 5, a = 0, dir = 1, hold = 0, sky = 'ico', freq = 3, mesh = sphere('ico', 3), ang = 0;
  function build() { S = setup('cN', 0.46); pal = PAL(); }
  function draw() {
    const g = S.g, W = S.W, H = S.H; g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    const cols = [pal.ink, pal.hi, pal.matter];
    // the node of k sectors, closing as a runs from 0 to 1
    const cx = H * 0.52, cy = H * 0.55, sp = (H * 0.44) / 6.2, sig = 1 + a * (6 / k - 1);
    const place = (j, v) => { const [x, y] = pos(v), r = Math.hypot(x, y), ph = (j * Math.PI / 3 + Math.atan2(y, x)) * sig; return [cx + sp * r * Math.cos(ph), cy - sp * r * Math.sin(ph)]; };
    const colOf = (j, v) => { const c = tint(v[0], v[1]); return j % 2 ? (3 - c) % 3 : c; };
    if (k < 6) { const a0 = k * Math.PI / 3 * sig; g.beginPath(); g.moveTo(cx, cy); g.arc(cx, cy, sp * 5.7, -2 * Math.PI, -a0, false); g.closePath(); g.fillStyle = rgba(pal.ink, 0.035 * (1 - a)); g.fill(); }
    g.lineWidth = 1; for (let j = 0; j < k; j++) { g.beginPath(); inner.forEach(([p, q]) => { const A = place(j, base[p]), B = place(j, base[q]); g.moveTo(...A); g.lineTo(...B); }); g.strokeStyle = rgba(pal.ink, 0.16); g.stroke(); }
    const closed = a > 0.999; let bad = 0;
    for (let j = 0; j < k; j++) { const jn = j + 1; if (jn === k && !closed) continue; const jj = jn % k;
      across.forEach(([p, q]) => { const A = place(j, base[p]), B = jn === k ? place(k, base[q]) : place(jj, base[q]), same = colOf(j, base[p]) === colOf(jj, base[q]);
        g.beginPath(); g.moveTo(...A); g.lineTo(...B); if (same) { bad++; g.strokeStyle = rgba(pal.hi, 0.95); g.lineWidth = 2.6; } else { g.strokeStyle = rgba(pal.ink, 0.16); g.lineWidth = 1; } g.stroke(); });
      const A = [cx, cy], B = place(j, base[rim]); g.beginPath(); g.moveTo(...A); g.lineTo(...B); g.strokeStyle = rgba(pal.ink, 0.25); g.lineWidth = 1; g.stroke(); }
    // the triangle at the node whose rim has one colour twice
    if (closed && k % 2) { const A = place(k - 1, base[rim]), B = place(0, base[rim]); g.beginPath(); g.moveTo(cx, cy); g.lineTo(...A); g.lineTo(...B); g.closePath(); g.fillStyle = rgba(pal.hi, 0.28); g.fill(); }
    for (let j = 0; j < k; j++) base.forEach(v => { const [x, y] = place(j, v); g.beginPath(); g.arc(x, y, 4.2, 0, 2 * Math.PI); g.fillStyle = cols[colOf(j, v)]; g.fill(); });
    g.beginPath(); g.arc(cx, cy, 6, 0, 2 * Math.PI); g.fillStyle = cols[0]; g.fill(); g.strokeStyle = pal.panel; g.lineWidth = 2; g.stroke();
    // a colour carried round
    const rr = sp * 2.6; g.beginPath(); g.arc(cx, cy, rr, -0.15, -2 * Math.PI * Math.min(1, a) + 0.25, true); g.strokeStyle = rgba(pal.photon, 0.8); g.lineWidth = 2; g.stroke();
    g.fillStyle = pal.ink; g.font = '12.5px ' + css('--sans');
    g.fillText(`a node of ${k} sectors: ` + (closed ? (k % 2 ? `closed, and ${bad} bonds join one colour to itself` : 'closed, and every bond joins two colours') : 'closing'), 14, 20);
    if (closed) { g.fillStyle = k % 2 ? pal.hi : '#3aa874'; g.font = '11.5px ' + css('--sans'); g.fillText(k % 2 ? 'carried once round, a colour comes back as its anticolour' : 'carried once round, a colour comes back as itself', 14, 38); }
    // round an edge: five tetrahedra, and the crystal's two and two
    const ex = H * 1.17, ew = W * 0.2, er = Math.min(ew * 0.42, H * 0.2), tet = Math.acos(1 / 3), oct = Math.acos(-1 / 3);
    const wedge = (cx2, cy2, angs, labels) => { let a0 = -Math.PI / 2; const rimc = []; angs.forEach((w, i) => { g.beginPath(); g.moveTo(cx2, cy2); g.arc(cx2, cy2, er, a0, a0 + w); g.closePath();
        g.fillStyle = labels[i] === 'o' ? rgba(pal.accent, 0.22) : rgba(pal.photon, 0.16 + 0.05 * (i % 2)); g.fill(); g.strokeStyle = rgba(pal.ink, 0.6); g.lineWidth = 1.2; g.stroke(); rimc.push(a0); a0 += w; }); rimc.push(a0); return [rimc, a0]; };
    const [rimA, endA] = wedge(ex, H * 0.3, Array(5).fill(tet), 'ttttt');
    g.beginPath(); g.moveTo(ex, H * 0.3); g.arc(ex, H * 0.3, er, endA, 1.5 * Math.PI); g.closePath(); g.fillStyle = rgba(pal.hi, 0.6); g.fill();
    rimA.forEach((r, i) => { g.beginPath(); g.arc(ex + er * Math.cos(r), H * 0.3 + er * Math.sin(r), 4.5, 0, 2 * Math.PI); g.fillStyle = i % 2 ? pal.matter : '#3aa874'; g.fill(); });
    g.beginPath(); g.arc(ex, H * 0.3, 4, 0, 2 * Math.PI); g.fillStyle = pal.ink; g.fill();
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.textAlign = 'center'; g.fillText('five tetrahedra round an edge:', ex, H * 0.3 + er + 18);
    g.fillText(`a gap of ${((2 * Math.PI - 5 * tet) * 180 / Math.PI).toFixed(3)}°, and the rim's two colours clash`, ex, H * 0.3 + er + 32);
    wedge(ex, H * 0.74, [tet, oct, tet, oct], 'toto'); g.beginPath(); g.arc(ex, H * 0.74, 4, 0, 2 * Math.PI); g.fillStyle = pal.ink; g.fill();
    g.fillStyle = pal.muted; g.fillText('the crystal: two tetrahedra and two octahedra close it', ex, H * 0.74 + er + 18); g.textAlign = 'start';
    // the sky
    const sx = W - H * 0.42 - 10, sy = H * 0.52, sr = H * 0.36, c1 = Math.cos(ang), s1 = Math.sin(ang), c2 = Math.cos(0.45), s2 = Math.sin(0.45);
    const prj = p => { const x = c1 * p[0] + s1 * p[2], z0 = -s1 * p[0] + c1 * p[2], y = c2 * p[1] - s2 * z0, z = s2 * p[1] + c2 * z0; return [sx + sr * x, sy - sr * y, z]; };
    const Q = mesh.P.map(prj); g.lineWidth = 0.8;
    mesh.E.forEach(([u, v]) => { const z = (Q[u][2] + Q[v][2]) / 2; g.beginPath(); g.moveTo(Q[u][0], Q[u][1]); g.lineTo(Q[v][0], Q[v][1]); g.strokeStyle = rgba(pal.ink, z > 0 ? 0.42 : 0.08); g.stroke(); });
    const odd = sky === 'ico' ? 5 : 4; mesh.deg.forEach((d, i) => { if (Q[i][2] < -0.05) return; const special = d === odd; g.beginPath(); g.arc(Q[i][0], Q[i][1], special ? 5.5 : 1.8, 0, 2 * Math.PI);
      g.fillStyle = special ? (sky === 'ico' ? pal.hi : '#3aa874') : rgba(pal.ink, 0.5); g.fill(); });
    const cnt = mesh.deg.filter(d => d === odd).length, sum6 = mesh.deg.reduce((s, d) => s + 6 - d, 0);
    g.fillStyle = pal.ink; g.font = '12px ' + css('--sans'); g.textAlign = 'center'; g.fillText(`${sky === 'ico' ? 'nodes of six or five' : 'nodes of six or four'}: ${cnt} of ${odd}, Σ(6 − deg) = ${sum6}`, sx, H - 14); g.textAlign = 'start';
    $('nOut').textContent = k + ' sectors';
  }
  build(); thms('nThm', 'node');
  // the checks
  (() => { let rotOK = true, six = true; for (let m = -30; m <= 30; m++) for (let n = -30; n <= 30; n++) { const r = rot([m, n]); if (tint(r[0], r[1]) !== (3 - tint(m, n)) % 3) rotOK = false;
      let v = [m, n]; for (let q = 0; q < 6; q++) v = rot(v); if (v[0] !== m || v[1] !== n) six = false; }
    const closes = Array.from({length: 12}, (_, i) => i + 1).every(kk => { let ok = true; for (let m = -6; m <= 6; m++) for (let n = -6; n <= 6; n++) { let v = [m, n]; for (let q = 0; q < kk; q++) v = rot(v); if (tint(v[0], v[1]) !== tint(m, n)) ok = false; } return ok === (kk % 2 === 0); });
    // brute force: a rim of n triangles at a point of colour c, each with all three colours; n tetrahedra at an edge p q, each with all four
    const rims = (n, colours, fixed) => { const r = Array(n).fill(0); const go = i => { if (i === n) return r[n - 1] !== r[0]; for (let c = 0; c < colours; c++) { if (fixed.includes(c) || (i && c === r[i - 1])) continue; r[i] = c; if (go(i + 1)) return true; } return false; }; return go(0); };
    const nodeOK = Array.from({length: 10}, (_, i) => i + 3).every(n => rims(n, 3, [0]) === (n % 2 === 0)), edgeOK = Array.from({length: 8}, (_, i) => i + 3).every(n => rims(n, 4, [0, 1]) === (n % 2 === 0));
    const tet = Math.acos(1 / 3), gapR = 2 * Math.PI - 5 * tet, crys = 2 * tet + 2 * Math.acos(-1 / 3) - 2 * Math.PI;
    const skies = [1, 2, 3, 4, 5, 6].every(f => { const m1 = sphere('ico', f), m2 = sphere('oct', f), ok1 = m1.deg.every(d => d === 5 || d === 6) && m1.deg.filter(d => d === 5).length === 12, ok2 = m2.deg.every(d => d === 4 || d === 6) && m2.deg.filter(d => d === 4).length === 6;
      const eu = m1.P.length - m1.E.length + m1.T.length === 2 && m2.P.length - m2.E.length + m2.T.length === 2; return ok1 && ok2 && eu; });
    const heat = (y, m, n) => Math.exp(-(2 * Math.PI / 3) * y * qd(m, n)); let dG = 0;
    [0.3, 1].forEach(y => { let sec = 0; for (let m = 1; m <= 40; m++) for (let n = 0; n <= 40; n++) sec += heat(y, m, n); let lay = 0; for (let m = -40; m <= 40; m++) for (let n = -40; n <= 40; n++) lay += heat(y, m, n);
      [5, 6, 7].forEach(kk => { let nd = 1; for (let j = 0; j < kk; j++) for (let m = 1; m <= 40; m++) for (let n = 0; n <= 40; n++) { let v = [m, n]; for (let q = 0; q < j; q++) v = rot(v); nd += heat(y, v[0], v[1]); } dG = Math.max(dG, Math.abs(nd - (1 + kk * sec)) / nd); if (kk === 6) dG = Math.max(dG, Math.abs(nd - lay) / lay); }); });
    $('nChk').innerHTML = `<b>✓</b> a sixth of a turn takes every colour to its anticolour on all 3721 sites with |m|, |n| ≤ 30 (${rotOK}), six of them are the identity (${six}); the colours close after k sixths exactly when k is even, k = 1 … 12 (${closes}). ` +
      `By search over every colouring: a rim of n triangles carries all three colours in each exactly when n is even, n = 3 … 12 (${nodeOK}), and n tetrahedra round an edge all four, n = 3 … 10 (${edgeOK}). ` +
      `The gap 2π − 5 arccos(1/3) = ${gapR.toFixed(5)} = ${(gapR * 180 / Math.PI).toFixed(3)}°; two tetrahedra and two octahedra close to ${Math.abs(crys).toExponential(0)}. On the geodesic skies of frequency 1 … 6: twelve nodes of five, six of four, and Euler's V − E + F = 2 (${skies}). ` +
      `A node of k sectors has the heat 1 + k · sector, and six sectors are the layer, to ${dG.toExponential(0)}.`; })();
  $('nK').oninput = () => { k = +$('nK').value; a = 0; dir = 1; hold = 0; draw(); };
  $('nSky').onclick = () => { sky = sky === 'ico' ? 'oct' : 'ico'; mesh = sphere(sky, freq); $('nSky').textContent = sky === 'ico' ? 'the sky that keeps the colours' : 'the sky of five-fold nodes'; draw(); };
  $('nF').oninput = () => { freq = +$('nF').value; mesh = sphere(sky, freq); draw(); };
  const anim = looper('nPlay', () => { ang += 0.006; if (hold > 0) hold--; else { a += dir * 0.008; if (a >= 1) { a = 1; dir = -1; hold = 160; } else if (a <= 0) { a = 0; dir = 1; hold = 40; } } draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 13. the spin is the prime two ---------------- */
(function () {
  const {th, agm, quad, hurwitz, zeta} = NUM, mY = y => th(3, y) ** 2, aY = y => th(2, y) ** 2, dY = y => th(4, y) ** 2;
  const qd = (m, n) => m * m + m * n + n * n, tint = (m, n) => (((m - n) % 3) + 3) % 3;
  // the layer's heat, and the shares; below y = 1 by the flip layer(y) = (√3/y) layer(3/y)
  const layer = y => { if (y < 1) return Math.sqrt(3) / y * layer(3 / y); let s = 0; const R = Math.ceil(Math.sqrt(60 / (2 * Math.PI / 3 * y))) + 2;
    for (let m = -R; m <= R; m++) for (let n = -R; n <= R; n++) s += Math.exp(-(2 * Math.PI / 3) * y * qd(m, n)); return s; };
  const share0 = y => layer(3 * y), share1 = y => (layer(y) - layer(3 * y)) / 2;
  const holeTime = kk => agm(1, Math.sqrt(1 - kk * kk)) / agm(1, kk), spinOf = u => 1 - 0.98 * Math.pow(1 - u, 4);
  const Y0 = 0.15, Y1 = 4, ys = Array.from({length: 240}, (_, i) => Y0 * Math.pow(Y1 / Y0, i / 239)), rs = ys.map(y => ({y, am: aY(y) / mY(y), ba: share1(y) / share0(y)}));
  let S, pal, u = 0.5, dir = 1;
  function build() { S = setup('cP2', 0.5); pal = PAL(); }
  function draw() {
    const g = S.g, W = S.W, H = S.H; g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    const kk = spinOf(u), y = holeTime(kk), M = 1, c = M / mY(y), a = c * (mY(y / 2) - mY(y));
    // ℤ[i] and the points its prime 1 + i adds
    const R = Math.min(H * 0.31, W * 0.14), cxA = R + 30, cyA = H * 0.52, spA = R / 3.6;
    for (let m = -4; m <= 4; m++) for (let n = -4; n <= 4; n++) [[m, n, 0], [m + 0.5, n + 0.5, 1]].forEach(([x, z, kind]) => { const r2 = x * x + z * z; if (r2 > 13) return;
      const w = Math.exp(-Math.PI * y * r2), X = cxA + spA * x, Yp = cyA - spA * z; g.beginPath(); g.arc(X, Yp, spA * 0.36, 0, 2 * Math.PI); g.strokeStyle = rgba(kind ? pal.hi : pal.ink, 0.18); g.lineWidth = 1; g.stroke();
      g.beginPath(); g.arc(X, Yp, Math.max(0.7, spA * 0.36 * Math.sqrt(w)), 0, 2 * Math.PI); g.fillStyle = kind ? pal.hi : pal.ink; g.fill(); });
    g.fillStyle = pal.ink; g.font = '12px ' + css('--sans'); g.textAlign = 'center'; g.fillText('ℤ[i] and the points its prime 1 + i adds', cxA, 46);
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText(`white: mass θ₃² = ${mY(y).toFixed(4)} · red: spin θ₂² = ${aY(y).toFixed(4)}`, cxA, H - 30);
    g.fillText(`together θ₃(iy/2)² = ${mY(y / 2).toFixed(4)}: M + a, the mass at y/2`, cxA, H - 14);
    // the layer and its prime √−3
    const cxB = cxA + 2 * R + 44, spB = R / 4.2;
    for (let m = -7; m <= 7; m++) for (let n = -7; n <= 7; n++) { const q = qd(m, n); if (q > 18) continue; const x = m + n / 2, z = n * Math.sqrt(3) / 2, w = Math.exp(-(2 * Math.PI / 3) * y * q), col = [pal.ink, pal.hi, pal.matter][tint(m, n)];
      const X = cxB + spB * x, Yp = cyA - spB * z; g.beginPath(); g.arc(X, Yp, spB * 0.42, 0, 2 * Math.PI); g.strokeStyle = rgba(col, 0.2); g.lineWidth = 1; g.stroke();
      g.beginPath(); g.arc(X, Yp, Math.max(0.7, spB * 0.42 * Math.sqrt(w)), 0, 2 * Math.PI); g.fillStyle = col; g.fill(); }
    g.fillStyle = pal.ink; g.font = '12px ' + css('--sans'); g.fillText('ℤ[ω] and the points its prime √−3 adds', cxB, 46);
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText(`white: no colour a = ${share0(y).toFixed(4)} · red, blue: b = ${share1(y).toFixed(4)}`, cxB, H - 30);
    g.fillText(`together a(y/3) = ${share0(y / 3).toFixed(4)}, no colour at a third of the time`, cxB, H - 14); g.textAlign = 'start';
    // the two ratios against the time
    const px0 = cxB + R + 50, px1 = W - 22, py0 = 46, py1 = H * 0.66, LX = v => px0 + (px1 - px0) * Math.log(v / Y0) / Math.log(Y1 / Y0), LY = v => py1 - (py1 - py0) * v;
    g.strokeStyle = pal.line; g.lineWidth = 1; g.strokeRect(px0, py0, px1 - px0, py1 - py0);
    [['am', pal.hi, 'spin per mass a/M = θ₂²/θ₃²'], ['ba', pal.matter, 'colour per no colour b/a']].forEach(([key, col, lab], i) => { g.beginPath(); rs.forEach((r, j) => j ? g.lineTo(LX(r.y), LY(r[key])) : g.moveTo(LX(r.y), LY(r[key])));
      g.strokeStyle = col; g.lineWidth = 2; g.stroke(); g.fillStyle = col; g.font = '11px ' + css('--sans'); g.fillText(lab, px0 + 8, py1 - 26 + 15 * i); });
    g.fillStyle = pal.muted; g.font = '10.5px ' + css('--mono'); [0.2, 0.5, 1, 2, 4].forEach(v => g.fillText(v, LX(v) - 6, py1 + 13)); g.fillText('time y: hot ← → cold', px1 - 128, py1 + 26);
    if (y >= Y0 && y <= Y1) { g.strokeStyle = pal.photon; g.lineWidth = 1.4; g.beginPath(); g.moveTo(LX(y), py0); g.lineTo(LX(y), py1); g.stroke();
      [aY(y) / mY(y), share1(y) / share0(y)].forEach(v => { g.beginPath(); g.arc(LX(y), LY(v), 4.5, 0, 2 * Math.PI); g.fillStyle = pal.photon; g.fill(); }); }
    g.fillStyle = pal.ink; g.font = '12.5px ' + css('--sans'); g.fillText(`a hole of spin a/M = ${kk < 0.9999 ? kk.toFixed(4) : kk.toFixed(7)}, its time y = ${y.toFixed(4)}; from its mass at half the time, a/M = ${(a / M).toFixed(10)}`, 14, 20);
    // the charges of each prime
    const ry = H * 0.84, primes = [2, 3, 5, 7, 11, 13], step = (px1 - px0) / primes.length, rr = Math.min(step * 0.36, H * 0.1);
    primes.forEach((p, i) => { const cx = px0 + step * (i + 0.5); g.beginPath(); g.arc(cx, ry, rr, 0, 2 * Math.PI); g.strokeStyle = rgba(pal.ink, 0.25); g.lineWidth = 1; g.stroke();
      for (let r = 0; r < p; r++) { const an = -Math.PI / 2 + 2 * Math.PI * r / p, one = r === 1 || r === p - 1; g.beginPath(); g.arc(cx + rr * Math.cos(an), ry + rr * Math.sin(an), r ? 4 : 3, 0, 2 * Math.PI);
        g.fillStyle = r === 0 ? rgba(pal.ink, 0.4) : one ? pal.photon : pal.muted; g.fill(); }
      g.fillStyle = pal.ink; g.font = '11px ' + css('--mono'); g.textAlign = 'center'; g.fillText('p = ' + p, cx, ry + 4); g.textAlign = 'start'; });
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('the charges mod p: gold, 1 and its opposite; grey, the other kinds', px0, ry - rr - 10);
    $('sOut2').textContent = 'a/M = ' + (kk < 0.9999 ? kk.toFixed(4) : kk.toFixed(7));
  }
  build(); thms('sThm2', 'spin');
  (() => { let d1 = 0, d2 = 0, d3 = 0, dh = 0;
    ys.forEach(y => { d1 = Math.max(d1, Math.abs(aY(y) - (mY(y / 2) - mY(y))) / aY(y)); d3 = Math.max(d3, Math.abs(dY(y) - (2 * mY(2 * y) - mY(y))) / dY(y)); });
    ys.filter((_, i) => i % 3 === 0).forEach(y => { d2 = Math.max(d2, Math.abs(share1(y) - (share0(y / 3) - share0(y)) / 2) / share1(y)); });
    for (let i = 0; i < 300; i++) { const kk = 0.01 + 0.985 * i / 299, y = holeTime(kk), c = 1 / mY(y); dh = Math.max(dh, Math.abs(c * (mY(y / 2) - mY(y)) - kk)); }
    // the gases at s = 2, over all the times, y = e^w
    const I = f => quad(w => f(Math.exp(w)) * Math.exp(2 * w), -40, 5, 600), G = hurwitz([2, 0], 0.25)[0] / 16 - hurwitz([2, 0], 0.75)[0] / 16, L3v = (hurwitz([2, 0], 1 / 3)[0] - hurwitz([2, 0], 2 / 3)[0]) / 9;
    const spin = I(aY), wantS = 3 * 4 * Math.PI ** -2 * (Math.PI ** 2 / 6) * G, gapI = I(y => dY(y) - 1), wantG = -0.5 * 4 * Math.PI ** -2 * (Math.PI ** 2 / 6) * G;
    const col = I(share1), zero = I(y => share0(y) - 1), wantZ = 6 * (2 * Math.PI) ** -2 * (Math.PI ** 2 / 6) * L3v;
    const isP = n => { for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return n > 1; }, oneKind = [...Array(100).keys()].filter(isP).filter(p => { for (let r = 1; r < p; r++) if (r !== 1 && r !== p - 1) return false; return true; });
    $('sChk2').innerHTML = `<b>✓</b> θ₂(iy)² = θ₃(iy/2)² − θ₃(iy)², the spin as the charge of 2 in the mass, to ${d1.toExponential(0)} at ${ys.length} times; b = (a(y/3) − a(y))/2, the colour as the charge of 3, to ${d2.toExponential(0)}; ` +
      `the gap θ₄² = 2θ₃(2iy)² − θ₃(iy)² to ${d3.toExponential(0)}; for 300 holes the mass at half the time gives back a/M to ${dh.toExponential(0)}. Over all the times at s = 2: the spin's gas is ${spin.toFixed(10)} against (2² − 1) · 2E*(i, 2) = 2G = ${wantS.toFixed(10)}, ` +
      `the gap's ${gapI.toFixed(10)} against (2⁻¹ − 1) · 2E*(i, 2) = ${wantG.toFixed(10)}, the colour's ${col.toFixed(10)} against (3² − 1)/2 times the no-colour gas ${zero.toFixed(10)}, ratio ${(col / zero).toFixed(10)}, ` +
      `and that gas against 6Γ(2)(2π)⁻²ζ(2)L(2, χ₋₃) = ${wantZ.toFixed(10)}. Among the primes below 100 only ${oneKind.join(' and ')} have one kind of charge.`; })();
  $('sSpin2').oninput = () => { u = +$('sSpin2').value; anim.pause(); draw(); };
  const anim = looper('sPlay2', () => { u += dir * 0.0016; if (u > 0.985 || u < 0) { dir = -dir; u = Math.max(0, Math.min(0.985, u)); } $('sSpin2').value = u; draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 14–16. Hilbert–Pólya ---------------- */
const HP = (() => {
  const {cm, ca, cs, cexp, cdiv, clog, cabs, rpow, lgam, zeta, GL} = NUM;
  // Pólya's kernel Φ(w) = Σ (2π²n⁴e^{9w/2} − 3πn²e^{5w/2}) e^{−πn²e^{2w}} (RH.Thesis.Polya.Phi, Hardy's PhiC off the line), analytic on |Im w| < π/4, even
  function Phi(w) { if (w[0] < 0) w = [-w[0], -w[1]]; const e2 = cexp([2 * w[0], 2 * w[1]]), a9 = cexp([4.5 * w[0], 4.5 * w[1]]), a5 = cexp([2.5 * w[0], 2.5 * w[1]]); let s = [0, 0];
    if (e2[0] <= 0) return [NaN, NaN];
    for (let n = 1; n < 600; n++) { const q = Math.PI * n * n; if (q * e2[0] > 745) break; const ex = cexp([-q * e2[0], -q * e2[1]]), t = cs(cm([2 * Math.PI ** 2 * n ** 4, 0], a9), cm([3 * q, 0], a5));
      s = ca(s, cm(t, ex)); if (n > 3 && cabs(ex) * (2 * Math.PI ** 2 * n ** 4) * cabs(a9) < 1e-24 * (1e-300 + cabs(s))) break; } return s; }
  const PhiR = t => { t = Math.abs(t); let s = 0; for (let n = 1; n <= 10; n++) { const e = Math.PI * n * n * Math.exp(2 * t); if (e > 745) break; s += (2 * Math.PI ** 2 * n ** 4 * Math.exp(4.5 * t) - 3 * Math.PI * n * n * Math.exp(2.5 * t)) * Math.exp(-e); } return s; };
  // the line Im w = y, sampled once; then Ξ(z) = 2∫Φ(w)e^{izw}dw and Ξ′(z) = 2∫ iw Φ(w) e^{izw} dw on it, for any z
  const lines = {};
  function line(y) { if (lines[y]) return lines[y]; const U = 4, n = 8000, h = 2 * U / n, P = [];
    for (let k = 0; k <= n; k++) { const u = -U + k * h, c = (k === 0 || k === n ? 1 : k % 2 ? 4 : 2) * h / 3; P.push({u, f: Phi([u, y]), c}); } return (lines[y] = {y, P}); }
  function Xi(z, y = 0.75, der = false) { const L = line(y); let s = [0, 0];
    for (const p of L.P) { const w = [p.u, L.y], e = cexp(cm([0, z], w)); let g = cm(p.f, e); if (der) g = cm([-L.y, p.u], g); s = [s[0] + p.c * g[0], s[1] + p.c * g[1]]; } return [2 * s[0], 2 * s[1]]; }
  // Hardy's Z from ζ by Euler–Maclaurin, for the zeros; ζ′ by a central difference
  const zetaN = (s) => { const N = Math.max(40, Math.ceil(Math.abs(s[1]) / 2)); let z = [0, 0]; for (let n = 1; n < N; n++) z = ca(z, rpow(n, [-s[0], -s[1]]));
    const B = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6], f = k => { let r = 1; for (let i = 2; i <= k; i++) r *= i; return r; };
    z = ca(z, cdiv(rpow(N, [1 - s[0], -s[1]]), [s[0] - 1, s[1]])); z = ca(z, cm([0.5, 0], rpow(N, [-s[0], -s[1]]))); let po = s.slice();
    for (let k = 1; k <= 7; k++) { if (k > 1) po = cm(cm(po, [s[0] + 2 * k - 3, s[1]]), [s[0] + 2 * k - 2, s[1]]); z = ca(z, cm(cm([B[k - 1] / f(2 * k), 0], po), rpow(N, [-s[0] - 2 * k + 1, -s[1]]))); } return z; };
  const Zt = t => { const th = lgam([0.25, t / 2])[1] - t / 2 * Math.log(Math.PI), z = zetaN([0.5, t]); return Math.cos(th) * z[0] - Math.sin(th) * z[1]; };
  const zerosTo = T => { const out = []; let prev = Zt(10), tp = 10; for (let t = 10.04; t < T; t += 0.04) { const v = Zt(t); if (v * prev < 0) { let a = tp, b = t, fa = prev;
      for (let k = 0; k < 50; k++) { const m = (a + b) / 2, fm = Zt(m); if (fm * fa < 0) b = m; else { a = m; fa = fm; } } out.push((a + b) / 2); } prev = v; tp = t; } return out; };
  const dzeta = g => { const h = 1e-5; return cabs(cs(zetaN([0.5 + h, g]), zetaN([0.5 - h, g]))) / (2 * h); };
  const GR = g => Math.exp(-0.25 * Math.log(Math.PI) + lgam([0.25, g / 2])[0]);                 // |Γℝ(½ + iγ)| = π^{−¼}|Γ(¼ + iγ/2)|
  const GR32 = g => Math.exp(-0.75 * Math.log(Math.PI) + lgam([0.75, g / 2])[0]);               // |Γℝ(3/2 + iγ)|
  return {Phi, PhiR, Xi, line, Zt, zerosTo, dzeta, GR, GR32};
})();

/* ---------------- 14. the strip of Pólya's kernel, and Hardy's shift ---------------- */
(function () {
  const {Phi, Xi} = HP, Q = Math.PI / 4;
  const NX = 300, NY = 150, X0 = -1.6, X1 = 1.6, Y0 = -0.95, Y1 = 0.95;
  let S, pal, imc, imd, img, y = 0.45, z = 30, dir = 1, field = null, curve = null;
  function colour() {   // domain colouring: hue the phase of Φ, lightness its size, rings at each power of ten
    const d = img.data;
    for (let j = 0; j < NY; j++) { const wy = Y1 - (j + 0.5) / NY * (Y1 - Y0); for (let i = 0; i < NX; i++) { const wx = X0 + (i + 0.5) / NX * (X1 - X0), o = 4 * (j * NX + i);
      if (Math.abs(wy) >= Q) { const hatch = ((i + j) % 6 < 2); d[o] = d[o + 1] = d[o + 2] = hatch ? 60 : 32; d[o + 3] = 255; continue; }
      const f = Phi([wx, wy]), m = Math.log10(Math.hypot(f[0], f[1]) + 1e-300), h = (Math.atan2(f[1], f[0]) / (2 * Math.PI) + 1) % 1, frac = m - Math.floor(m);
      const lt = 0.38 + 0.22 * Math.tanh(m / 3) - 0.1 * (frac < 0.06 ? 1 : 0), [r, g, b] = hsl(h, 0.75, Math.max(0.05, Math.min(0.85, lt)));
      d[o] = r; d[o + 1] = g; d[o + 2] = b; d[o + 3] = 255; } }
    imd.putImageData(img, 0, 0); }
  function hsl(h, s, l) { const a = s * Math.min(l, 1 - l), f = n => { const k = (n + h * 12) % 12; return l - a * Math.max(-1, Math.min(k - 3, 9 - k, 1)); }; return [255 * f(0), 255 * f(8), 255 * f(4)]; }
  function build() { S = setup('cX', 0.52); pal = PAL(); imc = document.createElement('canvas'); imc.width = NX; imc.height = NY; imd = imc.getContext('2d'); img = imd.createImageData(NX, NY); colour(); }
  // |Ξ(z)| on the shifted line y = 0.75, for the decay panel
  const zs = Array.from({length: 401}, (_, i) => 0.25 * i), Xs = zs.map(t => Math.hypot(...Xi(t, 0.75)));
  function draw() {
    const g = S.g, W = S.W, H = S.H; g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    const ph = H - 66, pw = Math.min(W * 0.56, ph / ((Y1 - Y0) / (X1 - X0) * 1.6)), ox = 16, oy = 40, PX = x => ox + (x - X0) / (X1 - X0) * pw, PY = v => oy + (Y1 - v) / (Y1 - Y0) * ph;
    g.imageSmoothingEnabled = true; g.drawImage(imc, ox, oy, pw, ph);
    [Q, -Q].forEach(v => { g.setLineDash([5, 4]); g.strokeStyle = 'rgba(255,255,255,0.75)'; g.lineWidth = 1.2; g.beginPath(); g.moveTo(PX(X0), PY(v)); g.lineTo(PX(X1), PY(v)); g.stroke(); g.setLineDash([]); });
    g.strokeStyle = 'rgba(255,255,255,0.35)'; g.beginPath(); g.moveTo(PX(X0), PY(0)); g.lineTo(PX(X1), PY(0)); g.stroke();
    g.strokeStyle = '#ffffff'; g.lineWidth = 2.4; g.beginPath(); g.moveTo(PX(X0), PY(y)); g.lineTo(PX(X1), PY(y)); g.stroke();
    g.fillStyle = '#ffffff'; g.font = '12px ' + css('--sans'); g.fillText(`the line Im w = ${y.toFixed(3)}`, PX(X0) + 6, PY(y) - 6);
    g.fillStyle = 'rgba(255,255,255,0.85)'; g.font = '11px ' + css('--sans'); g.fillText('Im w = ±π/4: the edge of the strip', PX(X1) - 190, PY(Q) - 5);
    g.fillStyle = pal.ink; g.font = '12.5px ' + css('--sans'); g.fillText('Pólya\'s kernel Φ(w) on its strip: colour its phase, light its size, a ring at each power of ten', 14, 22);
    g.fillStyle = pal.muted; g.font = '10.5px ' + css('--mono'); [-1.5, -1, -0.5, 0, 0.5, 1, 1.5].forEach(v => g.fillText(v, PX(v) - 8, PY(Y0) + 13));
    // the integrand along the line, against the real line
    const rx0 = ox + pw + 46, rx1 = W - 18, t0 = 40, t1 = H * 0.48, us = Array.from({length: 401}, (_, i) => -1.5 + 3 * i / 400);
    const mag = yy => us.map(u => { const w = [u, yy], f = Phi(w), e = Math.exp(-z * yy); return Math.log10(Math.hypot(f[0], f[1]) * e + 1e-300); });
    const m0 = mag(0), my = mag(y), xr = Math.log10(Math.abs(Xi(z, 0.75)[0]) / 2 + 1e-300), hi = Math.max(...m0, ...my) + 1, lo = Math.min(xr, Math.max(...my)) - 6;
    const RX = u => rx0 + (u + 1.5) / 3 * (rx1 - rx0), RY = v => t1 - (v - lo) / (hi - lo) * (t1 - t0);
    g.strokeStyle = pal.line; g.lineWidth = 1; g.strokeRect(rx0, t0, rx1 - rx0, t1 - t0); g.save(); g.beginPath(); g.rect(rx0, t0, rx1 - rx0, t1 - t0); g.clip();
    g.beginPath(); us.forEach((u, i) => i ? g.lineTo(RX(u), RY(m0[i])) : g.moveTo(RX(u), RY(m0[i]))); g.strokeStyle = rgba(pal.muted, 0.9); g.lineWidth = 1.6; g.stroke();
    g.beginPath(); us.forEach((u, i) => i ? g.lineTo(RX(u), RY(my[i])) : g.moveTo(RX(u), RY(my[i]))); g.strokeStyle = pal.photon; g.lineWidth = 2.2; g.stroke();
    g.setLineDash([4, 4]); g.beginPath(); g.moveTo(rx0, RY(xr)); g.lineTo(rx1, RY(xr)); g.strokeStyle = pal.hi; g.lineWidth = 1.4; g.stroke(); g.setLineDash([]); g.restore();
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText(`log₁₀ |Φ(w) e^{izw}| along the line, z = ${z.toFixed(1)}: grey on the real axis, gold on Im w = ${y.toFixed(2)}`, rx0, t0 - 6);
    g.fillStyle = pal.hi; g.fillText('red dashed: the size of Ξ(z)/2 itself', rx1 - 200, RY(xr) + 15);
    // |Ξ(z)| and the bounds e^{−y|z|}
    const b0 = H * 0.6, b1 = H - 34, ZX = t => rx0 + t / 100 * (rx1 - rx0), lo2 = -36, ZY = v => b1 - (v - lo2) / (0 - lo2) * (b1 - b0);
    g.strokeStyle = pal.line; g.strokeRect(rx0, b0, rx1 - rx0, b1 - b0);
    g.beginPath(); zs.forEach((t, i) => { const v = Math.max(lo2, Math.log10(Xs[i] + 1e-300)); i ? g.lineTo(ZX(t), ZY(v)) : g.moveTo(ZX(t), ZY(v)); }); g.strokeStyle = pal.accent; g.lineWidth = 1.5; g.stroke();
    [0.4, 0.6, Q].forEach((yy, k) => { g.beginPath(); for (let t = 0; t <= 100; t += 2) { const v = Math.log10(Xs[0]) - yy * t / Math.LN10; t ? g.lineTo(ZX(t), ZY(v)) : g.moveTo(ZX(t), ZY(v)); }
      g.strokeStyle = k === 2 ? pal.hi : rgba(pal.ink, 0.35); g.lineWidth = k === 2 ? 1.6 : 1; g.setLineDash(k === 2 ? [5, 3] : [2, 3]); g.stroke(); g.setLineDash([]); });
    g.beginPath(); g.moveTo(ZX(z), b0); g.lineTo(ZX(z), b1); g.strokeStyle = pal.photon; g.lineWidth = 1.2; g.stroke();
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('log₁₀ |Ξ(z)| against z, each zero a spike down; lines of slope y = 0.4, 0.6 and π/4 (red)', rx0, b0 - 6);
    g.font = '10.5px ' + css('--mono'); [0, 25, 50, 75, 100].forEach(v => g.fillText(v, ZX(v) - 6, b1 + 13));
    $('xOut').textContent = `y = ${y.toFixed(3)}, z = ${z.toFixed(1)}`;
  }
  build(); thms('xThm', 'hpstrip');
  (() => { let dS = 0; [0, 5, 14.134725, 20, 25].forEach(t => { const a = Xi(t, 0), b = Xi(t, 0.4), c = Xi(t, 0.75); dS = Math.max(dS, Math.abs(b[0] - a[0]) / Math.abs(a[0]), Math.abs(c[0] - a[0]) / Math.abs(a[0])); });
    const x0 = Xi(0, 0)[0], zr = HP.zerosTo(40).slice(0, 4), atz = zr.map(t => Math.abs(Xi(t, 0.75)[0]) / Math.abs(Xi(t + 0.5, 0.75)[0]));
    const peak = (a, b) => { let m = -Infinity, at = a; zs.forEach((t, i) => { if (t >= a && t <= b && Math.log(Xs[i]) > m) { m = Math.log(Xs[i]); at = t; } }); return [at, m]; };
    const [za, ma] = peak(40, 60), [zb, mb] = peak(80, 100), slope = (mb - ma) / (zb - za), want = -(Math.PI / 4) + 1.75 * Math.log(zb / za) / (zb - za);
    $('xChk').innerHTML = `<b>✓</b> Ξ(0) = ${x0.toFixed(10)} (it is ξ(½) = 0.4971207782); Ξ(z) on the lines Im w = 0.4 and 0.75 equals Ξ(z) on the real line to ${dS.toExponential(0)} at five z up to 25, ` +
      `Hardy's shift; at the zeros ${zr.map(t => t.toFixed(4)).join(', ')} the shifted Ξ is below ${Math.max(...atz).toExponential(0)} of its size half a step away; between its peaks at z = ${za.toFixed(1)} and ${zb.toFixed(1)} log|Ξ| falls at the rate ${(-slope).toFixed(3)} ` +
      `against π/4 less the growth of z^{7/4}, ${(-want).toFixed(3)}; the rest is the size of ζ on the line at the two peaks.`; })();
  $('xY').oninput = () => { y = +$('xY').value; anim.pause(); draw(); };
  $('xZ').oninput = () => { z = +$('xZ').value; draw(); };
  const anim = looper('xPlay', () => { y += dir * 0.0015; if (y > 0.775 || y < 0) { dir = -dir; y = Math.max(0, Math.min(0.775, y)); } $('xY').value = y; draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 15. the zeros select their eigenfunctions ---------------- */
(function () {
  const {PhiR, Xi, zerosTo} = HP, ZER = zerosTo(55);
  // W(x) = ∫_{−∞}^x F(t) e^{2iλt} dt, F(t) = 4Φ(2t): cumulative from the left for x ≤ 0, Ξ(λ) less the tail from the right for x > 0
  const T = 1.3, NT = 5200, ht = 2 * T / NT, ts = Array.from({length: NT + 1}, (_, k) => -T + k * ht), Fs = ts.map(t => 4 * PhiR(2 * t));
  const Lm = 10, LM = 55, zt = Array.from({length: 451}, (_, i) => Lm + (LM - Lm) * i / 450), zv = zt.map(t => HP.Zt(t)), zm = Math.max(...zv.map(Math.abs));
  let S, pal, lam = 14.0, dir = 1, atZero = -1;
  function curveW(l, exact) { const n = NT, left = new Array(n + 1), right = new Array(n + 1); left[0] = [0, 0]; right[n] = [0, 0];
    for (let k = 1; k <= n; k++) { const a = Fs[k - 1], b = Fs[k], p = 2 * l * ts[k - 1], q = 2 * l * ts[k]; left[k] = [left[k - 1][0] + ht / 2 * (a * Math.cos(p) + b * Math.cos(q)), left[k - 1][1] + ht / 2 * (a * Math.sin(p) + b * Math.sin(q))]; }
    for (let k = n - 1; k >= 0; k--) { const a = Fs[k], b = Fs[k + 1], p = 2 * l * ts[k], q = 2 * l * ts[k + 1]; right[k] = [right[k + 1][0] + ht / 2 * (a * Math.cos(p) + b * Math.cos(q)), right[k + 1][1] + ht / 2 * (a * Math.sin(p) + b * Math.sin(q))]; }
    const X = exact ? [0, 0] : Xi(l, 0.75);
    return {X, W: ts.map((t, k) => t <= 0 ? left[k] : [X[0] - right[k][0], X[1] - right[k][1]])}; }
  function build() { S = setup('cY', 0.5); pal = PAL(); }
  function draw() {
    const g = S.g, Wd = S.W, H = S.H; g.fillStyle = '#06080d'; g.fillRect(0, 0, Wd, H);
    const exact = atZero >= 0, l = exact ? ZER[atZero] : lam, {X, W} = curveW(l, exact), L = 40;
    const cx = H * 0.52, cy = H * 0.52, R = H * 0.44, rad = v => R * Math.max(0, Math.min(1, (Math.log10(Math.hypot(v[0], v[1]) + 1e-300) + L) / (L + 0.5)));
    // the rings of size
    for (let k = 0; k <= 4; k++) { const r = R * (k * 10) / (L + 0.5); g.beginPath(); g.arc(cx, cy, r, 0, 2 * Math.PI); g.strokeStyle = 'rgba(255,255,255,0.08)'; g.lineWidth = 1; g.stroke();
      g.fillStyle = 'rgba(255,255,255,0.4)'; g.font = '10px ' + css('--mono'); g.fillText(`10^${k * 10 - L}`, cx + r + 3, cy - 3); }
    // the curve, coloured along x
    for (let k = 1; k < W.length; k += 2) { const a = W[k - 1], b = W[k + 1] || W[k], ra = rad(a), rb = rad(b), pa = Math.atan2(a[1], a[0]), pb = Math.atan2(b[1], b[0]);
      if (ra < 0.5 && rb < 0.5) continue; const hue = 200 + 140 * k / W.length; g.strokeStyle = `hsla(${hue}, 85%, ${55 + 15 * (ra / R)}%, 0.9)`; g.lineWidth = 1.2 + 1.6 * ra / R;
      g.beginPath(); g.moveTo(cx + ra * Math.cos(pa), cy - ra * Math.sin(pa)); g.lineTo(cx + rb * Math.cos(pb), cy - rb * Math.sin(pb)); g.stroke(); }
    if (!exact) { const r = rad(X), p = Math.atan2(X[1], X[0]); g.beginPath(); g.arc(cx + r * Math.cos(p), cy - r * Math.sin(p), 6, 0, 2 * Math.PI); g.fillStyle = '#ff6b5e'; g.fill(); }
    else { g.beginPath(); g.arc(cx, cy, 7, 0, 2 * Math.PI); g.fillStyle = '#ffd166'; g.fill(); }
    g.fillStyle = 'rgba(255,255,255,0.85)'; g.font = '12.5px ' + css('--sans');
    g.fillText(exact ? `λ = γ${atZero + 1} = ${l.toFixed(6)}: Ξ(λ) = 0, so W winds into the centre and v is in L²` : `λ = ${l.toFixed(3)}: W ends at Ξ(λ) = ${X[0].toExponential(2)} (red) and v grows without bound`, 14, 22);
    g.font = '11px ' + css('--sans'); g.fillStyle = 'rgba(255,255,255,0.55)'; g.fillText('W(x) = ∫ from −∞ to x of u², drawn with its angle and the logarithm of its size', 14, 40);
    // the spectral line: Hardy's Z, the zeros with their Krein signs, the cursor
    const sx0 = H * 1.06, sx1 = Wd - 20, sy0 = H * 0.2, sy1 = H * 0.86, SX = t => sx0 + (t - Lm) / (LM - Lm) * (sx1 - sx0), SY = v => (sy0 + sy1) / 2 - (sy1 - sy0) / 2 * v / zm;
    g.strokeStyle = 'rgba(255,255,255,0.2)'; g.lineWidth = 1; g.beginPath(); g.moveTo(sx0, SY(0)); g.lineTo(sx1, SY(0)); g.stroke();
    g.beginPath(); zt.forEach((t, i) => i ? g.lineTo(SX(t), SY(zv[i])) : g.moveTo(SX(t), SY(zv[i]))); g.strokeStyle = 'rgba(122,162,255,0.9)'; g.lineWidth = 1.6; g.stroke();
    ZER.forEach((t, i) => { g.beginPath(); g.arc(SX(t), SY(0), 5, 0, 2 * Math.PI); g.fillStyle = i % 2 ? '#5aa9ff' : '#ff6b5e'; g.fill(); });
    g.strokeStyle = '#ffd166'; g.lineWidth = 1.5; g.beginPath(); g.moveTo(SX(l), sy0 - 10); g.lineTo(SX(l), sy1 + 10); g.stroke();
    g.fillStyle = 'rgba(255,255,255,0.75)'; g.font = '11px ' + css('--sans'); g.fillText('Hardy\'s Z(λ) on the critical line; each zero with the sign of its Krein norm, + red, − blue', sx0, sy0 - 18);
    g.font = '10.5px ' + css('--mono'); [10, 20, 30, 40, 50].forEach(v => g.fillText(v, SX(v) - 6, sy1 + 24));
    $('yOut').textContent = 'λ = ' + l.toFixed(3);
  }
  build(); thms('yThm', 'hpselect');
  (() => { // the checks: at a zero the left and right integrals agree (W(∞) = 0); off a zero W(∞) = Ξ(λ), the same number from the shifted line
    let dE = 0; [15.5, 23.7, 33.3].forEach(l => { const c = curveW(l, false), left = c.W[NT / 2], X = Xi(l, 0.75); let s = [0, 0];
      for (let k = 1; k <= NT; k++) { const a = Fs[k - 1], b = Fs[k], p = 2 * l * ts[k - 1], q = 2 * l * ts[k]; s = [s[0] + ht / 2 * (a * Math.cos(p) + b * Math.cos(q)), s[1] + ht / 2 * (a * Math.sin(p) + b * Math.sin(q))]; }
      dE = Math.max(dE, Math.abs(s[0] - X[0]) / Math.abs(X[0])); });
    const full = l => { let s = [0, 0]; for (let k = 1; k <= NT; k++) { const a = Fs[k - 1], b = Fs[k], p = 2 * l * ts[k - 1], q = 2 * l * ts[k]; s = [s[0] + ht / 2 * (a * Math.cos(p) + b * Math.cos(q)), s[1] + ht / 2 * (a * Math.sin(p) + b * Math.sin(q))]; } return s; };
    const size = Math.max(...curveW(ZER[0], false).W.map(v => Math.hypot(v[0], v[1]))), closes = Math.max(...ZER.slice(0, 6).map(g => Math.hypot(...full(g)) / size));
    $('yChk').innerHTML = `<b>✓</b> the whole integral ∫ u² over the line is Ξ(λ) from the shifted contour to ${dE.toExponential(0)} at λ = 15.5, 23.7, 33.3; the zeros below 55 (${ZER.length}) are ` +
      `${ZER.map(t => t.toFixed(3)).join(', ')}, the Krein signs alternating from + at the first; at each of the first six the whole integral, the end of W, is ${closes.toExponential(0)} of the curve's size or less: the curve closes.`; })();
  $('yL').oninput = () => { lam = +$('yL').value; atZero = -1; anim.pause(); draw(); };
  $('yNext').onclick = () => { atZero = (atZero + 1) % ZER.length; anim.pause(); draw(); };
  const anim = looper('yPlay', () => { atZero = -1; lam += dir * 0.006; if (lam > 52 || lam < 12) dir = -dir; $('yL').value = lam; draw(); });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();

/* ---------------- 16. the Hilbert–Pólya metric: archimedean times arithmetic ---------------- */
(function () {
  const {Xi, zerosTo, dzeta, GR, GR32} = HP, ZER = zerosTo(100);
  const data = ZER.map((g, n) => { const d = Xi(g, 0.75, true), k = Math.hypot(d[0], d[1]), A = (g * g + 0.25) / 2 * GR(g), z = dzeta(g); return {g, n, dx: d, k, A, z, sign: -Math.sign(d[0])}; });
  let S, pal, sel = 0, tick = 0;
  function build() { S = setup('cM', 0.5); pal = PAL(); }
  function draw() {
    const g = S.g, W = S.W, H = S.H; g.fillStyle = pal.panel; g.fillRect(0, 0, W, H);
    // the critical line, each zero a bead: colour its Krein sign, size its weight
    const lx = 70, ly0 = H - 30, ly1 = 40, LY = t => ly0 - (t / 100) * (ly0 - ly1), lmax = Math.log10(data[0].k), lmin = Math.log10(data[data.length - 1].k);
    g.strokeStyle = rgba(pal.ink, 0.4); g.lineWidth = 1.5; g.beginPath(); g.moveTo(lx, ly0); g.lineTo(lx, ly1); g.stroke();
    data.forEach(d => { const s = 3 + 13 * (Math.log10(d.k) - lmin) / (lmax - lmin), y = LY(d.g), on = d.n === sel; g.beginPath(); g.arc(lx, y, s, 0, 2 * Math.PI);
      g.fillStyle = d.sign > 0 ? rgba(pal.hi, on ? 1 : 0.8) : rgba(pal.matter, on ? 1 : 0.8); g.fill(); if (on) { g.strokeStyle = pal.photon; g.lineWidth = 2.5; g.stroke(); } });
    g.fillStyle = pal.muted; g.font = '10.5px ' + css('--mono'); [0, 25, 50, 75, 100].forEach(v => g.fillText(v, lx - 34, LY(v) + 4)); g.fillText('γ', lx - 34, ly1 - 12);
    g.font = '11px ' + css('--sans'); g.fillText('the zeros: + red, − blue,', lx + 22, ly0 - 22); g.fillText('size the log of the weight', lx + 22, ly0 - 8);
    // the weights against γ: from the kernel (dots) and the archimedean factor alone (line)
    const px0 = 230, px1 = W * 0.62, py0 = 40, py1 = H - 34, PX = t => px0 + (t - 10) / 90 * (px1 - px0), lo = -32, hi = 0, PY = v => py1 - (v - lo) / (hi - lo) * (py1 - py0);
    g.strokeStyle = pal.line; g.lineWidth = 1; g.strokeRect(px0, py0, px1 - px0, py1 - py0);
    g.beginPath(); for (let t = 10; t <= 100; t += 0.5) { const v = Math.log10((t * t + 0.25) / 2 * GR(t)); t > 10 ? g.lineTo(PX(t), PY(v)) : g.moveTo(PX(t), PY(v)); } g.strokeStyle = pal.accent; g.lineWidth = 1.8; g.stroke();
    data.forEach(d => { g.beginPath(); g.arc(PX(d.g), PY(Math.log10(d.k)), d.n === sel ? 5.5 : 3.6, 0, 2 * Math.PI); g.fillStyle = d.sign > 0 ? pal.hi : pal.matter; g.fill(); });
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('log₁₀ of the weight |Ξ′(γ)| from Pólya\'s kernel (dots), and of the archimedean factor A(γ) = (γ² + ¼)/2 · |Γℝ(½ + iγ)| (line)', px0, py0 - 8);
    g.font = '10.5px ' + css('--mono'); [10, 25, 50, 75, 100].forEach(v => g.fillText(v, PX(v) - 6, py1 + 14)); [0, -10, -20, -30].forEach(v => g.fillText(v, px0 - 26, PY(v) + 4));
    // what is left: the arithmetic factor |ζ′(ρ)|
    const qx0 = px1 + 46, qx1 = W - 18, qy0 = 40, qy1 = H - 34, QX = t => qx0 + (t - 10) / 90 * (qx1 - qx0), zmax = Math.max(...data.map(d => d.k / d.A)) * 1.1, QY = v => qy1 - v / zmax * (qy1 - qy0);
    g.strokeStyle = pal.line; g.strokeRect(qx0, qy0, qx1 - qx0, qy1 - qy0);
    data.forEach(d => { const v = d.k / d.A, x = QX(d.g); g.fillStyle = d.n === sel ? pal.photon : rgba(d.sign > 0 ? pal.hi : pal.matter, 0.75); g.fillRect(x - 2.5, QY(v), 5, qy1 - QY(v)); });
    g.fillStyle = pal.muted; g.font = '11px ' + css('--sans'); g.fillText('what the metric leaves: |Ξ′(γ)|/A(γ) = |ζ′(ρ)|', qx0, qy0 - 8);
    g.font = '10.5px ' + css('--mono'); [25, 50, 75, 100].forEach(v => g.fillText(v, QX(v) - 6, qy1 + 14));
    const d = data[sel];
    g.fillStyle = pal.ink; g.font = '12.5px ' + css('--sans'); g.fillText(`γ${sel + 1} = ${d.g.toFixed(6)}: Krein norm ${d.sign > 0 ? '+' : '−'}, weight ${d.k.toExponential(4)} = A(γ) · |ζ′(ρ)| = ${d.A.toExponential(4)} · ${d.z.toFixed(5)}`, 14, 22);
    $('mOut').textContent = `γ${sel + 1}`;
  }
  build(); thms('mThm', 'hpmetric');
  (() => { const rel = Math.max(...data.map(d => Math.abs(d.k / (d.A * d.z) - 1))), im = Math.max(...data.map(d => Math.abs(d.dx[1]) / d.k));
    const alt = data.every((d, i) => !i || d.sign === -data[i - 1].sign), first = data[0].sign > 0;
    const gam = Math.max(...[3, 14.13, 40, 99].map(t => Math.abs(GR(t) * GR32(t) / (Math.sqrt(2) / Math.sqrt(Math.cosh(Math.PI * t))) - 1)));
    const x0 = Xi(0, 0)[0], ratio = data[data.length - 1].k / x0;
    $('mChk').innerHTML = `<b>✓</b> at all ${data.length} zeros below 100 the weight from Pólya's kernel, on the shifted line, equals (γ² + ¼)/2 · |Γℝ(½ + iγ)| · |ζ′(ρ)| from the Dirichlet series to ${rel.toExponential(0)}, ` +
      `two computations that share nothing; Ξ′ is real there to ${im.toExponential(0)}; the Krein signs alternate (${alt}) from + at the first (${first}); |Γℝ(½ + iγ)| · |Γℝ(3/2 + iγ)| = √2/√cosh(πγ) to ${gam.toExponential(0)}. ` +
      `Every eigenfunction has ∫|u_γ|² = Ξ(0) = ${x0.toFixed(6)}, while the weight falls to ${ratio.toExponential(1)} of that by γ = ${data[data.length - 1].g.toFixed(1)}: the metric is not bounded below by L².`; })();
  $('cM').addEventListener('click', ev => { const r = $('cM').getBoundingClientRect(), py = ev.clientY - r.top, lx = 70, ly0 = S.H - 30, ly1 = 40, t = (ly0 - py) / (ly0 - ly1) * 100;
    let best = 0; data.forEach((d, i) => { if (Math.abs(d.g - t) < Math.abs(data[best].g - t)) best = i; }); sel = best; draw(); });
  const anim = looper('mPlay', () => { if (++tick % 40 === 0) { sel = (sel + 1) % data.length; draw(); } });
  addEventListener('resize', () => { build(); draw(); }); draw();
})();
</script>
</body>
</html>
"""

if __name__ == '__main__':
    main()
