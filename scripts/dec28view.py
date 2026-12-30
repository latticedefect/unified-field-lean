#!/usr/bin/env python3
"""scripts/dec28view.py — write dag/viewer/dec28.html: the Lean of 27 and 28 December as pictures.

Tom 2026-12-28: "update", "yeah new stuff proved". Six stories, each a picture computed from the definitions its theorems use:
  1. Serre's law for the supersingular networks (PastExtremal): the spectra of the step at 2 on the 58 prime levels of
     Definitions/Def_RH_Tower_FillM8.lean (through scripts/cuspview.py), diagonalised here by Jacobi, against the Plancherel density.
  2. One Frobenius (CMTorus/HodgeTate*, FrobeniusCount): the Frey curve of A + B, its points counted in the browser at every prime, each
     Frobenius a corner of the half-plane.
  3. The hidden classes of Eⁿ (CMTorus/HodgeInv): how many there are, on and off the corners.
  4. Light and gluons (FreeTurns, CurvatureBite, CellDefect, ColourClimb): what a turn costs, what an unfolding takes, and the defect of a cell.
  5. The doubling ladder (DoublingLadder): drawn on unfold.html.
  6. Collatz (Collatz/*): a word, its loop point, its gap, and the primes where it fails to close.
Tom 2026-12-28, "update the viewer based on the recent commits": the afternoon's Lean added to the same page.
  7. The Weil form (SerreLaw/JointLaw, FixedPair, WeilJoin): the networks' limit, and the primes' potential V(w) drawn from Pólya's Φ and Λ.
  8. Hysteresis (Hysteresis/*): the double well of the AdS₅ hole at a temperature on a slider; the band, Bose condensation, the flux average.
  9. Purity (OneFrobenius, TateTrace, WeilRoots, PhaseJoin, HurwitzWeil, TauSheaf, PotentialJoin, TrialityJoin, SqrtNegSeven), in words;
     Yang–Mills (OneTorusChain, CircleTime, BoundedExcess), in words; Steiner's one-run theorem (Collatz/OneRun*), with 3^k in binary.
Tom 2026-12-28, "line it up with our chemical potentials and also our fabric energy": DensityFabric in the Hysteresis section.

Read on every run: the theorems and their docstrings from the Lean files in CITED, and the formulas the page draws (`need`), so the generator
stops when Lean no longer states one. Statuses from dag/viewer/dec28.axioms.out, which `--axioms` rewrites with `#print axioms` on
every theorem named (one Lean process, under scripts/memguard.sh). No library, no network. Run from the repo root with /usr/bin/python3."""
import html, json, math, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
sys.path.insert(0, P('scripts'))
import dec25view, receiptlib as RL, viewer_nav   # the theorem parser and the axiom runner; the page's frame; the list of pages

OUT = P('dag', 'viewer', 'dec28.html')
AXF = P('dag', 'viewer', 'dec28.axioms.out')
STD = {'propext', 'Classical.choice', 'Quot.sound'}
W = 'Vendor/Whole/'
CITED = {
    'net': [('Dec27/PastExtremal/EntryMult', ['serreMoments_supersingular', 'entry_eq_rootMult']), ('Dec27/PastExtremal/HeckeRelation', ['resultant_eq']),
            ('Dec27/PastExtremal/TraceBound', ['every_level_trace_le']), ('Dec27/PastExtremal/Root', ['every_level_root'])],
    'wform': [('Dec28/SerreLaw/Coprime', ['resultant_coprime', 'pairTrace']), ('Dec28/SerreLaw/JointLaw', ['jointLaw']), ('Dec28/SerreLaw/FixedPair', ['fixedPair_error']),
             ('Dec28/SerreLaw/TwistedGram', ['abs_netError_le', 'twistedTraceGram_tendsto']), ('Dec28/SerreLaw/PolyaEdge', ['twistedTraceGram_tendsto_window']),
             ('Dec28/SerreLaw/WeilJoin', ['weilForm_eq_primePotential', 'rh_iff_network'])],
    'frob': [('Dec28/FrobeniusCount/FixedPoints', ['frobeniusTrace_eq_traceOfFrobenius']), ('Dec27/CMTorus/HodgeTateCurves', ['frey_corner', 'frey_tate_deuring', 'abc_frey_corners']),
             ('Dec28/FrobeniusCount/UnitRoot', ['curve_unit_root', 'frey_tateParameter']), ('Dec28/FrobeniusCount/TateTrace', ['trace_frobenius_tateModule']),
             ('Dec28/OneFrobenius/HoleCohomology', ['lefschetz_tate_pow', 'vacuum_kerrDelta', 'count_eq_mass_deficit']),
             ('Dec28/WeilRoots/WeilRoots', ['isPure_of_inCohomology']), ('Dec28/PhaseJoin/PhaseJoin', ['artin_isPure']),
             ('Dec28/HurwitzWeil/HurwitzWeil', ['hurwitz_satoTate_of_weil']), ('Dec28/TauSheaf/TauSheaf', ['ramanujan_of_sheaf']),
             ('Dec28/PotentialJoin/PotentialJoin', ['tau_local_on_line']), ('Dec28/TrialityJoin/TrialityJoin', ['ramanujanExponent_sixth']),
             ('Dec28/SqrtNegSeven/SqrtNegSeven', ['exists_cm7_omega', 'exists_cm7_sqrt_neg_seven']),
             ('Dec28/SqrtNegSeven/Cm7Split', ['hasse_f3375_iff', 'deuring_criterion_neg3375', 'deuring_criterion_16581375']), ('Nov21/ClosedPolynomial/ClosedPolynomial', ['ssRootsTwo_eq_coins'])],
    'hodge': [('Dec27/CMTorus/HodgeInv', ['hodge_classes_generated_by_divisors_all', 'Hdg_one_noncm'])],
    'band': [('Dec28/Hysteresis/DoubleWell', ['bistable_iff', 'band_eq', 'window_is_strip', 'latent']), ('Dec28/Hysteresis/Ladder', ['rh_iff_band_rungs', 'ladder_loop']),
             ('Dec28/Hysteresis/Bose', ['gas_condenses_at_barrier', 'vacuum_condenses']), ('Dec28/Hysteresis/FluxAverage', ['flux_average']),
             ('Dec28/Hysteresis/HeilmannLieb', ['real_roots', 'no_hole']), ('Dec28/DensityFabric/DensityFabric', ['density_fabric', 'mermin_fabric']),
             ('Dec28/DensityFabric/CriticalLine', ['tempered_real_zero_iff', 'density_tendsto_delta']),
             ('Dec28/DensityFabric/AllPrimes', ['curve_density_product']), ('Dec28/DensityFabric/TorusLaw', ['jointLaw_tendsto_dirac']),
             ('Dec28/DensityFabric/GibbsDensity', ['density_minimizes', 'minima_hasProd']), ('Dec28/DensityFabric/KohnSham', ['network_interaction_vanishes'])],
    'gauge': [('Dec28/FreeTurns/LightAndGluons', ['light_free', 'su2_angle_iff', 'su2_angle_cost']), ('Dec28/CurvatureBite/SharpStep', ['peak_step_sharp', 'steps_sharp', 'gap_after_sharp']),
              ('Dec28/CurvatureBite/Flat', ['light_stays']), ('Dec28/CellDefect/Cell', ['density_glue', 'defect_wins', 'cell_running', 'flat_iff']),
              ('Dec27/ColourClimb/StringAllN', ['tension_all_N']), ('Dec27/WallDrop/OneTwist', ['one_twist']),
              ('Dec28/OneTorusChain/ChainSU3', ['chain_su3']), ('Dec28/OneTorusChain/Family', ['far_iff_periodRate']),
              ('Dec28/CircleTime/WordEnergy', ['uniformTime_of_normalised']), ('Dec28/CircleTime/FieldModulus', ['continuumCore_of_gap']),
              ('Dec28/CircleTime/CouplingFloor', ['critical_of_slope']), ('Dec28/CircleTime/SlopeRefused', ['not_coreAt_of_slope', 'coreAt_tendsto_zero']),
              ('Dec28/BoundedExcess/BoundedExcess', ['uniformGap_of_boundedExcess', 'window_of_boundedExcess']),
              ('Dec28/BoundedExcess/TheirLattice', ['cubeZ_su_eq_boxZ', 'cubeBoundAt_iff_theirs']), ('Dec28/BoundedExcess/CubeGap', ['cubeDefect_le_of_cubeBoundAt', 'gap_of_passage']),
              ('Dec28/CarriedColour/Carry', ['carried_preserving']), ('Dec28/CarriedColour/Lattice', ['carried_ceiling', 'carried_second_moment']),
              ('Dec28/CarriedColour/CurrentTails', ['light_tails']), ('Dec28/CarriedColour/Deficit', ['swap_price']), ('Dec28/CarriedColour/TwoCycles', ['deficit_floor'])],
    'ladder': [('Dec27/DoublingLadder/Ladder', ['doubling_ladder', 'step_stops'])],
    'collatz': [('Dec27/Collatz/CycleRuns', ['cycle_runs']), ('Dec27/Collatz/Words', ['density_not_drops']), ('Dec27/Collatz/EigenLattice', ['cycle_iff_balanced', 'mem_loop_legs_iff']),
                ('Dec27/Collatz/Conjecture', ['collatz_iff']), ('Dec27/Collatz/OneRunSteiner', ['steiner', 'one_run_no_cycle']), ('Dec27/Collatz/TwoRunSimons', ['tworun_simons', 'two_run_no_cycle']),
                ('Dec28/CollatzTable/CollatzTable', ['convergent_era', 'cycle_reversed_by_wall']), ('Dec28/CollatzTable/TwoThreeFive', ['gap_five_no_cycle', 'nontrivial_cycle_gap_ge_seven']),
                ('Dec27/Collatz/LoopDen', ['cycle_iff_den_one']), ('Dec27/Collatz/LoopBench', ['same_count_test'])],
    'weil': [('Dec27/WeilCurves/WeilCurves', ['weilConjectures_curve'])],
}
FILES = [W + f + '.lean' for g in CITED.values() for f, _ in g]


def named():
    """The theorems named on the page, by group, each read from its own file."""
    out = []
    for g, fs in CITED.items():
        for f, names in fs:
            t = {x['s']: x for x in dec25view.theorems([W + f + '.lean'])}
            for n in names:
                if n not in t:
                    sys.exit(f'dec28: {f}.lean has no theorem {n}')
                out.append(dict(t[n], g=g))
    return out


def main():
    T = named()
    if '--axioms' in sys.argv:
        dec25view.run_axioms(T, FILES, AXF)
    ax = dec25view.read_axioms(AXF)
    for t in T:
        if t['n'] not in ax or not set(ax[t['n']]) <= STD:
            sys.exit(f"dec28: {t['n']} has no standard axiom line in {os.path.relpath(AXF, ROOT)}; run with --axioms")
    need = dec25view.need
    need(W + 'Dec14/HeckeAngleLaw/HeckeAngleLaw.lean', 'haar θ * (1 + r) / letter r θ', 'def plancherel (q θ : ℝ) : ℝ := law q⁻¹ θ')
    need(W + 'Dec14/FreyStitch/FreyStitch.lean', '⟨0, B - A, 0, -(A * B), 0⟩')
    need(W + 'Dec28/CurvatureBite/SharpStep.lean', 'def fall (K : ℝ) : ℝ := K - K / (4 * (K + 2))', '≤ 4 * β + 8 * log β + 36')
    need(W + 'Dec28/CurvatureBite/Bite.lean', 'exact (peak_wilson hβ).mono')
    need(W + 'Dec28/FreeTurns/LightAndGluons.lean', '= 2 * (l : ℝ) ^ 3 * Real.sin θ ^ 2')
    need(W + 'Dec28/CellDefect/Cell.lean', '4 - 2 * (x * (1 - x)) - f * (x ^ 2 + (1 - x) ^ 2) - s * (x * (1 - x))')
    need(W + 'Dec27/Collatz/CycleDivide.lean', 'if ε k then 3 * patGap ε k + 2 ^ k else patGap ε k')
    need(W + 'Dec27/Collatz/CycleGap.lean', 'if n % 2 = 0 then n / 2 else (3 * n + 1) / 2')
    need('Definitions/Def_RH_Thesis_Polya.lean', '(2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)',
         '- 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))')
    need(W + 'Dec28/SerreLaw/WeilJoin.lean', 'Λ n / Real.sqrt (n : ℝ) * ((Phi (w + Real.log (n : ℝ)) + Phi (w - Real.log (n : ℝ))) / Phi w)')
    need(W + 'Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean', '3 / 2 * offShell 4 lam ρ = 3 / 4 * ρ ^ 2 - lam / 2 * ρ ^ 3 + 3 / 4 * ρ ^ 4')
    need(W + 'Dec27/Collatz/OneRunPrime.lean', 'def oneRun (k : ℕ) (i : ℕ) : Bool := decide (i < k)')
    cwd = os.getcwd()
    os.chdir(ROOT)
    import cuspview
    L, bad, _ = cuspview.levels()
    os.chdir(cwd)
    if bad:
        sys.exit(f'dec28: {len(bad)} levels fail their integer checks')
    count = 0
    for d in ('Dec27', 'Dec28'):
        import subprocess
        for f in subprocess.run(['git', '-C', ROOT, 'ls-files', f'{W}{d}/*.lean'], capture_output=True, text=True).stdout.split():
            count += len(re.findall(r'^(?:theorem|lemma) ', open(P(f), encoding='utf-8').read(), re.M))
    blob = {'levels': [{'q': l['q'], 'B': l['B'], 'm': l['m']} for l in L]}
    link = lambda t: f'<a class="mono" href="../../{t["f"]}">{html.escape(t["s"])}</a>'
    by = {t['s']: link(t) for t in T}
    rows = ''.join(f'<tr><td>{link(t)}</td><td>{html.escape(t["d"].replace("**", "").replace("`", ""))}</td></tr>' for t in T)
    body = BODY
    for k, v in by.items():
        body = body.replace('{{' + k + '}}', v)
    left = re.findall(r'\{\{(\w+)\}\}', body)
    if left:
        sys.exit(f'dec28: the page names theorems that are not in CITED: {left}')
    body = body.replace('__COUNT__', f'{count:,}').replace('__N__', str(len(T))).replace('__ROWS__', rows)
    footer = ('Generated by <span class="mono">scripts/dec28view.py</span>. Theorems and formulas are read from the Lean files on every run; axioms from '
              '<span class="mono">dag/viewer/dec28.axioms.out</span>. The numbers in the pictures are computed in this page: pictures, not receipts.')
    out = RL.page('dec28.html', 'New in Lean: 27 and 28 December', [('net', 'Serre’s law'), ('weil', 'The Weil form'), ('frob', 'One Frobenius'), ('hodge', 'Hidden classes'),
                                                                     ('band', 'Hysteresis'), ('gauge', 'Light and gluons'), ('ladder', 'The ladder'), ('collatz', 'Collatz'),
                                                                     ('all', 'The theorems')], body, footer, blob, SCRIPT)
    with open(OUT, 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'dec28: {len(T)} theorems named, all on the standard axioms; {len(L)} levels; {count} theorems in the two days; wrote dag/viewer/dec28.html ({len(out) // 1024} KB)')
    viewer_nav.main()


BODY = r'''
<style>
:root{--s1:#257de0;--s2:#f47230;--s3:#00b894}
@media (prefers-color-scheme: dark){:root:where(:not([data-theme="light"])){--s1:#338ced;--s2:#e76624;--s3:#00a888}}
:root[data-theme="dark"]{--s1:#338ced;--s2:#e76624;--s3:#00a888}
.two{display:grid;grid-template-columns:minmax(0,3fr) minmax(0,2fr);gap:14px;align-items:start;margin:12px 0}
.two .card{margin:0}
.half{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:14px;margin:12px 0}
.kv{display:grid;grid-template-columns:auto 1fr;gap:3px 12px;font-size:13.5px}
.kv span{color:var(--muted)} .kv b{font-weight:600}
.key{display:flex;gap:16px;flex-wrap:wrap;font-size:13px;color:var(--muted);margin-top:6px}
.key i{display:inline-block;width:11px;height:11px;border-radius:3px;margin-right:6px;vertical-align:-1px}
.key i.ln{height:3px;border-radius:2px;vertical-align:3px;width:16px}
.not{border-left:3px solid var(--line);padding:2px 0 2px 12px;color:var(--muted);font-size:14px;max-width:820px}
.tiles{display:grid;grid-template-columns:repeat(5,1fr);gap:10px;margin:12px 0}
.tiles div{background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:12px 14px}
.tiles b{display:block;font-size:24px;font-weight:650;line-height:1.2} .tiles span{font-size:13px;color:var(--muted)}
.word{display:flex;flex-wrap:wrap;gap:4px;margin:6px 0}
.word button{font:600 14px var(--mono);width:34px;height:34px;border-radius:7px;border:1px solid var(--line);background:var(--panel);color:var(--ink);cursor:pointer}
.word button.odd{background:var(--ink);color:var(--bg)}
.gridn{display:grid;gap:3px;max-width:330px}
.gridn i{aspect-ratio:1;border-radius:5px;border:1px solid var(--line);display:flex;align-items:center;justify-content:center;font:11px var(--mono);color:var(--muted);font-style:normal}
.gridn i.d{background:var(--s1);border-color:var(--s1);color:#fff} .gridn i.s{background:var(--s2);border-color:var(--s2);color:#fff}
table.thm{border-collapse:collapse;font-size:13.5px;width:100%} table.thm td{border-top:1px solid var(--line);padding:7px 10px 7px 0;vertical-align:top} table.thm td:first-child{white-space:nowrap}
input[type=number]{font:inherit;width:84px;padding:4px 6px;border:1px solid var(--line);border-radius:7px;background:var(--panel);color:var(--ink)}
@media (max-width:820px){.two,.half{grid-template-columns:1fr}.tiles{grid-template-columns:repeat(2,1fr)}table.thm td:first-child{white-space:normal}}
</style>
<section>
  <h2>What two days proved</h2>
  <p class="lede">__COUNT__ theorems went into the tree on 27 and 28 December. This page draws the __N__ that carry the story. Each one rests on Lean's three
  standard axioms and nothing else. The two big ones: the supersingular networks fill their band by Serre's law, with no hypothesis left,
  and every Frobenius of an elliptic curve is a point of the same half-plane as a spinning hole. The afternoon of the 28th added more: the networks
  carry the Weil form, the band between Ramanujan's bound and the vacuum is a hysteresis loop, Collatz has no loop with one run of odd steps but 1 → 2 → 1, Alpöge and Sussman's
  lattice is ours, and the curve of discriminant −7 carries (1 + √−7)/2.</p>
</section>

<section id="net">
  <h2>The networks settle into one law</h2>
  <p class="lede">At each prime level there is a network: the supersingular curves, joined by steps of a fixed prime. Its step has a list of frequencies, and Ramanujan's bound keeps them in a
  band. Now the shape inside the band is proved too. For every prime step, there are levels along which the frequencies spread out as Serre's law says, and nothing is assumed
  ({{serreMoments_supersingular}}).</p>
  <div class="two"><div class="chart"><h4>Frequencies of the step at 2, as angles, against Serre's law</h4><div id="hist"></div>
      <div class="key"><span><i style="background:var(--s1)"></i>the networks, pooled</span><span><i class="ln" style="background:var(--s2)"></i>the law</span></div>
      <div class="controls" style="margin:8px 0 0"><div class="ctl"><label for="nq">levels up to <b id="nqv"></b></label><input id="nq" type="range" min="0" value="0"></div></div></div>
    <div class="card" id="netf"></div></div>
  <p class="lede"><b>How.</b> The number of steps from one curve to another is how often its j-value is a root of the modular polynomial ({{entry_eq_rootMult}}). Those polynomials multiply by
  Hecke's rule, as whole-number polynomials ({{resultant_eq}}). So going round a loop is rare: at most a fixed number of loops at every level ({{every_level_trace_le}}).</p>
  <p class="not">The picture pools the 58 levels whose networks the tree holds in full. They are small, so the bars are rough. The theorem is about the limit.</p>
</section>

<section id="weil">
  <h2>The networks carry the Weil form</h2>
  <p class="lede">Serre's law now holds for two primes at once. The modular polynomials multiply at coprime levels, Res(Φ<sub>M</sub>, Φ<sub>N</sub>) = Φ<sub>MN</sub> over ℤ ({{resultant_coprime}}),
  so on the networks the normalised trace of c<sub>a</sub>(T<sub>q</sub>) c<sub>b</sub>(T<sub>r</sub>) tends to 0 unless a = b = 0 ({{pairTrace}}), and the frequencies of the steps at 2 and at 3 on the same network
  become independent, each with its own law ({{jointLaw}}). The one arithmetic
  input that the thesis left as an external input, the fixed-pair limit, is a theorem on the actual networks: the normalised trace of two cyclic steps tends to the number of non-backtracking walks of
  that length on the tree when the two are the same, and to 0 when they differ ({{fixedPair_error}}).</p>
  <p class="lede"><b>The thesis's consumer, without its tower.</b> The thesis derived this limit inside a larger construction. Only two estimates are needed, and both are proved here. On the
  networks the class error is at most 20mn for prime powers m, n below the level ({{abs_netError_le}}), so for every family of edge vectors with Σ n‖e(n)‖ finite the networks' twisted V-trace Gram tends to the
  diagonal prime packing ({{twistedTraceGram_tendsto}}). On the thesis's Pólya edges, built on the tree's own kernel Φ, that limit is the prime side of Weil's explicit formula, for every window
  ({{twistedTraceGram_tendsto_window}}).</p>
  <p class="lede"><b>From there to the Riemann hypothesis.</b> One square opened per prime turns the tree's
  Weil form into the networks' energy, the pole and archimedean terms, and a single potential of the primes ({{weilForm_eq_primePotential}}):
  W(g) = archPart(g) + E(g/Φ) − ∫ g(w)² V(w) dw, with V(w) = Σ Λ(n)/√n · (Φ(w + log n) + Φ(w − log n))/Φ(w). The Riemann hypothesis holds exactly when, for every window g, the networks'
  limit is at least the diagonal energy less the archimedean part ({{rh_iff_network}}).</p>
  <div class="two"><div class="chart"><h4>The primes' potential V(w), computed here from Φ and Λ</h4><div id="pot"></div></div><div class="card" id="potf"></div></div>
  <p class="not">The inequality holds because the Riemann hypothesis is a theorem of the tree. That the networks' energy alone bounds the potential, without it, is not proved.</p>
</section>

<section id="frob">
  <h2>There is one Frobenius</h2>
  <p class="lede">Take the Frey curve y² = x(x − A)(x + B) and count its points at a prime. The count gives a number, the trace. It is the same number that
  Frobenius has as a degree ({{frobeniusTrace_eq_traceOfFrobenius}}), so its root is a point with a size and an angle. That point is always a corner: a shape with extra symmetry, like the square or the
  hexagon ({{frey_corner}}).</p>
  <div class="controls"><label>A <input id="fa" type="number" value="5"></label> <label>B <input id="fb" type="number" value="27"></label> <span class="note" id="fmsg"></span></div>
  <div class="two"><div class="chart"><h4>Its Frobenius at every prime below 500: the angle, with small primes near the centre</h4><div id="frey"></div>
      <div class="key"><span><i style="background:var(--s1);border-radius:50%"></i>ordinary: Tate's theorem holds for every power</span><span><i style="background:var(--s2);border-radius:50%"></i>supersingular: a quarter turn</span></div></div>
    <div class="card" id="freyf"></div></div>
  <p class="lede"><b>What it gives.</b> At every ordinary prime, each class that Frobenius fixes on any power of the curve is built from divisors: Tate's theorem ({{frey_tate_deuring}}). The primes with no corner are the odd primes
  that divide ABC, and abc bounds the discriminant by a constant times the power 6 + ε of their product ({{abc_frey_corners}}). At those primes the curve has a Tate parameter and at ordinary primes a unit root, and each is the fixed point of a contraction ({{curve_unit_root}}, {{frey_tateParameter}}).</p>
  <p class="lede"><b>One Frobenius in every degree.</b> On the ℓ-adic Tate module Frobenius has the characteristic polynomial X² − a_p X + p, the same for every ℓ ≠ p ({{trace_frobenius_tateModule}}), and the number of
  points over every 𝔽_{pⁿ} is 1 − trace + determinant, one term for each degree ({{lefschetz_tate_pow}}). In the tree's holes the vacuum is H⁰ ⊕ H² ({{vacuum_kerrDelta}}), a state is H¹, and the number
  of points is four times the mass the state lacks ({{count_eq_mass_deficit}}).</p>
  <p class="lede"><b>Purity.</b> The Weil conjectures, in the form AxiomMath proves them, give the three root conditions of Alpöge's route to purity once the Frobenius roots occur in a variety's
  cohomology ({{isPure_of_inCohomology}}). Where the roots are roots of unity nothing is needed: Artin representations are pure ({{artin_isPure}}). The same pattern gives Sato–Tate for the angles of
  the Hurwitz quaternions from the Weil conjectures and one occurrence ({{hurwitz_satoTate_of_weil}}), and Ramanujan's bound for τ from Weil II for the tenth symmetric power of the elliptic curves
  with the tower identity ({{ramanujan_of_sheaf}}). In the charged gas each of these says that a chemical potential is imaginary; for τ, that its local factor's zeros are on the line
  ({{tau_local_on_line}}). Triality's symmetric cube gives every Satake parameter of every wave the exponent 1/6 that Root I's door asks ({{ramanujanExponent_sixth}}), and the last unproved step on the Hasse invariant at j = −3375 is now proved. Divide y² = x³ − 35x − 98 by a point of order 2 and the curve comes back, so the quotient is an endomorphism of degree 2; a degree, the positivity of the
  degree form and one fixed point of order 2 make it a root of ω² − ω + 2, that is (1 + √−7)/2 ({{exists_cm7_omega}}), and 2ω − 1 squares to −7 ({{exists_cm7_sqrt_neg_seven}}). Deuring's criterion then
  holds both ways ({{hasse_f3375_iff}}), for j = −3375 and for j = 16581375 ({{deuring_criterion_neg3375}}, {{deuring_criterion_16581375}}), and the supersingular roots of Φ₂(X, X) are counted by the coin
  formula at every prime q ≥ 5, q ≠ 7 ({{ssRootsTwo_eq_coins}}). The positivity used is Hasse's, the same t² &lt; 4n that puts Frobenius on its circle, here with n = 2.</p>
  <p class="not">Each purity statement has an input that is named and not proved: the Weil conjectures themselves (AxiomMath's theorem, whose port here does not yet compile in full), the roots' occurrence in
  cohomology, the Sym¹⁰ sheaf with its tower identity, the cube lift. They are hypotheses of the theorems, stated in Lean.</p>
</section>

<section id="hodge">
  <h2>No hidden classes on the powers of a torus</h2>
  <p class="lede">Take n copies of one torus. Some of its classes must come from geometry, and the Hodge question asks whether all the rational ones do. For these spaces the answer is yes, at every shape: each is a combination of products of divisors
  ({{hodge_classes_generated_by_divisors_all}}). What changes with the shape is how many divisors there are.</p>
  <div class="controls"><div class="ctl"><label for="hn">copies n = <b id="hnv"></b></label><input id="hn" type="range" min="1" max="7" value="4"></div>
    <button class="btn on" id="hoff" type="button">an ordinary shape</button><button class="btn" id="hon" type="button">a corner</button></div>
  <div class="two"><div class="chart"><div class="gridn" id="hgrid"></div></div><div class="card" id="hf"></div></div>
  <p class="lede">Off the corners the divisors are the D's and nothing else ({{Hdg_one_noncm}}).</p>
  <p class="not">Here and in the section above, the classes live in the exterior algebra that models the cohomology of the torus, with Frobenius acting on it. That the model is the cohomology is classical, cited and not proved in the tree.</p>
</section>

<section id="band">
  <h2>Hysteresis on the band</h2>
  <p class="lede">Hold a black hole of anti-de Sitter space at a temperature λ and let its size vary. Its free energy has one well, empty space, up to Ramanujan's bound 2√q, and two wells above it
  ({{bistable_iff}}). The hole's well is the higher one up to the trivial eigenvalue q + 1, so the band where the system can stay in either phase is exactly the spectral gap,
  2√q &lt; λ &lt; q + 1 ({{band_eq}}). In the spectral parameter it is the right half of the critical strip, ½ &lt; s &lt; 1 ({{window_is_strip}}), and at q + 1 the free energy has a corner: the
  transition is of first order ({{latent}}).</p>
  <div class="controls"><div class="ctl"><label for="wl">temperature λ = <b id="wlv"></b></label><input id="wl" type="range" min="2.6" max="3.4" step="0.005" value="2.93"></div></div>
  <div class="two"><div class="chart"><h4>The free energy of a hole of radius ρ in AdS₅ (q = 2), held at the temperature λ</h4><div id="well"></div></div><div class="card" id="wellf"></div></div>
  <p class="lede"><b>Where it wires.</b> On the fold ladder the band is the corner where the Riemann hypothesis is decided ({{rh_iff_band_rungs}}), and the gauge theory on S³ closes the loop at the rung
  D = 4, where its Polyakov loop goes massless ({{ladder_loop}}). Bose condensation sits on the edges: the primon gas of λ condenses when its fugacity reaches the small hole, the barrier between the
  wells ({{gas_condenses_at_barrier}}), and a network whose other eigenvalues are within Ramanujan's bound condenses onto its vacuum as it cools, at the rate 2√q/(q + 1) ({{vacuum_condenses}}).
  Averaged over a ℤ₂ flux on every edge, a network's characteristic polynomial is its matching polynomial ({{flux_average}}); its roots are real, by Heilmann and Lieb ({{real_roots}}), and for
  degree at most q + 1 none of them holds a metastable hole ({{no_hole}}).</p>
  <p class="lede"><b>The density on the same gas.</b> The density of a prime on the <a href="density.html#one-s">density functional page</a> is this gas at an imaginary chemical potential. It is a ratio of
  the fabric's entropies, S<sub>R</sub>/(S<sub>L</sub> − 2πJ cos(θ − θ<sub>p</sub>)), for the hole of p<sup>σ+½</sup> + p<sup>½−σ</sup> ({{density_fabric}}). At a real potential the gas has Mermin's minimum principle, and its minimum
  is the logarithm of the slope of the free energy drawn here ({{mermin_fabric}}). A tempered prime's gas condenses only on the critical line: on the real axis its factor vanishes
  only at s = ½ ({{tempered_real_zero_iff}}), and there its density is a point mass at the Satake angle ({{density_tendsto_delta}}). Over all the primes at once, the product of an
  elliptic curve's densities continues to the centre and vanishes there to order exactly rank + 1, with no hypothesis ({{curve_density_product}}). At σ → 0 the joint law of every prime's angle, on the torus of all the primes,
  converges weakly to the point mass at the Satake point ({{jointLaw_tendsto_dirac}}). Each prime's density is the unique minimiser of an entropy plus
  the gas's energy at its imaginary potential ({{density_minimizes}}), and the minima of all the primes multiply to 1/ζ(2σ) ({{minima_hasProd}}). In a family of
  states the primes interact through the covariance of their eigenvalues, and on the networks that interaction vanishes with the level ({{network_interaction_vanishes}}).</p>
  <p class="not">The band is where Ramanujan's bound and the Riemann hypothesis say no wave sits; what is proved here is the shape of the landscape and the joins. The two bounds are theorems of the tree, proved elsewhere. More on its own page:
  <a href="hysteresis.html">hysteresis and condensation</a>.</p>
</section>

<section id="gauge">
  <h2>What light has free, gluons pay for</h2>
  <p class="lede">Turn every link of one sheet of the lattice by the same angle. For light it costs nothing, at any angle ({{light_free}}). For the gluons of SU(2) it is free only at no turn and at a half turn
  ({{su2_angle_iff}}), and in between some field pays for every link of the sheet ({{su2_angle_cost}}).</p>
  <div class="half"><div class="chart"><h4>What a turn costs, for each link of the sheet</h4><div id="turn"></div></div>
    <div class="chart"><h4>The coupling as the lattice is unfolded</h4><div id="bite"></div>
      <div class="controls" style="margin:8px 0 0"><div class="ctl"><label for="bb">start at β = <b id="bbv"></b></label><input id="bb" type="range" min="2" max="40" step="1" value="12"></div></div></div></div>
  <p class="lede"><b>The same difference, step after step.</b> Unfold the lattice by Migdal and Kadanoff's step, which doubles its spacing. Each unfolding lowers the gluons' coupling by about a quarter of a unit once it is large ({{peak_step_sharp}}). Light's does not move ({{light_stays}}). So after at most
  4β + 8 log β + 36 steps the unfolded theory is where a gap is proved ({{steps_sharp}}, {{gap_after_sharp}}).</p>
  <div class="two"><div class="chart"><h4>The defect of one cell, by the matter in the theory</h4><div id="cell"></div></div><div class="card" id="cellf"></div></div>
  <p class="lede">On a cell of the amplituhedron the gluons' copies fail to agree. The defect beats the screening at least eight to one at every point ({{density_glue}}, {{defect_wins}}), and it adds up to 11/3
  ({{cell_running}}). It vanishes everywhere only for four fermions and six scalars, the amplituhedron's own theory ({{flat_iff}}).</p>
  <p class="lede"><b>And the string.</b> At strong coupling the string between two quarks weighs one quark link for each unit of length, with one threshold for every number of colours from three up and every slice ({{tension_all_N}}).</p>
  <p class="lede"><b>Since the morning.</b> The open part of the chain for SU(3) is one input: on each large torus at its own coupling, time slices half a period apart are nearly independent, and that
  gives a gap in physical units ({{chain_su3}}). It is the same statement as the period rate that the door in ym_gap asks ({{far_iff_periodRate}}). On the circle, continuity in time uniform in the
  number of points is a theorem for insertions of slope C/g, with no bound on the couplings ({{uniformTime_of_normalised}}); the continuum core follows from a uniform gap with the two clauses of the
  limit ({{continuumCore_of_gap}}), and bounded slopes would need a critical point of the lattice at a finite coupling ({{critical_of_slope}}). No limit with bounded
  slopes meets the clauses of the continuum core ({{not_coreAt_of_slope}}), and with slopes C/g they force the couplings to 0 ({{coreAt_tendsto_zero}}): what is left is the class where uniform time is
  the theorem above. The continuum core itself is neither proved nor refuted. With Alpöge and Sussman's cube bound as a hypothesis
  (proved in their repository, not built here), the finite-size correction is at most one constant at every large β: below 1/1280 the gap holds ({{uniformGap_of_boundedExcess}}), and otherwise the
  correction lies in one interval ({{window_of_boundedExcess}}). The hypothesis is about our lattice with no translation left: their partition function at SU(N), restated from their files
  word for word, is our boxZ on every torus (ℤ/L)⁴ and at every β ({{cubeZ_su_eq_boxZ}}), so their cube bound at SU(N) is our CubeBoundAt ({{cubeBoundAt_iff_theirs}}). At twice the side it is
  exactly the two-cube defect of the tree's one-box criterion, with no infinite volume ({{cubeDefect_le_of_cubeBoundAt}}). So with one constant K at every large β and K n⁴ below 1/1280, the transfer
  operator has a mass m per passage block, the same m at every large β ({{gap_of_passage}}). Read with their passage scale, the block is a fixed physical length and the mass a continuum gap; whether
  the constant is that small is the open question.</p>
  <p class="not">That the cell's sum is the running of the coupling is physics, not a Lean theorem. The unfolding step is exact in two dimensions and an approximation in four, so the gap here belongs to the unfolded theory. The gap of the full four-dimensional lattice at weak coupling is still open. What is new there is one twist that loses something at every doubling, by an amount set by the mean Wilson loop round the block of that doubling ({{one_twist}}). A twist whose colours the field itself carries keeps Haar measure ({{carried_preserving}}), and its current has Gaussian tails with
  E J² ≤ price/β at every β and on every torus ({{carried_ceiling}}, {{carried_second_moment}}): ym_gap's ceiling, with the colours now read from the field. It bounds fluctuations from above, and light satisfies
  the same bound ({{light_tails}}), so it is not a gap. What light does not have is a deficit of colour: a twist pays the commutator of its turn with the relative colour of its two neighbours ({{swap_price}}), and in SU(2) two cycles whose holonomies do not commute leave at least their commutator, whatever colour is carried ({{deficit_floor}}). That is curvature, in one field; that it is a mass is not proved. Tested the same day and set aside, in NumPy and not in Lean: a curvature bound on the space of fields with the frames divided out stays positive only up to a coupling of order ½ on periodic lattices, which the tree's two-fifths gap already reaches. A bound that holds at every field cannot reach weak coupling at all, since there the gap in lattice units has to go to 0.</p>
</section>

<section id="ladder">
  <h2>Five lattices, one move</h2>
  <p class="lede">The lattices in 2, 4, 8, 16 and 32 dimensions are one lattice doubled four times: flip it, turn a copy into the new directions, and fill in between ({{doubling_ladder}}). Shortest arrows at each floor:</p>
  <div class="tiles"><div><b>4</b><span>dimension 2, ℤ²</span></div><div><b>24</b><span>dimension 4, D₄</span></div><div><b>240</b><span>dimension 8, E₈</span></div><div><b>4,320</b><span>dimension 16, BW₁₆</span></div><div><b>146,880</b><span>dimension 32, BW₃₂</span></div></div>
  <p class="lede"><a href="unfoldbench.html#one-s">Watch it move</a>. At 64 the description needs a third digit ({{step_stops}}).</p>
</section>

<section id="collatz">
  <h2>What a Collatz loop would have to be</h2>
  <p class="lede">Halve an even number; for an odd one take (3n + 1)/2. Write down only odd or even, and the word fixes the loop: exactly one number returns to itself along it, and it is almost always a fraction. Click the letters.</p>
  <div class="word" id="word" role="group" aria-label="the word"></div>
  <div class="controls"><button class="btn" id="wm" type="button">− letter</button><button class="btn" id="wp" type="button">+ letter</button><button class="btn" id="w1" type="button">1 → 2 → 1</button><button class="btn" id="w2" type="button">11 letters</button><button class="btn" id="w3" type="button">a fraction</button></div>
  <div class="two"><div class="chart"><h4>The loop along this word, in height (log scale)</h4><div id="loop"></div></div><div class="card" id="loopf"></div></div>
  <p class="lede"><b>What is proved.</b> The loop is a change of the plane's grid, and it is a whole-number loop exactly when the change is balanced ({{cycle_iff_balanced}}). The primes that block it are those of the gap where one
  sum fails to vanish ({{mem_loop_legs_iff}}). A loop with r runs of odd steps has a bounded length for each r ({{cycle_runs}}), and almost every number drops below where it started ({{density_not_drops}}).</p>
  <p class="lede"><b>One run of odd steps.</b> A loop of one run of k odd steps followed by even ones needs the binary expansion of 3^k to begin with k ones. That happens at k = 1, the loop 1 → 2 → 1,
  and, by Steiner's argument with 29 convergents of log 3/log 2 checked in the kernel, at no other k up to 1.7·10¹³, past which the tree's bound on two logarithms leaves no loop: no other loop has one run ({{steiner}}, {{one_run_no_cycle}}). Simons's argument does the same for two runs, with the cube of the gap against 2^m and the
  convergents up to q₂₉ = 431166034846567, past the tree's two-run bound, and the kernel's check of every split below m = 22: a loop with two runs is 1 → 2 → 1 walked twice ({{tworun_simons}},
  {{two_run_no_cycle}}). Behind it, the loop point is one
  rational number, and a pattern carries a whole-number loop exactly when it is a whole number ({{cycle_iff_den_one}}); no count of the steps decides that, as two patterns with the same counts show
  ({{same_count_test}}).</p>
  <p class="lede"><b>Two, three, five.</b> The gap 2<sup>K</sup> − 3<sup>m</sup> of a loop is never 5 ({{gap_five_no_cycle}}), so every loop but 1 → 2 → 1 has a gap of at least 7 ({{nontrivial_cycle_gap_ge_seven}}). The convergents of log 3/log 2
  that Steiner's argument checks are the eras of the billiard at the singularity started at that number ({{convergent_era}}), and that billiard's circle wall runs a loop backwards ({{cycle_reversed_by_wall}}).
  The <a href="hartnoll.html#two-s">Hartnoll–Yang page</a> draws both.</p>
  <div class="controls"><div class="ctl"><label for="rk">k = <b id="rkv"></b></label><input id="rk" type="range" min="1" max="60" value="5"></div></div>
  <div class="card" id="runf"></div>
  <p class="not">The conjecture itself is open. It is exactly two statements, no second loop and no escape ({{collatz_iff}}), and neither is proved here. Loops with three or more runs are not ruled out.</p>
</section>

<section id="all">
  <h2>The theorems on this page</h2>
  <p class="lede">Also new: the Weil conjectures for curves over finite fields in the form AxiomMath states them ({{weilConjectures_curve}}), and at every prime level all eigenvalues of the network but the constant's lie within Ramanujan's bound ({{every_level_root}}). The running record of all of it is the
  <a href="notebook.html">notebook</a>. Every line below prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. None has had a second reader.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the pictures of 27 and 28 December (scripts/dec28view.py). D.levels: the networks of the step at 2, B and the masses
const cap = (x, a, b) => Math.max(a, Math.min(b, x)), num = x => x.toLocaleString('en-US'), hov = 'transparent';

// ---- 1. Serre's law. Eigenvalues of B by Jacobi on D^(1/2) B D^(-1/2), D the masses; the constant (eigenvalue 3) left out; λ = 2√2 cos θ
function eig(L){ const n = L.m.length, A = L.B.map((r, i) => r.map((b, j) => b * Math.sqrt(L.m[i] / L.m[j])));
  for (let s = 0; s < 60; s++){ let off = 0; for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++) off += A[p][q] ** 2; if (off < 1e-20) break;
    for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ if (Math.abs(A[p][q]) < 1e-14) continue; const t0 = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = Math.sign(t0 || 1) / (Math.abs(t0) + Math.hypot(1, t0)), c = 1 / Math.hypot(1, t), z = t * c;
      for (let k = 0; k < n; k++){ const a = A[k][p], b = A[k][q]; A[k][p] = c * a - z * b; A[k][q] = z * a + c * b; } for (let k = 0; k < n; k++){ const a = A[p][k], b = A[q][k]; A[p][k] = c * a - z * b; A[q][k] = z * a + c * b; } } }
  const v = A.map((r, i) => r[i]).sort((a, b) => b - a); return {top: v[0], rest: v.slice(1)}; }
const EIG = D.levels.map(L => ({q: L.q, ...eig(L)})), E8 = 2 * Math.SQRT2;
const law = (q, t) => { const r = 1 / q; return 2 / Math.PI * Math.sin(t) ** 2 * (1 + r) / (1 - 2 * r * Math.cos(2 * t) + r * r); };   // plancherel q θ
const U = (k, t) => Math.abs(Math.sin(t)) < 1e-9 ? (k + 1) * (Math.cos(t) < 0 && k % 2 ? -1 : 1) : Math.sin((k + 1) * t) / Math.sin(t);
const lawMoment = k => { let s = 0; const N = 4000; for (let i = 0; i < N; i++){ const t = Math.PI * (i + .5) / N; s += U(k, t) * law(2, t) * Math.PI / N; } return s; };
$('nq').max = EIG.length - 1; $('nq').value = EIG.length - 1;
function drawNet(){ const n = +$('nq').value, use = EIG.slice(0, n + 1), all = use.flatMap(e => e.rest), th = all.map(l => Math.acos(cap(l / E8, -1, 1))), B = 18, w = Math.PI / B, c = new Array(B).fill(0); th.forEach(t => c[Math.min(B - 1, Math.floor(t / w))]++);
  const d = c.map(k => all.length ? k / (all.length * w) : 0), W = 620, H = 330, m = {l: 44, r: 12, t: 12, b: 40}, top = Math.max(0.9, ...d) * 1.06, x = t => m.l + t / Math.PI * (W - m.l - m.r), y = v => H - m.b - v / top * (H - m.t - m.b);
  let s = '<g class="ax">'; [0, .2, .4, .6, .8].filter(v => v < top).forEach(v => { s += `<line x1="${m.l}" y1="${y(v)}" x2="${W - m.r}" y2="${y(v)}"/><text x="${m.l - 7}" y="${y(v) + 4}" text-anchor="end">${v}</text>`; });
  [0, 45, 90, 135, 180].forEach(a => { s += `<text x="${x(a * Math.PI / 180)}" y="${H - m.b + 16}" text-anchor="middle">${a}°</text>`; }); s += `<text class="lab" x="${(m.l + W - m.r) / 2}" y="${H - 6}" text-anchor="middle">angle of the frequency: λ = 2√2 cos θ</text></g>`;
  d.forEach((v, i) => { const x0 = x(i * w) + 1, x1 = x((i + 1) * w) - 1, tip = `${Math.round(i * 10)}° to ${Math.round(i * 10 + 10)}°: ${c[i]} of ${all.length} frequencies, density ${v.toFixed(3)}; the law's middle value ${law(2, (i + .5) * w).toFixed(3)}`;
    s += `<rect x="${x0}" y="${y(v)}" width="${x1 - x0}" height="${Math.max(0, y(0) - y(v))}" rx="3" fill="var(--s1)" opacity=".85"/><rect x="${x0 - 1}" y="${m.t}" width="${x1 - x0 + 2}" height="${y(0) - m.t}" fill="transparent" data-tip="${esc(tip)}"/>`; });
  s += `<path d="${Array.from({length: 181}, (_, i) => { const t = Math.PI * i / 180; return (i ? 'L' : 'M') + x(t).toFixed(1) + ',' + y(law(2, t)).toFixed(1); }).join('')}" fill="none" stroke="var(--s2)" stroke-width="2.4" pointer-events="none"/>`;
  $('hist').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="histogram of the frequencies of ${use.length} networks against Serre's law">${s}</svg>`;
  $('nqv').textContent = EIG[n].q; const big = Math.max(0, ...all.map(Math.abs)), mo = k => all.length ? th.reduce((a, t) => a + U(k, t), 0) / th.length : 0;
  $('netf').innerHTML = `<div class="kv"><span>networks</span><b>${use.length}, at the prime levels 11 to ${EIG[n].q}</b><span>frequencies</span><b>${all.length}, the constant left out</b><span>the edge</span><b>2√2 = ${E8.toFixed(4)}; the largest here is ${big.toFixed(4)}: ${big <= E8 + 1e-9 ? 'inside' : 'OUTSIDE'}</b></div>
    <h4 style="margin:12px 0 4px">Averages, against the law's</h4><div class="kv">${[1, 2, 3, 4].map(k => `<span>wave ${k}</span><b>${mo(k).toFixed(3)} against ${Math.abs(lawMoment(k)) < 5e-4 ? '0' : lawMoment(k).toFixed(3)}</b>`).join('')}</div>`; }
$('nq').addEventListener('input', drawNet);

// ---- 2. the Frey curve y² = x(x − A)(x + B): a_p = − Σ_x (f(x)/p), over the odd primes p < 500 not dividing AB(A + B)
const PR = []; for (let n = 3; n < 500; n += 2){ let ok = true; for (let d = 3; d * d <= n; d += 2) if (n % d === 0){ ok = false; break; } if (ok) PR.push(n); }
const gcd = (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; }, md = (a, p) => ((a % p) + p) % p;
function apOf(A, B, p){ const sq = new Uint8Array(p); for (let x = 1; x < p; x++) sq[x * x % p] = 1; let s = 0; for (let x = 0; x < p; x++){ const f = md(md(x * md(x - A, p), p) * md(x + B, p), p); if (f) s += sq[f] ? 1 : -1; } return -s; }
function drawFrey(){ const A = Math.round(+$('fa').value), B = Math.round(+$('fb').value), C = A + B; const bad0 = !A || !B || !C || gcd(A, B) !== 1 || Math.max(Math.abs(A), Math.abs(B)) > 1e7;
  $('fmsg').textContent = bad0 ? 'A and B must be coprime, not zero, with A + B not zero' : `${A} + ${B} = ${C}`; if (bad0) return;
  const good = [], bad = []; PR.forEach(p => { if (md(A, p) && md(B, p) && md(C, p)){ const a = apOf(A, B, p); good.push({p, a, t: Math.acos(a / (2 * Math.sqrt(p))), ss: a % p === 0}); } else bad.push(p); });
  const W = 620, H = 350, cx = W / 2, cy = H - 34, R = 292, rad = p => R * Math.sqrt(p / 500); let s = '';
  [50, 200, 500].forEach(p => { const r = rad(p); s += `<path d="M${cx - r},${cy}A${r},${r} 0 0 1 ${cx + r},${cy}" fill="none" stroke="var(--grid)"/><text x="${cx + r - 4}" y="${cy + 15}" text-anchor="end" font-size="11" fill="var(--muted)">p = ${p}</text>`; });
  s += `<line x1="${cx - R}" y1="${cy}" x2="${cx + R}" y2="${cy}" stroke="var(--line)"/><line x1="${cx}" y1="${cy}" x2="${cx}" y2="${cy - R}" stroke="var(--grid)" stroke-dasharray="3 4"/><text x="${cx + 6}" y="${cy - R + 4}" font-size="11" fill="var(--muted)">90°: trace 0</text>`;
  good.forEach(g => { const r = rad(g.p), x = cx + r * Math.cos(g.t), y = cy - r * Math.sin(g.t); s += `<circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="4.5" fill="var(${g.ss ? '--s2' : '--s1'})" stroke="var(--panel)" stroke-width="1.5"/><circle cx="${x.toFixed(1)}" cy="${y.toFixed(1)}" r="9" fill="transparent" data-tip="p = ${g.p}: ${g.p + 1 - g.a} points, trace ${g.a}, angle ${(g.t * 180 / Math.PI).toFixed(1)}°; X² ${g.a < 0 ? '+' : '−'} ${Math.abs(g.a)}X + ${g.p}, discriminant ${g.a * g.a - 4 * g.p}"/>`; });
  $('frey').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the Frobenius of the Frey curve at ${good.length} primes, by angle">${s}</svg>`;
  const ss = good.filter(g => g.ss), wide = Math.max(...good.map(g => Math.abs(g.a) / (2 * Math.sqrt(g.p))));
  $('freyf').innerHTML = `<div class="kv"><span>corners</span><b>${good.length} odd primes below 500</b><span>supersingular</span><b>${ss.length ? ss.slice(0, 9).map(g => g.p).join(', ') + (ss.length > 9 ? ', …' : '') : 'none here'}</b><span>no corner</span><b>${bad.length ? bad.join(', ') : 'none below 500'}, the odd primes of ABC</b>
    <span>the band</span><b>the trace over 2√p is at most ${wide.toFixed(3)}, below 1</b><span>ABC</span><b>${num(A * B * C)}</b></div>
    <p class="note" style="margin:10px 0 0">The points stand in columns because the trace is a whole number. Hover a point for its count. Try 1 and 2, or 2 and 6436341.</p>`; }
['fa', 'fb'].forEach(i => $(i).addEventListener('input', drawFrey));

// ---- 3. the divisor classes of Eⁿ: D_ij (i ≤ j) at every shape, S_ij (i < j) only at a corner
let HC = false;
function drawHodge(){ const n = +$('hn').value; $('hnv').textContent = n; $('hgrid').style.gridTemplateColumns = `repeat(${n},1fr)`;
  $('hgrid').innerHTML = Array.from({length: n * n}, (_, k) => { const i = Math.floor(k / n), j = k % n; return i <= j ? `<i class="d">D${i + 1}${j + 1}</i>` : HC ? `<i class="s">S${j + 1}${i + 1}</i>` : `<i>·</i>`; }).join('');
  const d = n * (n + 1) / 2, s = n * (n - 1) / 2; $('hoff').classList.toggle('on', !HC); $('hon').classList.toggle('on', HC);
  $('hf').innerHTML = `<div class="kv"><span>divisor classes</span><b>${HC ? `${d} + ${s} = ${n * n}` : d}</b><span>${HC ? 'at a corner' : 'at an ordinary shape'}</span><b>${HC ? `the square has filled: all ${n * n} classes of type (1, 1) are rational` : 'the D’s and nothing else'}</b>
    <span>a corner is</span><b>a shape τ with a whole-number quadratic: i, the hexagon’s ω, or any Frobenius above</b></div>
    <p class="note" style="margin:10px 0 0">${HC ? 'The extra classes S are the graphs of the extra symmetry.' : 'Press “a corner” to see what the extra symmetry adds.'} Either way, products of these squares give every rational class of every degree.</p>`; }
$('hn').addEventListener('input', drawHodge); $('hoff').addEventListener('click', () => { HC = false; drawHodge(); }); $('hon').addEventListener('click', () => { HC = true; drawHodge(); });

// ---- 4. light and gluons
const lines = (el, o, S) => plot($(el), {...o, series: S.flatMap(q => [{pts: q.f, line: true, r: 0, color: q.c}, {pts: q.f.filter((_, i) => i % (q.every || 6) === 0).map(p => [p[0], p[1], q.tip(p)]), color: hov, r: 7}])});
const lab = (el, x, y, t, o) => { const svg = $(el).querySelector('svg'), W = o.w, H = o.h, m = {l: 58, r: 16, t: 14, b: 42}, X = m.l + (x - o.x.min) / (o.x.max - o.x.min) * (W - m.l - m.r), Y = H - m.b - (y - o.y.min) / (o.y.max - o.y.min) * (H - m.t - m.b);
  svg.insertAdjacentHTML('beforeend', `<text x="${X}" y="${Y}" font-size="12.5" font-weight="600" fill="var(--ink)" stroke="var(--panel)" stroke-width="3.5" paint-order="stroke">${t}</text>`); };
{ const o = {w: 480, h: 290, x: {min: 0, max: 360, label: 'angle of the turn', ticks: [0, 90, 180, 270, 360], fmt: v => v + '°'}, y: {min: -0.15, max: 2.3, label: 'energy per link', ticks: [0, 1, 2]}, aria: 'cost of a turn for SU(2) and for light'}, a = Array.from({length: 181}, (_, i) => 2 * i);
  lines('turn', o, [{f: a.map(d => [d, 2 * Math.sin(d * Math.PI / 180) ** 2]), c: 'var(--s2)', tip: p => `gluons at ${p[0]}°: ${p[1].toFixed(2)} for each link`}, {f: a.map(d => [d, 0]), c: 'var(--s1)', tip: p => `light at ${p[0]}°: free`}]);
  lab('turn', 104, 2.06, 'gluons', o); lab('turn', 205, 0.09, 'light', o); }
function drawBite(){ const b = +$('bb').value; $('bbv').textContent = b; const fall = K => K - K / (4 * (K + 2)), S = []; let K = b, n = 0; while (K > 0.5 && n < 400){ S.push([n, K]); K = fall(K); n++; } S.push([n, K]); const max = Math.max(20, n), cnt = Math.ceil(4 * b + 8 * Math.log(b) + 36);
  const o = {w: 480, h: 290, x: {min: 0, max, label: 'unfoldings'}, y: {min: 0, max: b * 1.15, label: 'coupling, at most'}, aria: 'the coupling after each unfolding'}, ev = Math.max(1, Math.round(n / 40));
  lines('bite', o, [{f: S, c: 'var(--s2)', every: ev, tip: p => `after ${p[0]} unfoldings: at most ${p[1].toFixed(2)}`}, {f: [[0, b], [max / 2, b], [max, b]], c: 'var(--s1)', every: 1, tip: () => `light: ${b} at every step`}]);
  lab('bite', max * 0.62, b * 1.045, 'light', o); lab('bite', max * 0.42, S[Math.floor(n * 0.4)][1] + b * 0.09, 'gluons', o); $('bbv').textContent = `${b} (at most ${cnt} steps)`; }
$('bb').addEventListener('input', drawBite);
{ const o = {w: 620, h: 300, x: {min: 0, max: 1, label: 'place on the cell'}, y: {min: -0.3, max: 4.4, label: 'defect less screening', ticks: [0, 1, 2, 3, 4]}, aria: 'defect density on the cell by matter content'}, xs = Array.from({length: 101}, (_, i) => i / 100), dn = (f, s) => xs.map(x => [x, 4 - 2 * x * (1 - x) - f * (x * x + (1 - x) ** 2) - s * x * (1 - x)]);
  const TH = [['gluons alone', 0, 0, 'var(--s2)'], ['one supersymmetry', 1, 0, 'var(--muted)'], ['two', 2, 2, 'var(--muted)'], ['four: the amplituhedron', 4, 6, 'var(--s1)']];
  lines('cell', o, TH.map(([n, f, s, c]) => ({f: dn(f, s), c, every: 5, tip: p => `${n}, at ${p[0].toFixed(2)}: ${p[1].toFixed(3)}`})));
  lab('cell', .4, 3.7, 'gluons alone', o); lab('cell', .4, 3.12, 'one supersymmetry', o); lab('cell', .4, 2.12, 'two supersymmetries', o); lab('cell', .4, .12, 'four: the amplituhedron’s theory', o);
  $('cellf').innerHTML = `<div class="kv"><span>gluons alone</span><b>4 − 2x(1 − x), between 3.5 and 4</b><span>over the cell</span><b>4 − 1/3 = 11/3</b><span>each fermion</span><b>takes 2/3</b><span>each scalar</span><b>takes 1/6</b><span>four and six</span><b>11/3 − 8/3 − 1 = 0, and zero at every point</b></div>`; }

// ---- 6. a Collatz word: K letters, m odd ones; S by patGap; the loop point S/G, G = 2^K − 3^m; whole exactly when G divides S
let WD = [1, 1, 0, 0, 0];
const bg = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
function primes(n){ const f = []; let x = n < 0n ? -n : n; for (let p = 2n; p * p <= x && p < 200000n; p += p === 2n ? 1n : 2n){ let e = 0; while (x % p === 0n){ x /= p; e++; } if (e) f.push([p, e]); } if (x > 1n) f.push([x, 1]); return f; }
function drawWord(){ $('word').innerHTML = WD.map((b, i) => `<button type="button" class="${b ? 'odd' : ''}" data-i="${i}" aria-label="letter ${i + 1}: ${b ? 'odd' : 'even'}" title="${b ? 'odd: (3n + 1)/2' : 'even: n/2'}">${b ? 'O' : 'E'}</button>`).join('');
  document.querySelectorAll('#word button').forEach(b => b.addEventListener('click', () => { WD[+b.dataset.i] ^= 1; drawWord(); }));
  const K = WD.length, m = WD.reduce((a, b) => a + b, 0); let S = 0n; WD.forEach((b, k) => { if (b) S = 3n * S + 2n ** BigInt(k); }); const G = 2n ** BigInt(K) - 3n ** BigInt(m), g = bg(G, S), ix = (G < 0n ? -G : G) / (g || 1n), whole = ix === 1n;
  const val = Number(S) / Number(G); let x = val; const P = [[0, x]]; WD.forEach((b, i) => { x = b ? (3 * x + 1) / 2 : x / 2; P.push([i + 1, x]); });
  const fr = whole ? String(S / G) : `${S / g * (G < 0n ? -1n : 1n)}/${ix}`, fail = primes(G).filter(([p, e]) => S % p ** BigInt(e) !== 0n).map(([p]) => String(p));
  const abs = P.map(p => [p[0], Math.abs(p[1])]);
  if (m && G !== 0n){ const lo = Math.min(...abs.map(p => p[1])), hi = Math.max(...abs.map(p => p[1])); plot($('loop'), {w: 620, h: 300, x: {min: 0, max: K, label: 'step', ticks: Array.from({length: K + 1}, (_, i) => i).filter(i => K <= 14 || i % 2 === 0)}, y: {min: lo / 1.35, max: hi * 1.35, log: true, label: 'height', ticks: [lo, Math.sqrt(lo * hi), hi].filter((v, i, a) => !i || v / a[i - 1] > 1.15), fmt: v => String(+v.toPrecision(3))}, aria: 'the loop along the word',
      series: [{pts: abs, line: true, r: 0, color: whole ? 'var(--s3)' : 'var(--s1)'}, {pts: abs.map((p, i) => [p[0], p[1], `after ${p[0]} step${p[0] === 1 ? '' : 's'}: ${G < 0n ? '−' : ''}${+p[1].toPrecision(6)}`]), color: whole ? 'var(--s3)' : 'var(--s1)', r: 4.5}]}); }
  else $('loop').innerHTML = '<p class="note" style="padding:20px">With no odd letter the only loop is 0.</p>';
  $('loopf').innerHTML = `<div class="kv"><span>the word</span><b>${K} steps, ${m} odd</b><span>the gap</span><b>2^${K} − 3^${m} = ${G}</b><span>the sum</span><b>${S}</b><span>the loop starts at</span><b>${m ? fr : '0'}</b><span>the change</span><b>${m ? `index ${ix}: ${whole ? 'balanced, a whole-number loop' : 'not balanced, a loop of fractions'}` : '—'}</b>
    ${m && !whole ? `<span>blocked at</span><b>${fail.join(', ')}</b>` : ''}</div>${G < 0n ? '<p class="note" style="margin:10px 0 0">Here 3^m is larger than 2^K, so the loop is among the negative numbers. The theorems on this page are about 3^m below 2^K.</p>' : ''}`; }
$('wm').addEventListener('click', () => { if (WD.length > 1){ WD.pop(); drawWord(); } }); $('wp').addEventListener('click', () => { if (WD.length < 24){ WD.push(0); drawWord(); } });
$('w1').addEventListener('click', () => { WD = [1, 0]; drawWord(); }); $('w2').addEventListener('click', () => { WD = [1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0]; drawWord(); }); $('w3').addEventListener('click', () => { WD = [1, 1, 0, 0, 0]; drawWord(); });

// ---- 7. the primes' potential: Φ (RH.Thesis.Polya.Phi, even by HZero.polya_even_vendored, so summed at |u|), V(w) = Σ Λ(n)/√n (Φ(w + log n) + Φ(w − log n))/Φ(w)
{ const Phi = u => { u = Math.abs(u); let s = 0; for (let n = 1; n < 40; n++){ const n2 = n * n; s += (2 * Math.PI ** 2 * n2 * n2 * Math.exp(4.5 * u) - 3 * Math.PI * n2 * Math.exp(2.5 * u)) * Math.exp(-Math.PI * n2 * Math.exp(2 * u)); } return s; };
  const vm = n => { for (let p = 2; p <= n; p++) if (n % p === 0){ let m = n; while (m % p === 0) m /= p; return m === 1 ? Math.log(p) : 0; } return 0; }, LAM = Array.from({length: 400}, (_, n) => n < 2 ? 0 : vm(n));
  const V = w => { let s = 0; for (let n = 2; n < 400; n++) if (LAM[n]) s += LAM[n] / Math.sqrt(n) * (Phi(w + Math.log(n)) + Phi(w - Math.log(n))); return s / Phi(w); };
  const pts = Array.from({length: 91}, (_, i) => { const w = (i - 45) / 50; return [w, V(w)]; });
  plot($('pot'), {w: 620, h: 300, x: {min: -0.9, max: 0.9, label: 'w', ticks: [-0.8, -0.4, 0, 0.4, 0.8]}, y: {min: 1e-3, max: 1e5, log: true, label: 'V(w)', ticks: [1e-2, 1, 1e2, 1e4], fmt: v => v >= 1 ? num(v) : String(v)}, aria: 'the potential of the primes',
    series: [{pts, line: true, r: 0, color: 'var(--s1)'}, {pts: pts.filter((_, i) => i % 5 === 0).map(p => [p[0], p[1], `w = ${p[0].toFixed(2)}: V = ${+p[1].toPrecision(4)}`]), color: hov, r: 7}]});
  $('potf').innerHTML = `<div class="kv"><span>at w = 0</span><b>${V(0).toFixed(4)}</b><span>at w = ±0.5</span><b>${V(0.5).toFixed(2)}</b><span>at w = ±0.8</span><b>${num(Math.round(V(0.8)))}</b><span>symmetric</span><b>V(−w) = V(w), as Φ is even</b><span>prime powers used</span><b>below 400; more change nothing visible</b></div>
    <p class="note" style="margin:10px 0 0">V is nonnegative and even, as the theorem says. It is small near w = 0 and grows faster than any exponential away from it: there Φ(w) is tiny while a shifted copy Φ(w − log n) falls near 0.</p>`; }

// ---- 8. the double well: offShell 4 λ ρ = ρ²/2 − λρ³/3 + ρ⁴/2 (offShell_ads5, times 2/3), q = 2: the edge 2√2, the vacuum 3, the holes (λ ± √(λ² − 8))/4
function drawWell(){ const l = +$('wl').value, e = 2 * Math.SQRT2; $('wlv').textContent = l.toFixed(3);
  const F = r => r * r / 2 - l * r ** 3 / 3 + r ** 4 / 2, D = l * l - 8, sm = (l - Math.sqrt(Math.max(D, 0))) / 4, lg = (l + Math.sqrt(Math.max(D, 0))) / 4;
  const top = Math.max(0.05, 2.4 * F(D > 0 ? sm : 1 / Math.SQRT2)), all = Array.from({length: 151}, (_, i) => [i / 100, F(i / 100)]), bot = Math.min(-0.02, 1.3 * Math.min(...all.map(p => p[1]))), pts = all.filter(p => p[1] <= top);
  const S = [{pts, line: true, r: 0, color: 'var(--s1)'}, {pts: [[0, 0, 'empty space: free energy 0']], r: 5.5, color: 'var(--s3)'}];
  if (D > 0) S.push({pts: [[sm, F(sm), `the barrier, the small hole ρ₋ = ${sm.toFixed(3)}: ${F(sm).toFixed(4)}`]], r: 5, color: 'var(--muted)'}, {pts: [[lg, F(lg), `the large hole ρ₊ = ${lg.toFixed(3)}: ${F(lg).toFixed(4)}`]], r: 6.5, color: 'var(--s2)'});
  plot($('well'), {w: 620, h: 300, x: {min: 0, max: 1.5, label: 'radius ρ of the hole'}, y: {min: bot, max: top, label: 'free energy'}, aria: 'the free energy of the hole at this temperature', series: S});
  const at3 = Math.abs(l - 3) < 1e-6, phase = l <= e ? 'one well: only empty space' : at3 ? 'two wells, level: coexistence' : l < 3 ? 'two wells; the hole is metastable, above empty space' : 'two wells; the hole is the stable phase';
  $('wellf').innerHTML = `<div class="kv"><span>Ramanujan's bound</span><b>2√2 = ${e.toFixed(4)}</b><span>the vacuum</span><b>q + 1 = 3</b><span>at λ = ${l.toFixed(3)}</span><b>${phase}</b>${D > 0 ? `<span>the holes</span><b>ρ₋ = ${sm.toFixed(3)}, ρ₊ = ${lg.toFixed(3)}</b><span>in the strip</span><b>s = ${(1 + Math.log2(lg)).toFixed(3)}, from ρ₊ = 2^(s − 1)</b>` : ''}</div>
    <p class="note" style="margin:10px 0 0">Slide across 2.83 and 3: the second well appears at Ramanujan's bound and drops below empty space at the vacuum. In between, the system keeps the phase it came from.</p>`; }
$('wl').addEventListener('input', drawWell);

// ---- 9. one run of odd steps: a loop needs 3^k to begin with k ones in binary (one_run_cycle_bits); Steiner: only k = 1
function drawRun(){ const k = +$('rk').value; $('rkv').textContent = k; const b = (3n ** BigInt(k)).toString(2), c = b.match(/^1*/)[0].length, show = b.slice(0, Math.min(b.length, k + 24));
  $('runf').innerHTML = `<div class="mono" style="font-size:14px;overflow-wrap:anywhere;margin-bottom:8px"><span style="color:var(--s1);font-weight:700">${show.slice(0, k)}</span>${show.slice(k)}${b.length > show.length ? '…' : ''}</div>
    <div class="kv"><span>3^${k} in binary</span><b>${b.length} digits, beginning with ${c} one${c === 1 ? '' : 's'}</b><span>a loop of one run of ${k} odd step${k === 1 ? '' : 's'}</span><b>${c >= k ? (k === 1 ? 'there is one: 1 → 2 → 1' : 'the digits allow it') : `ruled out: it would need ${k} leading ones`}</b></div>`; }
$('rk').addEventListener('input', drawRun);

drawNet(); drawFrey(); drawHodge(); drawBite(); drawWord(); drawWell(); drawRun();
'''

if __name__ == '__main__':
    main()
