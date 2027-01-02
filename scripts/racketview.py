#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""scripts/racketview.py — write dag/viewer/racket.html: the tennis racket theorem, the Frey curve of a free body, what Frobenius reads from it, Einstein's bounces, and two coupled tops.

The page, in the order of its sections: the question; six theorems with their hypotheses (`RH.SpinningTop`, Vendor/Whole/Dec31/SpinningTop): a free body is a Frey curve A + B = C (`legs_add`, `on_curve`, `moves_evenly`);
the flip (`wobble`, `rate_signs`, `flip_path`, `half_period`, `ends_stable`, `middle_unstable`, `split_iff_unstable`, `flip_is_boost`); Frobenius's sign (`frobenius_reads_stability`, `circle_and_handle`, `racket_in_factors`);
rational spins on one motion (`motion_reaches`, `top_123`, `top_123_motion`); the bounces of a closed vacuum universe (`bounce_is_flip`, `einstein_row`, `euc_bkl`, `squares_fill`); two coupled tops (`coupled_controlled_halfTurn`, `racket_in_field_stable`).
Five figures are computed in the page from the definitions in the Lean files: Euler's equations for the moments 1, 2, 3 with the point on the curve; point counts modulo ℓ (`frobSign`); the rational spins P, 3P, 5P, … of (1, 8, 2), in exact arithmetic; Euclid's algorithm (`euc`) as squares in a rectangle; the gyrostat against its threshold.
Theorems are read from the Lean files on every run, with their axioms (dag/viewer/racket.axioms.out, which `--axioms` rewrites, one Lean process under scripts/memguard.sh). The generator stops if a named theorem is not in its file.
Other generators import this module for `CSS`, `theorems`, `fill` and `STD`. No library, no network. Run from the repo root with /usr/bin/python3."""
import html, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
sys.path.insert(0, P('scripts'))
import dec25view, receiptlib as RL, viewer_nav

OUT = P('dag', 'viewer', 'racket.html')
AXF = P('dag', 'viewer', 'racket.axioms.out')
STD = {'propext', 'Classical.choice', 'Quot.sound'}
G = 'Vendor/Whole/Dec31/SpinningTop/'
CITED = [('Top', ['legs_add', 'on_curve', 'moves_evenly', 'wobble', 'rate_signs', 'split_iff_unstable']),
         ('Flip', ['flip_path', 'flip_is_boost', 'middle_unstable', 'ends_stable']),
         ('HalfPeriod', ['half_period', 'point_returns', 'body_returns']),
         ('Primes', ['frobenius_reads_stability', 'infinitely_many']),
         ('CircleHandle', ['circle_and_handle']),
         ('EulerFactors', ['racket_in_factors']),
         ('RationalSpins', ['racket_level', 'top_123']),
         ('MotionMeets', ['motion_reaches', 'motion_meets_partners', 'top_123_motion']),
         ('Joins', ['bounce_is_flip']),
         ('Root', ['flip_is_sign', 'euc_bkl', 'squares_fill', 'rates_fall', 'row_ends_iff', 'ends_at_schwarzschild', 'golden_row', 'golden_rate']),
         ('Universe', ['einstein_row']),
         ('Row', ['row_is_flips']),
         ('CoupledTops', ['coupled_unique', 'coupled_controlled_halfTurn', 'ising_quarter', 'cz_to_cnot', 'ising_cost', 'ising_two_spins', 'coupled_leeYang', 'boltzmann_imaginary']),
         ('UnequalTops', ['free_is_motion', 'energy_const', 'casimir_const', 'halfTurn_second', 'flip_reverses_coupling', 'axisym_unique', 'axisym_controlled_halfTurn']),
         ('CoupledRackets', ['steady_rotations', 'partner_on_axis', 'gyrostat_energy', 'free_flip_unstable', 'partner_stops_flip', 'mutual_stop']),
         ('CasimirStability', ['lyapunov_conserved', 'casimir_stops_flip', 'racket_in_field_stable']),
         ('QubitPrice', ['racket_circuit_free', 'racket_no_bell', 'two_rackets_bell'])]
NEED = [('Top', 'def legA : R := a * b * c * en a b c x y z ^ 2 * (b - a) * off a b c x y z c'),
        ('Top', 'def legB : R := a * b * c * en a b c x y z ^ 2 * (c - b) * off a b c x y z a'),
        ('Primes', 'def reading (m p q : ℤ) : ℤ := -((m - p) * (m - q)) * (p * q)'),
        ('Root', 'def euc (s : ℝ × ℝ) : ℝ × ℝ := if 2 * s.2 ≤ s.1 then (s.1 - s.2, s.2) else (s.2, s.1 - s.2)')]


def theorems(page, base, cited, axf):
    """The cited theorems, each found in its file and standing on the standard axioms, or the generator stops."""
    T = []
    for f, names in cited:
        t = {x['s']: x for x in dec25view.theorems([base + f + '.lean'])}
        for n in names:
            if n not in t:
                sys.exit(f'{page}: {base}{f}.lean has no theorem {n}')
            T.append(t[n])
    if '--axioms' in sys.argv:
        dec25view.run_axioms(T, [base + f + '.lean' for f, _ in cited], axf)
    ax = dec25view.read_axioms(axf)
    for t in T:
        if t['n'] not in ax or not set(ax[t['n']]) <= STD:
            sys.exit(f"{page}: {t['n']} has no standard axiom line in {os.path.relpath(axf, ROOT)}; run with --axioms")
    return T


def fill(page, body, T):
    """`{{name}}` in the body becomes a link to the theorem's file; the table of theorems is written at __ROWS__."""
    link = lambda t: f'<a class="mono" href="../../{t["f"]}">{html.escape(t["s"])}</a>'
    for t in T:
        body = body.replace('{{' + t['s'] + '}}', link(t))
    left = re.findall(r'\{\{(\w+)\}\}', body)
    if left:
        sys.exit(f'{page}: the page names theorems that are not in CITED: {left}')
    first = lambda d: re.split(r'(?<=[.:])\s', d.replace('**', '').replace('`', ''), maxsplit=1)[0] if len(d) > 420 else d.replace('**', '').replace('`', '')
    return body.replace('__ROWS__', ''.join(f'<tr><td>{link(t)}</td><td>{html.escape(first(t["d"]) or t.get("say", ""))}</td></tr>' for t in T))


def by_file(body):
    """`[[Folder/File|name]]` becomes a link to Vendor/Whole/Folder/File.lean, after a check that the file declares that name."""
    def link(m):
        f, n = m.group(1), m.group(2)
        with open(P('Vendor/Whole/' + f + '.lean'), encoding='utf-8') as h:
            if not re.search(r'(?m)^(?:theorem|lemma|def|abbrev|structure)\s+' + re.escape(n) + r'\b', h.read()):
                sys.exit(f'racket: Vendor/Whole/{f}.lean has no declaration {n}')
        return f'<a class="mono" href="../../Vendor/Whole/{f}.lean">{html.escape(n)}</a>'
    return re.sub(r'\[\[([\w/]+)\|(\w+)\]\]', link, body)


def main():
    T = theorems('racket', G, CITED, AXF)
    for f, text in NEED:
        dec25view.need(G + f + '.lean', text)
    footer = ('Generated by <span class="mono">scripts/racketview.py</span>; the theorems are read from the Lean files on every run, the axioms from '
              '<span class="mono">dag/viewer/racket.axioms.out</span>. The pictures are computed in this page from the definitions in those files; they illustrate the theorems and prove nothing.')
    out = RL.page('racket.html', 'The tennis racket', [('ask-s', 'The question'), ('thm-m', 'The theorems'), ('use-s', 'What it gives'), ('proof-s', 'The proofs'), ('end-s', 'Scope'), ('thm-s', 'Lean')],
                  fill('racket', CSS + by_file(BODY), T), footer, {}, SCRIPT)
    with open(OUT, 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'racket: {len(T)} theorems named, all on the standard axioms; wrote dag/viewer/racket.html ({len(out) // 1024} KB)')
    viewer_nav.main()


CSS = r'''
<style>
:root{--s1:#257de0;--s2:#d9591a;--s3:#23875b}
@media (prefers-color-scheme: dark){:root:where(:not([data-theme="light"])){--s1:#5aa5f5;--s2:#f58146;--s3:#4cc08f}}
:root[data-theme="dark"]{--s1:#5aa5f5;--s2:#f58146;--s3:#4cc08f}
.lede{color:var(--ink)}
.ctl{display:flex;flex-flow:row wrap;justify-content:flex-start;text-align:left;gap:8px 14px;align-items:center;margin:12px 0}
.ctl button{font:13.5px var(--sans);color:var(--ink);background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:6px 12px;cursor:pointer}
.ctl button:hover{border-color:var(--accent)} .ctl button[aria-pressed="true"]{border-color:var(--accent);box-shadow:inset 0 0 0 1px var(--accent);font-weight:600}
.ctl button:focus-visible,.ctl input:focus-visible,.ctl select:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
.ctl label{white-space:nowrap;font-size:13.5px;color:var(--muted);display:flex;gap:8px;align-items:center}
.ctl select{font:13.5px var(--sans);color:var(--ink);background:var(--panel);border:1px solid var(--line);border-radius:8px;padding:5px 8px}
canvas{display:block;width:100%;height:auto}
.stage{display:grid;grid-template-columns:3fr 2fr;gap:14px} .stage>.chart{display:flex;flex-direction:column} .two{display:grid;grid-template-columns:1fr 1fr;gap:14px;margin-top:14px}
.say{font-size:14px;margin:10px 0 0;min-height:1.5em}
.ax1{color:var(--s1);font-weight:600} .ax2{color:var(--s2);font-weight:600} .ax3{color:var(--s3);font-weight:600}
table.thm{border-collapse:collapse;font-size:13.5px;width:100%} table.thm td{border-top:1px solid var(--line);padding:7px 10px 7px 0;vertical-align:top} table.thm td:first-child{white-space:nowrap}
.scroll{overflow-x:auto} ul.open{max-width:860px;padding-left:20px} ul.open li{margin:7px 0}
table.row{border-collapse:collapse;font-size:13px;font-variant-numeric:tabular-nums;width:100%} table.row th{text-align:right;color:var(--muted);font-weight:500;padding:3px 10px} table.row td{text-align:right;padding:3px 10px;border-top:1px solid var(--line)}
table.row th:first-child,table.row td:first-child{text-align:left}
@media (max-width:820px){.stage,.two{grid-template-columns:1fr} table.thm td:first-child{white-space:normal}}
</style>
'''

BODY = r'''
<style>:root{--s3:#00b894} @media (prefers-color-scheme: dark){:root:where(:not([data-theme="light"])){--s3:#00a888}} :root[data-theme="dark"]{--s3:#00a888}
.big{font-size:17px;line-height:1.62;max-width:800px;margin:0 0 14px} .lead{font-size:20px;line-height:1.55;max-width:800px;margin:0 0 16px}
.big span.mono,.thmbox span.mono,.steps span.mono,.use span.mono,.fcap span.mono,.chart h4 span.mono{font-family:var(--sans);font-size:1em;white-space:nowrap} @media (max-width:640px){.big span.mono,.thmbox span.mono,.steps span.mono,.use span.mono,.fcap span.mono{white-space:normal}}
.thmbox{max-width:860px;margin:16px 0 18px;padding:14px 18px;border:1px solid var(--line);border-left:3px solid var(--accent);border-radius:8px;background:var(--panel);font-size:16.5px;line-height:1.6} .thmbox p{margin:0 0 10px} .thmbox p:last-child{margin:0}
.eq{font-family:"STIX Two Math","Cambria Math","Latin Modern Math",Georgia,"Times New Roman",serif;font-size:19px;line-height:1.7;text-align:center;margin:12px 0;overflow-x:auto;white-space:nowrap} .eq i{font-family:"STIX Two Math","Cambria Math",Georgia,"Times New Roman",serif;font-style:italic} .eq sub,.eq sup{font-size:.68em;line-height:0} @media (max-width:640px){.eq{white-space:normal;font-size:17px}}
ol.steps{max-width:800px;padding-left:22px;font-size:16.5px;line-height:1.62;margin:0 0 14px} ol.steps li{margin:0 0 12px} ol.steps b{font-weight:600}
ul.use{max-width:800px;padding-left:20px;font-size:16.5px;line-height:1.62;margin:0 0 14px} ul.use li{margin:0 0 10px}
.fcap{font-size:14px;line-height:1.55;color:var(--muted);max-width:860px;margin:8px 0 22px} .fcap b{color:var(--ink);font-weight:600}
.ax1{color:var(--s1);font-weight:600} .ax2{color:var(--s2);font-weight:600} .ax3{color:var(--s3);font-weight:600} .ax0{color:var(--ink);font-weight:600}
h3.pf{font-size:17px;margin:22px 0 8px} #thm-m .chart,#thm-m>.scrollx{max-width:860px} .scrollx{overflow-x:auto}
table.tf{border-collapse:collapse;width:100%;font-family:var(--sans);font-size:14.5px;margin:6px 0 2px;font-variant-numeric:tabular-nums} table.tf th{font-weight:500;color:var(--muted);font-size:12.5px;text-align:left;padding:2px 10px 6px 0;vertical-align:bottom;line-height:1.3} table.tf td{text-align:left;padding:5px 10px 5px 0;border-top:1px solid var(--line);vertical-align:top}
.ctl input[type=range]{width:min(260px,44vw);accent-color:var(--s1)} .say{font-size:15px;line-height:1.5;min-height:2.6em} .sg td,.sg th{text-align:center!important} .sg td:first-child,.sg th:first-child{text-align:left!important;white-space:nowrap}</style>
<section id="ask-s">
  <h2>The question</h2>
  <p class="lead">Hold a tennis racket by the handle, face up, and toss it so that it turns once end over end. When you catch it, the face that was up is down: besides the turn you gave it, it has made a half-turn you did not. Spin it about the handle, or flat like a wheel, and nothing of the kind happens. A wing nut spinning off its thread in orbit does the same, turning over at regular intervals with nothing touching it; the cosmonaut Vladimir Dzhanibekov saw it aboard Salyut 7 in 1985. Euler’s equations of 1758 contain the reason. The page asks what else those equations know.</p>
  <p class="big">A free rigid body with moments of inertia <span class="mono">a &lt; b &lt; c</span> is, at each instant, a point on an elliptic curve. The curve is Frey’s, <span class="mono">Y² = X(X − A)(X + B)</span>, the one in the proof of Fermat’s Last Theorem, and the identity <span class="mono">A + B = C</span> has one term for each axis of the body. Proved in Lean: a steady spin is a node of that curve, and the spin is unstable exactly when the node is split; at infinitely many primes the number of points modulo <span class="mono">ℓ</span> singles out the unstable axis; a body with whole-number moments passes through infinitely many rational spins; every bounce of a closed vacuum universe near its singularity is a racket’s flip, and the sequence of bounces is Euclid’s algorithm; and a second body spinning past a threshold stops the flip for all time.</p>
</section>

<section id="thm-m">
  <h2>The theorems</h2>
  <p>Write <span class="mono">(x, y, z)</span> for the spin along the body’s axes. Euler’s equations are <span class="mono">aẋ = (b − c)yz</span>, <span class="mono">bẏ = (c − a)zx</span>, <span class="mono">cż = (a − b)xy</span>. They conserve <span class="mono">E = ax² + by² + cz²</span>, twice the energy, and <span class="mono">M = a²x² + b²y² + c²z²</span>, the square of the angular momentum.</p>
  <div class="thmbox">
    <p><b>Theorem 1 (a free body is a Frey curve).</b> Put <span class="mono">k = abcE²</span> and</p>
    <div class="eq"><i>A</i> = <i>k</i>(<i>b</i> − <i>a</i>)(<i>cE</i> − <i>M</i>), &nbsp; <i>B</i> = <i>k</i>(<i>c</i> − <i>b</i>)(<i>aE</i> − <i>M</i>), &nbsp; <i>C</i> = <i>k</i>(<i>c</i> − <i>a</i>)(<i>bE</i> − <i>M</i>).</div>
    <p>Then <span class="mono">A + B = C</span> ({{legs_add}}), and each term vanishes on steady spins about one axis. The point</p>
    <div class="eq"><i>X</i> = <i>k b</i>(<i>b</i> − <i>a</i>)(<i>c</i> − <i>b</i>)<i>y</i>², &nbsp; <i>Y</i> = <i>k</i>·<i>abcE</i>·(<i>b</i> − <i>a</i>)(<i>c</i> − <i>b</i>)(<i>c</i> − <i>a</i>) <i>xyz</i></div>
    <p>lies on <span class="mono">Y² = X(X − A)(X + B)</span>, over every field ({{on_curve}}). Along a motion <span class="mono">dX/dt = (2/(abcE)) Y</span>, so the point moves at constant speed for the curve’s own differential <span class="mono">dX/Y</span> ({{moves_evenly}}).</p>
  </div>
  <div class="thmbox">
    <p><b>Theorem 2 (the flip).</b> Let <span class="mono">0 &lt; a &lt; b &lt; c</span>.</p>
    <p>(a) Near a steady spin <span class="mono">w</span> about the axis with moment <span class="mono">m</span>, the others being <span class="mono">p, q</span>, a small sideways spin satisfies <span class="mono">ü = λu</span> with <span class="mono">λ = −(m − p)(m − q)w²/(pq)</span> ({{wobble}}). This is negative for <span class="mono">a</span> and <span class="mono">c</span> and positive for <span class="mono">b</span> ({{rate_signs}}). For the full equations the spins about the end axes are Lyapunov stable ({{ends_stable}}), and arbitrarily near the spin <span class="mono">(0, w, 0)</span> there is a motion that ends near <span class="mono">(0, −w, 0)</span> and stays there ({{middle_unstable}}).</p>
    <p>(b) With <span class="mono">σ = √λ</span> for the middle axis there is an exact motion with <span class="mono">y = w tanh σt</span> and <span class="mono">x, z</span> proportional to <span class="mono">1/cosh σt</span> ({{flip_path}}). Every motion with <span class="mono">bE ≠ M</span> has a time <span class="mono">T &gt; 0</span> with <span class="mono">y(t + T) = −y(t)</span> for all <span class="mono">t</span>, one of the end spins reversed with it and the other unchanged ({{half_period}}). After <span class="mono">T</span> the point on the curve is back ({{point_returns}}); the body needs <span class="mono">2T</span> ({{body_returns}}).</p>
    <p>(c) At a steady spin two roots of the cubic meet and the curve has a node, <span class="mono">Y² = X²(X + D)</span> with <span class="mono">D</span> a nonzero square times <span class="mono">λ</span>. So <span class="mono">D</span> is a square in <span class="mono">ℝ</span>, and the node is split, exactly for the middle axis ({{split_iff_unstable}}). On that node the motion of (b) has the multiplicative coordinate <span class="mono">−e<sup>2σt</sup></span> ({{flip_is_boost}}).</p>
  </div>

  <div class="ctl" role="group" aria-label="the axis the racket is spun about"><button data-ax="0">about the handle</button><button data-ax="1">across the face (middle axis)</button><button data-ax="2">flat, like a wheel</button><label>wobble <input id="nud" type="range" min="0" max="100" value="40"></label><button id="play">Pause</button></div>
  <div class="chart"><canvas id="rk" role="img" aria-label="a racket turning by Euler's equations, its spin on the sphere of constant energy, its point on the Frey curve, and the three components of the spin against time"></canvas><p class="say" id="f1s"></p></div>
  <p class="fcap"><b>Figure 1.</b> Theorems 1 and 2 for the moments 1, 2, 3, computed in the page by integrating Euler’s equations. The racket in space, with its angular momentum (dashed, fixed); its spin on the sphere of constant energy, with the two curves through the middle axis that separate the loops; its point on the real curve <span class="mono">Y² = X(X − A)(X + B)</span>; and below, the spin about the <span class="ax1">handle</span>, the <span class="ax2">middle axis</span> and the <span class="ax3">flat axis</span> against time. One circuit of the oval is one flip.</p>

  <div class="thmbox">
    <p><b>Theorem 3 (the primes that see which axis flips).</b> Let <span class="mono">0 &lt; a &lt; b &lt; c</span> and <span class="mono">w ≠ 0</span> be integers, and let <span class="mono">N</span> be the product of the three numbers <span class="mono">−(m − p)(m − q)pq</span>. For a prime <span class="mono">ℓ ≡ −1 (mod 4|N|)</span> not dividing <span class="mono">w</span>, the number <span class="mono">ℓ + 1 − #E(𝔽<sub>ℓ</sub>)</span>, where <span class="mono">E</span> is the curve of the steady spin <span class="mono">w</span> and its node is counted as a point, is</p>
    <div class="eq">−1, &nbsp; +1, &nbsp; −1</div>
    <p>about the first, the middle and the last axis ({{frobenius_reads_stability}}); there are infinitely many such primes ({{infinitely_many}}). The same signs occur for bodies that are not in steady spin: above every bound there is a prime <span class="mono">ℓ</span> at which the curves of the spins <span class="mono">(1, ℓ, 0)</span>, <span class="mono">(ℓ, 1, 0)</span>, <span class="mono">(0, ℓ, 1)</span> have the Euler factors <span class="mono">1 + T, 1 − T, 1 + T</span> ({{racket_in_factors}}).</p>
    <p>Over <span class="mono">ℝ</span> the smooth points of the middle axis’s node form the group <span class="mono">ℝ<sup>×</sup></span>, and those of the other two embed in the unit circle; and at an odd prime that divides none of <span class="mono">A, B, C</span> the Euler factor is <span class="mono">(1 − αT)(1 − ᾱT)</span> with <span class="mono">|α| = √p</span> ({{circle_and_handle}}).</p>
  </div>
  <div class="ctl"><label>moments <select id="mom"><option value="1,2,3">1, 2, 3</option><option value="1,2,4">1, 2, 4</option><option value="2,3,4">2, 3, 4</option><option value="1,3,4">1, 3, 4</option></select></label></div>
  <div class="chart"><div class="scroll" id="fro"></div><p class="say" id="f2s"></p></div>
  <p class="fcap"><b>Figure 2.</b> Theorem 3, by counting points in the page, for the steady spin <span class="mono">w = 1</span>. Left: the first primes that do not divide <span class="mono">6N</span>, where the sign is the quadratic character of the growth rate <span class="mono">λ</span> modulo <span class="mono">ℓ</span> and varies. Right: the first primes that are <span class="mono">−1</span> modulo <span class="mono">4|N|</span>.</p>

  <div class="thmbox" id="whole-s" style="scroll-margin-top:64px">
    <p><b>Theorem 4 (rational spins on one motion).</b> Let <span class="mono">0 &lt; a &lt; b &lt; c</span>.</p>
    <p>(a) A motion with <span class="mono">bE ≠ M</span> passes through every spin <span class="mono">(P, Q, R)</span> with its <span class="mono">E</span> and <span class="mono">M</span>, or through one of the half-turned spins <span class="mono">(−P, −Q, R)</span>, <span class="mono">(−P, Q, −R)</span> ({{motion_reaches}}).</p>
    <p>(b) If <span class="mono">a, b, c</span> and the starting spin are rational, no component of the spin is 0, and its point on the curve has infinite order, the motion passes through infinitely many rational spins ({{motion_meets_partners}}).</p>
    <p>(c) For the moments <span class="mono">1, 2, 3</span> and the spin <span class="mono">(1, 8, 2)</span> the point has infinite order. That body passes through infinitely many rational spins ({{top_123_motion}}), all with <span class="mono">E = 141</span> and <span class="mono">M = 293</span>, and the <span class="mono">L</span>-function of its curve vanishes at <span class="mono">s = 1</span> ({{top_123}}; the criterion, for any integer moments, is {{racket_level}}).</p>
  </div>
  <div class="ctl"><button id="fn">The next rational spin</button><button id="f0">Start again</button></div>
  <div class="chart"><canvas id="fr" role="img" aria-label="the motion seen along the third axis, a circle, with the rational spins marked on it"></canvas><div id="fl" class="mono" style="font-size:12.5px;line-height:1.5;overflow-wrap:anywhere;max-height:230px;overflow-y:auto;margin-top:8px"></div><p class="say" id="f5s"></p></div>
  <p class="fcap"><b>Figure 3.</b> Theorem 4(c), computed in the page in exact arithmetic. For this body <span class="mono">3E − M = 2(x² + y²) = 130</span>, so seen along the third axis the motion is the circle <span class="mono">x² + y² = 65</span>. The rational spins are the odd multiples <span class="mono">P, 3P, 5P, …</span> of the starting point in the group of the curve, and the body passes through each with both signs of <span class="mono">x</span> and of <span class="mono">y</span>: the <span class="ax2">latest</span> and the <span class="ax3">earlier</span> ones.</p>

  <div class="thmbox">
    <p><b>Theorem 5 (the bounces of a closed universe).</b> (a) For every vacuum Bianchi II metric and every <span class="mono">0 &lt; p &lt; q &lt; r</span> there is a flip <span class="mono">(x, y, z)</span> of the body with moments <span class="mono">p, q, r</span>, running from <span class="mono">(0, −w, 0)</span> to <span class="mono">(0, w, 0)</span>, and there are positive constants with <span class="mono">b₀′ = −κ₂y</span> and <span class="mono">e<sup>2b₀</sup> = κ₁x = κ₃z</span>, where <span class="mono">b₀</span> is the logarithmic scale factor of the axis that bounces ({{bounce_is_flip}}).</p>
    <p>(b) Between bounces the three expansion rates are <span class="mono">v<sub>i</sub> = −s<sub>j</sub>s<sub>k</sub></span> with <span class="mono">s₀ + s₁ + s₂ = 0</span>, and a bounce reverses the sign of one of the <span class="mono">s</span> ({{flip_is_sign}}). For every diagonal vacuum Bianchi IX metric that is expanding at some moment and in which no two axes stay equal, the limit at the singularity is such a sequence: a single triple <span class="mono">s</span>, carried along by integer matrices congruent to 1 modulo 2 ({{einstein_row}}).</p>
    <p>(c) Order the triple as <span class="mono">(P, Q, −(P + Q))</span> with <span class="mono">P ≥ Q ≥ 0</span>. A bounce replaces <span class="mono">(P, Q)</span> by the ordered pair of <span class="mono">P − Q</span> and <span class="mono">Q</span>; on <span class="mono">u = P/Q</span> this is the map of Belinskii, Khalatnikov and Lifshitz ({{euc_bkl}}). The <span class="mono">n</span>-th bounce is a flip with growth rate <span class="mono">2P<sub>n</sub>Q<sub>n</sub></span> ({{row_is_flips}}), the rates decrease ({{rates_fall}}), and</p>
    <div class="eq">∑<sub><i>n</i></sub> <i>Q<sub>n</sub></i>² = <i>P</i><sub>0</sub><i>Q</i><sub>0</sub></div>
    <p>({{squares_fill}}). The sequence ends exactly when <span class="mono">P₀/Q₀</span> is rational ({{row_ends_iff}}), and the last epoch that ends in a bounce has <span class="mono">P = Q</span>, the rates of the interior of Schwarzschild’s black hole at its singularity ({{ends_at_schwarzschild}}). It is self-similar exactly when <span class="mono">P/Q</span> is the golden ratio <span class="mono">φ</span> ({{golden_row}}), and then each rate is <span class="mono">φ<sup>−2</sup></span> times the one before ({{golden_rate}}).</p>
  </div>
  <div class="ctl" role="group" aria-label="the first epoch"><button data-pq="47,13">47, 13</button><button data-pq="55,34">55, 34</button><button data-pq="355,113">355, 113</button><button data-pq="g">φ, 1</button></div>
  <div class="chart"><canvas id="ec" role="img" aria-label="a rectangle cut into squares by Euclid's algorithm, and the growth rate of each bounce"></canvas><p class="say" id="f3s"></p></div>
  <p class="fcap"><b>Figure 4.</b> Theorem 5(c), computed in the page. Left: the rectangle <span class="mono">P₀ × Q₀</span> with a square of side <span class="mono">Q<sub>n</sub></span> removed at each bounce; a colour is an <i>era</i>, a run of bounces with the same <span class="mono">Q</span>. Right: the growth rate <span class="mono">2P<sub>n</sub>Q<sub>n</sub></span> of each bounce, on a logarithmic scale.</p>

  <div class="thmbox" id="gate-s" style="scroll-margin-top:64px">
    <p><b>Theorem 6 (two bodies coupled along one axis).</b> Let two bodies with angular momenta <span class="mono">L</span> and <span class="mono">L′</span> have inverse moments <span class="mono">p, q, r</span> and <span class="mono">p′, q′, r′</span>, and add <span class="mono">λL₃L₃′</span> to their energy. The total energy and the two lengths are conserved ({{energy_const}}, {{casimir_const}}).</p>
    <p>(a) <i>A conditional half-turn.</i> If each body is symmetric about the coupled axis, <span class="mono">p = q</span> and <span class="mono">p′ = q′</span>, take two motions in which the second body starts alike and the first has <span class="mono">L₃ = s</span> in one and <span class="mono">−s</span> in the other. At the time with <span class="mono">λst = π/2</span> the second bodies differ by exactly a half-turn about the coupled axis ({{axisym_controlled_halfTurn}}; for two spheres, {{coupled_unique}} and {{coupled_controlled_halfTurn}}). If the first body is a racket instead, its half-turn about its first axis takes a motion with coupling <span class="mono">λ</span> to one with coupling <span class="mono">−λ</span>, so each flip reverses the push on the partner ({{flip_reverses_coupling}}).</p>
    <p>(b) <i>A partner that stops the flip.</i> Let the coupled axis be the middle one of the first body, <span class="mono">q &lt; r &lt; p</span>, with spin <span class="mono">s &gt; 0</span> about it, and let the partner spin steadily about the same axis with <span class="mono">L₃′ = s′</span>. If</p>
    <div class="eq"><i>λs</i>′ &gt; (<i>p</i> − <i>r</i>) <i>s</i></div>
    <p>the steady spin of the first body is Lyapunov stable for the full equations ({{racket_in_field_stable}}). Without the partner it is unstable ({{free_flip_unstable}}). Two bodies that each pass the threshold for the other are both stable to first order ({{partner_stops_flip}}, {{mutual_stop}}).</p>
  </div>
  <div class="ctl"><label>λs′ / ((p − r)s) <input id="gs" type="range" min="0" max="2" step="0.01" value="0.9"></label></div>
  <div class="chart"><canvas id="gy" role="img" aria-label="the middle component of the spin against time for the chosen partner, and its lowest value against the partner's spin"></canvas><p class="say" id="f4s"></p></div>
  <p class="fcap"><b>Figure 5.</b> Theorem 6(b) for <span class="mono">p, q, r = 1, 1/3, 1/2</span>, computed in the page, with the spin started 2° from the middle axis. Left: <span class="mono">L₃/|L|</span> against time; 1 is the steady spin and −1 is turned over. Right: the lowest value it reaches in a long run, against the partner’s spin in units of the threshold. The <span class="ax3">dashed line</span> is the lower bound that the conserved function in the proof gives past the threshold.</p>
</section>

<section id="use-s">
  <h2>What it gives</h2>
  <ul class="use">
    <li><b>Instability is a quadratic residue symbol.</b> Whether an axis is stable is the sign of <span class="mono">λ</span>, and the type of the node modulo <span class="mono">ℓ</span> is the quadratic character of the same <span class="mono">λ</span>. By quadratic reciprocity the two agree at every prime that is <span class="mono">−1</span> modulo <span class="mono">4|N|</span>, so at those primes point counts recover a statement about the motion over the real numbers.</li>
    <li><b>A body with an <span class="mono">L</span>-function.</b> Whole-number moments and spin give an elliptic curve over <span class="mono">ℚ</span>. Theorem 4 then combines mechanics with the proved rank statement of Birch and Swinnerton-Dyer: infinitely many rational states on one orbit, and <span class="mono">L(1) = 0</span>.</li>
    <li><b>The approach to a singularity in one identity.</b> The continued-fraction description of the closed universe’s oscillations is from 1970. The sum rule <span class="mono">∑Q<sub>n</sub>² = P₀Q₀</span> adds the sizes: the total over all remaining bounces is fixed by the present epoch, and each bounce obeys the racket’s own equation.</li>
    <li><b>A control law.</b> The threshold <span class="mono">(p − r)s</span> is the spin a flywheel must carry to hold a satellite about its intermediate axis. The first-order calculation gives the number; Theorem 6(b) says that the same number is enough for the full equations and for all time.</li>
    <li><b>A gate with a known price.</b> On two quantum spins the coupling <span class="mono">Z ⊗ Z</span> at a quarter turn is the controlled-<span class="mono">Z</span> gate up to phase gates on each spin ({{ising_quarter}}), and with Hadamard gates the controlled NOT ({{cz_to_cnot}}). In the tensor prices used in this project’s proof of the Riemann hypothesis the one-body gates are free ({{racket_circuit_free}}) and never entangle two bodies ({{racket_no_bell}}); the coupling costs one wire, <span class="mono">log 2</span> times its weight ({{ising_cost}}), which is exactly the price of the entangled pair it makes ({{two_rackets_bell}}).</li>
    <li><b>Three half-turns, three Pauli matrices, three points of order 2.</b> Conjugation by the Pauli matrix <span class="mono">σ<sub>i</sub></span> is the half-turn of the body about its <span class="mono">i</span>-th axis ([[Dec31/SpinningTop/QubitAxes|pauli_conj_bloch]]), and the one-qubit Pauli group modulo phases is isomorphic to the 2-torsion of the body’s curve, axis by axis ([[Dec31/SpinningTop/QubitAxes|two_torsion_toPt]]).</li>
    <li><b>The same operator, hot.</b> <span class="mono">e<sup>βJ Z⊗Z</sup></span> is the Boltzmann weight of Ising’s model for two spins ({{ising_two_spins}}). For <span class="mono">J ≥ 0</span> the zeros of its partition function in the fugacity lie on the unit circle, the smallest case of the Lee–Yang theorem ({{coupled_leeYang}}), and at <span class="mono">βJ = −iπ/4</span> its weights are those of the gate ({{boltzmann_imaginary}}).</li>
  </ul>
</section>

<section id="proof-s">
  <h2>The proofs</h2>
  <ol class="steps">
    <li><b>Theorem 1.</b> <span class="mono">aE − M</span>, <span class="mono">bE − M</span>, <span class="mono">cE − M</span> are each a combination of two of <span class="mono">x², y², z²</span>, and <span class="mono">(b − a)(cE − M) + (c − b)(aE − M) = (c − a)(bE − M)</span>. So <span class="mono">X</span>, <span class="mono">X − A</span> and <span class="mono">X + B</span> are constants times <span class="mono">y²</span>, <span class="mono">x²</span>, <span class="mono">z²</span>, and their product is a square. The derivative of <span class="mono">X</span> is Euler’s second equation.</li>
    <li><b>Theorem 2.</b> The end axes: <span class="mono">aE − M</span> is definite in the two sideways spins, is conserved, and together with <span class="mono">E</span> confines the motion. The flip path is checked by differentiation. For the half-period, when <span class="mono">bE &gt; M</span> the first spin is bounded away from 0, and then <span class="mono">(y, z)</span> is an elliptic rotation of its start by an angle that grows at least linearly; at the angle <span class="mono">π</span> both are reversed, and uniqueness of solutions makes the relation hold for all time. Where <span class="mono">bE &lt; M</span> the last axis takes the place of the first. Elliptic functions are not used.</li>
    <li><b>Theorem 3.</b> A nodal cubic <span class="mono">Y² = X²(X + D)</span> over <span class="mono">𝔽<sub>ℓ</sub></span> has <span class="mono">ℓ − χ(D)</span> points besides the node, <span class="mono">χ</span> the quadratic character, and <span class="mono">D</span> is a square times <span class="mono">λ</span>. For <span class="mono">ℓ ≡ −1 (mod 4|n|)</span> quadratic reciprocity gives <span class="mono">(n/ℓ) = sign n</span> ([[Dec31/SpinningTop/Primes|legendre_reads_sign]]), and Dirichlet’s theorem supplies the primes. At the primes of good reduction <span class="mono">|α| = √p</span> is Hasse’s bound.</li>
    <li><b>Theorem 4.</b> In (a) the elliptic rotation of Theorem 2 turns through every angle, so it reaches every point of its ellipse. For (b), the values <span class="mono">X</span>, <span class="mono">X − A</span>, <span class="mono">X + B</span> at a point, modulo squares, give a homomorphism on the curve’s rational points (the 2-descent map, from Stoll’s Mordell–Weil files); it takes the same value at <span class="mono">P</span> and at every odd multiple of <span class="mono">P</span>, so each odd multiple is again the point of a rational spin with the same <span class="mono">E</span> and <span class="mono">M</span> ([[Dec31/SpinningTop/RationalSpins|rational_spins]]). In (c) infinite order is a 2-adic condition: 2 divides <span class="mono">by² = 128</span> seven times and <span class="mono">abcE²(aE − M)(cE − M) = −2357091360</span> only five times ([[Dec31/SpinningTop/RationalSpins|two_adic_racket]]). The vanishing of <span class="mono">L</span> is the rank statement proved for every elliptic curve over <span class="mono">ℚ</span>.</li>
    <li><b>Theorem 5.</b> Every vacuum Bianchi II metric is one of Taub’s, whose scale factors are <span class="mono">tanh</span> and <span class="mono">1/cosh</span>; matching the constants gives (a). A Kasner epoch is a null vector of DeWitt’s metric on the three rates, and a null vector in three dimensions is the square of a two-component spinor, which is (b); the bounce law at the singularity is the tree’s theorem on Bianchi IX. In (c) <span class="mono">P<sub>n+1</sub>Q<sub>n+1</sub> = P<sub>n</sub>Q<sub>n</sub> − Q<sub>n</sub>²</span>, so the sum telescopes, and the product tends to 0.</li>
    <li><b>Theorem 6.</b> For symmetric bodies <span class="mono">L₃</span> and <span class="mono">L₃′</span> are constant and each body turns at a constant rate, its own precession plus <span class="mono">λ</span> times the other’s spin ({{axisym_unique}}); reversing <span class="mono">s</span> changes the angle by <span class="mono">2λst = π</span>. In (b) the first body is a gyrostat, a body with a rotor ({{partner_on_axis}}), and with <span class="mono">k = λs′/s</span> the combination of energy and length
      <span class="mono">V = ½(r + k − p)L₁² + ½(r + k − q)L₂² + ½k(L₃ − s)²</span> is conserved ({{lyapunov_conserved}}). Past the threshold all three coefficients are positive, which bounds every component at all times ({{casimir_stops_flip}}). At <span class="mono">k = 0</span> the first coefficient is <span class="mono">r − p &lt; 0</span>.</li>
  </ol>
  <p class="big"><b>Reading.</b> What follows is a reading, not a theorem. The flip is usually told as a curiosity of toys and wing nuts. Here it is the simplest case of something general: two branches cross at a point, the motion along them is a boost rather than a rotation, and a state that starts near the crossing leaves it. Near a cosmological singularity the same crossing is one oscillation of space, and the integers that order the oscillations are the ones Euclid’s algorithm produces. At a prime the crossing is the split node, whose two numbers are <span class="mono">1</span> and <span class="mono">ℓ</span>; in this project those are, up to a factor of two, the horizon radii of the Kerr black hole attached to the prime ([[Dec31/SpinningTop/HandleKerr|handle_is_kerr]]).</p>
</section>

<section id="end-s">
  <h2>Scope</h2>
  <ul class="use">
    <li><b>Proved in Lean,</b> with no hypothesis beyond those stated: Theorems 1 to 6 and the statements linked above.</li>
    <li><b>Classical.</b> The instability of the intermediate axis and the solution of Euler’s top by elliptic functions (Euler, Poinsot, Jacobi); Taub’s solution; the map <span class="mono">u ↦ u − 1</span> and the continued fraction of Bianchi IX (Belinskii, Khalatnikov, Lifshitz); stabilisation of a gyrostat by the energy–Casimir method; the controlled-<span class="mono">Z</span> gate from the Ising coupling; the Lee–Yang circle.</li>
    <li><b>New here.</b> That the body’s curve is the Frey curve of a sum with one term for each axis, and that the number <span class="mono">D</span> of its node is the growth rate up to a square; Theorem 3; the rational spins on the orbit itself; the identification of each bounce with a flip, with its rate, and the sum rule for the row.</li>
    <li><b>The universe at a finite time.</b> Theorem 5(b) is about the limit at the singularity. It does not say how long an epoch lasts or how closely the exact solution follows the sequence before the limit.</li>
    <li><b>Not proved here.</b> At which times the rational spins occur. Stability when both coupled bodies are free to move with all moments different, beyond first order; no closed form of that motion is claimed. The quantum gate is a statement about matrices; it is not derived from the two classical bodies.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems in Lean</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The descriptions are the ones in the Lean files.</p>
  <div class="card scroll"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
(() => {
const css = v => getComputedStyle(document.documentElement).getPropertyValue(v).trim(), TAU = 2 * Math.PI, num = (x, k = 2) => { const s = Math.abs(x).toFixed(k); return (x < 0 && +s ? '−' : '') + s; };
// a canvas drawn at the size it is shown
const ALL = [], canvas = (id, h, draw) => { const c = $(id), o = {c, W: 0, H: 0}; o.go = () => { const W = c.clientWidth, H = Math.round(h(W)), r = Math.min(3, devicePixelRatio || 1); if (!W) return; if (o.W !== W || o.H !== H || o.r !== r){ c.width = W * r; c.height = H * r; c.style.height = H + 'px'; Object.assign(o, {W, H, r}); } const g = c.getContext('2d'); g.setTransform(r, 0, 0, r, 0, 0); g.clearRect(0, 0, W, H); g.lineCap = g.lineJoin = 'round'; draw(g, W, H); };
  new ResizeObserver(() => { if (c.clientWidth !== o.W) requestAnimationFrame(o.go); }).observe(c); ALL.push(o); return o; };
const text = (g, t, x, y, s = 13, c = '--muted', al = 'center', w = '') => { g.font = w + ' ' + s + 'px ' + css('--sans'); g.fillStyle = css(c); g.textAlign = al; g.fillText(t, x, y); }, seg = (g, a, b, c, w = 2, d) => { g.strokeStyle = css(c); g.lineWidth = w; if (d) g.setLineDash(d); g.beginPath(); g.moveTo(a[0], a[1]); g.lineTo(b[0], b[1]); g.stroke(); if (d) g.setLineDash([]); }, disc = (g, p, r, c, al = 1) => { g.globalAlpha = al; g.fillStyle = css(c); g.beginPath(); g.arc(p[0], p[1], r, 0, TAU); g.fill(); g.globalAlpha = 1; };
// The tennis racket (scripts/racketview.py). Figure 1: a x' = (b − c) y z, b y' = (c − a) z x, c z' = (a − b) x y (`Motion`) with the moments 1, 2, 3, by Runge–Kutta; the attitude R' = R [spin]×.
const M = [1, 2, 3], AX = ['--s1', '--s2', '--s3'], still = matchMedia('(prefers-reduced-motion: reduce)').matches, E0 = 12;
const euler = ([x, y, z]) => [(M[1] - M[2]) / M[0] * y * z, (M[2] - M[0]) / M[1] * z * x, (M[0] - M[1]) / M[2] * x * y], ax = (v, u, h) => v.map((t, i) => t + h * u[i]);
const rk4 = (f, v, h) => { const a = f(v), b = f(ax(v, a, h / 2)), c = f(ax(v, b, h / 2)), d = f(ax(v, c, h)); return v.map((t, i) => t + h / 6 * (a[i] + 2 * b[i] + 2 * c[i] + d[i])); };
const en = v => M.reduce((s, m, i) => s + m * v[i] ** 2, 0), mo = v => M.reduce((s, m, i) => s + m * m * v[i] ** 2, 0);
const legs = v => { const [a, b, c] = M, e = en(v), m = mo(v), k = a * b * c * e * e; return [k * (b - a) * (e * c - m), k * (c - b) * (e * a - m), k * (c - a) * (e * b - m)]; };
const point = v => { const [a, b, c] = M, e = en(v), k = a * b * c * e * e; return [k * b * (b - a) * (c - b) * v[1] ** 2, k * a * b * c * e * (b - a) * (c - b) * (c - a) * v[0] * v[1] * v[2]]; };
let axis = 1, v, R, t = 0, hist, running = !still, flips = [], res = 0;
function start(){ const n = +$('nud').value === 0 ? 0 : 10 ** (-4 + 3.4 * $('nud').value / 100), u = [0, 0, 0]; u[axis] = 1; u[(axis + 1) % 3] = n; u[(axis + 2) % 3] = .7 * n; const s = Math.sqrt(E0 / en(u)); v = u.map(x => x * s);
  const L = v.map((x, i) => x * M[i]), N = Math.hypot(...L), up = L.map(x => x / N); let w = Math.abs(up[0]) < .8 ? [1, 0, 0] : [0, 0, 1]; const d = w.reduce((q, x, i) => q + x * up[i], 0); w = w.map((x, i) => x - d * up[i]); const wn = Math.hypot(...w); w = w.map(x => x / wn);
  R = [w, up, [w[1] * up[2] - w[2] * up[1], w[2] * up[0] - w[0] * up[2], w[0] * up[1] - w[1] * up[0]]]; t = 0; hist = [[0, ...v]]; flips = []; res = 0; document.querySelectorAll('[data-ax]').forEach(b => b.setAttribute('aria-pressed', +b.dataset.ax === axis)); }
function step(h){ const q = rk4(euler, v, h), [x, y, z] = v.map((c, i) => (c + q[i]) / 2); if (v[1] * q[1] < 0) flips.push(t + h * v[1] / (v[1] - q[1])); v = q;
  R = R.map(r => { const a = [r[1] * z - r[2] * y, r[2] * x - r[0] * z, r[0] * y - r[1] * x], b = [a[1] * z - a[2] * y, a[2] * x - a[0] * z, a[0] * y - a[1] * x]; return r.map((c, i) => c + h * a[i] + h * h / 2 * b[i]); });
  for (let i = 0; i < 3; i++){ for (let j = 0; j < i; j++){ const d = R[i].reduce((s, c, k) => s + c * R[j][k], 0); R[i] = R[i].map((c, k) => c - d * R[j][k]); } const n = Math.hypot(...R[i]); R[i] = R[i].map(c => c / n); } t += h; }
// the racket: head an ellipse, throat, handle along the first axis, face in the plane of the first two
const head = [...Array(41).keys()].map(i => { const a = .42 + (TAU - .84) * i / 40; return [.42 - .62 * Math.cos(a), .46 * Math.sin(a), 0]; });
function racket(g, x0, y0, s){ const c = Math.cos(.38), q = Math.sin(.38), V = p => { const [X, Y, Z] = R.map(r => r[0] * p[0] + r[1] * p[1] + r[2] * p[2]), y = Y * c - Z * q, z = Y * q + Z * c, k = 5.2 / (5.2 - z); return [x0 + s * X * k, y0 - s * y * k]; }, path = P => { g.beginPath(); P.forEach((p, i) => { const e = V(p); i ? g.lineTo(...e) : g.moveTo(...e); }); };
  const top = y0 - s * 1.1, bot = y0 + s * 1.02; seg(g, [x0, bot], [x0, top], '--muted', 1.5, [4, 5]); g.fillStyle = css('--muted'); g.beginPath(); g.moveTo(x0, top - 8); g.lineTo(x0 - 5, top + 2); g.lineTo(x0 + 5, top + 2); g.fill();
  const A = V([.42, 0, 0]), B = V([.72, 0, 0]), C = V([.42, .3, 0]), col = css((B[0] - A[0]) * (C[1] - A[1]) - (B[1] - A[1]) * (C[0] - A[0]) < 0 ? '--s1' : '--s2'), k = s / 268; path(head); g.closePath(); g.fillStyle = col; g.globalAlpha = .24; g.fill(); g.globalAlpha = .5; g.strokeStyle = col; g.lineWidth = 1;
  for (let i = -5; i <= 5; i++){ const x = .42 + .1 * i, h = .46 * Math.sqrt(Math.max(0, 1 - ((x - .42) / .62) ** 2)); path([[x, -h, 0], [x, h, 0]]); g.stroke(); } for (let i = -3; i <= 3; i++){ const y = .12 * i, h = .62 * Math.sqrt(Math.max(0, 1 - (y / .46) ** 2)); path([[.42 - h, y, 0], [.42 + h, y, 0]]); g.stroke(); }
  g.globalAlpha = 1; path(head); g.closePath(); g.lineWidth = Math.max(4, 9 * k); g.stroke(); path([[-.16, .2, 0], [-.42, .03, 0], [-.42, -.03, 0], [-.16, -.2, 0]]); g.lineWidth = Math.max(3, 7 * k); g.stroke(); path([[-.42, 0, 0], [-1.25, 0, 0]]); g.lineWidth = Math.max(6, 15 * k); g.stroke(); g.strokeStyle = css('--ink'); g.globalAlpha = .55; path([[-.74, 0, 0], [-1.25, 0, 0]]); g.stroke(); g.globalAlpha = 1; }
// the sphere of one energy: coordinates √m·ω/√E
const onS = w => { const s = Math.sqrt(en(w)); return w.map((x, i) => Math.sqrt(M[i]) * x / s); }, eye = p => { const a = 1.02, e = .42, X = Math.cos(a) * p[1] - Math.sin(a) * p[0], D = Math.cos(a) * p[0] + Math.sin(a) * p[1]; return [X, p[2] * Math.cos(e) - D * Math.sin(e), D * Math.cos(e) + p[2] * Math.sin(e)]; }, LOOPS = [];
for (const d of [.2, .42, .66]) for (const s of [1, -1]) for (const i of [0, 2]){ const u = [0, 0, 0]; u[i] = s * Math.cos(d) / Math.sqrt(M[i]); u[1] = Math.sin(d) / Math.sqrt(M[1]); let q = ax([0, 0, 0], u, Math.sqrt(E0)); const P = []; for (let k = 0; k <= 400; k++){ P.push(onS(q)); q = rk4(euler, q, .02); } LOOPS.push([i, P]); }
for (const a of [1, -1]) for (const b of [1, -1]){ const P = []; for (let s = -5; s <= 5; s += .05) P.push(onS([a / Math.cosh(s), a * b * Math.tanh(s), b / Math.sqrt(3) / Math.cosh(s)])); LOOPS.push([1, P]); }   // topX = w, topZ = w/√3 for the moments 1, 2, 3
function sphere(g, x0, y0, r){ g.fillStyle = css('--soft'); g.beginPath(); g.arc(x0, y0, r, 0, TAU); g.fill(); const at = p => { const e = eye(p); return [x0 + r * e[0], y0 - r * e[1], e[2]]; };
  const line = (P, c, w) => { for (const f of [0, 1]){ g.strokeStyle = css(c); g.lineWidth = w; g.globalAlpha = f ? 1 : .2; g.beginPath(); let on = 0; for (const p of P){ const q = at(p); if ((q[2] >= 0) == f) on++ ? g.lineTo(q[0], q[1]) : g.moveTo(q[0], q[1]); else on = 0; } g.stroke(); } g.globalAlpha = 1; };
  LOOPS.forEach(([i, P]) => line(P, AX[i], i === 1 ? 1.8 : 1)); ['handle', 'middle', 'flat'].forEach((n, i) => { const p = [0, 0, 0]; p[i] = 1; const q = at(p); disc(g, q, 4, AX[i]); text(g, n, x0 + (q[0] - x0) * 1.12 + (q[0] < x0 ? -4 : 4), y0 + (q[1] - y0) * 1.14 + 4, 12.5, AX[i], q[0] < x0 ? 'right' : 'left', '600'); });
  line(hist.slice(-600).map(h => onS(h.slice(1))), '--ink', 2.4); const q = at(onS(v)); disc(g, q, 6, '--ink', q[2] >= 0 ? 1 : .4); }
// the real points of Y² = X (X − A)(X + B), scaled by the larger of |A|, |B|
function frey(g, x0, y0, w, h){ const [A, B] = legs(v), s = Math.max(Math.abs(A), Math.abs(B)), al = A / s, be = -B / s, lo = Math.min(al, be), hi = Math.max(al, be), xm = 1.5, X = x => x0 + 16 + (w - 26) * (x + .1) / (xm + .1), Y = y => y0 + h / 2 - (h / 2 - 20) * y / .9, f = x => Math.sqrt(Math.max(0, x * (x - al) * (x - be)));
  seg(g, [x0 + 4, Y(0)], [x0 + w - 4, Y(0)], '--line', 1); g.save(); g.beginPath(); g.rect(x0, y0 + 20, w, h - 24); g.clip(); g.strokeStyle = css('--accent'); g.lineWidth = 2.4; const cur = (a, b, close) => { const P = [...Array(121).keys()].map(i => a + (b - a) * (1 - Math.cos(Math.PI * i / 120)) / 2); g.beginPath(); P.slice().reverse().forEach((x, i) => i ? g.lineTo(X(x), Y(f(x))) : g.moveTo(X(x), Y(f(x)))); P.forEach(x => g.lineTo(X(x), Y(-f(x)))); if (close) g.closePath(); g.stroke(); };
  if (lo > 1e-6) cur(0, lo, 1); cur(hi, 2 * xm - hi, 0); if (lo < .004) disc(g, [X(0), Y(0)], 3, '--accent'); const [px, py] = point(v); disc(g, [X(px / s), Y(py / s ** 1.5)], 6, '--ink'); g.restore(); text(g, '0', X(0), Y(0) + 17, 12); text(g, 'A', X(al), Y(0) - 8, 12); text(g, '−B', X(be) + 4, Y(0) + 17, 12); res = Math.max(res, Math.abs(py * py / (px * (px - A) * (px + B)) - 1) * (Math.abs(py) > 1e-3 * s ** 1.5 ? 1 : 0)); }
function strip(g, x0, y0, w, h){ const T = 24, t0 = Math.max(0, t - T), X = s => x0 + w * (s - t0) / T, top = 1.05 * Math.sqrt(E0), Y = y => y0 + h / 2 - y / top * h / 2; seg(g, [x0, Y(0)], [x0 + w, Y(0)], '--line', 1); for (const i of [0, 2, 1]){ g.strokeStyle = css(AX[i]); g.lineWidth = i === 1 ? 2.4 : 1.5; g.beginPath(); let on = 0; for (const q of hist) if (q[0] >= t0) on++ ? g.lineTo(X(q[0]), Y(q[i + 1])) : g.moveTo(X(q[0]), Y(q[i + 1])); g.stroke(); } }
const RK = canvas('rk', W => W >= 700 ? Math.min(460, W * .36 + 110) : 930, (g, W, H) => { if (!v) return; if (W >= 700){ const h = H - 112; text(g, 'in space', W * .19, 14, 12.5, '--ink'); text(g, 'the spin, on the sphere of one energy', W * .53, 14, 12.5, '--ink'); text(g, 'on its Frey curve', W * .85, 14, 12.5, '--ink'); racket(g, W * .19, h * .54 + 6, Math.min(h * .38, W * .15)); sphere(g, W * .53, h * .54 + 6, Math.min(h * .41, W * .145)); frey(g, W * .71, 8, W * .28, h); strip(g, 10, H - 98, W - 20, 90); }
  else { text(g, 'in space', W / 2, 14, 12.5, '--ink'); racket(g, W / 2, 145, 108); text(g, 'the spin, on the sphere of one energy', W / 2, 290, 12.5, '--ink'); sphere(g, W / 2, 425, 112); text(g, 'on its Frey curve', W / 2, 572, 12.5, '--ink'); frey(g, 8, 570, W - 16, 230); strip(g, 8, 820, W - 16, 100); } });
function say1(){ const [A, B, C] = legs(v), s = Math.max(Math.abs(A), Math.abs(B)), e = en(v), m = mo(v), names = ['handle', 'middle axis', 'flat axis'], r = [[0, 1, 2], [1, 0, 2], [2, 0, 1]].map(([i, j, k]) => -(M[i] - M[j]) * (M[i] - M[k]) / (M[j] * M[k])), gap = flips.length > 1 ? flips.slice(1).map((x, i) => x - flips[i]) : [];
  $('f1s').textContent = `Spun about the ${names[axis]}: λ/w² = ${r[axis] > 0 ? '+' : ''}${num(r[axis], 3)}. A : B : C = ${num(A / s, 5)} : ${num(B / s, 5)} : ${num(C / s, 5)}. E = ${e.toFixed(9)}, M = ${m.toFixed(9)}.` + (axis === 1 ? (gap.length ? ` Turned over ${flips.length} times, every ${gap[gap.length - 1].toFixed(3)} units of time.` : ' ') : ' It does not turn over.'); Object.assign(RK.c.dataset, { e, m, flips: flips.length, spread: gap.length ? Math.max(...gap) - Math.min(...gap) : '', res, sum: (A + B - C) / s }); }
let last = 0, seen = false, n1 = 0; new IntersectionObserver(e => { seen = e[0].isIntersecting; }).observe($('rk'));
const run = s => { while (s > 1e-9){ const h = Math.min(.004, s); step(h); s -= h; } hist.push([t, ...v]); if (hist.length > 2400) hist.shift(); };
const settle = () => { for (let i = 0; i < 1100; i++) run(.02); say1(); RK.go(); };   // the picture opens after 22 units of time
(function frame(now){ const dt = Math.min(.05, ((now || 0) - last) / 1000); last = now || 0; if (running && seen && v){ run(dt * 1.15); RK.go(); if (++n1 % 12 === 0) say1(); } requestAnimationFrame(frame); })();
document.querySelectorAll('[data-ax]').forEach(b => b.onclick = () => { axis = +b.dataset.ax; start(); settle(); }); $('nud').oninput = () => { start(); settle(); }; $('play').onclick = () => { running = !running; $('play').textContent = running ? 'Pause' : 'Play'; }; if (still) $('play').textContent = 'Play'; start(); settle();

// ---------- Figure 2: `frobSign` ℓ + 1 − #E(𝔽_ℓ), the node counted, for the steady spin 1 about each axis, by counting; `reading`, `modulus` as in Primes.lean ----------
const prime = n => { if (n < 2) return false; for (let d = 2; d * d <= n; d++) if (n % d === 0) return false; return true; }, rd = (m, p, q) => -((m - p) * (m - q)) * (p * q);
function sign(l, [a, b, c], i){ const w = [0, 0, 0]; w[i] = 1; const e = a * w[0] + b * w[1] + c * w[2], q = a * a * w[0] + b * b * w[1] + c * c * w[2], k = a * b * c * e * e, md = x => ((x % l) + l) % l, A = md(k * (b - a) * (e * c - q)), B = md(k * (c - b) * (e * a - q)), sq = new Uint8Array(l); for (let y = 0; y < l; y++) sq[y * y % l] = y ? 2 : 1; let n = 1; for (let x = 0; x < l; x++) n += sq[md(md(x * md(x - A)) * md(x + B))]; return l + 1 - n; }
function frob(){ const m = $('mom').value.split(',').map(Number), [a, b, c] = m, N = Math.abs(rd(a, b, c) * rd(b, a, c) * rd(c, a, b)), F = 4 * N, sm = [], big = []; for (let l = 5; sm.length < 12; l += 2) if (prime(l) && N % l) sm.push(l); for (let l = F - 1; big.length < 5; l += F) if (prime(l)) big.push(l);
  const S = l => [0, 1, 2].map(i => sign(l, m, i)), Q = [...sm, ...big].map(S), cell = (q, r, k) => `<td style="color:var(${AX[r]});font-weight:600${k ? ';background:var(--soft)' : ''}">${q > 0 ? '+1' : '−1'}</td>`, row = ['handle', 'middle', 'flat'].map((n, r) => `<tr><td style="color:var(${AX[r]});font-weight:600">${n}</td>${Q.map((q, i) => cell(q[r], r, i >= 12)).join('')}</tr>`).join('');
  $('fro').innerHTML = `<table class="row sg"><thead><tr><th>ℓ</th>${[...sm, ...big].map((l, i) => `<th${i >= 12 ? ' style="background:var(--soft);color:var(--ink)"' : ''}>${l}</th>`).join('')}</tr></thead><tbody>${row}</tbody></table>`;
  const ok = Q.slice(12).every(q => q.join() === '-1,1,-1'), also = sm.filter((l, i) => Q[i].join() === '-1,1,-1'); $('f2s').textContent = `|N| = ${N}. At the ${big.length} shaded primes, all −1 modulo ${F}, the signs are ${ok ? '−1, +1, −1, as Theorem 3 says' : 'not those of Theorem 3: the page has a mistake'}. Among the first ${sm.length} primes the same pattern occurs at ${also.length ? also.join(', ') : 'none'}.`; $('f2s').dataset.ok = ok; }
$('mom').onchange = frob; frob();

// ---------- Figure 4: `euc` (P, Q) ↦ (P − Q, Q) or (Q, P − Q); squares of side Q_n in the rectangle P₀ × Q₀; rates 2 P_n Q_n ----------
const PHI = (1 + Math.sqrt(5)) / 2; let RW;
function row(P, Q, g){ const S = []; let p = P, q = Q, x = 0, y = 0, w = P, h = Q, era = 0, la = null; while (q > 1e-9 * P && S.length < (g ? 14 : 400)){ const a = Math.min(w, h); if (la !== null && Math.abs(a - la) > 1e-9 * P) era++; la = a; S.push({ x, y, a, p, q, era }); if (w >= h){ x += a; w -= a; } else { y += a; h -= a; } [p, q] = 2 * q <= p ? [p - q, q] : [q, p - q]; } RW = { P, Q, S, g }; }
const EC = canvas('ec', W => W >= 640 ? 260 : 400, (g, W, H) => { if (!RW) return; const wide = W >= 640, bw = wide ? W * .56 : W - 8, bh = wide ? H - 34 : 200, k = Math.min(bw / RW.P, bh / RW.Q), x0 = 4, y0 = 26, f = z => Number.isInteger(z) ? String(z) : z.toFixed(3); text(g, `${RW.g ? 'φ × 1' : RW.P + ' × ' + RW.Q}`, x0, 14, 12.5, '--ink', 'left');
  RW.S.forEach(s => { const c = AX[s.era % 3], d = s.a * k; g.globalAlpha = .28; g.fillStyle = css(c); g.fillRect(x0 + s.x * k, y0 + s.y * k, d, d); g.globalAlpha = 1; g.strokeStyle = css(c); g.lineWidth = 1; g.strokeRect(x0 + s.x * k + .5, y0 + s.y * k + .5, Math.max(.5, d - 1), Math.max(.5, d - 1)); if (d > 24) text(g, f(s.a), x0 + (s.x + s.a / 2) * k, y0 + (s.y + s.a / 2) * k + 4, Math.min(14, d / 2.6), '--ink'); });
  const X0 = wide ? W * .6 : 4, Y0 = wide ? 26 : 262, w = W - X0 - 8, h = wide ? H - 50 : 110, L = RW.S.map(s => Math.log10(2 * s.p * s.q)), hi = Math.max(...L), lo = Math.min(...L, hi - 1) - .15, b = w / L.length; text(g, 'growth rate 2PQ of each bounce', X0, Y0 - 12, 12.5, '--ink', 'left'); L.forEach((l, i) => { g.fillStyle = css(AX[RW.S[i].era % 3]); g.globalAlpha = .7; const e = h * (l - lo) / (hi - lo); g.fillRect(X0 + i * b + 1, Y0 + h - e, Math.max(1, b - 2), e); g.globalAlpha = 1; }); text(g, 'first', X0, Y0 + h + 15, 12, '--muted', 'left'); text(g, 'last', X0 + w, Y0 + h + 15, 12, '--muted', 'right'); });
function pickRow(b){ document.querySelectorAll('[data-pq]').forEach(x => x.setAttribute('aria-pressed', x === b)); const gold = b.dataset.pq === 'g', [P, Q] = gold ? [PHI, 1] : b.dataset.pq.split(',').map(Number); row(P, Q, gold); const S = RW.S, sum = S.reduce((a, s) => a + s.q ** 2, 0), era = S[S.length - 1].era + 1, z = S[S.length - 1];
  $('f3s').textContent = gold ? `P/Q = φ: the row never ends, and each rate is ${(S[1].p * S[1].q / (S[0].p * S[0].q)).toFixed(6)} = φ⁻² times the one before. After ${S.length} bounces the squares cover ${(100 * sum / (P * Q)).toFixed(5)}% of the rectangle.` : `${S.length} bounces in ${era} eras. The squares add up to ${sum} = ${P} × ${Q}. The last bounce has P = Q = ${z.q}.`; Object.assign(EC.c.dataset, { sum, pq: P * Q, same: S.every(s => Math.abs(s.a - s.q) < 1e-9 * P) }); EC.go(); }
document.querySelectorAll('[data-pq]').forEach(b => b.onclick = () => pickRow(b)); pickRow(document.querySelector('[data-pq]'));

// ---------- Figure 3: 6 y² = x (x − 130)(x − 152), the curve of (1, 8, 2) scaled by 6·141², P = (128, 32); x² = (130 − X)/2, y² = X/2, z² = (152 − X)/6 (`ptX`, `rational_spins`), exact ----------
const gcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; }, Q_ = (a, b = 1n) => { if (b < 0n){ a = -a; b = -b; } const g = gcd(a, b) || 1n; return [a / g, b / g]; }, qa = (p, q, s = 1n) => Q_(p[0] * q[1] + s * q[0] * p[1], p[1] * q[1]), qm = (p, q) => Q_(p[0] * q[0], p[1] * q[1]), qd = (p, q) => Q_(p[0] * q[1], p[1] * q[0]), I_ = v => [BigInt(v), 1n];
const plus = (P, Q) => { const same = P[0][0] === Q[0][0] && P[0][1] === Q[0][1], l = same ? qd(qa(qa(qm(I_(3), qm(P[0], P[0])), qm(I_(-564), P[0])), I_(19760)), qm(I_(12), P[1])) : qd(qa(P[1], Q[1], -1n), qa(P[0], Q[0], -1n)), x = qa(qa(qa(qm(I_(6), qm(l, l)), I_(282)), P[0], -1n), Q[0], -1n); return [x, qa(qm(l, qa(P[0], x, -1n)), P[1], -1n)]; };
const isq = v => { if (v < 2n) return v; let x = 1n << BigInt((v.toString(2).length + 1) >> 1); for (;;){ const y = (x + v / x) >> 1n; if (y >= x) return x; x = y; } }, rt = f => { const a = isq(f[0]), b = isq(f[1]); return a * a === f[0] && b * b === f[1] ? [a, b] : null; }, lcm = (a, b) => a / gcd(a, b) * b, flt = ([a, b]) => { const c = Math.max(0, b.toString().length - 17, a.toString().length - 17), t = 10n ** BigInt(c); return Number(a / t) / Number(b / t); };
const spinOf = P => { const X = P[0], r = [rt(Q_(130n * X[1] - X[0], 2n * X[1])), rt(Q_(X[0], 2n * X[1])), rt(Q_(152n * X[1] - X[0], 6n * X[1]))]; if (r.includes(null)) return null; const d = r.reduce((a, q) => lcm(a, q[1]), 1n), n = r.map(q => q[0] * d / q[1]); return { n, d, v: n.map(a => flt([a, d])), ok: n[0] ** 2n + 2n * n[1] ** 2n + 3n * n[2] ** 2n === 141n * d * d && n[0] ** 2n + 4n * n[1] ** 2n + 9n * n[2] ** 2n === 293n * d * d }; };
const P1 = [I_(128), I_(32)], P2 = plus(P1, P1), ORB = (() => { let w = [1, 8, 2]; const O = [w]; for (let i = 0; i < 9000; i++){ w = rk4(euler, w, .0005); O.push(w); } return O; })(); let cur = P1, got = [];
const near = v => { let b = 1e9; for (let i = 1; i < ORB.length; i++){ const p = ORB[i - 1], q = ORB[i], d = q.map((x, k) => x - p[k]), L = d.reduce((s, x) => s + x * x, 0), t = Math.max(0, Math.min(1, d.reduce((s, x, k) => s + x * (v[k] - p[k]), 0) / L)); b = Math.min(b, Math.hypot(...v.map((x, k) => x - p[k] - t * d[k]))); } return b; };
const FR = canvas('fr', () => 300, (g, W, H) => { const r = H / 2 - 24, x0 = W / 2, y0 = H / 2, at = (x, y) => [x0 + r * x / Math.sqrt(65), y0 - r * y / Math.sqrt(65)]; seg(g, [x0 - r - 12, y0], [x0 + r + 12, y0], '--line', 1); seg(g, [x0, y0 - r - 12], [x0, y0 + r + 12], '--line', 1); g.strokeStyle = css('--s1'); g.lineWidth = 2; g.beginPath(); ORB.forEach((w, i) => { if (i % 10) return; const q = at(w[0], w[1]); i ? g.lineTo(...q) : g.moveTo(...q); }); g.stroke(); got.forEach((s, i) => { for (const a of [1, -1]) for (const b of [1, -1]) disc(g, at(a * s.v[0], b * s.v[1]), i === got.length - 1 ? 6 : 4, i === got.length - 1 ? '--s2' : '--s3'); }); text(g, 'x', x0 + r + 20, y0 + 4, 12.5, '--ink'); text(g, 'y', x0 + 10, y0 - r - 8, 12.5, '--ink', 'left'); });
function frac(){ const s = spinOf(cur); if (s) got.push(s); cur = plus(cur, P2); const z = got[got.length - 1]; $('fl').innerHTML = got.map((q, i) => `<div>${i ? 2 * i + 1 : ''}P: (${q.n.join(', ')})${q.d > 1n ? ' / ' + q.d : ''}</div>`).reverse().join(''); const d = near(z.v); $('f5s').textContent = `E = 141 and M = 293 ${got.every(q => q.ok) ? 'hold exactly' : 'FAIL'} for ${got.length === 1 ? 'the starting spin' : 'all ' + got.length + ' spins'}. ${z.d > 1n ? `The denominator of the latest has ${z.d.toString().length} digits. ` : ''}The motion from (1, 8, 2), integrated in the page, passes within ${d.toExponential(0)} of it.`; $('fn').disabled = got.length >= 9; Object.assign(FR.c.dataset, { ok: got.every(q => q.ok), n: got.length, far: d, dig: got.map(q => q.d.toString().length).join() }); FR.go(); }
$('fn').onclick = frac; $('f0').onclick = () => { cur = P1; got = []; frac(); }; frac(); frac();

// ---------- Figure 5: `Gyrostat` with p, q, r = 1, 1/3, 1/2, |L| = 1, rotor h = μ (p − r) s ----------
const KP = 1, KQ = 1 / 3, KR = 1 / 2, L0 = (() => { const d = Math.PI / 90; return [Math.sin(d) * .8, Math.sin(d) * .6, Math.cos(d)]; })(), gyro = h => ([a, b, c]) => [(KR - KQ) * b * c + h * b, (KP - KR) * c * a - h * a, (KQ - KP) * a * b];
const traj = (mu, T, h) => { const f = gyro(mu * (KP - KR)), P = [L0]; let q = L0; for (let i = 0; i < T / h; i++){ q = rk4(f, q, h); P.push(q); } return P; };
const low = mu => Math.min(...traj(mu, 160, .05).map(q => q[2])), bound = mu => { const k = mu * (KP - KR), V2 = (KR + k - KP) * L0[0] ** 2 + (KR + k - KQ) * L0[1] ** 2 + k * (L0[2] - 1) ** 2; return 1 - Math.sqrt(V2 / k); }, SC = [...Array(101).keys()].map(i => [i / 50, low(i / 50)]); let TR = [], mu = .9;
const GY = canvas('gy', W => W >= 640 ? 250 : 440, (g, W, H) => { if (!TR.length) return; const wide = W >= 640, B = wide ? [[0, 0, W * .56, H], [W * .6, 0, W * .4, H]] : [[0, 0, W, 210], [0, 226, W, 214]]; B.forEach(([x0, y0, w, h], k) => { const Y = z => y0 + 24 + (h - 50) * (1 - z) / 2, X = k ? m => x0 + 30 + (w - 42) * m / 2 : i => x0 + 30 + (w - 42) * i / (TR.length - 1); [1, 0, -1].forEach(z => { seg(g, [x0 + 30, Y(z)], [x0 + w - 12, Y(z)], '--line', 1); text(g, num(z, 0), x0 + 24, Y(z) + 4, 12, '--muted', 'right'); });
  const path = (P, c, wd, d) => { g.strokeStyle = css(c); g.lineWidth = wd; if (d) g.setLineDash(d); g.beginPath(); P.forEach(([a, b], i) => i ? g.lineTo(X(a), Y(b)) : g.moveTo(X(a), Y(b))); g.stroke(); g.setLineDash([]); };
  if (!k){ text(g, 'L₃/|L| against time', x0 + 30, y0 + 13, 12.5, '--ink', 'left'); path(TR.map((q, i) => [i, q[2]]), '--s2', 2); } else { text(g, 'lowest L₃/|L| against λs′/((p − r)s)', x0 + 30, y0 + 13, 12.5, '--ink', 'left'); seg(g, [X(1), Y(1)], [X(1), Y(-1)], '--muted', 1.2, [3, 4]); path(SC.filter(q => q[0] > 1.005).map(q => [q[0], bound(q[0])]), '--s3', 2, [6, 4]); path(SC, '--s1', 2); disc(g, [X(mu), Y(low(mu))], 5, '--s2'); [0, 1, 2].forEach(m => text(g, m, X(m), y0 + h - 8, 12)); } }); });
function gs(){ mu = +$('gs').value; TR = traj(mu, 60, .05); const l = low(mu), w = TR[TR.length - 1], h = mu * (KP - KR), e = q => (KP * q[0] ** 2 + KQ * q[1] ** 2 + KR * q[2] ** 2) / 2 + h * q[2]; $('f4s').textContent = `Partner at ${mu.toFixed(2)} times the threshold: the lowest value of L₃/|L| is ${num(l, 5)}. ` + (mu > 1 ? `The bound of Theorem 6(b) is ${num(bound(mu), 5)}.` : mu === 1 ? 'This is the threshold itself.' : l < 0 ? 'The body turns over.' : 'The body leaves the axis by a large angle and comes back.'); Object.assign(GY.c.dataset, { l, b: mu > 1 ? bound(mu) : '', drift: Math.abs(e(w) - e(L0)) + Math.abs(Math.hypot(...w) - 1), all: SC.filter(q => q[0] > 1.005).every(q => q[1] >= bound(q[0]) - 1e-9) }); GY.go(); }
$('gs').oninput = gs; gs();
const again = () => ALL.forEach(o => o.go()); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', again); new MutationObserver(again).observe(document.documentElement, {attributes: true, attributeFilter: ['data-theme']});
})();
'''

if __name__ == '__main__':
    main()
