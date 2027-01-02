#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""scripts/chapter7view.py — write dag/viewer/chapter7.html: thesis chapter 7, the mass spectrum: the theorems about the isogeny networks that the chapter uses, and apart from them what it reads into them and what an agreement with a measured mass is worth.

The page, in the order of its sections: the question; seven theorems with their hypotheses: the lowest value of 1 − at + qt² (`depth_eq_sin_sq`, `inside_never_condenses`, `photon_condenses`); the golden pair at 2, 3, 5, 7 (`golden_values`, `golden_shares`, `golden_never_condenses`); what the steps at 2 and 3 agree on (`photon_closed`, `kernel_is_photon`);
det(1 − B − B²) at other primes (`golden_det`, `golden_remainders`, `lepton_dets`, `remainder_norms`); three colours with only paths between two of them (`colour_proper`, `red_green_dynkin`, `red_blue_dynkin`, `green_blue_dynkin`, `pair_edges`, `golden_support`, `golden_path_eigen`); the golden ladder of Kohnen's form (`hecke_3`, `plus_space`, `inert_zero`, `norms_below_200`, `c571`);
the counts (`walk_counts`, `orbit_b_values`, `proton_backbone`, `digits_forced`) (`RH.ThesisCh7`, Vendor/Whole/Dec30/ThesisCh7 and Vendor/Whole/Dec31/ThesisCh7). Then the chapter's reading with what an agreement is worth (`proton_constraints`), what the theorems give, the proofs, the scope.
Five figures are computed in the page; the eigenvalues at eight primes and the determinants come from scripts/ssnetworks.py and are checked against the Lean, the colours and the table c(n) are read from the Lean files. The chapter is docs/thesis_ch7_mass_spectrum_september_2026-09-25.md; the catalogue, section by section, is thesis7.html.
Theorems are read from the Lean files on every run, with their axioms (dag/viewer/chapter7.axioms.out, which `--axioms` rewrites, one Lean process under scripts/memguard.sh). No library, no network. Run from the repo root with /usr/bin/python3."""
import html, math, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
sys.path.insert(0, P('scripts'))
import racketview as RV, receiptlib as RL, viewer_nav, jl167view as J, ssnetworks as SS

OUT, AXF = P('dag', 'viewer', 'chapter7.html'), P('dag', 'viewer', 'chapter7.axioms.out')
CITED = [('Dec30/ThesisCh7/PairInterference', ['depth_eq_sin_sq', 'inside_never_condenses', 'photon_condenses', 'golden_never_condenses']), ('Dec30/ThesisCh7/GoldenAngles', ['golden_values', 'golden_shares']),
         ('Dec31/ThesisCh7/Spectral', ['photon_closed', 'kernel_is_photon', 'golden_remainders', 'remainder_norms']), ('Dec31/ThesisCh7/GoldenDet', ['golden_det', 'lepton_dets']),
         ('Dec30/ThesisCh7/QuarkDynkin', ['colour_proper', 'red_green_dynkin', 'red_blue_dynkin', 'green_blue_dynkin', 'pair_edges', 'golden_support', 'golden_path_eigen']),
         ('Dec31/ThesisCh7/Kohnen', ['hecke_3', 'plus_space', 'inert_zero', 'norms_below_200', 'c571']), ('Dec31/ThesisCh7/Backbones', ['walk_counts', 'orbit_b_values', 'proton_backbone']), ('Dec31/ThesisCh7/Digits', ['digits_forced', 'proton_constraints'])]
LEVELS = {167: 0, 197: -319, 263: 142351, 349: 7684864, 191: 0, 223: None, 269: None, 337: None}


def tones(q):
    """The tones of the step at 2 at level q, and det(1 − B − B²) from the characteristic polynomial, exactly."""
    _, _, B, w, _ = SS.network(q)
    n = len(B)
    for u in (w, [1 / x for x in w]):                                                  # the weights balance the steps one way or the other
        A = [[math.sqrt(u[k] / u[i]) * B[i][k] for k in range(n)] for i in range(n)]
        if max(abs(A[i][k] - A[k][i]) for i in range(n) for k in range(n)) < 1e-9:
            break
    else:
        sys.exit(f'chapter7: the network at {q} is not balanced')
    for _ in range(60):
        for p in range(n):
            for r in range(p + 1, n):
                if abs(A[p][r]) < 1e-15:
                    continue
                h = (A[r][r] - A[p][p]) / (2 * A[p][r])
                t = (1 if h >= 0 else -1) / (abs(h) + math.sqrt(1 + h * h))
                c = 1 / math.sqrt(1 + t * t)
                z = t * c
                for k in range(n):
                    a, b = A[k][p], A[k][r]
                    A[k][p], A[k][r] = c * a - z * b, z * a + c * b
                for k in range(n):
                    a, b = A[p][k], A[r][k]
                    A[p][k], A[r][k] = c * a - z * b, z * a + c * b
    co, M = [1], [[int(i == j) for j in range(n)] for i in range(n)]                  # Faddeev–LeVerrier, in whole numbers
    for k in range(1, n + 1):
        X = [[sum(B[i][l] * M[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        co.append(-sum(X[i][i] for i in range(n)) // k)
        M = [[X[i][j] + (co[-1] if i == j else 0) for j in range(n)] for i in range(n)]
    r = s = 0
    for c in co:                                                                       # the remainder rX + s modulo X² + X − 1
        r, s = s - r, r + c
    d = (-1) ** n * (s * s - r * s - r * r)
    if LEVELS[q] is not None and d != LEVELS[q]:
        sys.exit(f'chapter7: at {q} the determinant is {d}, and the Lean has {LEVELS[q]}')
    return [round(A[i][i], 9) for i in range(n)], d


def lean_data():
    """The colours of the fifteen curves from QuarkDynkin.lean, and Kohnen's coefficients c(n) = A + Bφ, n < 200, from Kohnen.lean."""
    t = open(P('Vendor/Whole/Dec30/ThesisCh7/QuarkDynkin.lean'), encoding='utf-8').read()
    col = [int(x) for x in re.search(r'def colour : .*? := !\[([\d, ]+)\]', t).group(1).split(',')]
    k = open(P('Vendor/Whole/Dec31/ThesisCh7/Kohnen.lean'), encoding='utf-8').read()
    k = k[k.index('def kTab'):k.index('/-- The coefficient')]
    K = [[int(x) for x in m] for m in re.findall(r'\((\d+), (-?\d+), (-?\d+)\)', k)]
    if len(col) != 15 or K[0] != [15, 0, -1] or K[-1][0] != 1000:
        sys.exit('chapter7: the Lean files do not give fifteen colours and the table of coefficients')
    return col, [e for e in K if e[0] < 200]


def by_file(body):
    """`[[Folder/File|name]]` becomes a link to Vendor/Whole/Folder/File.lean, after a check that the file declares that name."""
    def link(m):
        f, n = m.group(1), m.group(2)
        with open(P('Vendor/Whole/' + f + '.lean'), encoding='utf-8') as h:
            if not re.search(r'(?m)^(?:theorem|lemma|def|abbrev|structure)\s+' + re.escape(n) + r'\b', h.read()):
                sys.exit(f'chapter7: Vendor/Whole/{f}.lean has no declaration {n}')
        return f'<a class="mono" href="../../Vendor/Whole/{f}.lean">{html.escape(n)}</a>'
    return re.sub(r'\[\[([\w/]+)\|(\w+)\]\]', link, body)


def main():
    T = RV.theorems('chapter7', 'Vendor/Whole/', CITED, AXF)
    N = J.network()[0]
    col, K = lean_data()
    lv = {q: tones(q) for q in LEVELS}
    blob = {'B': {str(q): N[q] for q in (2, 3, 5, 7)}, 'xy': J.layout(N[2]), 'col': col, 'K': K, 'L': {q: v[0] for q, v in lv.items()}, 'd': {q: v[1] for q, v in lv.items()}}
    footer = ('Generated by <span class="mono">scripts/chapter7view.py</span>; the theorems are read from the Lean files on every run, the axioms from <span class="mono">dag/viewer/chapter7.axioms.out</span>. '
              'The figures are computed in this page from the definitions in the Lean files; they illustrate the theorems and prove nothing.')
    out = RL.page('chapter7.html', 'What makes things heavy? (thesis chapter 7)', [('ask-s', 'The question'), ('thm-m', 'The theorems'), ('read-s', 'The reading'), ('use-s', 'What it gives'), ('proof-s', 'The proofs'), ('end-s', 'Scope'), ('thm-s', 'Lean')],
                  RV.fill('chapter7', RV.CSS + by_file(BODY), T), footer, blob, SCRIPT)
    with open(OUT, 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'chapter7: {len(T)} theorems named, all on the standard axioms; wrote dag/viewer/chapter7.html ({len(out) // 1024} KB)')
    viewer_nav.main()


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
.ctl input[type=range]{width:min(260px,44vw);accent-color:var(--s1)} .say{font-size:15px;line-height:1.5;min-height:2.6em} #read-s .chart{max-width:860px}</style>
<section id="ask-s">
  <h2>The question</h2>
  <p class="lead">Pick up a book. Nearly all of its weight is protons and neutrons. A proton weighs as much as 1836 electrons, a neutron a little more, and the light by which you see the book weighs nothing at all. Physics has measured these numbers with great care and then written them into its equations by hand, about twenty of them. Nobody knows why they are what they are. Chapter 7 of the thesis asks whether they can be read off the network of <a href="thesis4.html">chapter 4</a>.</p>
  <p class="big">The chapter has one idea: light is what closes, and mass is by how much a thing fails to close. The idea can be made exact in several ways, and each of them is a theorem about the matrices <span class="mono">B<sub>q</sub></span> that count the isogenies of prime degree <span class="mono">q</span> between the fifteen supersingular curves in characteristic 167. Those theorems come first on this page. None of them contains a mass. The chapter then lays them beside the measured weights and finds agreements. They come after the theorems, with an account of what each one is worth, because with enough numbers in hand one can hit any target.</p>
</section>

<section id="thm-m">
  <h2>The theorems</h2>
  <div class="thmbox" id="door-s" style="scroll-margin-top:64px">
    <p><b>Theorem 1 (how near a wave comes to cancelling).</b> Let <span class="mono">q &gt; 0</span>. To an eigenvalue <span class="mono">a</span> of <span class="mono">B<sub>q</sub></span> belongs the factor <span class="mono">1 − at + qt²</span>, which Euler’s product for the eigenvector contains at the prime <span class="mono">q</span>. If <span class="mono">a = 2√q cos θ</span>, its lowest value on the real line is <span class="mono">sin²θ</span>, and</p>
    <div class="eq">1 − sin<sup>2</sup><i>θ</i> = <i>a</i><sup>2</sup>/4<i>q</i></div>
    <p>({{depth_eq_sin_sq}}). So if <span class="mono">a² &lt; 4q</span> the factor is positive for every real <span class="mono">t</span> ({{inside_never_condenses}}). For the constant vector <span class="mono">a = q + 1</span>, the factor is <span class="mono">(1 − t)(1 − qt)</span>, and it vanishes at <span class="mono">1</span> and at <span class="mono">1/q</span> ({{photon_condenses}}). By Ramanujan’s bound every other eigenvector is of the first kind.</p>
  </div>
  <div class="thmbox" id="gold-s" style="scroll-margin-top:64px">
    <p><b>Theorem 2 (the golden pair at 2, 3, 5 and 7).</b> Let <span class="mono">μ² = μ + 1</span>, so that <span class="mono">μ</span> is <span class="mono">φ</span> or <span class="mono">−1/φ</span>. The network has an eigenvector on which the isogenies of degree 2, 3, 5 and 7 act by</p>
    <div class="eq">−<i>μ</i>,&nbsp;&nbsp; <i>μ</i> − 1,&nbsp;&nbsp; −1,&nbsp;&nbsp; −2 − <i>μ</i></div>
    <p>({{golden_values}}). At 3, 5 and 7 the shares <span class="mono">a²/4q</span> of Theorem 1 are <span class="mono">(μ − 1)²/12</span>, <span class="mono">1/20</span> and <span class="mono">5μ²/28</span> ({{golden_shares}}), and none of these factors has a real zero ({{golden_never_condenses}}).</p>
  </div>
  <div class="ctl" id="qs" role="group" aria-label="the degree"></div>
  <div class="chart"><canvas id="pf" role="img" aria-label="the factor of each of the fifteen eigenvectors against t, with its lowest point"></canvas><p class="say" id="f1s"></p></div>
  <p class="fcap"><b>Figure 1.</b> Theorems 1 and 2, computed in the page. The factor <span class="mono">1 − at + qt²</span> of each of the fifteen eigenvectors, with its lowest point: <span class="ax1">the constant vector</span>, which crosses zero; <span class="ax2">the golden pair</span>; the other twelve in grey. The height of each lowest point is <span class="mono">sin²θ</span>.</p>

  <div class="thmbox" id="turn-s" style="scroll-margin-top:64px">
    <p><b>Theorem 3 (what two kinds of step agree on).</b> If all rows of <span class="mono">B<sub>p</sub></span> have sum <span class="mono">p + 1</span> and all rows of <span class="mono">B<sub>q</sub></span> sum <span class="mono">q + 1</span>, then <span class="mono">(q − p) − (B<sub>q</sub> − B<sub>p</sub>)</span> sends the constant functions to 0 ({{photon_closed}}). At 167 with <span class="mono">p = 2</span> and <span class="mono">q = 3</span> it sends nothing else to 0 ({{kernel_is_photon}}).</p>
  </div>

  <div class="thmbox" id="left-s" style="scroll-margin-top:64px">
    <p><b>Theorem 4 (what is left over at other primes).</b> Let <span class="mono">B</span> be an integer matrix with <span class="mono">n</span> rows whose characteristic polynomial leaves the remainder <span class="mono">rX + s</span> on division by <span class="mono">X² + X − 1</span>. Then</p>
    <div class="eq">det(1 − <i>B</i> − <i>B</i><sup>2</sup>) = (−1)<sup><i>n</i></sup>(<i>s</i><sup>2</sup> − <i>rs</i> − <i>r</i><sup>2</sup>)</div>
    <p>({{golden_det}}). It is 0 exactly when the matrix has the golden eigenvalues <span class="mono">1/φ</span> and <span class="mono">−φ</span>. For the networks of 2-isogenies it is 0 at 167, and at 197, 263 and 349 it is</p>
    <div class="eq">−319,&nbsp;&nbsp; 142 351,&nbsp;&nbsp; 7 684 864</div>
    <p>({{golden_remainders}}, {{lepton_dets}}). Each is divisible by 11, because the eigenvalue 3 that all these networks have contributes <span class="mono">3² + 3 − 1 = 11</span> ({{remainder_norms}}).</p>
  </div>
  <div class="ctl" id="pz" role="group" aria-label="the prime"></div>
  <div class="chart"><canvas id="lo" role="img" aria-label="the eigenvalues at the chosen prime with the value of x squared plus x minus 1 at each, and the product for eight primes"></canvas><p class="say" id="f2s"></p></div>
  <p class="fcap"><b>Figure 2.</b> Theorem 4. Above: the eigenvalues at the chosen prime, each raised to <span class="mono">λ² + λ − 1</span>; an eigenvalue on the axis would be <span class="ax2">golden</span>. Below: the size of the product for eight primes, on a logarithmic scale. <span class="ax1">Blue</span>: the three that the chapter gives to the electron, the muon and the tau.</p>

  <div class="thmbox" id="trip-s" style="scroll-margin-top:64px">
    <p><b>Theorem 5 (three colours, and only paths between two of them).</b> Set the curves 0, 11 and 12 aside. The other twelve are divided into three sets of four, red, green and blue, so that no 2-isogeny joins two different curves of one set ({{colour_proper}}). Keep two colours and the edges between them. What remains is a union of disjoint paths, with these numbers of points:</p>
    <div class="scrollx"><table class="tf"><tr><th>colours</th><th>paths</th><th>largest eigenvalue</th><th></th></tr>
      <tr><td>red and green</td><td>6, 2</td><td>2 cos(π/7) = 1.802</td><td>{{red_green_dynkin}}</td></tr>
      <tr><td>red and blue</td><td>4, 3, 1</td><td>2 cos(π/5) = φ = 1.618</td><td>{{red_blue_dynkin}}</td></tr>
      <tr><td>green and blue</td><td>3, 3, 2</td><td>2 cos(π/4) = √2 = 1.414</td><td>{{green_blue_dynkin}}</td></tr></table></div>
    <p>({{pair_edges}}). The golden pair of Theorem 2 lives on the path of four points between red and blue: it is zero at all other curves, and it changes sign when the path is reversed ({{golden_support}}, {{golden_path_eigen}}).</p>
  </div>
  <div class="ctl" role="group" aria-label="two colours"><button id="c01">red and green</button><button id="c02">red and blue</button><button id="c12">green and blue</button><button id="c3">all three</button></div>
  <div class="chart"><canvas id="cg" role="img" aria-label="the network with its three colours and the paths between two of them"></canvas><p class="say" id="f3s"></p></div>
  <p class="fcap"><b>Figure 3.</b> Theorem 5. Left: the network, with the edges between the chosen colours. Right: the same edges drawn out as paths. The eigenvalues in the text are computed from the matrix.</p>

  <div class="thmbox" id="lad-s" style="scroll-margin-top:64px">
    <p><b>Theorem 6 (a golden ladder).</b> The golden pair has a partner, a modular form of weight 3/2 in the space of Kohnen, with coefficients <span class="mono">c(n)</span> in <span class="mono">ℤ[φ]</span>. On its table for <span class="mono">n ≤ 1000</span> the following hold. It obeys the same eigenvalues as the golden pair: <span class="mono">c(9n) + (−n/3) c(n) + 3c(n/9) = a₃c(n)</span>, and likewise at 5, 7, 11 and 13 ({{hecke_3}}). <span class="mono">c(n) = 0</span> if <span class="mono">n ≡ 1, 2 mod 4</span> ({{plus_space}}) and if <span class="mono">−n</span> is not a square modulo 167 ({{inert_zero}}). For <span class="mono">n &lt; 200</span> every other coefficient is a power of <span class="mono">φ</span>, or 2 or <span class="mono">√5</span> times one, up to sign ({{norms_below_200}}). The pattern ends: <span class="mono">c(571) = −3</span> ({{c571}}).</p>
  </div>
  <div class="chart"><canvas id="kh" role="img" aria-label="the coefficients c(n) for n below 200, on a scale of powers of the golden ratio"></canvas><p class="say" id="f4s"></p></div>
  <p class="fcap"><b>Figure 4.</b> Theorem 6, from the table in the Lean file. Each point is a coefficient; its height is its size in steps of <span class="mono">φ</span>. <span class="ax2">Orange</span>: powers of <span class="mono">φ</span>. <span class="ax3">Green</span>: the four others. The marks on the axis are the coefficients that vanish although neither rule requires it. Move over the figure to read a value.</p>

  <div class="thmbox" id="walk-s" style="scroll-margin-top:64px">
    <p><b>Theorem 7 (the counts).</b> The numbers of closed walks of one to four steps in the network at 167 are 4, 50, 34 and 278, and <span class="mono">Tr T₆₄ = 144</span> ({{walk_counts}}). Let <span class="mono">Q</span> be the factor of degree 12 of the characteristic polynomial. Then <span class="mono">Q′(1) = 54 = 4 + 50</span> ({{orbit_b_values}}), and</p>
    <div class="eq">34 · 54 = 1836</div>
    <p>({{proton_backbone}}). In the system of eight conditions of <a href="thesis6.html#dig-s">chapter 6</a> the eight values determine the eight digits ({{digits_forced}}).</p>
  </div>
</section>

<section id="read-s">
  <h2>The chapter’s reading</h2>
  <p class="big">None of what follows is a theorem. It is what the chapter proposes that the theorems mean.</p>
  <ul class="use">
    <li><b>Light is the constant vector,</b> the one pattern that closes in every sense above: its factor reaches zero, it is the same for every kind of step, and it contributes the same 11 everywhere. Mass is the failure of the others.</li>
    <li><b>The golden shares are ratios of quark masses.</b> Measured, from lattice calculations: up to down 0.465 ± 0.024, and <span class="mono">5φ²/28 = 0.4675</span>; down to strange about 1/19.95, and 1/20; charm to bottom 0.2184 ± 0.0004, and <span class="mono">φ²/12 = 0.2182</span>. All three agree within the errors. Which share goes with which pair was chosen after looking, and no rule is known that would choose it. Among 1062 other eigenvectors, searched in the same way, none gave three. The <a href="quarks.html">page on the quarks</a> has the rest.</li>
    <li><b>The leftovers of Theorem 4 are masses of leptons.</b> Electron, muon and tau get the primes 197, 263 and 349, and the leftovers stand in the right order. They have the order only: the muon weighs 207 electrons and its leftover is 446 times the electron’s. And the other primes have leftovers too. At 191 there is none, at 269 it is larger than at 263, and no particle goes with either.</li>
    <li><b>A quark is an edge between two colours,</b> and that is why none is seen alone: an edge inside one colour does not exist, and a walk that closes without going back on itself has to pass through all three. The theorem gives the paths; that the three sets are the colours of the strong force is the reading.</li>
    <li><b>The counts of Theorem 7 are the weights of the composite particles,</b> in electrons or in protons. Measured: proton 1836.15, neutron 1838.68, pion 273.13, and in protons Z 97.19 and Higgs 133.5. The chapter’s counts are <span class="mono">34 · 54 = 1836</span>, <span class="mono">1836 + 3</span>, <span class="mono">278 − 5</span>, <span class="mono">50 + 47</span> and <span class="mono">144 − 11</span>.</li>
  </ul>
  <h3 class="pf" id="luck-s" style="scroll-margin-top:64px">What an agreement is worth</h3>
  <p class="big">The last group is the one that impresses, and it can be tested. Take the counts 4, 50, 34, 278, 54 and 144 together with the small numbers 3, 5, 7, 11 and 47 that the chapter uses, and form every sum, difference and product of two. Small whole numbers are easy to reach in this way, and large ones are not.</p>
  <div class="ctl" role="group" aria-label="how many counts"><button id="l2">two counts</button><button id="l3">three counts</button></div>
  <div class="chart"><canvas id="lk" role="img" aria-label="the share of whole numbers near each size that two or three of the counts can make, with the five particles"></canvas><p class="say" id="f5s"></p></div>
  <p class="fcap"><b>Figure 5.</b> The share of the whole numbers near <span class="mono">N</span> that can be made from two, or from three, of the eleven counts, computed in the page; the window is a fifth of <span class="mono">N</span> on each side. The five particles are marked at the size of their weight.</p>
  <p class="big">So the pion, the Z and the Higgs carry little weight as evidence, and the proton some. The eight digits after the whole number carry none. Eight digits in base 240 can spell any number to nineteen places. The conditions of Theorem 7 determine the digits from eight values, but nothing in the network has been shown to fix those values: in the Lean they are computed from the digits ({{proton_constraints}}), and in the chapter they are written as expressions in the constants afterwards. What would change this is one rule, stated before the comparison, that says which count belongs to which particle.</p>
</section>

<section id="use-s">
  <h2>What it gives</h2>
  <ul class="use">
    <li><b>A reason for the golden ratio among the quarks’ edges.</b> The chapter found <span class="mono">φ</span> as a singular value of the block between red and blue and took it for a coupling. Theorem 5 says what it is: the largest eigenvalue of a path of four points. It is not a number that could be a little different.</li>
    <li><b>A connection with a classification.</b> By a theorem of Smith the connected graphs whose eigenvalues all stay below 2 are the Dynkin diagrams <span class="mono">A, D, E</span>, and paths are the diagrams of type <span class="mono">A</span>. Their squares <span class="mono">4cos²(π/n)</span> are the values below 4 that Jones found for the index of a subfactor. The colouring splits the network into such pieces, two colours at a time.</li>
    <li><b>A test for the golden pair.</b> Theorem 4 turns the question whether a network has the eigenvalue <span class="mono">1/φ</span> into the vanishing of one integer, which can be computed without finding any eigenvalue.</li>
    <li><b>Why one eigenvalue is different.</b> The zero of <span class="mono">1 − at + qt²</span> at <span class="mono">t = 1/q</span> is the pole that the zeta function has and no other <span class="mono">L</span>-function of this kind has. Theorem 1 puts a distance in the place of that alternative.</li>
    <li><b>A ladder with something on its rungs.</b> By the theorem of Gross, Kohnen and Zagier the number <span class="mono">c(n)</span> says which multiple of one fixed point the Heegner point of discriminant <span class="mono">−n</span> is, on the abelian surface that belongs to the golden pair. Below 200 the multiples are almost all powers of <span class="mono">φ</span>. Those are points on a surface. Nothing joins them to the ladder of powers of <span class="mono">φ</span> on which the chapter places the three leptons.</li>
  </ul>
</section>

<section id="proof-s">
  <h2>The proofs</h2>
  <ol class="steps">
    <li><b>Theorem 1.</b> Complete the square: <span class="mono">1 − at + qt² = (1 − a²/4q) + q(t − a/2q)²</span>.</li>
    <li><b>Theorem 2.</b> The two golden vectors are <span class="mono">e₄ − e₆</span> and <span class="mono">e₇ − e₈</span>. On them <span class="mono">B₃ = −1 − B₂</span>, <span class="mono">B₅ = −1</span> and <span class="mono">B₇ = B₂ − 2</span>, by evaluation. The form <span class="mono">5μ²</span> comes from <span class="mono">(2 + μ)² = 5μ²</span>.</li>
    <li><b>Theorem 3.</b> The first part is the row sums. For the second there is an explicit integer matrix <span class="mono">N</span> with <span class="mono">N(1 − (B₃ − B₂)) = 12(15 − J)</span>, where <span class="mono">J</span> has all entries 1; so a vector in the kernel equals its own mean.</li>
    <li><b>Theorem 4.</b> <span class="mono">B² + B − 1 = (B − 1/φ)(B + φ)</span>, so the determinant is the product of the characteristic polynomial’s values at <span class="mono">1/φ</span> and <span class="mono">−φ</span>. There it equals its remainder, and the product of the two values is the norm of <span class="mono">r/φ + s</span>.</li>
    <li><b>Theorem 5.</b> The blocks of the matrix are compared with <span class="mono">2 − C</span>, where <span class="mono">C</span> is the Cartan matrix of the path. The largest eigenvalue is recognised by a positive eigenvector, for example <span class="mono">(1, φ, φ, 1)</span> on four points; this is enough by the theorem of Perron and Frobenius, in the form proved for these diagrams in the project.</li>
    <li><b>Theorem 6.</b> The table was computed once with PARI and is part of the Lean file. The relations are checked on it, for every <span class="mono">n</span> in range.</li>
    <li><b>Theorem 7.</b> Traces of integer matrices, and the division of the characteristic polynomial by <span class="mono">(T − 3)(T² + T − 1)</span>. The determinant of the eight conditions is −768.</li>
  </ol>
</section>

<section id="end-s">
  <h2>Scope</h2>
  <ul class="use">
    <li><b>Proved in Lean:</b> Theorems 1 to 5 and 7, with no hypothesis, and Theorem 6 for the table of <span class="mono">n ≤ 1000</span>. That the table is that of a modular form is the computation’s and not proved. That <span class="mono">B₅</span> and <span class="mono">B₇</span> are the isogeny matrices is also taken from a computation; their row sums and that they commute with <span class="mono">B₂</span> are checked.</li>
    <li><b>Classical.</b> The local factor and Ramanujan’s bound; the eigenvalues of a path; Kohnen’s space and the theorem of Gross, Kohnen and Zagier.</li>
    <li><b>New here.</b> The remainders of Theorem 4; the colouring and its paths; the kernel in Theorem 3; the golden values as exact shares.</li>
    <li><b>Not proved.</b> Any mass. No theorem here has a measured number in its statement, and no derivation leads from one of them to a weight. The chapter’s lists of masses, mixing angles and magnetic moments are computations and identifications; section by section they are on <a href="thesis7.html">the page of the whole chapter</a>.</li>
    <li><b>Corrections.</b> The Lean corrects the printed chapter in several places. Among them: <span class="mono">c(67) = −φ²</span> and not <span class="mono">φ²</span> ([[Dec31/ThesisCh7/Kohnen|c67_correction]]); the matrix of the three colour planes has the eigenvalues 11, −4, −6 only with the loop at one curve included ([[Dec31/ThesisCh7/Spectral|printed_plane_matrix]]); <span class="mono">(7 + √13)/6</span> is not <span class="mono">√π</span> ([[Dec31/ThesisCh7/Golden|baryon_ratio_not_sqrt_pi]]).</li>
  </ul>
  <p class="big">Next: <a href="chapter8.html">chapter 8</a>, on the forces.</p>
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
// Thesis chapter 7 (scripts/chapter7view.py). 1 − at + qt² for the joint eigenvectors of B₂, B₃, B₅, B₇; λ² + λ − 1 at eight primes; the colour graph; Kohnen's c(n); sums and products of the counts.
const n = 15, N0 = [...Array(n).keys()], B2 = D.B[2], PHI = (1 + Math.sqrt(5)) / 2, lg = Math.log10, m = Array(n).fill(0); m[1] = 1; for (let go = true; go;){ go = false; for (const i of N0) for (const k of N0) if (m[i] && !m[k] && B2[i][k]){ m[k] = m[i] * B2[i][k] / B2[k][i]; go = true; } }
const eig = (A, V) => { const s0 = A.length, I = [...Array(s0).keys()]; for (let s = 0; s < 60; s++) for (let p = 0; p < s0; p++) for (let q = p + 1; q < s0; q++){ if (Math.abs(A[p][q]) < 1e-15) continue; const h = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = Math.sign(h || 1) / (Math.abs(h) + Math.sqrt(1 + h * h)), c = 1 / Math.sqrt(1 + t * t), z = t * c; for (const X of V ? [A, V] : [A]) for (const k of I){ const a = X[k][p], b = X[k][q]; X[k][p] = c * a - z * b; X[k][q] = z * a + c * b; } for (const k of I){ const a = A[p][k], b = A[q][k]; A[p][k] = c * a - z * b; A[q][k] = z * a + c * b; } } return I.map(i => A[i][i]); };
const V0 = N0.map(i => N0.map(k => +(i === k))), L2 = eig(N0.map(i => N0.map(k => Math.sqrt(m[i] / m[k]) * B2[i][k])), V0), SY = q => N0.map(i => N0.map(k => Math.sqrt(m[i] / m[k]) * D.B[q][i][k])), val = (q, j) => { const A = SY(q); let s = 0; for (const i of N0) for (const k of N0) s += V0[i][j] * A[i][k] * V0[k][j]; return s; }, EV = Object.fromEntries([2, 3, 5, 7].map(q => [q, N0.map(j => val(q, j))])), kind = L2.map(l => l > 2.99 ? 0 : Math.abs(l * l + l - 1) < 1e-8 ? 1 : 2);
// ---- one: the factor
let Q = 3; const PF = canvas('pf', W => W >= 640 ? 380 : 360, (g, W, H) => { const t0 = -.55 / Math.sqrt(Q / 3), t1 = Q === 2 ? 1.12 : 1.08, X = t => 40 + (W - 54) * (t - t0) / (t1 - t0), lo = -(((Q + 1) ** 2) / (4 * Q) - 1) - .18, hi = 2.1, Y = v => 16 + (H - 50) * (hi - v) / (hi - lo); [0, 1, 2].forEach(v => { seg(g, [36, Y(v)], [W - 8, Y(v)], v ? '--line' : '--ink', v ? 1 : 1.5); text(g, v, 29, Y(v) + 4, 12, '--muted', 'right'); });
  g.save(); g.beginPath(); g.rect(36, 10, W - 44, H - 38); g.clip(); [2, 1, 0].forEach(w => N0.filter(j => kind[j] === w).forEach(j => { const a = EV[Q][j]; g.strokeStyle = css(w === 0 ? '--s1' : w === 1 ? '--s2' : '--muted'); g.globalAlpha = w === 2 ? .45 : 1; g.lineWidth = w === 2 ? 1.2 : 2.6; g.beginPath(); for (let i = 0; i <= 240; i++){ const t = t0 + (t1 - t0) * i / 240, y = Y(1 - a * t + Q * t * t); i ? g.lineTo(X(t), y) : g.moveTo(X(t), y); } g.stroke(); disc(g, [X(a / (2 * Q)), Y(1 - a * a / (4 * Q))], w === 2 ? 3 : 5.5, w === 0 ? '--s1' : w === 1 ? '--s2' : '--muted'); g.globalAlpha = 1; })); g.restore();
  [1, 1 / Q].forEach((t, i) => text(g, i ? '1/' + Q : 't = 1', X(t), H - 8, 12)); text(g, '0', X(0), H - 8, 12); });
const qs = $('qs'); qs.innerHTML = [2, 3, 5, 7].map(q => `<button>degree ${q}</button>`).join(''); const setQ = q => { Q = q; [...qs.children].forEach((b, i) => b.setAttribute('aria-pressed', [2, 3, 5, 7][i] === q)); const au = N0.filter(j => kind[j] === 1).map(j => EV[q][j] ** 2 / (4 * q)).sort((a, b) => b - a), low = Math.min(...N0.filter(j => kind[j]).map(j => 1 - EV[q][j] ** 2 / (4 * q))); $('f1s').textContent = `Degree ${q}. The constant vector has a = ${q + 1} and zeros at 1/${q} and 1. The golden pair has a = ${N0.filter(j => kind[j] === 1).map(j => num(EV[q][j], 3)).join(' and ')}, shares a²/4q = ${au.map(x => x.toFixed(4)).join(' and ')}. Of the fourteen the nearest to zero comes to ${low.toFixed(4)}.`; Object.assign(PF.c.dataset, { shares: au.join(), low, top: Math.max(...N0.filter(j => !kind[j]).map(j => Math.abs(EV[q][j] - q - 1))) }); PF.go(); }; qs.onclick = e => { const i = [...qs.children].indexOf(e.target.closest('button')); if (i >= 0) setQ([2, 3, 5, 7][i]); };
// ---- two: λ² + λ − 1
const PR = Object.keys(D.L).map(Number).sort((a, b) => a - b), LEP = { 197: 'electron', 263: 'muon', 349: 'tau' }, gp = x => x * x + x - 1, big = x => String(x).replace(/\B(?=(\d{3})+(?!\d))/g, ' '); let pz = 263;
const LO = canvas('lo', W => 520, (g, W, H) => { const X = v => 20 + (W - 40) * (v + 3) / 6.2, Y = v => 262 - 222 * v / 11.6, T = D.L[pz]; text(g, W < 480 ? `${T.length} eigenvalues, at height λ² + λ − 1` : `the ${T.length} eigenvalues at ${pz}, each at the height λ² + λ − 1`, 12, 16, 13, '--ink', 'left'); seg(g, [10, Y(0)], [W - 10, Y(0)], '--muted', 1.3); g.strokeStyle = css('--line'); g.lineWidth = 2.4; g.beginPath(); for (let v = -2.95; v <= 3.1; v += .02) v < -2.94 ? g.moveTo(X(v), Y(gp(v))) : g.lineTo(X(v), Y(gp(v))); g.stroke(); [[1 / PHI, '1/φ'], [-PHI, '−φ']].forEach(([v, t]) => { seg(g, [X(v), Y(0) - 5], [X(v), Y(0) + 5], '--s2', 2); text(g, t, X(v), Y(-1.25) + 20, 13, '--s2'); }); T.forEach(v => { const au = Math.abs(gp(v)) < 1e-6, L = Math.abs(v - 3) < 1e-6; seg(g, [X(v), Y(0)], [X(v), Y(gp(v))], L ? '--ink' : '--muted', 1); disc(g, [X(v), Y(gp(v))], au ? 8 : 5, au ? '--s2' : L ? '--ink' : '--s3'); }); text(g, 'λ = 3, height 11', X(3) - 12, Y(11) + 4, 13, '--ink', 'right');
  const y0 = 490, bw = (W - 30) / PR.length, hh = e => e ? 22 + 20 * lg(e) : 0; text(g, 'the product, by size', 12, 322, 13, '--ink', 'left'); seg(g, [10, y0], [W - 10, y0], '--line', 1); PR.forEach((p, i) => { const e = Math.abs(D.d[p]), x = 15 + bw * (i + .5), h = Math.min(150, 20 * lg(Math.max(1, e))); g.fillStyle = css(LEP[p] ? '--s1' : '--muted'); g.globalAlpha = p === pz ? 1 : .55; if (e) g.fillRect(x - bw * .28, y0 - h, bw * .56, h); g.globalAlpha = 1; text(g, W < 480 && e > 99999 ? (e > 999999 ? (e / 1e6).toFixed(1) + 'M' : Math.round(e / 1000) + 'k') : big(e), x, y0 - h - 7, W < 480 ? 10.5 : 12.5, '--ink'); text(g, p, x, y0 + 18, 12.5, p === pz ? '--ink' : '--muted', 'center', p === pz ? '600' : ''); }); });
$('pz').innerHTML = PR.map(p => `<button>${p}</button>`).join(''); const setP = p => { pz = p; [...$('pz').children].forEach((b, i) => b.setAttribute('aria-pressed', PR[i] === p)); const T = D.L[p], e = D.d[p], pr = T.reduce((s, v) => s * (Math.abs(gp(v)) < 1e-6 ? 0 : gp(v)), 1), near = T.filter(v => v < 2.9).reduce((a, b) => Math.abs(gp(b)) < Math.abs(gp(a)) ? b : a); $('f2s').textContent = e ? `p = ${p}${LEP[p] ? `, given to the ${LEP[p]} by the chapter` : ''}: ${big(Math.abs(e))} = 11 · ${big(Math.abs(e) / 11)}. The eigenvalue nearest to being golden is ${num(near, 4)}.` : `p = ${p}: 0. Two of the ${T.length} eigenvalues are golden.${p === 191 ? ' The chapter has no particle here.' : ''}`; LO.c.dataset['e' + p] = Math.abs(Math.abs(pr) - Math.abs(e)) / Math.max(1, Math.abs(e)); LO.go(); }; $('pz').onclick = e => { const i = [...$('pz').children].indexOf(e.target.closest('button')); if (i >= 0) setP(PR[i]); };
// ---- three: the colours
const COL = ['#d9534f', '#2fa36b', '#3f7fd9'], CN = ['red', 'green', 'blue'], edge = (i, k) => B2[i][k] || B2[k][i]; let pr = [0, 2]; const trace = (a, b) => { const S = N0.filter(i => D.col[i] === a || D.col[i] === b), nb = i => S.filter(k => k !== i && D.col[k] !== D.col[i] && edge(i, k)), seen = new Set(), P = []; S.filter(i => nb(i).length < 2).forEach(i => { if (seen.has(i)) return; const p = [i]; seen.add(i); for (let c = i, go = true; go;){ const nx = nb(c).find(k => !seen.has(k)); go = nx !== undefined; if (go){ p.push(nx); seen.add(nx); c = nx; } } P.push(p); }); return { P: P.sort((x, y) => y.length - x.length), all: seen.size === S.length, deg: Math.max(...S.map(i => nb(i).length)) }; };
const CG = canvas('cg', W => W >= 640 ? 400 : 620, (g, W, H) => { const wide = W >= 640, w = wide ? W * .56 : W, h = wide ? H : 360, P = D.xy.map(([x, y]) => [w * (.07 + .86 * x), h * (.08 + .84 * y)]), on = (i, k) => pr.length === 3 ? D.col[i] < 3 && D.col[k] < 3 : pr.includes(D.col[i]) && pr.includes(D.col[k]) && D.col[i] !== D.col[k]; N0.forEach(i => N0.forEach(k => { if (k > i && edge(i, k)) seg(g, P[i], P[k], on(i, k) ? '--ink' : '--line', on(i, k) ? 2.6 : 1.3); })); const node = (i, p, r, f) => { const c = D.col[i]; disc(g, p, r + 2, '--panel'); g.globalAlpha = f ? 1 : .25; g.fillStyle = c < 3 ? COL[c] : css('--muted'); g.beginPath(); g.arc(p[0], p[1], r, 0, TAU); g.fill(); g.globalAlpha = 1; text(g, i, p[0], p[1] + 4.3, 12, f ? '--panel' : '--muted', 'center', '600'); }; N0.forEach(i => node(i, P[i], 12, pr.length === 3 ? D.col[i] < 3 : pr.includes(D.col[i])));
  const x0 = wide ? W * .61 : 20, x1 = W - 20, y0 = wide ? 60 : 410; if (pr.length === 3){ text(g, 'choose two colours to see their paths', (x0 + x1) / 2, y0 + 60, 13); return; } trace(...pr).P.forEach((p, j) => { const y = y0 + j * (wide ? 110 : 70), s = Math.min(56, (x1 - x0 - 30) / 5); p.forEach((i, k) => k && seg(g, [x0 + 15 + s * (k - 1), y], [x0 + 15 + s * k, y], '--ink', 2.6)); p.forEach((i, k) => node(i, [x0 + 15 + s * k, y], 12, true)); text(g, `${p.length} point${p.length > 1 ? 's' : ''}: largest eigenvalue 2cos(π/${p.length + 1}) = ${(2 * Math.cos(Math.PI / (p.length + 1))).toFixed(3)}`, x0 + 3, y + 32, 12.5, '--muted', 'left'); }); });
const setC = p => { pr = p; [['c01', [0, 1]], ['c02', [0, 2]], ['c12', [1, 2]], ['c3', [0, 1, 2]]].forEach(([i, q]) => $(i).setAttribute('aria-pressed', q.join() === p.join())); if (p.length === 3){ const S = N0.filter(i => D.col[i] < 3), e = S.flatMap(i => S.filter(k => k > i && edge(i, k))).length, tri = S.flatMap(i => S.filter(k => k > i && edge(i, k)).flatMap(k => S.filter(l => l > k && edge(k, l) && edge(i, l)).map(l => [i, k, l]))); $('f3s').textContent = `The twelve coloured curves with ${e} edges, none of them between two of one colour. There ${tri.length === 1 ? 'is one triangle' : 'are ' + tri.length + ' triangles'}, ${tri.map(t => t.join(', ')).join('; ')}, with one curve of each colour.`; Object.assign(CG.c.dataset, { tri: tri.length }); return CG.go(); } const t = trace(...p), S = N0.filter(i => p.includes(D.col[i])), ev = eig(S.map(i => S.map(k => D.col[i] !== D.col[k] && edge(i, k) ? 1 : 0))).sort((a, b) => b - a), ex = t.P.flatMap(q => q.map((_, k) => 2 * Math.cos(Math.PI * (k + 1) / (q.length + 1)))).sort((a, b) => b - a); $('f3s').textContent = `${CN[p[0]]} and ${CN[p[1]]}: paths of ${t.P.map(q => q.length).join(', ')} points. Eigenvalues of the matrix: ${ev.map(x => num(Math.abs(x) < 5e-10 ? 0 : x, 3)).join(', ')}.${p.join() === '0,2' ? ' The path 4, 8, 7, 6 carries the golden pair.' : ''}`; Object.assign(CG.c.dataset, { ['p' + p.join('')]: t.P.map(q => q.length).join('+'), err: Math.max(...ev.map((x, i) => Math.abs(x - ex[i]))), ok: t.all && t.deg <= 2 }); CG.go(); }; $('c01').onclick = () => setC([0, 1]); $('c02').onclick = () => setC([0, 2]); $('c12').onclick = () => setC([1, 2]); $('c3').onclick = () => setC([0, 1, 2]);
// ---- four: Kohnen's coefficients
const KT = D.K.map(([k, a, b]) => { const v = a + b * PHI, N = Math.abs(a * a + a * b - b * b); return { k, v, N, r: Math.log(Math.abs(v)) / Math.log(PHI) }; }), pw = (a, e, p) => { let r = 1; a %= p; for (; e; e >>= 1){ if (e & 1) r = r * a % p; a = a * a % p; } return r; }, rule = k => k % 4 === 1 || k % 4 === 2 || (k % 167 && pw(167 - k % 167, 83, 167) !== 1), HAS = new Set(KT.map(e => e.k)), FREE = [...Array(199).keys()].map(i => i + 1).filter(k => !HAS.has(k) && !rule(k)), nm = e => { const s = e.v < 0 ? '−' : '', mu = { 1: 1, 4: 2, 5: Math.sqrt(5) }[e.N], r = Math.round(Math.log(Math.abs(e.v) / mu) / Math.log(PHI)), p = { '-3': '1/φ³', '-2': '1/φ²', '-1': '1/φ', 0: '', 1: 'φ', 2: 'φ²', 3: 'φ³' }[r], f = { 1: '', 4: '2', 5: '√5' }[e.N]; return s + (f + p || '1'); }; let hot = null, KX = null;
const KH = canvas('kh', W => 300, (g, W, H) => { const X = k => 44 + (W - 56) * k / 200, Y = r => 128 - 38 * r; KX = X; for (let r = -2; r <= 2; r++){ seg(g, [40, Y(r)], [W - 8, Y(r)], '--line', 1); text(g, ['1/φ²', '1/φ', '1', 'φ', 'φ²'][r + 2], 34, Y(r) + 4, 12.5, '--muted', 'right'); } seg(g, [40, 252], [W - 8, 252], '--muted', 1); FREE.forEach(k => seg(g, [X(k), 246], [X(k), 258], '--muted', 1.6)); KT.forEach(e => { seg(g, [X(e.k), 252], [X(e.k), Y(e.r)], e.N === 1 ? '--s2' : '--s3', e === hot ? 2.4 : .7); disc(g, [X(e.k), Y(e.r)], e === hot ? 7 : 4.5, e.N === 1 ? '--s2' : '--s3'); }); [1, 50, 100, 150, 200].forEach(k => text(g, k, X(k), 278, 12)); text(g, 'n', W - 12, 294, 12); });
const setK = e => { hot = e; const on = KT.filter(x => x.N === 1).length; $('f4s').textContent = `c(${e.k}) = ${nm(e)}. Below 200 there are ${KT.length} coefficients other than 0: ${on} are powers of φ and ${KT.length - on} are not. ${FREE.length} vanish although neither rule requires it.`; Object.assign(KH.c.dataset, { on, all: KT.length, free: FREE.length, bad: KT.filter(x => rule(x.k)).length }); KH.go(); }; const near = e => { const x = e.clientX - $('kh').getBoundingClientRect().left; setK(KT.reduce((a, b) => Math.abs(KX(b.k) - x) < Math.abs(KX(a.k) - x) ? b : a)); }; $('kh').onmousemove = near; $('kh').onclick = near;
// ---- five: what the counts can make
const CNT = [4, 50, 34, 278, 54, 144, 3, 5, 7, 11, 47], OPS = [(a, b) => a + b, (a, b) => a - b, (a, b) => a * b], S2 = new Set(), S3 = new Set(); for (const f of OPS) for (const a of CNT) for (const b of CNT){ const v = f(a, b); if (v > 0) S2.add(v); } for (const v of S2){ S3.add(v); for (const f of OPS) for (const c of CNT){ for (const x of [f(v, c), c - v]) if (x > 0) S3.add(x); } } for (const a of CNT) for (const b of CNT) for (const c of CNT) for (const x of [c + (a - b), c * (a - b)]) if (x > 0) S3.add(x);
const PT = [['Z', 97], ['Higgs', 133], ['pion', 273], ['proton', 1836], ['neutron', 1839]], share = (S, N) => { const a = Math.max(1, Math.round(.8 * N)), b = Math.round(1.2 * N); let c = 0; for (let v = a; v <= b; v++) c += S.has(v); return [c, b - a + 1]; }; let three = false;
const LK = canvas('lk', W => 320, (g, W, H) => { const X = N => 46 + (W - 62) * (lg(N) - 1.3) / 2.25, Y = v => 262 - 226 * v; [0, .25, .5, .75, 1].forEach(v => { seg(g, [42, Y(v)], [W - 8, Y(v)], '--line', 1); text(g, v * 100 + '%', 38, Y(v) + 4, 12, '--muted', 'right'); }); const S = three ? S3 : S2; g.strokeStyle = css('--s1'); g.lineWidth = 2.4; g.beginPath(); for (let i = 0; i <= 160; i++){ const N = 10 ** (1.3 + 2.2 * i / 160), [c, t] = share(S, N); i ? g.lineTo(X(N), Y(c / t)) : g.moveTo(X(N), Y(c / t)); } g.stroke(); [20, 100, 500, 2000].forEach(N => text(g, N, X(N), 282, 12)); text(g, 'size N', W - 30, 300, 12); PT.slice(0, 4).forEach(([t, N], i) => { const [c, k] = share(S, N), p = [X(N), Y(c / k)]; seg(g, [p[0], Y(0)], p, '--s2', 1); disc(g, p, 6, '--s2'); text(g, i === 3 ? 'proton, neutron' : t, p[0] + (i === 3 ? 4 : 0), p[1] - 12 - (i === 1 ? 16 : 0), 13, '--ink', i === 3 ? 'right' : 'center', '600'); }); });
const setL = v => { three = v; $('l2').setAttribute('aria-pressed', !v); $('l3').setAttribute('aria-pressed', v); const S = v ? S3 : S2, q = PT.filter(([t]) => t !== 'neutron').map(([t, N]) => { const [c, k] = share(S, N); return `near the ${t}, ${N}: ${c} of ${k}`; }); let c = 0; for (let x = 1836 - 183; x <= 1836 + 183; x++) c += S.has(x); $('f5s').textContent = `With ${v ? 'three' : 'two'} counts, ${q.join('; ')}.${v ? ' The neutron’s 1839 needs three.' : ' The neutron’s 1839 cannot be made from two.'}`; Object.assign(LK.c.dataset, { has: PT.map(([, N]) => S.has(N)).join(), c1836: c }); LK.go(); }; $('l2').onclick = () => setL(false); $('l3').onclick = () => setL(true);
setQ(3); setP(263); setC([0, 2]); setK(KT.find(e => e.k === 52)); setL(false);
const again = () => ALL.forEach(o => o.go()); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', again); new MutationObserver(again).observe(document.documentElement, {attributes: true, attributeFilter: ['data-theme']});
})();
'''

if __name__ == '__main__':
    main()
