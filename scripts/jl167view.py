#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""scripts/jl167view.py — write dag/viewer/jl167.html: Jacquet–Langlands at 167 and at every level, and the modes of the links.

The page, in the order of its sections: the question; five theorems with their hypotheses (the network is the Fermat library's, `RH.JL167.hecke_entry`; charpoly(T_q | S₂(Γ₀(167)))·(X − (q + 1)) = charpoly(B_q(167))
at every prime q ≠ 167 with one pairing of eigenvectors and eigenforms, `jl167_every_prime`, `jl167_joint`, and Gal(Q_b) = S₁₂; the eigenvalue statements at every level, `brandt_kill_pair`, `jl_every_level`,
`OnePrimeDecides.every_level`; the 42 links and level 334, `EdgeModes.net167_split`, `fricke_split`; each eigenvalue as a universe of Boyle and Turok, `OneLoop/UniverseTransfer`); what it gives; the proofs in steps; scope.
Two figures are computed in the page. Figure 1: the matrices B_q(167), q < 100, are read from the tree's Lean on every run (isoNbr167, B3_167, brandt167q5 … q97); the page finds the eigenvectors of B₂ and applies
every other matrix to them, and compares with scripts/data/jl167_forms.json, from PARI's modular symbols, which use no supersingular curve, and the characteristic polynomials in exact integers.
Figure 2: the 42 links (`src`, `tgt`, `flp`, read from the Lean); the page finds the rank of the incidence matrix and the new modes by elimination and splits them under the reversal: 29, 13, 7 and 6.
Theorems are read from the Lean files on every run, with their axioms (dag/viewer/jl167.axioms.out, which `--axioms` rewrites, one Lean process under scripts/memguard.sh).
No library, no network access. Run from the repo root with /usr/bin/python3."""
import html, json, math, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
sys.path.insert(0, P('scripts'))
import racketview as RV, receiptlib as RL, viewer_nav

OUT, AXF = P('dag', 'viewer', 'jl167.html'), P('dag', 'viewer', 'jl167.axioms.out')
CITED = [('JL167/Bridge', ['sj_mem', 'hecke_entry']), ('JL167/JL', ['jl167_eigenvalue', 'jl167_charpoly', 'jl167_charpoly_explicit']), ('JL167/Pair', ['lattice_charpoly_of_stable', 'brandt_kill_pair', 'brandt_pair_eigen']),
         ('JL167/AllPrimes', ['cq_real', 'cq_eq_dq', 'jl167_joint', 'jl167_every_prime']), ('DedekindGalois/QbGalois', ['qb_irreducible', 'galois_S12']), ('ThesisCh7/H167', ['h167']), ('ThesisCh5/BowenLanford', ['pencil_newforms']),
         ('JLEveryLevel/EveryLevel', ['brandt_kill_level', 'jl_every_level', 'jl_every_level_real']), ('OnePrimeDecides/OnePrimeDecides', ['band_or_vacuum', 'every_level']),
         ('EdgeModes/Flip', ['flip_split']), ('EdgeModes/Network167', ['edges_are_B167', 'flp_fixed', 'net167_split']), ('JLEveryLevel/Level334', ['card_places', 'dim_334', 'split_334', 'jl_334']),
         ('EdgeModes/EveryLevel', ['ss_connected', 'ss_nonBipartite', 'split_every_level']), ('EdgeModes/Fricke', ['fricke_sq', 'ssNet_edge', 'fricke_split']),
         ('OneLoop/UniverseTransfer', ['potential_det', 'mode_universe', 'modes_are_twisted_universes', 'twisted_iff_rotation', 'recollapse_iff_boost', 'photon_recollapses'])]
Y = 'Vendor/Whole/Nov17/YmGapNewer/'


def network():
    """B_q(167) for the 25 primes q < 100, and the fifteen j's, from the Lean sources."""
    read = lambda f: open(P(f), encoding='utf-8').read()
    c = read(Y + 'Level167Curves.lean')
    nb = [[int(x) for x in r.split(',')] for r in re.findall(r'!\[(\d+, \d+, \d+)\]', c[c.index('def isoNbr167'):c.index('theorem brandt167_eq_card_isoNbr')])]
    j = [(int(a), int(b)) for a, b in re.findall(r'⟨(\d+), (\d+)⟩', c[c.index('def ssJ167'):c.index('theorem ssJ167_zero')])]
    N = {2: [[r.count(k) for k in range(15)] for r in nb]}
    b = read('Vendor/Nov01/RicciBrandt/BrandtMatrix167.lean')
    b = b[b.index('def B3_167'):]
    N[3] = [[int(x) for x in r.split(',')] for r in b[b.index('!![') + 3:b.index(']')].split(';')]
    for f in 'ab':
        for m in re.finditer(r'def brandt167q(\d+) : Fin 15 → Fin 15 → ℕ :=\s*(!\[.*?\]\])', read(f'{Y}Ramanujan167{f}.lean'), re.S):
            N[int(m.group(1))] = [[int(x) for x in re.findall(r'\d+', r)] for r in re.findall(r'!\[([\d,\s]+)\]', m.group(2))]
    for q, m in N.items():
        if len(m) != 15 or any(len(r) != 15 or sum(r) != q + 1 for r in m):
            sys.exit(f'jl167: the matrix at {q} is not 15 by 15 with rows adding to {q + 1}')
    if len(j) != 15 or len(N) != 25:
        sys.exit('jl167: the Lean sources do not give 15 curves and 25 primes')
    return N, [str(a) + (f'+{b}i' if b else '') for a, b in j]


def links():
    """The 42 links of the step at 2, from the Lean: the curve each starts at, the one it ends at, and its reverse."""
    s = open(P('Vendor/Whole/Dec31/EdgeModes/Network167.lean'), encoding='utf-8').read()
    L = [[int(x) for x in re.search(r'def ' + n + r' : Fin 42 → Fin \d+ := !\[(.*?)\]', s, re.S).group(1).split(',')] for n in ('src', 'tgt', 'flp')]
    a, b, r = L
    if any(len(x) != 42 for x in L) or any(a[r[e]] != b[e] or r[r[e]] != e for e in range(42)):
        sys.exit('jl167: the links in the Lean are not 42 with a reverse each')
    return L


def layout(B):
    """Places for the fifteen curves: distances on the page as near as can be to distances along the steps at 2."""
    n, far = 15, 99
    d = [[0 if a == b else 1 if B[a][b] or B[b][a] else far for b in range(n)] for a in range(n)]
    for k in range(n):
        for a in range(n):
            for b in range(n):
                d[a][b] = min(d[a][b], d[a][k] + d[k][b])
    best = None
    for s in range(12):
        x = [[3 * math.cos(2 * math.pi * ((i * (s + 1) * 7 + s) % 15) / 15 + s), 2 * math.sin(2 * math.pi * ((i * (s + 1) * 7 + s) % 15) / 15 + s)] for i in range(n)]
        for it in range(500):
            for i in range(n):
                X = Y_ = W = 0
                for k in range(n):
                    if k != i:
                        w, r = d[i][k] ** -2, math.hypot(x[i][0] - x[k][0], x[i][1] - x[k][1]) or 1e-6
                        X += w * (x[k][0] + d[i][k] * (x[i][0] - x[k][0]) / r); Y_ += w * (x[k][1] + d[i][k] * (x[i][1] - x[k][1]) / r); W += w
                x[i] = [X / W, Y_ / W]
        e = sum((math.hypot(x[i][0] - x[k][0], x[i][1] - x[k][1]) / d[i][k] - 1) ** 2 for i in range(n) for k in range(i))
        if best is None or e < best[0]:
            best = (e, x)
    x = best[1]
    for _ in range(300):   # no two curves closer than three quarters of a step
        for i in range(n):
            for k in range(i):
                dx, dy = x[i][0] - x[k][0], x[i][1] - x[k][1]
                r = math.hypot(dx, dy) or 1e-6
                if r < .85:
                    u = (.85 - r) / 2 / r
                    x[i] = [x[i][0] + u * dx, x[i][1] + u * dy]; x[k] = [x[k][0] - u * dx, x[k][1] - u * dy]
    mx, my = (sum(p[i] for p in x) / n for i in (0, 1))
    t = .5 * math.atan2(2 * sum((p[0] - mx) * (p[1] - my) for p in x), sum((p[0] - mx) ** 2 - (p[1] - my) ** 2 for p in x))
    x = [((p[0] - mx) * math.cos(t) + (p[1] - my) * math.sin(t), (p[1] - my) * math.cos(t) - (p[0] - mx) * math.sin(t)) for p in x]
    lo, hi = [min(p[i] for p in x) for i in (0, 1)], [max(p[i] for p in x) for i in (0, 1)]
    return [[round((p[i] - lo[i]) / (hi[i] - lo[i]), 4) for i in (0, 1)] for p in x]


def by_file(body):
    """`[[Folder/File|name]]` becomes a link to Vendor/Whole/Folder/File.lean, after a check that the file declares that name."""
    def link(m):
        f, n = m.group(1), m.group(2)
        with open(P('Vendor/Whole/' + f + '.lean'), encoding='utf-8') as h:
            if not re.search(r'(?m)^(?:theorem|lemma|def|abbrev|structure)\s+' + re.escape(n) + r'\b', h.read()):
                sys.exit(f'jl167: Vendor/Whole/{f}.lean has no declaration {n}')
        return f'<a class="mono" href="../../Vendor/Whole/{f}.lean">{html.escape(n)}</a>'
    return re.sub(r'\[\[([\w/]+)\|(\w+)\]\]', link, body)


def main():
    T = RV.theorems('jl167', 'Vendor/Whole/Dec31/', CITED, AXF)
    N, j = network()
    F = json.load(open(P('scripts', 'data', 'jl167_forms.json'), encoding='utf-8'))
    if F['primes'] != sorted(N):
        sys.exit('jl167: the two sides do not have the same primes')
    if max(v for m in N.values() for r in m for v in r) > 74:
        sys.exit('jl167: an entry is too large for the page\'s packing')
    blob = {'L': links(), 'P': F['primes'], 'B': [''.join(chr(48 + v) for r in N[q] for v in r) for q in F['primes']], 'j': j, 'xy': layout(N[2]), 'poly': F['charpoly'], 'forms': [f['a'] for f in F['forms']], 'gold': [f['deg'] == 2 for f in F['forms']]}
    footer = ('Generated by <span class="mono">scripts/jl167view.py</span>; the theorems and the 25 step matrices are read from the Lean files on every run, the axioms from <span class="mono">dag/viewer/jl167.axioms.out</span>. '
              'The forms are PARI’s, in <span class="mono">scripts/data/jl167_forms.json</span>. The comparisons made in the page illustrate the theorem at 25 primes; the theorem is for all of them.')
    out = RL.page('jl167.html', 'Fifteen curves, fourteen waves', [('ask-s', 'The question'), ('thm-m', 'The theorems'), ('use-s', 'What it gives'), ('proof-s', 'The proofs'), ('end-s', 'Scope'), ('thm-s', 'Lean')],
                  RV.fill('jl167', RV.CSS + by_file(BODY), T), footer, blob, SCRIPT)
    with open(OUT, 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'jl167: {len(T)} theorems named, all on the standard axioms; 25 primes; wrote dag/viewer/jl167.html ({len(out) // 1024} KB)')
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
.ctl input[type=range]{width:min(260px,44vw);accent-color:var(--s1)} .say{font-size:15px;line-height:1.5;min-height:2.6em} #f1c{gap:5px} #f1c button{padding:5px 8px;font-variant-numeric:tabular-nums} #f2c{gap:6px 18px} #f2c .grp{display:inline-flex;flex-wrap:wrap;gap:5px;align-items:center;font-size:13.5px;color:var(--muted)} #f2c button{padding:5px 10px} #g2{margin-top:6px}</style>
<section id="ask-s">
  <h2>The question</h2>
  <p class="lead">A drum has its own notes, fixed by its shape. A finite network has notes too: lay a number on every node, replace each by the sum over its neighbours, and a few special patterns come back unchanged in shape, only multiplied by a number. This page is about one network of fifteen nodes that comes from arithmetic, and about a second object that looks nothing like it, a space of fourteen functions of a complex variable with a great deal of symmetry. The two carry the same notes, prime by prime, and here that is a theorem checked by machine.</p>
  <p class="big">The nodes are the fifteen supersingular elliptic curves in characteristic 167. For each prime <span class="mono">q ≠ 167</span> the matrix <span class="mono">B<sub>q</sub>(167)</span> counts the isogenies of degree <span class="mono">q</span> between them; it is the Brandt matrix of the quaternion algebra ramified at 167 and <span class="mono">∞</span>. The functions are the cusp forms of weight 2 on <span class="mono">Γ<sub>0</sub>(167)</span>, a space of dimension 14, with its Hecke operators <span class="mono">T<sub>q</sub></span>. Proved in Lean with no hypothesis: for every prime <span class="mono">q ≠ 167</span> the characteristic polynomial of <span class="mono">B<sub>q</sub>(167)</span> is <span class="mono">X − (q + 1)</span> times that of <span class="mono">T<sub>q</sub></span>, and one pairing of eigenvectors with eigenforms serves all primes at once. This is the correspondence of Jacquet and Langlands, in the form Eichler gave it, at one level. At every level <span class="mono">Lp</span> the eigenvalues of the network are proved to be Hecke eigenvalues, and the links of the network at 167 are shown to carry the forms of level <span class="mono">2 · 167</span>.</p>
</section>

<section id="thm-m">
  <h2>The theorems</h2>
  <div class="thmbox">
    <p><b>Theorem 1 (the network is the one in the Fermat library).</b> Let <span class="mono">K</span> be an algebraically closed field of characteristic 167. The fifteen elements of <span class="mono">𝔽<sub>167</sub>[i] ⊂ K</span> listed in Figure 1 are <span class="mono">j</span>-invariants of supersingular curves, and they are all of them ({{sj_mem}}; the count 15 is the library’s). Let <span class="mono">B = B<sub>2</sub>(167)</span> be the 15 × 15 matrix whose row <span class="mono">i</span> lists the roots of the modular polynomial <span class="mono">Φ<sub>2</sub>(j<sub>i</sub>, Y)</span> with their multiplicities, so that every row adds up to 3. Over the residue field of a place of <span class="mono">ℚ̄</span> above 167, the supersingular Hecke matrix of the Fermat library at level 1 and the prime 2, a matrix defined through places of function fields, is the transpose of <span class="mono">B</span> in this labelling ({{hecke_entry}}).</p>
    <p>For the other primes, <span class="mono">B<sub>q</sub>(167)</span> denotes the library’s matrix at <span class="mono">q</span> in the same labelling. Every row of it adds up to <span class="mono">q + 1</span>, so the constant vector is an eigenvector with the eigenvalue <span class="mono">q + 1</span>.</p>
  </div>

  <div class="thmbox">
    <p><b>Theorem 2 (Jacquet–Langlands at 167, every prime).</b> For every prime <span class="mono">q ≠ 167</span>,</p>
    <div class="eq">charpoly(<i>T<sub>q</sub></i> | <i>S</i><sub>2</sub>(Γ<sub>0</sub>(167))) · (<i>X</i> − (<i>q</i> + 1)) = charpoly(<i>B<sub>q</sub></i>(167)).</div>
    <p>Lean: {{jl167_every_prime}}; at <span class="mono">q = 2</span>, {{jl167_charpoly}}. More is true. At 2 the polynomial is</p>
    <div class="eq">charpoly(<i>T</i><sub>2</sub>) = (<i>X</i>² + <i>X</i> − 1) · <i>Q<sub>b</sub></i>(<i>X</i>),<br><i>Q<sub>b</sub></i> = <i>X</i><sup>12</sup> − 2<i>X</i><sup>11</sup> − 17<i>X</i><sup>10</sup> + 33<i>X</i><sup>9</sup> + 103<i>X</i><sup>8</sup> − 189<i>X</i><sup>7</sup> − 277<i>X</i><sup>6</sup> + 447<i>X</i><sup>5</sup> + 363<i>X</i><sup>4</sup> − 433<i>X</i><sup>3</sup> − 205<i>X</i><sup>2</sup> + 120<i>X</i> + 9,</div>
    <p>with fourteen real roots, all different ({{jl167_charpoly_explicit}}). For each root <span class="mono">r</span> there are an eigenvector <span class="mono">u<sub>r</sub></span> of <span class="mono">B<sub>2</sub>(167)</span> whose entries add up to zero, an eigenform <span class="mono">f<sub>r</sub></span> of <span class="mono">T<sub>2</sub></span>, and real numbers <span class="mono">c<sub>q</sub>(r)</span>, such that for every prime <span class="mono">q ≠ 167</span></p>
    <div class="eq"><i>B<sub>q</sub></i>(167) <i>u<sub>r</sub></i> = <i>c<sub>q</sub></i>(<i>r</i>) <i>u<sub>r</sub></i> &nbsp;and&nbsp; <i>T<sub>q</sub> f<sub>r</sub></i> = <i>c<sub>q</sub></i>(<i>r</i>) <i>f<sub>r</sub></i>.</div>
    <p>Lean: {{jl167_joint}}, {{cq_eq_dq}}, {{cq_real}}. The factor <span class="mono">Q<sub>b</sub></span> is irreducible over <span class="mono">ℚ</span> and its Galois group is the full symmetric group <span class="mono">S<sub>12</sub></span> ({{qb_irreducible}}, {{galois_S12}}): twelve of the fourteen forms are conjugate to one another, with a Hecke field of degree 12. The other two, at the roots <span class="mono">1/φ</span> and <span class="mono">−φ</span> of <span class="mono">X² + X − 1</span>, are one form with coefficients in <span class="mono">ℚ(√5)</span> and its conjugate.</p>
  </div>

  <div class="ctl" id="f1c" role="group" aria-label="the eigenvalue at 2"></div>
  <div class="chart"><canvas id="g1" role="img" aria-label="the fifteen supersingular curves at 167 joined by isogenies of degree 2, with the chosen eigenvector drawn on them"></canvas><canvas id="g2" role="img" aria-label="the eigenvalues of the chosen eigenvector at the 25 primes below 100, from the network and from the modular form"></canvas><p class="say" id="f1s"></p></div>
  <p class="fcap"><b>Figure 1.</b> Theorem 2 at the 25 primes below 100, computed in the page. Above: the fifteen curves with their <span class="mono">j</span>-invariants in <span class="mono">𝔽<sub>167</sub>[i]</span>, joined where <span class="mono">B<sub>2</sub>(167)</span> is not zero, and the chosen eigenvector of <span class="mono">B<sub>2</sub>(167)</span>: the area of a disc is the size of the entry, <span class="ax1">positive</span> or <span class="ax2">negative</span>. Below: its eigenvalue under each <span class="mono">B<sub>q</sub>(167)</span>, divided by <span class="mono">2√q</span> (<span class="ax1">dots</span>), and the coefficient <span class="mono">a<sub>q</sub></span> of the matching eigenform divided by the same (<span class="ax2">rings</span>); the shaded band is <span class="mono">|a<sub>q</sub>| ≤ 2√q</span>. The matrices are read from the Lean files; the forms were computed apart from them, by PARI’s modular symbols. The line under the chart gives the largest difference and the result of comparing the two characteristic polynomials in exact integers at all 25 primes. The buttons give the eigenvalue at 2; the first, 3, is the constant vector, which is no cusp form.</p>

  <div class="thmbox">
    <p><b>Theorem 3 (every level).</b> Let <span class="mono">p</span> be a prime and write <span class="mono">B<sub>q</sub>(p)</span> for the supersingular Hecke matrix at level <span class="mono">p</span>.</p>
    <p>(a) For primes <span class="mono">q, ℓ ≠ p</span> and every integer <span class="mono">k</span>: every polynomial <span class="mono">R</span> with integer coefficients that kills <span class="mono">T<sub>q</sub> + kT<sub>ℓ</sub></span> on <span class="mono">S<sub>2</sub>(Γ<sub>0</sub>(p))</span> kills <span class="mono">B<sub>q</sub>(p) + kB<sub>ℓ</sub>(p)</span> on the integer vectors whose entries add up to zero. On a common eigenvector with such a sum, <span class="mono">B<sub>q</sub>v = cv</span> and <span class="mono">B<sub>ℓ</sub>v = av</span>, the number <span class="mono">c + ka</span> is an eigenvalue of <span class="mono">T<sub>q</sub> + kT<sub>ℓ</sub></span>, or its complex conjugate is ({{brandt_kill_pair}}, {{brandt_pair_eigen}}).</p>
    <p>(b) For <span class="mono">L</span> prime to <span class="mono">p</span> and a prime <span class="mono">ℓ ≠ p</span>: every eigenvalue <span class="mono">μ</span>, on a vector of sum zero, of the supersingular Hecke matrix of <span class="mono">X<sub>0</sub>(L)</span> in characteristic <span class="mono">p</span> is an eigenvalue of the Hecke operator at <span class="mono">ℓ</span> on <span class="mono">S<sub>2</sub>(Γ<sub>0</sub>(Lp))</span>, which is <span class="mono">T<sub>ℓ</sub></span> for <span class="mono">ℓ ∤ L</span> and <span class="mono">U<sub>ℓ</sub></span> for <span class="mono">ℓ | L</span>, or <span class="mono">μ̄</span> is; for real <span class="mono">μ</span> it is <span class="mono">μ</span> itself ({{brandt_kill_level}}, {{jl_every_level}}, {{jl_every_level_real}}).</p>
    <p>(c) For primes <span class="mono">ℓ, ℓ′ ≠ p</span>: a common real eigenvector of <span class="mono">B<sub>ℓ</sub>(p)</span> and <span class="mono">B<sub>ℓ′</sub>(p)</span>, with eigenvalues <span class="mono">λ</span> and <span class="mono">λ′</span>, has <span class="mono">λ² ≤ 4ℓ</span> and <span class="mono">λ′² ≤ 4ℓ′</span>, or else <span class="mono">λ = ℓ + 1</span> and <span class="mono">λ′ = ℓ′ + 1</span>. One prime decides which ({{band_or_vacuum}}, {{every_level}}).</p>
  </div>

  <div class="thmbox" id="link-s" style="scroll-margin-top:64px">
    <p><b>Theorem 4 (the links carry level 334).</b> An oriented link of the network at 2 is a supersingular curve with a subgroup of order 2, up to isomorphism: a supersingular point of <span class="mono">X<sub>0</sub>(2)</span> in characteristic 167. There are 42 ({{card_places}}, from the library’s mass formula; {{edges_are_B167}} lists them, with the double link out of <span class="mono">j = 1728</span> and the triple link out of <span class="mono">j = 0</span> counted once each). Reversing a link, which takes an isogeny to its dual, is an involution <span class="mono">ι</span> of the 42. It fixes exactly two, the loops at <span class="mono">j = 1728</span> and at <span class="mono">j = 8000</span> ({{flp_fixed}}).</p>
    <p>On the functions on the 42 links, call <i>old</i> those of the form <span class="mono">h<sub>1</sub>(start) + h<sub>2</sub>(end)</span>, and <i>new</i> those that add up to zero over the links out of each curve and over the links into each curve. Then ({{net167_split}}, from {{flip_split}})</p>
    <div class="eq">42 = 29 + 13, &nbsp; 29 = 1 + 2 · 14,<br>and on the 13 new modes <i>ι</i> = +1 on 7 and <i>ι</i> = −1 on 6.</div>
    <p>On the side of the forms, <span class="mono">dim S<sub>2</sub>(Γ<sub>0</sub>(334)) = 41 = 2 · 14 + 13</span>: two copies of level 167 and thirteen dimensions new at <span class="mono">334 = 2 · 167</span> ({{dim_334}}, {{split_334}}), and every real eigenvalue of the Hecke matrices on the 42 points is an eigenvalue of <span class="mono">T<sub>ℓ</sub></span>, at <span class="mono">ℓ = 2</span> of <span class="mono">U<sub>2</sub></span>, on that space ({{jl_334}}).</p>
    <p>The same holds at every pair of primes <span class="mono">p ≠ ℓ</span>. Let <span class="mono">P</span> be the number of supersingular points of <span class="mono">X<sub>0</sub>(ℓ)</span> in characteristic <span class="mono">p</span>, <span class="mono">V</span> the number of supersingular curves, and <span class="mono">f</span> the number of points fixed by the Fricke involution <span class="mono">W<sub>ℓ</sub></span>, which is built here on the function field of <span class="mono">X<sub>0</sub>(ℓ)</span> with <span class="mono">W<sub>ℓ</sub>² = 1</span> ({{fricke_sq}}, {{ssNet_edge}}). Then ({{fricke_split}})</p>
    <div class="eq">dim old = 2<i>V</i> − 1, &nbsp; dim new = <i>P</i> − 2<i>V</i> + 1,<br><i>W<sub>ℓ</sub></i> = +1 on (<i>P</i> + <i>f</i>)/2 − <i>V</i> new modes and −1 on (<i>P</i> − <i>f</i>)/2 − <i>V</i> + 1.</div>
    <p>The two counts differ by <span class="mono">f − 1</span>. The inputs are that the network is connected and not bipartite at every pair of primes ({{ss_connected}}, {{ss_nonBipartite}}, {{split_every_level}}).</p>
  </div>

  <div class="ctl" id="f2c" role="group" aria-label="a new mode on the links"></div>
  <div class="chart"><canvas id="ed" role="img" aria-label="the 42 links of the network at 2 with one new mode drawn on them"></canvas><p class="say" id="f2s"></p></div>
  <p class="fcap"><b>Figure 2.</b> Theorem 4, computed in the page from the three lists <span class="mono">src</span>, <span class="mono">tgt</span>, <span class="mono">flp</span> of the Lean file. The page forms the 30 × 42 incidence matrix, finds its rank and its kernel by elimination, and splits the kernel under the reversal; the line under the picture gives the four dimensions it finds. A mode with <span class="mono">ι = −1</span> is a flow that is conserved at every curve, a sum of closed circuits; the arrow gives its direction on each link and the width its size. A mode with <span class="mono">ι = +1</span> has the same value in both directions, <span class="ax1">positive</span> or <span class="ax2">negative</span>, and the values at each curve add up to zero. Each button shows a basis vector with few links. The two loops fixed by the reversal are drawn heavier.</p>

  <div class="thmbox" id="uni-s" style="scroll-margin-top:64px">
    <p><b>Theorem 5 (each eigenvalue is a universe of Boyle and Turok).</b> For every <span class="mono">K</span> and <span class="mono">a</span>, <span class="mono">a⁴ − Ka² + 1 = det(a² − T<sub>K</sub>)</span> with <span class="mono">T<sub>K</sub></span> the 2 × 2 matrix of rows <span class="mono">(K, −1)</span>, <span class="mono">(1, 0)</span>: the right side of the Friedmann equation <span class="mono">a′² = a⁴ − Ka² + 1</span> of a universe with radiation, curvature and a cosmological constant, in conformal time, is the characteristic polynomial of a transfer matrix ({{potential_det}}). For an eigenvalue <span class="mono">λ</span> of the network at <span class="mono">q</span>, Ihara’s factor <span class="mono">qu² − λu + 1</span> is that polynomial at <span class="mono">K = λ/√q</span> ({{mode_universe}}).</p>
    <p>At every odd prime level, every eigenvalue of the network at 2 on a vector whose weighted sum is zero has <span class="mono">K² ≤ 4</span>, and for <span class="mono">K² &lt; 4</span> the universe of that curvature never recollapses: its time torus is twisted, and <span class="mono">T<sub>K</sub></span> is a rotation ({{modes_are_twisted_universes}}, {{twisted_iff_rotation}}). The constant vector has <span class="mono">K = 3/√2 &gt; 2</span>; its matrix is a boost and its universe recollapses ({{recollapse_iff_boost}}, {{photon_recollapses}}). The page <a href="tunnel.html">How do you get through a wall?</a> has these theorems in full.</p>
  </div>
</section>

<section id="use-s">
  <h2>What it gives</h2>
  <ul class="use">
    <li><b>Hecke operators as integer matrices.</b> The fourteen systems of eigenvalues <span class="mono">(a<sub>q</sub>(f))<sub>q ≠ 167</sub></span> of weight 2 and level 167 are the fourteen systems <span class="mono">(c<sub>q</sub>(r))<sub>q</sub></span> of a family of commuting 15 × 15 matrices of non-negative integers, each system once. Nothing about the upper half plane is needed to compute them.</li>
    <li><b>The bound of Ramanujan and Petersson, from a graph.</b> The network has Ramanujan’s bound at every prime level: an eigenvalue of <span class="mono">B<sub>ℓ</sub>(p)</span> on a vector of sum zero has <span class="mono">λ² ≤ 4ℓ</span> ([[Dec23/FltInputs/EveryLevel|ramanujan_every_level]], Theorem 3(c)). With Theorem 2 this is <span class="mono">|a<sub>q</sub>(f)| ≤ 2√q</span> for the fourteen eigenforms of level 167 and every prime <span class="mono">q ≠ 167</span>, which is the bound of Eichler and Shimura. The two statements are combined here in words, not in one Lean theorem.</li>
    <li><b>The Euler factor at 2.</b> For every <span class="mono">u</span>, <span class="mono">det((1 + 2u²) − uB<sub>2</sub>(167)) = (1 − u)(1 − 2u) ∏<sub>f</sub> (1 − a<sub>2</sub>(f)u + 2u²)</span>, the product over the fourteen eigenforms ({{pencil_newforms}}). The determinant on the left is the one that gives Ihara’s zeta function for a regular graph of degree 3; on the right are the Euler factors at 2 of the fourteen <span class="mono">L</span>-functions and of <span class="mono">ζ(s)ζ(s − 1)</span>.</li>
    <li><b>Where the signs of Atkin and Lehner come from.</b> The thirteen new dimensions at level 334 sit on the links of the network, not on its curves, and the sign of <span class="mono">W<sub>2</sub></span> on them is the parity of a mode under reversal of the links. With 22 links up to direction, 15 curves and 2 self-dual loops, <span class="mono">7 = 22 − 15</span> and <span class="mono">6 = (22 − 2) − (15 − 1)</span>. The two self-dual loops are at the curves whose endomorphism ring has an element of norm 2 that is its own dual up to a unit: <span class="mono">1 + i</span> in <span class="mono">ℤ[i]</span> at <span class="mono">j = 1728</span>, and <span class="mono">√−2</span> at <span class="mono">j = 8000</span>.</li>
    <li><b>Weight 3/2.</b> On the two-dimensional golden block the matrices <span class="mono">B<sub>q</sub>(167)</span> at <span class="mono">q = 3, 5, 7, 11, 13</span> are <span class="mono">a<sub>q</sub> + b<sub>q</sub>B<sub>2</sub></span> with <span class="mono">(a, b) = (−1, −1), (−1, 0), (−2, 1), (0, 0), (−3, −1)</span>, and the relations of the Hecke operators <span class="mono">T(q²)</span> hold with the same pairs on the coefficients up to 1000 of a form of weight 3/2 and level 668 in Kohnen’s plus space ({{h167}}). This is the correspondence of Shimura between the golden form and its partner of weight 3/2, checked at five primes on a table of coefficients.</li>
  </ul>
</section>

<section id="proof-s">
  <h2>The proofs</h2>
  <h3 class="pf">Theorems 2 and 3: from the forms to the network</h3>
  <ol class="steps">
    <li><b>Relations pass from the forms to the Jacobian.</b> The Hecke algebra acts faithfully on <span class="mono">S<sub>2</sub>(Γ<sub>0</sub>(N))</span>, so a polynomial relation with integer coefficients among Hecke operators on the forms holds on the Jacobian <span class="mono">J<sub>0</sub>(N)</span> and on its reduction. This transfer is a theorem of the Fermat library; at <span class="mono">ℓ | N</span> it carries <span class="mono">U<sub>ℓ</sub></span> ([[Dec31/JLEveryLevel/EveryLevel|heckeOperatorBar_aeval_level]]).</li>
    <li><b>From the Jacobian to the supersingular points.</b> In characteristic <span class="mono">p</span> the Jacobian <span class="mono">J<sub>0</sub>(Lp)</span> has a toric part, and its character lattice is the lattice of integer vectors of sum zero on the supersingular points of <span class="mono">X<sub>0</sub>(L)</span>, with the Hecke operator at <span class="mono">ℓ</span> acting as the supersingular Hecke matrix. This is the library’s description of the bad fibre, with one pairing for all <span class="mono">ℓ</span>. A relation that holds on the torsion of order <span class="mono">r<sup>m</sup></span> of the torus for every <span class="mono">m</span>, with <span class="mono">r ≠ p</span> a prime, holds on the lattice. So a relation on the forms holds on the vectors of sum zero ({{brandt_kill_pair}}, {{brandt_kill_level}}).</li>
    <li><b>From relations to eigenvalues.</b> The lattice of periods in the dual of <span class="mono">S<sub>2</sub></span> is stable under the Hecke operators, so each has a monic characteristic polynomial <span class="mono">χ</span> with integer coefficients whose roots are its eigenvalues or their conjugates ({{lattice_charpoly_of_stable}}). By step 2, <span class="mono">χ</span> kills the matrix on an eigenvector <span class="mono">v</span> of sum zero, so its eigenvalue is a root of <span class="mono">χ</span> ({{brandt_pair_eigen}}, {{jl_every_level}}; at 167 and <span class="mono">q = 2</span>, {{jl167_eigenvalue}}).</li>
    <li><b>At 167 every eigenvalue is simple.</b> The characteristic polynomial of the explicit matrix <span class="mono">B<sub>2</sub>(167)</span> is <span class="mono">(X − 3)(X² + X − 1)Q<sub>b</sub></span>, computed by the kernel, with fifteen simple real roots, and <span class="mono">dim S<sub>2</sub>(Γ<sub>0</sub>(167)) = 14</span> by the genus formula. The fourteen roots other than 3 are eigenvalues of <span class="mono">T<sub>2</sub></span> by step 3, and there is room for no more: {{jl167_charpoly}}.</li>
    <li><b>Which form belongs to which vector.</b> The matrices <span class="mono">B<sub>q</sub></span> commute with <span class="mono">B<sub>2</sub></span> ([[Dec30/BrandtCommute/EveryLevel|ss_hecke_comm_every_level]]), so each is diagonal in the eigenbasis of <span class="mono">B<sub>2</sub></span>: <span class="mono">B<sub>q</sub>u<sub>r</sub> = c<sub>q</sub>(r)u<sub>r</sub></span>. In the same way <span class="mono">T<sub>q</sub>f<sub>s</sub> = d<sub>q</sub>(s)f<sub>s</sub></span>. Step 3 for one operator only says that the list of the <span class="mono">c<sub>q</sub></span> is inside the list of the <span class="mono">d<sub>q</sub></span>, not who is paired with whom. Apply it to <span class="mono">T<sub>q</sub> + kT<sub>2</sub></span> for every integer <span class="mono">k</span>: the number <span class="mono">c<sub>q</sub>(r) + kr</span> is one of the <span class="mono">d<sub>q</sub>(s) + ks</span>. For <span class="mono">s ≠ r</span> the equation <span class="mono">c<sub>q</sub>(r) + kr = d<sub>q</sub>(s) + ks</span> holds for at most one <span class="mono">k</span>, because <span class="mono">r ≠ s</span>. So for all but finitely many <span class="mono">k</span> the match is <span class="mono">s = r</span>, and then <span class="mono">c<sub>q</sub>(r) = d<sub>q</sub>(r)</span> ({{cq_eq_dq}}). Two operators with the same eigenvalues on bases have the same characteristic polynomial ({{jl167_every_prime}}).</li>
    <li><b>The bridge.</b> <span class="mono">j = 1728</span> is supersingular because <span class="mono">167 ≡ 3 mod 4</span>, and a root of <span class="mono">Φ<sub>2</sub>(j, Y)</span> at a supersingular <span class="mono">j</span> is supersingular. A spanning tree of the network from 1728 reaches all fifteen, so no Hasse invariant is computed. The library’s entry is the multiplicity of a root of <span class="mono">Φ<sub>2</sub></span>, which is how the explicit matrix was defined ({{sj_mem}}, {{hecke_entry}}).</li>
    <li><b>The Galois group.</b> Modulo 5, <span class="mono">Q<sub>b</sub></span> is irreducible, so the group is transitive. Modulo 11 it is a linear factor times an irreducible factor of degree 11, so by Dedekind’s theorem the group has a cycle of length 11 fixing one root, and is primitive. Modulo 13 the Frobenius has the cycle type <span class="mono">1, 1, 2, 3, 5</span>, and its fifteenth power is a transposition. A primitive group with a transposition is the symmetric group, by Jordan ([[Dec31/DedekindGalois/QbGalois|eleven_cycle]], [[Dec31/DedekindGalois/QbGalois|transposition]], {{galois_S12}}).</li>
  </ol>
  <h3 class="pf">Theorem 3(c): one prime decides</h3>
  <ol class="steps">
    <li>The matrices at two primes have the same positive weights <span class="mono">m<sub>i</sub></span>, smaller for a curve with more automorphisms, and each is symmetric for them. Summing <span class="mono">B<sub>ℓ</sub>u = λu</span> against the weights gives <span class="mono">(λ − ℓ − 1) ∑ m<sub>i</sub>u<sub>i</sub> = 0</span> ([[Dec31/OnePrimeDecides/OnePrimeDecides|value_of_sum]]).</li>
    <li>If the weighted sum is zero, Ramanujan’s bound gives <span class="mono">λ² ≤ 4ℓ</span>. If it is not, <span class="mono">λ = ℓ + 1</span>. The weighted sum does not depend on the prime, so the alternative is the same at every prime ({{band_or_vacuum}}, {{every_level}}).</li>
  </ol>
  <h3 class="pf">Theorem 4: the modes of the links</h3>
  <ol class="steps">
    <li><b>Old and new are complements.</b> The new modes are the kernel of the incidence matrix <span class="mono">M</span>, the old ones the range of its transpose, and <span class="mono">g · g = x · Mg</span> for <span class="mono">g = M<sup>T</sup>x</span> shows they meet in zero ([[Dec31/EdgeModes/Flip|disjoint_old_new]]). The reversal preserves both.</li>
    <li><b>The old modes.</b> They split into <span class="mono">h(start) + h(end)</span>, fixed by the reversal, and <span class="mono">h(start) − h(end)</span>, negated by it. The first map is injective when no function changes sign along every link, that is, when the network is not bipartite; the second has the constants as its kernel when the network is connected. So <span class="mono">dim old = V + (V − 1)</span>.</li>
    <li><b>The reversal.</b> A function negated by the reversal is free on one link of each pair exchanged by it and zero on the fixed links, so that space has the dimension <span class="mono">(P − f)/2</span> ([[Dec31/EdgeModes/Flip|finrank_W_neg]]); the functions fixed by the reversal have the rest. Subtracting the old parts gives the two counts of Theorem 4 ({{flip_split}}).</li>
    <li><b>Connected, and not bipartite, at every pair of primes.</b> A function that is constant along every link is an eigenvector for <span class="mono">ℓ + 1</span>, and one that changes sign along every link is an eigenvector for <span class="mono">−(ℓ + 1)</span> with weighted sum zero. Ramanujan’s bound <span class="mono">2√ℓ &lt; ℓ + 1</span> leaves only the constants in the first case and zero in the second ([[Dec31/EdgeModes/EveryLevel|connected_of_ramanujan]], [[Dec31/EdgeModes/EveryLevel|nonBipartite_of_ramanujan]]).</li>
    <li><b>The involution.</b> The Fermat library has an automorphism of the function field of <span class="mono">X<sub>0</sub>(ℓ)</span> that exchanges the two maps to <span class="mono">X<sub>0</sub>(1)</span>. Its square fixes <span class="mono">j</span> and <span class="mono">j<sub>ℓ</sub></span>, which generate the field, so it is an involution; it acts on the places over two supersingular curves and exchanges their two ends ({{fricke_sq}}, {{ssNet_edge}}, {{fricke_split}}).</li>
  </ol>
  <p class="big"><b>Reading.</b> What follows is a reading, not a theorem. In the language of this project a pattern on the network is a wave, the constant vector is the vacuum, and the prime <span class="mono">q</span> is a way of taking one step. Theorem 2 then says that the fourteen waves of this small world are the fourteen modular forms of its level, and Theorem 5 that each of them, seen at one prime, is a universe that does not recollapse, while the vacuum is one that does.</p>
</section>

<section id="end-s">
  <h2>Scope</h2>
  <ul class="use">
    <li><b>Proved in Lean, on the standard axioms, with no hypothesis:</b> every statement in the five boxes. Each is in the table below with its axioms.</li>
    <li><b>Classical, and new.</b> The correspondence is due to Eichler for these matrices and to Jacquet and Langlands in general; Ramanujan’s bound for these graphs is due to Eichler, Shimura and Deligne, and the graphs themselves were studied by Pizer. What is new is a formal proof: the equality of characteristic polynomials at every prime at one level, with the pairing, and the eigenvalue statement at every level <span class="mono">Lp</span>. The proof stands on Anthropic’s Fermat library for the bad fibre of <span class="mono">J<sub>0</sub>(N)</span> and the transfer of relations. The count of the new modes by the fixed points of <span class="mono">W<sub>ℓ</sub></span> is elementary linear algebra once the involution exists.</li>
    <li><b>The figures.</b> The matrices for <span class="mono">q &gt; 2</span> in Figure 1 are the explicit tables in the tree’s Lean files. Theorem 2 is about the library’s matrices; that the two agree entry by entry is proved at <span class="mono">q = 2</span> ({{hecke_entry}}) and not written for the other primes. The figures illustrate the theorems and prove nothing.</li>
    <li><b>Not proved here.</b> At a level other than 167, that the two lists of eigenvalues are equal with multiplicities: Theorem 3 gives one inclusion. That the thirteen new modes on the links are the thirteen newforms of level 334, eigenvalue by eigenvalue: the dimensions agree, and the signs of <span class="mono">W<sub>2</sub></span> on the newforms, six of one and seven of the other, were computed in Sage, not in Lean. The count of the fixed points <span class="mono">f</span> by class numbers. The prime 167 itself, where the operator is <span class="mono">U<sub>167</sub></span>.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems in Lean</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean file.</p>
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
// Jacquet–Langlands at 167 (scripts/jl167view.py). D.B[t] is B_q(167) at q = D.P[t], row i the neighbours of curve i, read from the Lean; D.forms[r][t] is a_q of the r-th eigenform and D.poly[t] charpoly(T_q), from PARI.
const n = 15, P = D.P, R = [...Array(n).keys()], M = D.B.map(s => R.map(i => R.map(k => s.charCodeAt(i * n + k) - 48))), apply = (B, v) => B.map(r => r.reduce((s, b, k) => s + b * v[k], 0)), peak = v => Math.max(...v.map(Math.abs));
// weights with w_i B_ik = w_k B_ki: every B_q is symmetric for them
const w = Array(n).fill(0); w[0] = 1; for (let go = true; go;){ go = false; for (const i of R) for (const k of R) if (w[i] && !w[k] && M[0][i][k]){ w[k] = w[i] * M[0][i][k] / M[0][k][i]; go = true; } }
const dot = (a, b) => a.reduce((s, x, i) => s + w[i] * x * b[i], 0);
// the eigenvectors of B_2: Jacobi's rotations on its symmetric form, largest eigenvalue first
const U = (() => { const A = R.map(i => R.map(k => Math.sqrt(w[i] / w[k]) * M[0][i][k])), V = R.map(i => R.map(k => +(i === k))); for (let s = 0; s < 60; s++) for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ if (Math.abs(A[p][q]) < 1e-16) continue; const t = (A[q][q] - A[p][p]) / (2 * A[p][q]), h = (t < 0 ? -1 : 1) / (Math.abs(t) + Math.sqrt(t * t + 1)), c = 1 / Math.sqrt(h * h + 1), z = h * c; for (const k of R){ const a = A[k][p], b = A[k][q]; A[k][p] = c * a - z * b; A[k][q] = z * a + c * b; } for (const k of R){ const a = A[p][k], b = A[q][k]; A[p][k] = c * a - z * b; A[q][k] = z * a + c * b; } for (const k of R){ const a = V[k][p], b = V[k][q]; V[k][p] = c * a - z * b; V[k][q] = z * a + c * b; } }
  return R.map(r => { const v = R.map(i => V[i][r] / Math.sqrt(w[i])), m = peak(v); return { l: A[r][r], v: v.map(x => x / m) }; }).sort((a, b) => b.l - a.l); })();
// its eigenvalue under every B_q, and how far B_q u is from a multiple of u
const E = U.map(u => P.map((_, t) => dot(u.v, apply(M[t], u.v)) / dot(u.v, u.v))), blur = Math.max(...U.flatMap((u, r) => P.map((_, t) => peak(apply(M[t], u.v).map((x, i) => x - E[r][t] * u.v[i])))));
const form = E.map((e, r) => r === 0 ? -1 : D.forms.findIndex(f => Math.abs(f[0] - e[0]) < 1e-9)), gap = Math.max(...E.slice(1).flatMap((e, r) => e.map((x, t) => Math.abs(x - D.forms[form[r + 1]][t]))));
// charpoly(B_q) in exact integers (Faddeev and Le Verrier) against (X − q − 1) · charpoly(T_q)
const mulB = (A, B) => A.map(a => R.map(k => a.reduce((s, x, i) => x ? s + x * B[i][k] : s, 0n)));
function agree(t){ const A = M[t].map(a => a.map(BigInt)), c = [1n]; let X = R.map(a => R.map(b => a === b ? 1n : 0n)); for (let k = 1; k <= n; k++){ const Y = mulB(A, X), tr = R.reduce((s, a) => s + Y[a][a], 0n); c.push(-tr / BigInt(k)); X = Y.map((a, p) => a.map((v, b) => p === b ? v + c[k] : v)); }
  const f = D.poly[t].map(BigInt), e = BigInt(P[t] + 1), g = [...f, 0n].map((v, k) => v - (k ? e * f[k - 1] : 0n)); return c.length === g.length && c.every((v, k) => v === g[k]); }
let good = -1, r = 12;

// ---------- Figure 1 ----------
const place = (W, H) => { const rho = Math.max(10, Math.min(20, W / 42)); return { rho, XY: D.xy.map(([x, y]) => [rho + 26 + (W - 2 * rho - 52) * x, rho + 24 + (H - 2 * rho - 66) * y]) }; };
const label = (g, i, X, Y, rho, W) => text(g, D.j[i], X, Y + rho + 14, W < 520 ? 10.5 : 12.5, '--muted');
const G1 = canvas('g1', W => Math.max(300, Math.min(W * .56, 470)), (g, W, H) => { const { rho, XY } = place(W, H), B = M[0], u = U[r].v;
  for (const i of R) for (const k of R) if (k > i && (B[i][k] || B[k][i])) seg(g, XY[i], XY[k], '--muted', 1.4);
  for (const i of R) if (B[i][i]){ g.strokeStyle = css('--muted'); g.lineWidth = 1.4; g.beginPath(); g.arc(XY[i][0], XY[i][1] + (i ? -1 : 1) * rho * 1.25, rho * .8, 0, TAU); g.stroke(); }
  for (const i of R){ const [X, Y] = XY[i]; g.fillStyle = css('--panel'); g.strokeStyle = css('--muted'); g.lineWidth = 1.5; g.beginPath(); g.arc(X, Y, rho, 0, TAU); g.fill(); g.stroke(); disc(g, [X, Y], (rho - 1) * Math.sqrt(Math.abs(u[i])), u[i] >= 0 ? '--s1' : '--s2'); label(g, i, X, i ? Y : Y - 2 * rho - 18, rho, W); } });
const G2 = canvas('g2', W => Math.max(210, Math.min(W * .34, 290)), (g, W, H) => { const L = 50, x = i => L + 14 + (W - L - 30) * i / (P.length - 1), y = v => (H - 24) / 2 - v * ((H - 24) / 2 - 16), e = E[r], f = r ? D.forms[form[r]] : null;
  g.globalAlpha = .09; g.fillStyle = css('--s3'); g.fillRect(L, y(1), W - L - 4, y(-1) - y(1)); g.globalAlpha = 1;
  [[1, '2√q'], [0, '0'], [-1, '−2√q']].forEach(([v, t]) => { seg(g, [L, y(v)], [W - 4, y(v)], '--line', 1); text(g, t, L - 6, y(v) + 4, 12, '--muted', 'right'); });
  P.forEach((q, i) => { const v = e[i] / (2 * Math.sqrt(q)), c = Math.min(1.12, v); seg(g, [x(i), y(0)], [x(i), y(c)], '--s1', 1.2); if (f){ g.strokeStyle = css('--s2'); g.lineWidth = 2; g.beginPath(); g.arc(x(i), y(f[i] / (2 * Math.sqrt(q))), W < 520 ? 5 : 7, 0, TAU); g.stroke(); }
    if (v > 1.12){ g.fillStyle = css('--s1'); g.beginPath(); g.moveTo(x(i) - 5, y(c) + 5); g.lineTo(x(i), y(c) - 5); g.lineTo(x(i) + 5, y(c) + 5); g.fill(); } else disc(g, [x(i), y(v)], W < 520 ? 2.6 : 3.6, '--s1');
    if (W >= 520 || i % 2 === 0) text(g, q, x(i), H - 6, W < 520 ? 10.5 : 12, '--muted'); }); });
function say1(){ const ex = good < 0 ? 'Comparing the characteristic polynomials…' : `In exact integers, charpoly(B_q) = (X − q − 1) · charpoly(T_q) at ${good} of the ${P.length} primes.`, gold = r && D.gold[form[r]];
  $('f1s').textContent = (r ? `Eigenvalue ${num(E[r][0], 3)} at 2${gold ? ', one of the golden pair' : ''}. The vector is an eigenvector of all ${P.length} matrices (largest residual ${blur.toExponential(1)}), and over the fourteen vectors and ${P.length} primes its eigenvalues differ from the form’s coefficients by at most ${gap.toExponential(1)}. ` : 'The constant vector: its eigenvalue is q + 1 at every prime, above the band. It accounts for the factor X − (q + 1). ') + ex;
  [...$('f1c').children].forEach((b, i) => b.setAttribute('aria-pressed', i === r)); G1.go(); G2.go(); }
$('f1c').innerHTML = U.map((u, i) => `<button data-r="${i}">${i && D.gold[form[i]] ? (u.l > 0 ? '1/φ' : '−φ') : i ? num(u.l, 3) : '3'}</button>`).join('');
$('f1c').onclick = e => { const b = e.target.closest('button'); if (b){ r = +b.dataset.r; say1(); } };
say1(); setTimeout(() => { good = P.filter((_, t) => agree(t)).length; document.body.dataset.check = JSON.stringify({ blur, gap, good, pairs: new Set(form.slice(1)).size }); say1(); }, 60);

// ---------- Figure 2. The 42 links: D.L = [src, tgt, flp] of RH.EdgeModes ----------
const [LS, LT, LF] = D.L, NE = 42, EE = [...Array(NE).keys()];
// reduced echelon form (small integers, doubles are exact enough); one null vector for each free column, in the column order given
function nul(rows, m, ord){ const A = rows.map(x => ord.map(c => x[c])), piv = []; let r0 = 0; for (let c = 0; c < m && r0 < A.length; c++){ let p = -1; for (let i = r0; i < A.length; i++) if (Math.abs(A[i][c]) > 1e-9 && (p < 0 || Math.abs(A[i][c]) > Math.abs(A[p][c]))) p = i; if (p < 0) continue; [A[r0], A[p]] = [A[p], A[r0]]; const v = A[r0][c]; A[r0] = A[r0].map(x => x / v); for (let i = 0; i < A.length; i++) if (i !== r0 && Math.abs(A[i][c]) > 1e-12){ const f = A[i][c]; A[i] = A[i].map((x, k) => x - f * A[r0][k]); } piv.push(c); r0++; }
  const out = []; for (let c = 0; c < m; c++) if (!piv.includes(c)){ const v = Array(m).fill(0); v[ord[c]] = 1; piv.forEach((p, i) => { v[ord[p]] = -A[i][c]; }); out.push(v); } return out; }
const rank = rows => rows[0].length - nul(rows, rows[0].length, [...Array(rows[0].length).keys()]).length;
const inc = [...R.map(v => EE.map(e => +(LS[e] === v))), ...R.map(v => EE.map(e => +(LT[e] === v)))], turn = s => EE.map(e => EE.map(k => +(k === LF[e]) - s * +(k === e)));
// a basis of the new modes with ι = s, made of vectors on few links: many orders of the columns, then the shortest independent ones
function modes(s){ const rows = [...inc, ...turn(s)], seen = new Map(); let sd = 7; const rnd = () => (sd = (sd * 48271) % 2147483647) / 2147483647; for (let k = 0; k < 90; k++){ const ord = EE.slice(); if (k) for (let i = NE - 1; i > 0; i--){ const j = Math.floor(rnd() * (i + 1)); [ord[i], ord[j]] = [ord[j], ord[i]]; } for (let v of nul(rows, NE, ord)){ const h = peak(v), f = v.find(x => Math.abs(x) > 1e-9); v = v.map(x => Math.abs(x) < 1e-9 ? 0 : x / h * Math.sign(f)); seen.set(v.map(x => x.toFixed(3)).join(), v); } }
  const all = [...seen.values()].sort((a, b) => a.filter(x => x).length - b.filter(x => x).length), B = []; for (const v of all) if (rank([...B, v]) > B.length) B.push(v); return B; }
const MD = { '-1': modes(-1), '1': modes(1) }, dims = [rank(inc), NE - rank(inc), MD[1].length, MD[-1].length], pairs = EE.filter(e => LF[e] >= e);
let kind = -1, which = Math.min(2, MD[-1].length - 1);
const ED = canvas('ed', W => Math.max(300, Math.min(W * .56, 470)), (g, W, H) => { const { rho, XY } = place(W, H), mode = MD[kind][which], flow = kind < 0, rn = rho * .55;
  for (const e of pairs){ const a = LS[e], b = LT[e], v = mode[e], on = Math.abs(v) > 1e-9, col = !on ? '--muted' : flow ? '--s3' : v > 0 ? '--s1' : '--s2', wd = on ? 2.5 + 5 * Math.abs(v) : LF[e] === e ? 3 : 1.2; g.globalAlpha = on ? .95 : LF[e] === e ? .7 : .45;
    if (a !== b){ seg(g, XY[a], XY[b], col, wd); if (on && flow){ const [p, q] = v > 0 ? [XY[a], XY[b]] : [XY[b], XY[a]], m = [(p[0] + q[0]) / 2, (p[1] + q[1]) / 2], d = Math.hypot(q[0] - p[0], q[1] - p[1]), ux = (q[0] - p[0]) / d, uy = (q[1] - p[1]) / d, s = Math.min(d / 4, 5 + 3 * Math.abs(v)); g.fillStyle = css(col); g.beginPath(); g.moveTo(m[0] + ux * s, m[1] + uy * s); g.lineTo(m[0] - ux * s - uy * s * .8, m[1] - uy * s + ux * s * .8); g.lineTo(m[0] - ux * s + uy * s * .8, m[1] - uy * s - ux * s * .8); g.fill(); } }
    else { const dir = a ? -1 : 1, cx = XY[a][0], cy = XY[a][1] + dir * (rn + rho * .9), lr = rho * .9; g.strokeStyle = css(col); g.lineWidth = wd; g.beginPath(); g.arc(cx, cy, lr, 0, TAU); g.stroke(); if (on && flow){ const sg = v > 0 ? 1 : -1, ty = cy + dir * lr, s = 6 + 4 * Math.abs(v); g.fillStyle = css(col); g.beginPath(); g.moveTo(cx + sg * s, ty); g.lineTo(cx - sg * s, ty - s * .8); g.lineTo(cx - sg * s, ty + s * .8); g.fill(); } } }
  g.globalAlpha = 1; for (const i of R){ const [X, Y] = XY[i]; g.fillStyle = css('--panel'); g.strokeStyle = css('--muted'); g.lineWidth = 1.5; g.beginPath(); g.arc(X, Y, rn, 0, TAU); g.fill(); g.stroke(); label(g, i, X, i ? Y : Y - 2 * rn - 18, rn, W); } });
function say2(){ const mode = MD[kind][which], bad = peak(inc.map(x => x.reduce((s, c, e) => s + c * mode[e], 0))), m = pairs.filter(e => Math.abs(mode[e]) > 1e-9).length, flip = Math.max(...EE.map(e => Math.abs(mode[LF[e]] - kind * mode[e])));
  $('f2s').textContent = `Computed from the 42 links: the incidence matrix has rank ${dims[0]}, so ${dims[0]} old modes and ${dims[1]} new; on the new modes ι = +1 on ${dims[2]} and ι = −1 on ${dims[3]}. Shown: mode ${which + 1} of ${MD[kind].length} with ι = ${kind < 0 ? '−1' : '+1'}, on ${m} of the 22 links; the largest sum at a curve is ${bad.toExponential(0)}.`;
  Object.assign(ED.c.dataset, { dims: dims.join(), ok: bad < 1e-9 && flip < 1e-9 }); document.querySelectorAll('#f2c button').forEach(b => b.setAttribute('aria-pressed', +b.dataset.k === kind && +b.dataset.i === which)); ED.go(); }
$('f2c').innerHTML = [-1, 1].map(k => `<span class="grp"><span>ι = ${k < 0 ? '−1' : '+1'}</span>` + MD[k].map((_, i) => `<button data-k="${k}" data-i="${i}">${i + 1}</button>`).join('') + '</span>').join('');
$('f2c').onclick = e => { const b = e.target.closest('button'); if (b){ kind = +b.dataset.k; which = +b.dataset.i; say2(); } };
say2();
const again = () => ALL.forEach(o => o.go()); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', again); new MutationObserver(again).observe(document.documentElement, {attributes: true, attributeFilter: ['data-theme']});
})();
'''

if __name__ == '__main__':
    main()
