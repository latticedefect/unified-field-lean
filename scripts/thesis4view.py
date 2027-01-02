#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""scripts/thesis4view.py — write dag/viewer/thesis4.html: thesis chapter 4, the substrate: the theorems behind it, and apart from them what the chapter takes them to mean.

The page, in the order of its sections: the question; six theorems with their hypotheses (`RH.ThesisCh4`, Vendor/Whole/Dec31/ThesisCh4): golden extremality (`extremal_ratio`, `extremal_even`, `golden_extremality_iff`); the contact switch of the jitterbug
(`contact_switch`, `tetra_gram_det`); E₈ as fifteen frames of sixteen (`neighbours_card`, `partition`, `other_block_neighbours`, `block_quotient`); the golden projection (`two_shells`, `rung_operator`, `frames_split_by_fold`);
the isogeny matrix at seven primes (`charpoly_eq`, `cascade_golden`, `lepton_no_golden`, `krein_ladder`); the golden plane and the block of twelve (`golden_off_cm`, `core_charpoly`, `clock_obstruction`). Then the chapter's reading, what the theorems give, the proofs, the scope.
Four figures: the horizons and their extremal ratio; the jitterbug; the 240 roots with the fifteen sets and the projection at an angle (the lists are read from RootGraph.lean); the eigenvalues at the seven primes, computed from the curves, and those of the block of twelve.
Theorems are read from the Lean files on every run, with their axioms (dag/viewer/thesis4.axioms.out, which `--axioms` rewrites, one Lean process under scripts/memguard.sh). No library, no network. Run from the repo root with /usr/bin/python3."""
import html, json, math, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
sys.path.insert(0, P('scripts'))
import racketview as RV, receiptlib as RL, viewer_nav, jl167view as J, re, ssnetworks as SS

OUT, AXF = P('dag', 'viewer', 'thesis4.html'), P('dag', 'viewer', 'thesis4.axioms.out')
CITED = [('ThesisCh4/Substrate', ['extremal_ratio', 'extremal_even', 'phi_add_inv', 'golden_extremality_iff', 'contact_switch', 'tetra_gram_det', 'clock_obstruction']), ('ThesisCh4/FrameworkJoins2', ['cubocta_grounded']),
         ('ThesisCh4/RootGraph', ['neighbours_card', 'root_field', 'partition', 'block_independent', 'other_block_neighbours', 'block_quotient']), ('ThesisCh4/H4Items', ['two_shells', 'rung_operator']), ('ThesisCh4/FoldShells', ['frames_split_by_fold']),
         ('ThesisCh4/CharPoly', ['charpoly_eq', 'orbitB_four_eight']), ('ThesisCh4/OrbitThreshold', ['no_eigenvalue_on_threshold']), ('ThesisCh4/Cascade', ['cascade_golden', 'lepton_no_golden']), ('ThesisCh4/Signatures', ['krein_ladder']),
         ('ThesisCh4/GoldenCore', ['golden_off_cm', 'core_golden']), ('ThesisCh4/Spectrum167', ['det_B', 'fricke_minus', 'core_charpoly', 'core_det'])]



def frames():
    """The fifteen orthogonal frames of E₈, sixteen roots each (coordinates doubled), from RootGraph.lean."""
    t = open(P('Vendor/Whole/Dec31/ThesisCh4/RootGraph.lean'), encoding='utf-8').read()
    F = [[[int(x) for x in v.split(',')] for v in re.findall(r'!\[([-\d, ]+)\]', re.search(r'def blkList%d : .*? := \[(.*?)\]\n' % k, t, re.S).group(1) + ']')] for k in range(15)]
    if any(len(f) != 16 or any(len(v) != 8 for v in f) for f in F) or len({tuple(v) for f in F for v in f}) != 240:
        sys.exit('thesis4: RootGraph.lean does not give fifteen frames of sixteen')
    return F


def levels():
    """The tones of the step at 2 on the supersingular curves at the chapter's seven levels."""
    out = {}
    for q in (23, 67, 107, 167, 197, 263, 349):
        _, _, B, w, _ = SS.network(q)
        n = len(B)
        A = [[math.sqrt(w[k] / w[i]) * B[i][k] for k in range(n)] for i in range(n)]
        if max(abs(A[i][k] - A[k][i]) for i in range(n) for k in range(n)) > 1e-9:
            A = [[math.sqrt(w[i] / w[k]) * B[i][k] for k in range(n)] for i in range(n)]
        if max(abs(A[i][k] - A[k][i]) for i in range(n) for k in range(n)) > 1e-9:
            sys.exit(f'thesis4: the network at {q} is not balanced')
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
        out[q] = [round(A[i][i], 9) for i in range(n)]
    return out


def by_file(body):
    """`[[Folder/File|name]]` becomes a link to Vendor/Whole/Folder/File.lean, after a check that the file declares that name."""
    def link(m):
        f, n = m.group(1), m.group(2)
        with open(P('Vendor/Whole/' + f + '.lean'), encoding='utf-8') as h:
            if not re.search(r'(?m)^(?:theorem|lemma|def|abbrev|structure)\s+' + re.escape(n) + r'\b', h.read()):
                sys.exit(f'thesis4: Vendor/Whole/{f}.lean has no declaration {n}')
        return f'<a class="mono" href="../../Vendor/Whole/{f}.lean">{html.escape(n)}</a>'
    return re.sub(r'\[\[([\w/]+)\|(\w+)\]\]', link, body)


def main():
    T = RV.theorems('thesis4', 'Vendor/Whole/Dec31/', CITED, AXF)
    blob = {'B': {'2': J.network()[0][2]}, 'xy': J.layout(J.network()[0][2]), 'F': frames(), 'L': levels()}
    footer = ('Generated by <span class="mono">scripts/thesis4view.py</span>; the theorems are read from the Lean files on every run, the axioms from <span class="mono">dag/viewer/thesis4.axioms.out</span>. '
              'The figures are computed in this page from the definitions in the Lean files; they illustrate the theorems and prove nothing.')
    out = RL.page('thesis4.html', 'What is space made of? (thesis chapter 4)', [('ask-s', 'The question'), ('thm-m', 'The theorems'), ('read-s', 'The reading'), ('use-s', 'What it gives'), ('proof-s', 'The proofs'), ('end-s', 'Scope'), ('thm-s', 'Lean')],
                  RV.fill('thesis4', RV.CSS + by_file(BODY), T), footer, blob, SCRIPT)
    with open(OUT, 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'thesis4: {len(T)} theorems named, all on the standard axioms; wrote dag/viewer/thesis4.html ({len(out) // 1024} KB)')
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
.ctl input[type=range]{width:min(260px,44vw);accent-color:var(--s1)} .say{font-size:15px;line-height:1.5;min-height:2.6em} #thm-m h3{font-size:18px;margin:30px 0 10px}</style>
<section id="ask-s">
  <h2>The question</h2>
  <p class="lead">A crystal looks smooth until you look closely, and then it is one small piece repeated. Chapter 4 of the thesis asks whether space is like that, and if it is, what the piece must be. The question is older than the thesis and has no accepted answer. What the chapter does is to fix three demands. The piece must be able to rotate and hold matter, it must be able to shrink from more dimensions down to ours, and its counting must lead to one particular table of fifteen rows, because the rest of the thesis runs on that table.</p>
  <p class="big">The mathematics that comes out of the three demands is proved in Lean and stands on its own. It concerns rotating black holes in eight dimensions, the twelve neighbours of a ball in a close packing, the 240 shortest vectors of the lattice <span class="mono">E₈</span> and their projection to four dimensions, and the matrix <span class="mono">B₂(167)</span> of the 2-isogenies between the fifteen supersingular elliptic curves in characteristic 167. In all of them the same quadratic equation appears, <span class="mono">x² + x − 1 = 0</span>, whose roots are <span class="mono">1/φ</span> and <span class="mono">−φ</span> for the golden ratio <span class="mono">φ</span>. That these objects are parts of one thing, and that the thing is space, is the chapter’s proposal. This page keeps the two apart.</p>
</section>

<section id="thm-m">
  <h2>The theorems</h2>
  <h3>The cell and its motion</h3>
  <div class="thmbox" id="cell-s" style="scroll-margin-top:64px">
    <p><b>Theorem 1 (the extremal hole in <span class="mono">d</span> dimensions).</b> The horizons of a Myers–Perry black hole that rotates equally, with parameter <span class="mono">a</span>, in all its <span class="mono">N</span> planes are the roots of</p>
    <div class="eq"><i>X</i>(<i>r</i>) = (<i>r</i>² + <i>a</i>²)<sup><i>N</i></sup> − <i>μ r<sup>p</sup></i>.</div>
    <p>If <span class="mono">X</span> has a double root at <span class="mono">r₀ &gt; 0</span>, where the outer and the inner horizon meet, then <span class="mono">2N r₀² = p(r₀² + a²)</span> ({{extremal_ratio}}). In an even dimension <span class="mono">d ≥ 4</span>, where <span class="mono">N = (d − 2)/2</span> and <span class="mono">p = 1</span>, this is <span class="mono">(r₀/a)² = 1/(d − 3)</span> ({{extremal_even}}). Since <span class="mono">φ + 1/φ = √5</span> ({{phi_add_inv}}), the value <span class="mono">r₀/a = 1/(φ + 1/φ)</span> occurs for <span class="mono">d = 8</span> and for no other dimension ({{golden_extremality_iff}}).</p>
  </div>
  <div class="ctl"><label>dimension d <input id="dm" type="range" min="4" max="20" step="2" value="8"></label><label>spin, as a share of the largest <input id="sp" type="range" min="0.3" max="1" step="0.001" value="0.9"></label></div>
  <div class="chart"><canvas id="hz" role="img" aria-label="the two horizons of an equally spinning hole, and the ratio of radius to spin at the extremal point in each even dimension"></canvas><p class="say" id="f1s"></p></div>
  <p class="fcap"><b>Figure 1.</b> Theorem 1, computed in the page. Left: the <span class="ax1">outer</span> and <span class="ax2">inner</span> horizon for <span class="mono">μ = 1</span>. Right: <span class="mono">r₀/a = 1/√(d − 3)</span> at the largest spin, for the even dimensions; the dashed line is <span class="mono">1/√5</span>.</p>

  <div class="thmbox" id="jit-s" style="scroll-margin-top:64px">
    <p><b>Theorem 2 (the contact switch).</b> In the close packing of balls in three dimensions each ball touches twelve others, whose centres are the vertices of a cuboctahedron, with 24 edges and 8 triangles ({{cubocta_grounded}}). Move the twelve points to <span class="mono">(±1, ±t, 0)</span> and its cyclic permutations; <span class="mono">t = 1</span> is the cuboctahedron and <span class="mono">t = 0</span> the octahedron. The squared distance of neighbours along a triangle is <span class="mono">2(t² − t + 1)</span>, and that of the pairs across a square which approach each other is <span class="mono">4t²</span>. They are equal exactly when</p>
    <div class="eq"><i>t</i>² + <i>t</i> − 1 = 0</div>
    <p>({{contact_switch}}), that is at <span class="mono">t = 1/φ</span>, where the points form a regular icosahedron and each has five nearest neighbours in place of four. The tetrahedron spanned by the centre and one triangle has Gram determinant <span class="mono">(1 + t³)²</span> ({{tetra_gram_det}}), so it is not flattened anywhere on the way.</p>
  </div>
  <div class="ctl"><label>t <input id="jt" type="range" min="0" max="1" step="0.001" value="0.8"></label><button id="jg">t = 1/φ</button></div>
  <div class="chart"><canvas id="jb" role="img" aria-label="the twelve points at the parameter t, and the two squared distances against t"></canvas><p class="say" id="f2s"></p></div>
  <p class="fcap"><b>Figure 2.</b> Theorem 2, computed in the page. Left: the twelve points, with the edges <span class="ax1">along the triangles</span> and <span class="ax2">across the squares</span>; the nearer of the two classes is drawn strongly. Right: the two squared distances against <span class="mono">t</span>.</p>

  <h3>E₈</h3>
  <div class="thmbox" id="pack-s" style="scroll-margin-top:64px">
    <p><b>Theorem 3 (240 = 15 × 16).</b> Call two roots of <span class="mono">E₈</span>, normalised to length <span class="mono">√2</span>, neighbours if their inner product is 1.</p>
    <p>(a) Each root has 56 neighbours ({{neighbours_card}}), and they add up to 28 times the root. As a <span class="mono">240 × 8</span> matrix <span class="mono">X</span> the roots satisfy <span class="mono">XᵀX = 60</span> and <span class="mono">AX = 28X</span>, with <span class="mono">A</span> the adjacency matrix ({{root_field}}).</p>
    <p>(b) The roots are the disjoint union of fifteen sets of sixteen, each consisting of eight mutually orthogonal lines ({{partition}}). A root has no neighbour in its own set ({{block_independent}}) and exactly four in each of the other fourteen ({{other_block_neighbours}}).</p>
    <p>(c) So the average of <span class="mono">A</span> over the fifteen sets is the matrix with 0 on the diagonal and 4 elsewhere ({{block_quotient}}).</p>
  </div>
  <div class="thmbox" id="fold-s" style="scroll-margin-top:64px">
    <p><b>Theorem 4 (the golden projection).</b> There is a four-dimensional subspace on which the 240 roots have only two squared lengths, <span class="mono">1 + 1/√5</span> and <span class="mono">1 − 1/√5</span>, with 120 roots each; the ratio is <span class="mono">φ²</span> ({{two_shells}}). There is an integer matrix <span class="mono">C</span>, invertible over <span class="mono">ℤ</span> and preserving the lattice, with</p>
    <div class="eq"><i>C</i>² = <i>C</i> + 1,</div>
    <p>whose action on the projection is multiplication by <span class="mono">φ</span>, and on the complementary projection by <span class="mono">−1/φ</span> ({{rung_operator}}). Each of the fifteen sets of Theorem 3 has eight roots of each length ({{frames_split_by_fold}}).</p>
  </div>
  <div class="ctl"><button id="pf">another root</button><label>angle of the projection <input id="ft" type="range" min="0" max="90" step="0.05" value="35"></label><button id="fg">tan = φ</button></div>
  <div class="chart"><canvas id="e8" role="img" aria-label="the 240 roots in the Coxeter plane with the neighbours of one root, the number of its neighbours in each of the fifteen sets, and the lengths of the roots under a projection to four dimensions"></canvas><p class="say" id="f3s"></p></div>
  <p class="fcap"><b>Figure 3.</b> Theorems 3 and 4, computed in the page from the lists in the Lean. Left: the 240 roots in the Coxeter plane, a <span class="ax2">root</span> and its <span class="ax1">56 neighbours</span>; press another root to choose it. Below it, the number of neighbours in each of the fifteen sets. Right: the roots written as <span class="mono">a + bφ</span> with <span class="mono">a, b</span> in four dimensions, at the distance <span class="mono">|a cos θ + b sin θ|</span> from the centre, for the chosen angle <span class="mono">θ</span>; below it, how many different distances there are at each angle.</p>

  <h3>The table of fifteen</h3>
  <div class="thmbox" id="net-s" style="scroll-margin-top:64px">
    <p><b>Theorem 5 (the isogeny matrix at 167 and at six other primes).</b> For a prime <span class="mono">p</span> let <span class="mono">B₂(p)</span> count the 2-isogenies between the supersingular elliptic curves in characteristic <span class="mono">p</span>.</p>
    <p>(a) <span class="mono">B₂(167)</span> is a <span class="mono">15 × 15</span> matrix with characteristic polynomial</p>
    <div class="eq">(<i>T</i> − 3)(<i>T</i>² + <i>T</i> − 1) <i>Q</i>(<i>T</i>), &nbsp; deg <i>Q</i> = 12</div>
    <p>({{charpoly_eq}}). It has no eigenvalue with <span class="mono">|λ| = 2</span> ({{no_eigenvalue_on_threshold}}); of the twelve roots of <span class="mono">Q</span> four have <span class="mono">|λ| &gt; 2</span> and eight have <span class="mono">|λ| &lt; 2</span> ({{orbitB_four_eight}}). Its determinant is −27 ({{det_B}}).</p>
    <p>(b) <span class="mono">1/φ</span> and <span class="mono">−φ</span> are eigenvalues of <span class="mono">B₂(p)</span> for <span class="mono">p = 23, 67, 107, 167</span>, where there are 3, 6, 10 and 15 curves ({{cascade_golden}}), and are not for <span class="mono">p = 197, 263, 349</span> ({{lepton_no_golden}}). The numbers of positive and negative eigenvalues at the seven primes are (2, 1), (3, 3), (5, 5), (8, 7), (9, 8), (11, 12), (15, 14), and 0 is never one ({{krein_ladder}}).</p>
  </div>
  <div class="thmbox" id="core-s" style="scroll-margin-top:64px">
    <p><b>Theorem 6 (the golden plane at 167).</b> (a) The eigenvectors for <span class="mono">1/φ</span> and <span class="mono">−φ</span> span a plane of vectors supported on four curves. They vanish at the four curves over <span class="mono">𝔽₁₆₇</span> with <span class="mono">j = 1728, 0, −3375, 8000</span> ({{golden_off_cm}}), and the Frobenius conjugation of the curves, which fixes the other eleven, acts on the plane as −1 ({{fricke_minus}}).</p>
    <p>(b) Remove the curves with <span class="mono">j = 1728, 0, −3375</span>. The remaining <span class="mono">12 × 12</span> block has characteristic polynomial <span class="mono">(T² + T − 1)Q₁₀(T)</span> and determinant 21 ({{core_charpoly}}, {{core_det}}): the golden pair is unchanged ({{core_golden}}).</p>
    <p>(c) A real <span class="mono">2 × 2</span> matrix that commutes with a rotation of order three has discriminant at most 0 ({{clock_obstruction}}). The action on the golden plane has discriminant 5, so it commutes with no such rotation.</p>
  </div>
  <div class="ctl" id="lv" role="group" aria-label="the prime"></div>
  <div class="chart"><canvas id="tn" role="img" aria-label="the eigenvalues of the isogeny matrix at the chosen prime, and at 167 those of the twelve-curve block"></canvas><p class="say" id="f4s"></p></div>
  <p class="fcap"><b>Figure 4.</b> Theorems 5 and 6. The eigenvalues of <span class="mono">B₂(p)</span>, computed from the curves; <span class="ax2">orange</span>, the pair <span class="mono">1/φ, −φ</span> when it is there. For <span class="mono">p = 167</span> the lower line has the eigenvalues of the block of twelve. The dashed lines are <span class="mono">±2</span>.</p>
</section>

<section id="read-s">
  <h2>The chapter’s reading</h2>
  <p class="big">None of what follows is a theorem. It is what the chapter proposes that the theorems mean.</p>
  <ul class="use">
    <li><b>The cell of space</b> is the extremal hole of Theorem 1. In eight dimensions it rotates in three planes and has one direction left over. The chapter takes the three planes for the three colours of the strong force and the remaining direction for the origin of time. The golden value of <span class="mono">r₀/a</span> is used as a selection rule: it is assumed, and eight follows.</li>
    <li><b>The crystal</b> is the packing by <span class="mono">E₈</span>, and <b>gravity</b> is its compression, of which the motion in Theorem 2 is the three-dimensional picture. A unit of matter is the tetrahedron that the motion never flattens.</li>
    <li><b>What we see</b> is the projection of Theorem 4, and the step from one shell to the other, multiplication by <span class="mono">φ</span>, is the step of a clock.</li>
    <li><b>The operator</b> that the cell carries is <span class="mono">B₂(167)</span>. The primes 23, 67, 107, 167 are the stages in the growth of the cell, and the three at which the golden pair is missing are assigned to the charged leptons. Removing three curves stands for what the network sheds when it is compressed, following a computation of Ricci flow in the chapter.</li>
    <li><b>The clock has not started.</b> Three colours suggest a symmetry of order three, and Theorem 6(c) says that the golden plane does not admit one. The chapter concludes that something must break before time begins, and passes the question to <a href="chapter5.html">chapter 5</a>.</li>
  </ul>
  <p class="big">The chapter also tested an identification and withdrew it. It asked whether the fifteen curves are the fifteen sets of roots, with <span class="mono">B₂(167)</span> as the average of the root graph. Theorem 3(c) settles this: the average is the same for any such partition and is not <span class="mono">B₂(167)</span>. Nothing proved so far maps the roots to the curves. They share the number fifteen and the field <span class="mono">ℚ(√5)</span>.</p>
</section>

<section id="use-s">
  <h2>What it gives</h2>
  <ul class="use">
    <li><b>A count that explains itself.</b> The numbers 56, 28, 4 and 8 + 8 in Theorems 3 and 4 are usually found by listing. Here they all follow from one identity, that the outer products of the vectors in a set add up to a multiple of the identity, applied to the whole root system or to one of the fifteen sets.</li>
    <li><b>E₈ as a lattice over the golden integers.</b> The matrix <span class="mono">C</span> makes the eight-dimensional lattice over <span class="mono">ℤ</span> a four-dimensional one over <span class="mono">ℤ[φ]</span>, the icosians. The two lengths of Theorem 4 are the two real embeddings of that ring.</li>
    <li><b>The golden pair is a modular form.</b> An eigenvalue pair <span class="mono">1/φ, −φ</span> of <span class="mono">B₂(p)</span> belongs to a form of weight 2 and level <span class="mono">p</span> with coefficients in <span class="mono">ℚ(√5)</span>. Theorem 5(b) says at which of the seven levels there is one with this coefficient at 2. The correspondence for every prime and level is on <a href="jl167.html">Fifteen curves, fourteen waves</a>.</li>
    <li><b>A local mode of a global operator.</b> The golden eigenvectors live on four of fifteen curves, so they survive the removal of curves elsewhere. For the other twelve eigenvalues nothing of the kind holds.</li>
  </ul>
</section>

<section id="proof-s">
  <h2>The proofs</h2>
  <ol class="steps">
    <li><b>Theorem 1.</b> Multiply <span class="mono">X′(r₀) = 0</span> by <span class="mono">r₀</span>, replace <span class="mono">μr₀<sup>p</sup></span> by <span class="mono">(r₀² + a²)<sup>N</sup></span> and cancel the common factor. The last step is the equation <span class="mono">d − 3 = 5</span>.</li>
    <li><b>Theorem 2.</b> The two distances are read from the coordinates, and their difference is <span class="mono">2(t² + t − 1)</span>.</li>
    <li><b>Theorem 3.</b> The lattice is integral, so two roots have inner product 2, 1, 0, −1 or −2, and ±2 only for a root with itself or its negative. If a set <span class="mono">S</span> of roots, closed under negation, has <span class="mono">∑γγᵀ = c</span>, then summing the squares of the inner products with a fixed root <span class="mono">α</span> gives the number of its neighbours in <span class="mono">S</span>. For all roots <span class="mono">c = 60</span> and the number is 56. For a set of eight orthogonal lines <span class="mono">c = 4</span>, and the number is 0 if <span class="mono">α</span> belongs to the set and 4 if it does not. The fifteen sets are written down: seven come from the partition of the pairs of eight points into seven perfect matchings, and eight are cosets of the extended Hamming code.</li>
    <li><b>Theorem 4.</b> The projection is that of Moody and Patera and of Elser and Sloane, in Moxness’s coordinates. In these a root has the squared length <span class="mono">A + Bφ</span> with integers <span class="mono">(A, B)</span> that take two values. The division of each set into 8 + 8 needs only that the projector has trace 4: the squared lengths in a set then add up to 8, half of them longer and half shorter than the mean ([[Dec31/ThesisCh4/RootGraph|frame_shell_split]]).</li>
    <li><b>Theorem 5.</b> The stated polynomial annihilates the matrix. One coordinate vector together with its first fourteen images under <span class="mono">B₂</span> is a basis, shown by an explicit integer inverse up to a factor, so no polynomial of degree below 15 annihilates the matrix; by the theorem of Cayley and Hamilton the two monic polynomials of degree 15 agree. The places of the roots follow from changes of sign on a grid of rational points. At 197, 263 and 349 an integer matrix <span class="mono">M</span> with <span class="mono">M(B₂² + B₂ − 1) = d ≠ 0</span> excludes the golden pair.</li>
    <li><b>Theorem 6.</b> (a) and the last statement of (b) are evaluations on the two vectors <span class="mono">e₄ − e₆</span> and <span class="mono">e₇ − e₈</span>. The characteristic polynomial of the block is found as in Theorem 5. For (c), a real matrix that commutes with a rotation <span class="mono">R</span> of order three is <span class="mono">a + bR</span>, with discriminant <span class="mono">−3b²</span>.</li>
  </ol>
</section>

<section id="end-s">
  <h2>Scope</h2>
  <ul class="use">
    <li><b>Proved in Lean,</b> with no hypothesis beyond those stated: Theorems 1 to 6.</li>
    <li><b>Classical.</b> The black holes of Myers and Perry; the jitterbug, named by Buckminster Fuller, and the icosahedron at <span class="mono">1/φ</span>; the root system and its golden projection; supersingular isogeny matrices, known as Brandt matrices.</li>
    <li><b>New here.</b> The proof of Theorem 3 without listing pairs, and the even division of every set between the two shells; the exact spectra at the seven levels, and the golden plane at 167 with its support, its sign under Frobenius and its survival in the block of twelve.</li>
    <li><b>What the repetition of φ proves.</b> Theorems 1, 2, 4 and 5 each contain the equation <span class="mono">x² + x − 1 = 0</span> for a reason of its own. No theorem derives one of them from another.</li>
    <li><b>Open in the chapter.</b> One law of motion from which the cell, its compression and the operator follow together. A map between the lattice and the isogeny graph. Why the level should be 167.</li>
  </ul>
  <p class="big">Next: <a href="chapter5.html">chapter 5</a>, on the matrix as a law of motion, and <a href="thesis6.html">chapter 6</a>, on the number that the thesis derives from it.</p>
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
// Thesis chapter 4 (scripts/thesis4view.py).
const PHI = (1 + Math.sqrt(5)) / 2, still = matchMedia('(prefers-reduced-motion: reduce)').matches, dot = (a, b) => a.reduce((s, x, i) => s + x * b[i], 0);
// ---------- Figure 1: X(r) = (r² + a²)^N − μ r, N = (d − 2)/2, μ = 1 ----------
let HZ_ = null; const HZ = canvas('hz', W => W >= 640 ? 290 : 560, (g, W, H) => { if (!HZ_) return; const { d, ro, ri, top } = HZ_, wide = W >= 640, B = wide ? [[0, 0, W * .42, H], [W * .46, 0, W * .54, H]] : [[0, 0, W, 270], [0, 285, W, 275]];
  { const [x0, y0, w, h] = B[0], x = x0 + w / 2, y = y0 + h / 2 + 8, s = (h / 2 - 26) / 1.0; text(g, 'the two horizons', x, y0 + 13, 12.5, '--ink'); g.fillStyle = css('--ink'); g.globalAlpha = .07; g.beginPath(); g.arc(x, y, ro * s, 0, TAU); g.fill(); g.globalAlpha = 1; [[ro, '--s1', 4], [ri, '--s2', top ? 1.6 : 4]].forEach(([r, c, k]) => { g.strokeStyle = css(c); g.lineWidth = k; g.beginPath(); g.arc(x, y, Math.max(1, r * s), 0, TAU); g.stroke(); }); }
  { const [x0, y0, w, h] = B[1], X = k => x0 + 40 + (w - 56) * (k - 3) / 18, Y = v => y0 + h - 30 - (h - 56) * v; text(g, 'r₀/a at the largest spin', x0 + 40, y0 + 13, 12.5, '--ink', 'left'); [0, .5, 1].forEach(v => { seg(g, [x0 + 36, Y(v)], [x0 + w - 8, Y(v)], '--line', 1); text(g, v, x0 + 30, Y(v) + 4, 12, '--muted', 'right'); }); seg(g, [x0 + 36, Y(1 / Math.sqrt(5))], [x0 + w - 8, Y(1 / Math.sqrt(5))], '--s3', 1.5, [6, 5]); for (let k = 4; k <= 20; k += 2){ disc(g, [X(k), Y(1 / Math.sqrt(k - 3))], k === d ? 7 : 4, k === 8 ? '--s2' : '--ink'); text(g, k, X(k), y0 + h - 8, 12); } } });
function cell(){ const d = +$('dm').value, K = (d - 2) / 2, e = 2 * K - 1, mu = (1 / e + 1) ** K * Math.sqrt(e), a = mu ** (-1 / e) * +$('sp').value, X = r => (r * r + a * a) ** K - r; let lo = 1e-9, hi = 1.2; for (let i = 0; i < 200; i++){ const u = lo + (hi - lo) / 3, v = hi - (hi - lo) / 3; X(u) < X(v) ? hi = v : lo = u; } const r0 = (lo + hi) / 2, top = +$('sp').value >= .9995, bis = (p, q) => { const sp = X(p) > 0; for (let i = 0; i < 90; i++){ const c = (p + q) / 2; (X(c) > 0) === sp ? p = c : q = c; } return (p + q) / 2; }, ok = !top && X(r0) < 0, ro = ok ? bis(r0, 1.3) : r0, ri = ok ? bis(1e-12, r0) : r0; HZ_ = { d, ro, ri, top };
  $('f1s').textContent = top ? `d = ${d}: the horizons have met at r₀ = ${(r0 / a).toFixed(6)} a, and 1/√${d - 3} = ${(1 / Math.sqrt(d - 3)).toFixed(6)}.` + (d === 8 ? ` 1/(φ + 1/φ) = ${(1 / (PHI + 1 / PHI)).toFixed(6)}.` : '') : `d = ${d}, ${K} plane${K > 1 ? 's' : ''} of rotation: outer horizon ${ro.toFixed(4)}, inner ${ri.toFixed(4)}, spin a = ${a.toFixed(4)}.`; HZ.c.dataset.r = r0 / a; HZ.go(); }
['dm', 'sp'].forEach(i => { $(i).oninput = cell; }); cell();

// ---------- Figure 2: (±1, ±t, 0) and its cyclic permutations; 2(t² − t + 1) and 4t² ----------
let jt = .8, jr = .4; const jv = t => { const o = []; for (const a of [1, -1]) for (const b of [1, -1]) o.push([a, b * t, 0], [b * t, 0, a], [0, a, b * t]); return o; }, pairs = (t, v2) => { const v = jv(t), o = []; for (let i = 0; i < 12; i++) for (let k = i + 1; k < 12; k++) if (Math.abs(v[i].reduce((s, x, q) => s + (x - v[k][q]) ** 2, 0) - v2) < 1e-9) o.push([i, k]); return o; }, TRI = pairs(.3, 2 * (.09 - .3 + 1)), CRO = pairs(.3, .36);
const JB = canvas('jb', W => W >= 640 ? 320 : 600, (g, W, H) => { const wide = W >= 640, B = wide ? [[0, 0, W * .5, H], [W * .54, 0, W * .46, H]] : [[0, 0, W, 310], [0, 330, W, 270]], A2 = 2 * (jt * jt - jt + 1), C2 = 4 * jt * jt, tie = Math.abs(A2 - C2) < 1e-3;
  { const [x0, y0, w, h] = B[0], v = jv(jt), ca = Math.cos(jr), sa = Math.sin(jr), s0 = Math.min(w, h) * .33, pr = p => { const x = p[0] * ca + p[2] * sa, z = -p[0] * sa + p[2] * ca, y = p[1] * .93 - z * .36, u = p[1] * .36 + z * .93, s = s0 / (1 + .09 * (1 - u)); return [x0 + w / 2 + s * x, y0 + h / 2 + 4 - s * y, u]; }, q = v.map(pr), T = [[0, 0, 0], [1, jt, 0], [jt, 0, 1], [0, 1, jt]].map(pr); g.fillStyle = css('--s3'); g.globalAlpha = .2; [[0, 1, 2], [0, 2, 3], [0, 1, 3], [1, 2, 3]].forEach(f => { g.beginPath(); f.forEach((i, n) => n ? g.lineTo(T[i][0], T[i][1]) : g.moveTo(T[i][0], T[i][1])); g.closePath(); g.fill(); });
    const draw = (L, c, on) => L.forEach(([i, k]) => { const u = (q[i][2] + q[k][2]) / 2; g.globalAlpha = (on ? .6 : .12) * (.75 + .25 * Math.max(-1, Math.min(1, u))); seg(g, q[i], q[k], c, on ? 3.2 : 1.4); }); draw(TRI, '--s1', tie || A2 < C2); draw(CRO, '--s2', tie || C2 < A2); g.globalAlpha = 1; q.forEach(p => disc(g, p, 5.5, '--ink', .7 + .3 * Math.max(-1, Math.min(1, p[2])))); }
  { const [x0, y0, w, h] = B[1], X = t => x0 + 30 + (w - 42) * t, Y = z => y0 + h - 28 - (h - 52) * z / 4; text(g, 'squared distance', x0 + 30, y0 + 13, 12.5, '--ink', 'left'); [0, 1, 2, 3, 4].forEach(k => { seg(g, [X(0), Y(k)], [X(1), Y(k)], '--line', 1); text(g, k, x0 + 22, Y(k) + 4, 12, '--muted', 'right'); }); [[t => 2 * (t * t - t + 1), '--s1', A2], [t => 4 * t * t, '--s2', C2]].forEach(([f, c, z]) => { g.strokeStyle = css(c); g.lineWidth = 2.2; g.beginPath(); for (let i = 0; i <= 100; i++) i ? g.lineTo(X(i / 100), Y(f(i / 100))) : g.moveTo(X(0), Y(f(0))); g.stroke(); disc(g, [X(jt), Y(z)], 5, c); }); seg(g, [X(1 / PHI), Y(0)], [X(1 / PHI), Y(4)], '--muted', 1, [4, 5]); text(g, '1/φ', X(1 / PHI), y0 + h - 8, 12); text(g, 0, X(0), y0 + h - 8, 12); text(g, 't = 1', X(1), y0 + h - 8, 12, '--muted', 'right'); } });
function jit(){ const A2 = 2 * (jt * jt - jt + 1), C2 = 4 * jt * jt, v = jv(jt), ds = v.slice(1).map(p => Math.hypot(...p.map((x, i) => x - v[0][i]))), mn = Math.min(...ds), n = ds.filter(x => x < mn + 1e-6).length; $('f2s').textContent = `t = ${jt.toFixed(4)}: ${A2.toFixed(4)} along a triangle, ${C2.toFixed(4)} across a square. Each point has ${n} nearest neighbour${n > 1 ? 's' : ''}. Gram determinant of the tetrahedron (1 + t³)² = ${((1 + jt ** 3) ** 2).toFixed(4)}.`; JB.c.dataset.n = n; JB.go(); }
$('jt').oninput = () => { jt = +$('jt').value; jit(); }; $('jg').onclick = () => { jt = 1 / PHI; $('jt').value = jt; jit(); }; jit(); let on2 = false; new IntersectionObserver(e => { on2 = e[0].isIntersecting; }).observe($('jb')); if (!still){ let l = 0; const go = now => { const d = Math.min(.05, (now - l) / 1000); l = now; if (on2){ jr += .22 * d; JB.go(); } requestAnimationFrame(go); }; requestAnimationFrame(go); }

// ---------- Figure 3: the lists `blkList` of RootGraph.lean, in the Coxeter plane; and the roots a + bφ over the icosians, |a cos θ + b sin θ| ----------
const RT = D.F.flatMap((f, k) => f.map(v => ({ v, k }))), SIMP = [[1, -1, -1, -1, -1, -1, -1, 1], [2, 2, 0, 0, 0, 0, 0, 0], ...[0, 1, 2, 3, 4, 5].map(i => { const v = Array(8).fill(0); v[i] = -2; v[i + 1] = 2; return v; })], cox = v => SIMP.reduce((u, s) => { const c = dot(u, s) / 4; return u.map((x, i) => x - c * s[i]); }, v);
{ let v = [1, .3, -.7, .2, .9, -.4, .6, .1]; const p = Array(8).fill(0), q = Array(8).fill(0); for (let k = 0; k < 30; k++){ v.forEach((x, i) => { p[i] += x * Math.cos(TAU * k / 30); q[i] += x * Math.sin(TAU * k / 30); }); v = cox(v); } const a = Math.sqrt(dot(p, p)), b = Math.sqrt(dot(q, q)); RT.forEach(r => { r.x = dot(r.v, p) / a; r.y = dot(r.v, q) / b; }); } const RM = Math.max(...RT.map(r => Math.hypot(r.x, r.y)));
const ICO = (() => { const o = [], z = [0, 0]; for (let i = 0; i < 4; i++) for (const s of [1, -1]){ const v = [z, z, z, z].map(x => x.slice()); v[i] = [s, 0]; o.push(v); } for (let b = 0; b < 16; b++) o.push([0, 1, 2, 3].map(i => [b >> i & 1 ? -.5 : .5, 0])); const ev = [[0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2], [1, 0, 3, 2], [1, 2, 0, 3], [1, 3, 2, 0], [2, 0, 1, 3], [2, 1, 3, 0], [2, 3, 0, 1], [3, 0, 2, 1], [3, 1, 0, 2], [3, 2, 1, 0]]; for (const p of ev) for (let b = 0; b < 8; b++){ const s = i => b >> i & 1 ? -.5 : .5, w = [[0, s(0)], [s(1), 0], [-s(2), s(2)], [0, 0]], v = []; p.forEach((q, i) => { v[q] = w[i]; }); o.push(v); } return o; })(), E8I = [...ICO, ...ICO.map(u => u.map(([a, b]) => [b, a + b]))];
const lens = th => { const c = Math.cos(th), s = Math.sin(th); return E8I.map(v => Math.sqrt(v.reduce((q, [a, b]) => q + (a * c + b * s) ** 2, 0))); }, distinct = L => { const z = L.slice().sort((a, b) => a - b); let n = 1; for (let i = 1; i < z.length; i++) if (z[i] - z[i - 1] > 1e-6) n++; return n; }, GA = Math.atan(PHI), CNT = [...Array(181).keys()].map(i => distinct(lens(i * Math.PI / 360)));
let pick = 30, fth = 35 * Math.PI / 180, at3 = null; const E8 = canvas('e8', W => W >= 640 ? 470 : 900, (g, W, H) => { const wide = W >= 640, B = wide ? [[0, 0, W * .5, H], [W * .53, 0, W * .47, H]] : [[0, 0, W, 450], [0, 460, W, 440]];
  { const [x0, y0, w, h] = B[0], r = Math.min(w, h - 110) / 2 - 8, c = [x0 + w / 2, y0 + r + 22], P = RT[pick], ex = q => [c[0] + r * q.x / RM, c[1] - r * q.y / RM]; at3 = { ex }; text(g, 'the 240 roots', x0 + w / 2, y0 + 12, 12.5, '--ink'); const nb = RT.filter(q => dot(q.v, P.v) === 4); g.globalAlpha = .35; nb.forEach(q => seg(g, ex(P), ex(q), '--s1', 1)); g.globalAlpha = 1; RT.forEach(q => disc(g, ex(q), nb.includes(q) ? 4 : 2.6, nb.includes(q) ? '--s1' : '--muted', nb.includes(q) ? 1 : .55)); disc(g, ex(P), 7, '--s2');
    const C = Array(15).fill(0); nb.forEach(q => C[q.k]++); const by = y0 + h - 16, bw = (w - 20) / 15; C.forEach((n, k) => { g.fillStyle = css(k === P.k ? '--s2' : '--s1'); g.globalAlpha = .75; g.fillRect(x0 + 10 + bw * k + 2, by - 9 * n, bw - 4, Math.max(1.5, 9 * n)); g.globalAlpha = 1; text(g, n, x0 + 10 + bw * (k + .5), by - 9 * n - 4, 11.5, '--ink'); }); text(g, 'neighbours in each set', x0 + w / 2, by + 13, 11.5); }
  { const [x0, y0, w, h] = B[1], r = Math.min(w, h - 130) / 2 - 8, c = [x0 + w / 2, y0 + r + 22], L = lens(fth); text(g, 'lengths under the projection', x0 + w / 2, y0 + 12, 12.5, '--ink'); L.forEach((l, i) => { const a = TAU * (i * .6180339887 % 1); disc(g, [c[0] + r * l / 1.02 * Math.cos(a), c[1] - r * l / 1.02 * Math.sin(a)], 2.8, i < 120 ? '--s1' : '--s2', .85); }); const X = d => x0 + 26 + (w - 40) * d / 90, Y = k => y0 + h - 22 - 20 * (k - 1); [2, 3, 4].forEach(k => text(g, k, x0 + 16, Y(k) + 4, 11.5, '--muted', 'right')); CNT.forEach((k, i) => disc(g, [X(i / 2), Y(k)], 1.4, '--muted')); disc(g, [X(GA * 180 / Math.PI), Y(2)], 4.5, '--s3'); disc(g, [X(fth * 180 / Math.PI), Y(distinct(L))], 5.5, '--ink'); [0, 45, 90].forEach(d => text(g, d + '°', X(d), y0 + h - 4, 11.5)); } });
function roots(){ const P = RT[pick], nb = RT.filter(q => dot(q.v, P.v) === 4), C = Array(15).fill(0), sum = Array(8).fill(0); nb.forEach(q => { C[q.k]++; q.v.forEach((x, i) => { sum[i] += x; }); }); const L = lens(fth), n = distinct(L), oth = [...new Set(C.filter((_, k) => k !== P.k))]; $('f3s').textContent = `This root has ${nb.length} neighbours: ${C[P.k]} in its own set, ${oth.join(' or ')} in each of the other fourteen; their sum is ${sum.every((x, i) => x === 28 * P.v[i]) ? '28 times the root' : 'WRONG'}. At ${(fth * 180 / Math.PI).toFixed(2)}° the projection has ${n} different lengths` + (n === 2 ? `: ${L.filter(l => l < .7).length} roots at one and ${L.filter(l => l >= .7).length} at the other, in the ratio ${(Math.max(...L) / Math.min(...L)).toFixed(6)}.` : '.'); Object.assign(E8.c.dataset, { c: C.join(), n }); E8.go(); }
$('e8').onclick = e => { const b = $('e8').getBoundingClientRect(), x = e.clientX - b.left, y = e.clientY - b.top, z = RT.map(q => at3.ex(q)).map(p => Math.hypot(p[0] - x, p[1] - y)), m = Math.min(...z); if (m < 14){ pick = z.indexOf(m); roots(); } }; $('pf').onclick = () => { pick = (pick + 97) % 240; roots(); }; $('ft').oninput = () => { fth = +$('ft').value * Math.PI / 180; if (Math.abs(fth - GA) < .0012) fth = GA; roots(); }; $('fg').onclick = () => { fth = GA; $('ft').value = GA * 180 / Math.PI; roots(); }; roots();

// ---------- Figure 4: the eigenvalues at the seven primes (computed from the curves by the generator), and those of the block `coreIdx` of B₂(167) ----------
const B2 = D.B[2], R15 = [...Array(15).keys()], ms = Array(15).fill(0); ms[1] = 1; for (let go = true; go;){ go = false; for (const i of R15) for (const k of R15) if (ms[i] && !ms[k] && B2[i][k]){ ms[k] = ms[i] * B2[i][k] / B2[k][i]; go = true; } }
const jac = A0 => { const A = A0.map(r => r.slice()), n = A.length; for (let s = 0; s < 60; s++) for (let p = 0; p < n; p++) for (let q = p + 1; q < n; q++){ if (Math.abs(A[p][q]) < 1e-14) continue; const h = (A[q][q] - A[p][p]) / (2 * A[p][q]), t = Math.sign(h || 1) / (Math.abs(h) + Math.sqrt(1 + h * h)), c = 1 / Math.sqrt(1 + t * t), z = t * c; for (let k = 0; k < n; k++){ const a = A[k][p], b = A[k][q]; A[k][p] = c * a - z * b; A[k][q] = z * a + c * b; } for (let k = 0; k < n; k++){ const a = A[p][k], b = A[q][k]; A[p][k] = c * a - z * b; A[q][k] = z * a + c * b; } } return A.map((r, i) => r[i]).sort((a, b) => a - b); }, KEEP = R15.filter(i => ![0, 11, 12].includes(i)), T12 = jac(KEEP.map(i => KEEP.map(k => Math.sqrt(ms[i] / ms[k]) * B2[i][k])));
const LV = Object.keys(D.L).map(Number).sort((a, b) => a - b), au = v => Math.abs(v * v + v - 1) < 1e-6; let lv = 167; const TN = canvas('tn', () => 190, (g, W, H) => { const X = v => W / 2 + (W - 70) * (v - .1) / 6.2, line = (T, y, name) => { seg(g, [X(-2.9), y], [X(3.1), y], '--line', 1); text(g, name, X(-2.9), y - 34, 12, '--ink', 'left'); T.forEach(v => seg(g, [X(v), y], [X(v), y - (au(v) ? 30 : 20)], au(v) ? '--s2' : '--s1', au(v) ? 4 : 2.4)); }; [-2, 2].forEach(v => seg(g, [X(v), 16], [X(v), H - 22], '--muted', 1, [4, 5])); line(D.L[lv], lv === 167 ? 70 : 110, `${D.L[lv].length} curves`); if (lv === 167) line(T12, 145, 'the block of twelve'); [-2, -1, 0, 1, 2, 3].forEach(k => text(g, num(k, 0), X(k), H - 6, 12)); });
function tones(){ const T = D.L[lv]; [...$('lv').children].forEach((b, i) => b.setAttribute('aria-pressed', LV[i] === lv)); const p = T.filter(v => v > 1e-9).length, n = T.filter(v => v < -1e-9).length; $('f4s').textContent = `p = ${lv}: ${T.length} curves, ${p} positive and ${n} negative eigenvalues. ${T.filter(au).length ? 'The golden pair is among them.' : 'There is no golden pair.'}` + (lv === 167 ? ` Product of the fifteen: ${T.reduce((a, b) => a * b, 1).toFixed(5)}; of the twelve: ${T12.reduce((a, b) => a * b, 1).toFixed(5)}. Golden eigenvalues in the block: ${T12.filter(au).length}.` : ''); Object.assign(TN.c.dataset, { g: T.filter(au).length, p, n }); TN.go(); }
$('lv').innerHTML = LV.map(p => `<button>p = ${p}</button>`).join(''); $('lv').onclick = e => { const i = [...$('lv').children].indexOf(e.target.closest('button')); if (i >= 0){ lv = LV[i]; tones(); } }; tones();
const again = () => ALL.forEach(o => o.go()); matchMedia('(prefers-color-scheme: dark)').addEventListener('change', again); new MutationObserver(again).observe(document.documentElement, {attributes: true, attributeFilter: ['data-theme']});
})();
'''

if __name__ == '__main__':
    main()
