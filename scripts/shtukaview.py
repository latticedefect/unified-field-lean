#!/usr/bin/env python3
"""scripts/shtukaview.py — write dag/viewer/shtuka.html: the shtuka over ℚ as the tree has it, in the notebook's manner.

Tom 2026-12-28, of the page that was here (now dag/viewer/sketch_shtuka.html, kept in the repository and not published) and of the Leech
projection: "seems misplaced and a bad page a crank share vs. a notesbook". So: the definition first, in Lean, read from the file on every run;
one step drawn; the ranks where it is built with no hypothesis, their counts made here twice, by counting and by the formula; one modification
that is not balanced; and what is missing. Theorems with their axioms (dag/viewer/shtuka.axioms.out, which `--axioms` rewrites, one Lean process
under scripts/memguard.sh). The generator stops if the Lean no longer says what the page draws. No library, no network.
Run from the repo root with /usr/bin/python3."""
import html, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
P = lambda *a: os.path.join(ROOT, *a)
sys.path.insert(0, P('scripts'))
import dec25view, receiptlib as RL, viewer_nav   # the theorem parser and the axiom runner; the page's frame; the list of pages

OUT = P('dag', 'viewer', 'shtuka.html')
AXF = P('dag', 'viewer', 'shtuka.axioms.out')
STD = {'propext', 'Classical.choice', 'Quot.sound'}
W = 'Vendor/Whole/'
ABS = W + 'Dec14/AbsoluteShtuka/AbsoluteShtuka.lean'
CITED = [('Dec29/GLnGalois/Representation', ['deligneDelta_of_gln']), ('Dec29/GLnGalois/Rank16', ['rank16_of_gln']), ('Dec14/AbsoluteShtuka/AbsoluteShtuka', ['degChange_eq_sum', 'balanced_iff', 'kneser_shtuka', 'freyMod_not_balanced', 'frey_szpiro_legs']),
         ('Dec15/HurwitzShtuka/HurwitzShtuka', ['doubling_run']), ('Dec24/WittEight/Nbr8', ['isGenusOfLattices_rank8']), ('Dec24/PlaneJoins/NeighbourGenus16', ['isGenusOfLattices_rank16']),
         ('Dec15/GlobalShtuka/GlobalShtuka', ['unconditional']), ('Dec13/ShtukaRungs/ShtukaFamily', ['hasGaloisRep_photon', 'photon_compress_character', 'rank8_only_photon']), ('Dec24/ThetaEveryRank/GenusClause', ['photonGenus_not_genus']),
         ('Dec14/KerrCFT/KerrCFT', ['frobenius_of_temps']), ('Dec25/Rank16Joins/ThreeJoins', ['countCLAt_lattices']), ('Dec27/EichlerProof/D4Theta', ['countCL_iff_schottkyEigen']),
         ('Dec18/TurokCmHartnollMp/RamanujanBlock', ['residual_delta']),
         ('Dec30/TreeStitch/ChenevierLannes', ['mu16_eq_chenevierLannes', 'countCL_of_chenevierLannes', 'shtuka_picture_of_published']),
         ('Dec30/TreeStitch/LinksGlnShtuka', ['shtuka_picture_of_gln', 'delta_phases_of_gln']), ('Dec24/SpectralShtuka/SpectralWitt', ['lehmer_at_iff_genus_count']),
         ('Dec24/LehmerClasses/ClassesKolberg', ['lehmer_lt_396156469247999']),
         ('Dec30/TreeStitch/PictureButPhases', ['picture_but_phases_of_published', 'shtukaPicture_iff']),
         ('Dec30/TreeStitch/Rank32Gln', ['repAt_a16_of_gln', 'rank32_visible_holonomy_of_gln']),
         ('Dec30/TreeStitch/Rank24Gln', ['constituents_of_gln', 'globalHolonomy_rank24_of_published']),
         ('Dec13/BoostRotation/BoostRotation', ['velocity_up_eight']), ('Dec14/Rank24Ladder/Rank24Ladder', ['thetaBW_eq']),
         ('Jan01/CrystalMorph/Compression', ['alpha_base_is_compression_roots', 'photon_step', 'step_compress', 'band_is_crystal_roots'])]
# RH.FiveProved.one_balance is linked in the text but not run here: its module imports OpenAI's whole rank proof (14,697 modules); its axioms are
# printed by Vendor/Whole/Dec30/FiveProved/Axioms.lean.
ONEBAL = W + 'Dec30/FiveProved/OneBalance.lean'
FILES = [W + f + '.lean' for f, _ in CITED]


def block(f, head):
    """The Lean text of one structure, from its first line to the blank line after it."""
    m = re.search(r'^' + re.escape(head) + r'.*?(?=\n\n)', dec25view.src(f), re.S | re.M)
    if not m:
        sys.exit(f'shtuka: {f} has no {head!r}')
    return m.group(0)


def main():
    T = []
    for f, names in CITED:
        t = {x['s']: x for x in dec25view.theorems([W + f + '.lean'])}
        for n in names:
            if n not in t:
                sys.exit(f'shtuka: {f}.lean has no theorem {n}')
            T.append(t[n])
    if '--axioms' in sys.argv:
        dec25view.run_axioms(T, FILES, AXF)
    ax = dec25view.read_axioms(AXF)
    for t in T:
        if t['n'] not in ax or not set(ax[t['n']]) <= STD:
            sys.exit(f"shtuka: {t['n']} has no standard axiom line in {os.path.relpath(AXF, ROOT)}; run with --axioms")
    need = dec25view.need
    need(ABS, 'def kneserM (L : AddSubgroup V) (p : ℕ) (v : V)', 'carrier := {x | x ∈ L ∧ ∃ z : ℤ, B x v = p * z}', 'kneserM B L p v ⊔ AddSubgroup.zmultiples ((p : ℚ)⁻¹ • v)',
         'def FrobeniusEquation : Prop := ∀ f a, M.IsEigen f a → RH.GluedGenus.HasGaloisRep M.rank a', 'AddSubgroup.zmultiples ((16 * (A * B * C) ^ 2 : ℕ) : ℤ)')
    need(W + 'Dec13/ShtukaRungs/ShtukaFamily.lean', '∑ j ∈ range (n - 1), p ^ j + p ^ (n / 2 - 1)')
    need(W + 'Dec14/GaussianShtuka/GaussianShtuka.lean', '(1 + ZMod.χ₄ (p : ZMod 4)).toNat')
    need('Definitions/Def_U64_GluedGenus.lean', '∑ j ∈ Finset.range 7, p ^ j + p ^ 3')
    need('Definitions/Def_U64_Rank16Defs.lean', '(tau p : ℚ) * (1 + p + p ^ 2 + p ^ 3) + ∑ j ∈ Finset.range 7, (p : ℚ) ^ (j + 4) + (p : ℚ) ^ 7')
    need('Definitions/Def_U64_Rank16Count.lean', '405 * ((1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11 - tau p)) / 691')
    link = lambda t: f'<a class="mono" href="../../{t["f"]}">{html.escape(t["s"])}</a>'
    body = BODY
    for t in T:
        body = body.replace('{{' + t['s'] + '}}', link(t))
    left = re.findall(r'\{\{(\w+)\}\}', body)
    if left:
        sys.exit(f'shtuka: the page names theorems that are not in CITED: {left}')
    rows = ''.join(f'<tr><td>{link(t)}</td><td>{html.escape(t["d"].replace("**", "").replace("`", ""))}</td></tr>' for t in T)
    body = (body.replace('__MOD__', html.escape(block(ABS, 'structure LegModification'))).replace('__ABS__', html.escape(block(ABS, 'structure AbsShtuka')))
            .replace('__ABSF__', '../../' + ABS).replace('__ONEBAL__', '../../' + ONEBAL).replace('__ROWS__', rows))
    footer = ('Generated by <span class="mono">scripts/shtukaview.py</span>; the definition and the theorems are read from the Lean files on every run, the axioms from '
              '<span class="mono">dag/viewer/shtuka.axioms.out</span>. The counts and the picture are made in this page.')
    out = RL.page('shtuka.html', 'The shtuka over ℚ', [('def-s', 'The definition'), ('step-s', 'One step'), ('cases-s', 'The cases'), ('frey-s', 'Not balanced'), ('rank16-s', 'Rank 16'), ('ladder-s', 'Rank 32 to E₈'), ('open-s', 'What is missing'),
                                                         ('thm-s', 'The theorems')], body, footer, {}, SCRIPT)
    with open(OUT, 'w', encoding='utf-8') as f:
        f.write(out)
    print(f'shtuka: {len(T)} theorems named, all on the standard axioms; wrote dag/viewer/shtuka.html ({len(out) // 1024} KB)')
    viewer_nav.main()


BODY = r'''
<style>
:root{--s1:#257de0;--s2:#f47230}
@media (prefers-color-scheme: dark){:root:where(:not([data-theme="light"])){--s1:#338ced;--s2:#e76624}}
:root[data-theme="dark"]{--s1:#338ced;--s2:#e76624}
.two{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:14px;align-items:start;margin:12px 0}
.two .card{margin:0}
pre.lean{margin:0;font:12.5px/1.6 var(--mono);white-space:pre;overflow-x:auto}
dl.f{margin:0;font-size:14px} dl.f dt{font-family:var(--mono);font-size:12.5px;margin-top:9px} dl.f dt:first-child{margin-top:0} dl.f dd{margin:1px 0 0;color:var(--muted)}
.key{display:flex;gap:16px;flex-wrap:wrap;font-size:13px;color:var(--muted);margin-top:6px}
.key svg{width:12px;height:12px;vertical-align:-1px;margin-right:6px}
.kv{display:grid;grid-template-columns:auto 1fr;gap:4px 12px;font-size:14px} .kv span{color:var(--muted)} .kv b{font-weight:600}
table.n{border-collapse:collapse;font-size:14px;width:100%} table.n th{font-weight:600;color:var(--muted);text-align:right;padding:6px 10px;font-size:13px} table.n td{border-top:1px solid var(--line);padding:6px 10px;text-align:right;font-variant-numeric:tabular-nums}
table.n th:first-child,table.n td:first-child{text-align:left} table.n .no{color:var(--muted)}
table.thm{border-collapse:collapse;font-size:13.5px;width:100%} table.thm td{border-top:1px solid var(--line);padding:7px 10px 7px 0;vertical-align:top} table.thm td:first-child{white-space:nowrap}
ul.open{max-width:820px;padding-left:20px} ul.open li{margin:7px 0}
input[type=number]{font:inherit;width:90px;padding:4px 6px;border:1px solid var(--line);border-radius:7px;background:var(--panel);color:var(--ink)}
@media (max-width:820px){.two{grid-template-columns:1fr}table.thm td:first-child{white-space:normal}table.n th,table.n td{padding:6px 5px}}
</style>
<section>
  <h2>A shtuka over ℚ</h2>
  <p class="lede">Over a function field, a shtuka is a vector bundle together with a change of it at a few points, where the changed bundle is the bundle's own Frobenius twist. Drinfeld and Lafforgue used them to prove the
  Langlands correspondence there. Over the rational numbers there is no Frobenius to twist by. At a single prime there are Scholze's p-adic shtukas. For all of ℚ at once we know of no published definition.</p>
  <p class="lede">The tree contains a candidate. This page gives the definition as Lean has it, the ranks where it is built with nothing assumed, and what it does not yet do.</p>
  <p class="lede"><b>New, 31 December:</b> at rank 16, where a second system of eigenvalues appears with Ramanujan's τ, fifteen of the sixteen fields of the tree's picture hold on accepted and published theorems with no
  Lehmer hypothesis, and the walk between the two lattices is Chenevier and Lannes's published theorem (<a href="#rank16-s">Rank 16</a>).</p>
</section>

<section id="def-s">
  <h2>The definition</h2>
  <p class="lede">The bundle becomes a lattice. The change at a point becomes a second lattice that agrees with the first away from finitely many primes, called the legs.</p>
  <div class="two"><div class="card"><pre class="lean">__MOD__</pre></div>
    <div class="card"><dl class="f"><dt>L, L'</dt><dd>two lattices in the same space</dd><dt>legs</dt><dd>a finite set of primes</dd><dt>down_ne_zero, up_ne_zero</dt><dd>the part they share has finite index in each</dd>
      <dt>down_legs, up_legs</dt><dd>only the legs divide those two indices, so L and L' are the same lattice at every other prime</dd></dl></div></div>
  <p class="lede">The degree goes down by the logarithm of one index and up by the logarithm of the other. The change is a sum over the legs ({{degChange_eq_sum}}), and it is zero exactly when the two indices are equal ({{balanced_iff}}).
  A shtuka asks for that, and for two more things.</p>
  <div class="two"><div class="card"><pre class="lean">__ABS__</pre></div>
    <div class="card"><dl class="f"><dt>leg, legs_eq</dt><dd>one leg: a single prime where the lattice changes</dd><dt>balanced</dt><dd>the change of degree is zero</dd><dt>moduli, cls, counted</dt><dd>a finite list of classes of lattices with the number of steps between them, in which this step is
      counted</dd><dt>frobenius</dt><dd>every system of eigenvalues of those counts is the list of Frobenius traces of one Galois representation. This takes the place of “the changed bundle is the Frobenius twist”</dd></dl></div></div>
  <p class="note">Both are copied from <a class="mono" href="__ABSF__">AbsoluteShtuka.lean</a> each time this page is made. A second version has infinity as a leg, balanced by covolume.</p>
</section>

<section id="step-s">
  <h2>One step, drawn</h2>
  <p class="lede">The smallest case is the square grid ℤ². Pick a prime p and a direction whose squared length p² divides. Keep the points that pair with that direction to a multiple of p, throw the rest out, and bring in the points a p-th of the way along
  it. This is Kneser's step, and it is always balanced: down by p, up by p ({{kneser_shtuka}}).</p>
  <div class="controls"><label for="sp">prime p</label> <select id="sp" class="btn"><option>3</option><option selected>5</option><option>7</option><option>13</option><option>17</option><option>29</option></select>
    <button class="btn on" id="sa" type="button">one direction</button><button class="btn" id="sb" type="button">the other</button></div>
  <div class="two"><div class="chart"><div id="step"></div>
      <div class="key"><span><svg viewBox="0 0 12 12"><circle cx="6" cy="6" r="4.6" fill="var(--ink)"/></svg>kept</span><span><svg viewBox="0 0 12 12"><circle cx="6" cy="6" r="4" fill="none" stroke="var(--s1)" stroke-width="1.8"/></svg>thrown out</span><span><svg viewBox="0 0 12 12"><circle cx="6" cy="6" r="4.6" fill="var(--s2)"/></svg>brought in</span></div></div>
    <div class="card" id="stepf"></div></div>
</section>

<section id="cases-s">
  <h2>Where it is built, with nothing assumed</h2>
  <p class="lede">Three lattices have every field of the definition filled in: ℤ² at the primes one more than a multiple of 4, D₄ at every odd prime, and E₈ at every prime ({{doubling_run}}). In each case there is one class, and the number of steps at p is the trace of
  Frobenius on an explicit sum of characters: powers of the cyclotomic one, and at ℤ² the sign χ₄. The table counts the steps on this page by brute force, and beside each count is the trace.</p>
  <div class="card" style="overflow-x:auto"><table class="n" id="counts"></table></div>
  <p class="lede">At rank 8 the list of classes is the list of actual lattices: E₈ alone, with its true automorphisms, theta series and neighbours ({{isGenusOfLattices_rank8}}). The same is proved at rank 16, where there are two
  ({{isGenusOfLattices_rank16}}). There the picture is met on accepted and published theorems in all but one field (<a href="#rank16-s">below</a>).</p>
</section>

<section id="frey-s">
  <h2>One that is not balanced</h2>
  <p class="lede">The first structure alone, without balance, already holds the abc conjecture's object. For A + B = C take the multiples of 16(ABC)² inside ℤ. The legs are the primes of ABC. The degree only goes up, so it is never a shtuka
  ({{freyMod_not_balanced}}). Szpiro's inequality, proved in the tree from OpenAI's abc, says how far up it can go: at most 6 + ε times the weight of the legs, plus a constant ({{frey_szpiro_legs}}).</p>
  <p class="lede">The same object, a lattice changed at finitely many primes, carries the closing steps of OpenAI's proofs, in one theorem (<a class="mono" href="__ONEBAL__">one_balance</a>). The bound on the zeros in the proof of the extended
  Riemann hypothesis is a bound on the change of degree of one such change, the savings in the rank proof are its local changes, and they count the order of L(E, s) at 1, which is the rank. abc and Beal sit on the two sides of Szpiro's line for the
  Frey change above. It is one object and not one inequality: the zeros' bound is on another change than the Frey one. Its axioms are printed in <span class="mono">FiveProved/Axioms.lean</span>; this page does not print them again, because that module loads
  OpenAI's whole rank proof.</p>
  <div class="controls"><label>A <input id="ga" type="number" min="1" value="5"></label> <label>B <input id="gb" type="number" min="1" value="27"></label></div>
  <div class="card" id="freyf"></div>
</section>

<section id="rank16-s">
  <h2>Rank 16: the picture on accepted and published theorems</h2>
  <p class="lede">At rank 16 there are two lattices, E₈ ⊕ E₈ and D₁₆⁺, and a second system of eigenvalues appears beside the first, tied to Ramanujan's τ. The tree's statement of the whole picture there has sixteen
  fields: rank 16 woven, with its spectrum and its gap, Δ's roots on the spin circle of the rung p¹¹ + 1 at Re s = ½, the independence of Δ's angles, the extended Riemann hypothesis and the twists mod 5040. When it was
  written, on 13 December, it had four inputs. Three are now proved in accepted or published work, and the picture follows from them and Lehmer ({{shtuka_picture_of_published}}).</p>
  <p class="lede"><b>Fifteen of the sixteen fields need no Lehmer</b>, and they are one theorem: rank 8 woven, pure photon and on its rungs; rank 16 woven, with its photon, its spectrum, its cusp on the photon's side and its gap;
  Δ touching at a real angle with algebraic phase, its roots on the spin circle at Re s = ½; the extended Riemann hypothesis, the zeros of ζ on their ladder of lines, the Hecke and Artin strips, and the twists mod 5040, all on gln's
  statements and Chenevier–Lannes's theorem ({{picture_but_phases_of_published}}). The picture is exactly these fifteen and the sixteenth, the phases of Δ ({{shtukaPicture_iff}}).</p>
  <div class="card" style="overflow-x:auto"><table class="thm">
    <tr><td><b>the walk between the two lattices</b></td><td>how many neighbours of E₈ ⊕ E₈ at an odd prime are D₁₆⁺ (<span class="mono">CountCL</span>)</td><td><b>published</b>: Chenevier and Lannes, Théorème V.2.2. For every prime the Kneser
      operator on [E₈ ⊕ E₈] − [E₁₆] has the eigenvalue p⁴(p⁷ − 1)/(p − 1) + p⁷ + τ(p)(p⁴ − 1)/(p − 1). This is the tree's μ₁₆(p) term for term ({{mu16_eq_chenevierLannes}}), and with it the count
      ({{countCL_of_chenevierLannes}}). They prove it from Ikeda's lift of Δ to degree 4, the Schottky form, and again by triality, without Ikeda. The tree proves it from the lattices at 2 and 3.</td></tr>
    <tr><td><b>Δ's Galois representation</b></td><td>a continuous 2-dimensional ℓ-adic representation with traces τ(p)</td><td><b>accepted Lean</b>: constantterm/gln ({{deligneDelta_of_gln}})</td></tr>
    <tr><td><b>Deligne's bound</b></td><td>|τ(p)| ≤ 2p<sup>11/2</sup> at every prime</td><td><b>accepted Lean</b>: constantterm/gln; with the two above, every field but the phases ({{shtuka_picture_of_gln}})</td></tr>
    <tr><td><b>Lehmer at the primes</b></td><td>τ(p) ≠ 0</td><td><b>open past 396156469247999</b>, on three residue classes modulo 151653648384000; proved below that and off those classes ({{lehmer_lt_396156469247999}}). It enters one field only, the
      phases of Δ ({{delta_phases_of_gln}}).</td></tr>
  </table></div>
  <p class="lede">Given the count, Lehmer is itself a statement about the two lattices. Of the lines in E₈ ⊕ E₈ modulo p, 405(1 + p + p² + p³)(1 + p¹¹ − τ(p))/691 lead to D₁₆⁺. τ(p) ≠ 0 says exactly that this count, times 691/405,
  is never the centre of its window, (1 + p + p² + p³)(1 + p¹¹) ({{lehmer_at_iff_genus_count}}): the last column is never 0. The table computes τ from Δ = q∏(1 − qⁿ)²⁴ in this page, and the eigenvalue both ways, the tree's
  μ₁₆(p) and Chenevier–Lannes's printed formula (a ✗ would mark a difference). The counts at 2 and 3, 18225 and 4147200, are the ones the tree reads off the lattices.</p>
  <div class="card" style="overflow-x:auto"><table class="n" id="r16"></table></div>
  <p class="note">So at rank 16 the shtuka is a count of grids. Its Galois side is the automorphic theory of GL₂ that gln carries; its geometric side, the walk between the two grids, is the Ikeda lift of Δ read on lattices; and
  what is left is that the walk's cusp count never lands on the centre of its window.</p>
</section>

<section id="ladder-s">
  <h2>From rank 32 down to E₈</h2>
  <p class="lede">The lattices of rank 8k form one family, and going up eight ranks is one operation, seen three ways. On the Galois side the photon's representation is boosted by ε⁴ and gains four modes at each end,
  R<sub>n+8</sub> = (R<sub>n</sub> ⊗ ε⁴) ⊕ (ε⁰ ⊕ ⋯ ⊕ ε³) ⊕ (ε<sup>n+3</sup> ⊕ ⋯ ⊕ ε<sup>n+6</sup>) ({{photon_compress_character}}). For the photon's outer pair, 1 and p<sup>n−2</sup>, it is a boost of rapidity 4 log p, added to the
  last by the relativistic law ({{velocity_up_eight}}). On theta series it is one more summand E₈: multiplication by Θ<sub>E₈</sub> = E₄, whose q¹ coefficient is E₈'s 240 roots; from rank 24 to rank 32 the extremal
  series of Barnes and Wall is Θ<sub>E₈</sub> Θ<sub>Λ</sub> less those 240 roots, Θ<sub>BW</sub> = E₄Θ<sub>Λ</sub> − 240 E₄Δ ({{thetaBW_eq}}). Read downwards, from 32 to 24 to 16 to 8, each step takes off one E₈, and at rank 8
  only the photon is left ({{rank8_only_photon}}).</p>
  <p class="lede">In the speeds spd(x) = (x − 1)/(x + 1) the rule is Einstein's. At the rung q = p<sup>8k−2</sup> of the outer pair, the step of the smallest crystal of glue (the <a href="yangmills.html#held-s">Yang–Mills page</a>) is
  spd(p<sup>4k−1</sup>), the speed of the photon's centre mode, which sits at √q ({{photon_step}}). Each step of compression adds spd(p⁴) to it ({{step_compress}}). At every rung Ramanujan's bound |λ| ≤ 2√q reads
  (q − 1) f ≤ q + 1 − λ ≤ (q − 1)/f, with f that step ({{band_is_crystal_roots}}).</p>
  <p class="lede">The first coefficient of the compression factor, the 240 roots of E₈, is the root set on which the derivation of α runs, and the base of its digits, read from the 167 network as 6σ₂ − 4H = 240
  ({{alpha_base_is_compression_roots}}; <a href="thesis6.html">chapter 6</a>). No link of the crystal sits at these rungs: its own are q = 3, 2 and 5/3. The 240 meets the network as a count, not as a map from the roots to the walks.
  The floors at ranks 24 and 32 need Deligne's bound for Δ and E₄Δ.</p>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>It is a candidate.</b> Nobody outside the project has proposed or checked this definition, and nothing here compares it with other approaches to shtukas over ℚ.</li>
    <li><b>The hard part is only done where it is easy.</b> At ranks 2, 4 and 8 there is one class, so there is one system of eigenvalues, and it is a short sum: powers of p, and a sign at rank 2. At rank 16 a second system appears, tied to Ramanujan's τ, and the Frobenius equation there rests on two
      inputs. <span class="mono">CountCL</span> is the number of neighbours of E₈ ⊕ E₈ that are D₁₆⁺ at each odd prime. It is proved from the lattices at 2 and 3 ({{countCLAt_lattices}}), and at every odd prime it is the same statement as one Hecke eigenvalue of the
      Schottky form, the Ikeda lift of Δ to degree 4 ({{countCL_iff_schottkyEigen}}). It is a published theorem, Chenevier and Lannes's Théorème V.2.2, proved there twice and not in Lean (the section above). <span class="mono">DeligneDelta</span> is Deligne's representation of Δ. Modulo 691 it is built here with nothing
      assumed, as the reduction of 1 ⊕ χ¹¹ ({{residual_delta}}). In full it follows at every ℓ from two theorems of constantterm/gln ({{deligneDelta_of_gln}}), a Lean proof of reciprocity for GL<sub>n</sub> that Andrew Sutherland's comparator accepted on 30 December. It is
      proved there and not compiled here, so its statements enter as named hypotheses. With a third of them, for the bound, <span class="mono">CountCL</span> is the one input left ({{rank16_of_gln}}), and it is published, so rank 16 is woven on accepted and published work; the whole picture waits on Lehmer past 396156469247999.
      Ramanujan's bound for τ itself is proved without it, in two halves, on the <a href="tau.html">τ page</a>. Above that only the first system is done, at every rank 8k ({{hasGaloisRep_photon}}). At rank 32, for any genus with its own conditions (balanced counts,
      Eichler's relation in degree one, theta series of weight 16), both systems its theta series sees are done: the second needs Deligne's representation of E₄Δ, the cusp form of weight 16, and
      constantterm/gln gives it as it gives Δ's ({{repAt_a16_of_gln}}, {{rank32_visible_holonomy_of_gln}}). What is left at rank 32 is the Siegel side, the systems theta does not see. At rank 24, the 24 Niemeier lattices, the Frobenius equation holds on
      gln, Weissauer's theorem for four Siegel forms of genus 2, and Chenevier and Lannes's Théorème E: the seven constituents that are not Siegel forms, Δ, E₄Δ, E₆Δ, E₄²Δ, E₄E₆Δ
      and the symmetric square of Δ, have their representations here ({{constituents_of_gln}}, {{globalHolonomy_rank24_of_published}}).</li>
    <li><b>Above rank 24 the classes are not built.</b> The tree has a placeholder with the right number of steps and its theta row left at zero, so it is not the table of any lattices ({{photonGenus_not_genus}}).</li>
    <li><b>The primes are not yet one object.</b> The lattice, its step at each prime and the gluing from rank to rank are proved to fit together ({{unconditional}}), but the steps at different primes are separate steps of one lattice, not one step with every prime as a leg.</li>
  </ul>
  <p class="lede"><b>On black holes.</b> At a prime q a step with eigenvalue λ has the quadratic X² − λX + q. Up to scale that is also the quadratic for the two horizons of a spinning black hole, and when λ² ≥ 4q its roots are given by the hole's two temperatures
  ({{frobenius_of_temps}}). That is an exact identity between two quadratics. It does not say that a lattice is a black hole.</p>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the shtuka's page (scripts/shtukaview.py)
const num = x => x.toLocaleString('en-US'), md = (a, p) => ((a % p) + p) % p;
let SG = 1;
// p = a² + b² gives v = (a² − b², ±2ab), of squared length p²; M = {x : x·v ∈ pℤ}, L' = M + ℤ v/p (kneserM, kneserL')
function drawStep(){ const p = +$('sp').value; let ab = null; for (let a = 1; a * a < p; a++) for (let b = 1; b <= a; b++) if (a * a + b * b === p) ab = [a, b];
  $('sa').disabled = $('sb').disabled = !ab; $('sa').classList.toggle('on', SG === 1 && !!ab); $('sb').classList.toggle('on', SG === -1 && !!ab);
  const W = 460, R = 5.6, k = W / (2 * R), X = x => W / 2 + k * x, Y = y => W / 2 - k * y; let s = `<line x1="0" y1="${W / 2}" x2="${W}" y2="${W / 2}" stroke="var(--line)"/><line x1="${W / 2}" y1="0" x2="${W / 2}" y2="${W}" stroke="var(--line)"/>`;
  const dot = (x, y, c, tip) => { s += `<circle cx="${X(x).toFixed(1)}" cy="${Y(y).toFixed(1)}" ${c}/><circle cx="${X(x).toFixed(1)}" cy="${Y(y).toFixed(1)}" r="11" fill="transparent" data-tip="${tip}"/>`; }, N = Math.floor(R);
  if (!ab){ for (let x = -N; x <= N; x++) for (let y = -N; y <= N; y++) dot(x, y, 'r="4.4" fill="var(--ink)"', `(${x}, ${y})`);
    $('step').innerHTML = `<svg viewBox="0 0 ${W} ${W}" role="img" aria-label="the square grid">${s}</svg>`; let z = 0; for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) if ((x * x + y * y) % p === 0) z++;
    $('stepf').innerHTML = `<div class="kv"><span>directions</span><b>none: x² + y² is a multiple of ${p} only when x and y both are (${z} solution modulo ${p})</b><span>steps at ${p}</span><b>0</b></div><p class="note" style="margin:10px 0 0">${p} is one less than a multiple of 4. The square grid has no step there, so no shtuka.</p>`; return; }
  const [a, b] = ab, v = [a * a - b * b, SG * 2 * a * b], inM = (x, y) => md(x * v[0] + y * v[1], p) === 0; let keep = 0; for (let x = 0; x < p; x++) for (let y = 0; y < p; y++) if (inM(x, y)) keep++;
  for (let x = -N; x <= N; x++) for (let y = -N; y <= N; y++) if (!inM(x, y)) dot(x, y, 'r="4" fill="none" stroke="var(--s1)" stroke-width="1.7"', `thrown out: (${x}, ${y}) pairs to ${x * v[0] + y * v[1]}, not a multiple of ${p}`);
  const seen = new Set(), S = Math.ceil(R + p); for (let j = 1; j < p; j++) for (let x = -S; x <= S; x++) for (let y = -S; y <= S; y++){ if (!inM(x, y)) continue; const q = [x + j * v[0] / p, y + j * v[1] / p]; if (Math.abs(q[0]) > R || Math.abs(q[1]) > R) continue; const key = Math.round(q[0] * p) + ',' + Math.round(q[1] * p); if (seen.has(key)) continue; seen.add(key);
    dot(q[0], q[1], 'r="4.4" fill="var(--s2)"', `brought in: (${Math.round(q[0] * p)}/${p}, ${Math.round(q[1] * p)}/${p})`); }
  for (let x = -N; x <= N; x++) for (let y = -N; y <= N; y++) if (inM(x, y)) dot(x, y, 'r="4.8" fill="var(--ink)"', `kept: (${x}, ${y}) pairs to ${x * v[0] + y * v[1]}`);
  s += `<path d="M${X(0)},${Y(0)}L${X(v[0] / p)},${Y(v[1] / p)}" stroke="var(--s2)" stroke-width="2.4"/>`;
  $('step').innerHTML = `<svg viewBox="0 0 ${W} ${W}" role="img" aria-label="Kneser's step of the square grid at ${p}">${s}</svg>`;
  $('stepf').innerHTML = `<div class="kv"><span>the direction</span><b>v = (${v.join(', ')}), squared length ${v[0] ** 2 + v[1] ** 2} = ${p}²</b><span>kept</span><b>1 point in ${p * p / keep}: down by ${p * p / keep}</b><span>brought in</span><b>${p - 1} new points for each one kept: up by ${p}</b>
    <span>change of degree</span><b>log ${p} − log ${p} = 0</b><span>the new grid</span><b>is square again: ℤ² turned by ${(Math.atan2(v[1], v[0]) * 180 / Math.PI).toFixed(2)}°</b><span>directions at ${p}</span><b>2, one for each square root of −1 modulo ${p}</b></div>
    <p class="note" style="margin:10px 0 0">Hover a point to see why it stays or goes.</p>`; }
$('sp').addEventListener('change', drawStep); $('sa').addEventListener('click', () => { SG = 1; drawStep(); }); $('sb').addEventListener('click', () => { SG = -1; drawStep(); });

// steps at an odd p: the lines on which x₁² + … + xₙ² = 0 modulo p. Solutions are counted by adding one square at a time
function lines(n, p){ let c = new Array(p).fill(0n); c[0] = 1n; const sq = new Array(p).fill(0n); for (let x = 0; x < p; x++) sq[x * x % p]++; for (let i = 0; i < n; i++){ const d = new Array(p).fill(0n); for (let a = 0; a < p; a++) for (let b = 0; b < p; b++) d[(a + b) % p] += c[a] * sq[b]; c = d; } return (c[0] - 1n) / BigInt(p - 1); }
{ const tr = (n, p) => { let s = 0n; for (let j = 0; j < n - 1; j++) s += BigInt(p) ** BigInt(j); return s + BigInt(p) ** BigInt(n / 2 - 1); }, chi = p => p % 4 === 1 ? 2n : 0n; let bad = 0;
  $('counts').innerHTML = `<tr><th>prime</th><th>ℤ²: steps</th><th>trace of 1 ⊕ χ₄</th><th>D₄: steps</th><th>1 + p + p² + p</th><th>E₈: steps</th><th>1 + p + ⋯ + p⁶ + p³</th></tr>` + [3, 5, 7, 11, 13, 17, 19, 23, 29].map(p => { const r = [[lines(2, p), chi(p)], [lines(4, p), tr(4, p)], [lines(8, p), tr(8, p)]]; r.forEach(([a, b]) => { if (a !== b) bad++; });
    return `<tr><td>${p}</td>` + r.map(([a, b]) => `<td class="${a === 0n ? 'no' : ''}">${num(a)}</td><td class="${a === b ? 'no' : ''}">${num(b)}${a === b ? '' : ' ✗'}</td>`).join('') + '</tr>'; }).join(''); $('counts').dataset.bad = bad; }

function drawFrey(){ const A = Math.round(+$('ga').value), B = Math.round(+$('gb').value), g = (a, b) => b ? g(b, a % b) : a; if (!(A > 0 && B > 0) || g(A, B) !== 1 || A + B > 1e9){ $('freyf').innerHTML = '<p class="note" style="margin:0">A and B must be positive and coprime.</p>'; return; }
  const C = A + B, legs = []; [A, B, C].forEach(n => { for (let p = 2; p * p <= n; p++) if (n % p === 0){ legs.push(p); while (n % p === 0) n /= p; } if (n > 1) legs.push(n); }); legs.sort((a, b) => a - b); const up = Math.log(16) + 2 * (Math.log(A) + Math.log(B) + Math.log(C)), w = legs.reduce((s, p) => s + Math.log(p), 0);
  $('freyf').innerHTML = `<div class="kv"><span>the sum</span><b>${num(A)} + ${num(B)} = ${num(C)}</b><span>legs</span><b>${legs.map(num).join(', ')}</b><span>down, up</span><b>1, and 16 · ${num(A)}² · ${num(B)}² · ${num(C)}²</b><span>change of degree</span><b>${up.toFixed(3)}</b><span>weight of the legs</span><b>${w.toFixed(3)}</b><span>ratio</span><b>${(up / w).toFixed(3)}</b></div>`; }
['ga', 'gb'].forEach(i => $(i).addEventListener('input', drawFrey));
// rank 16: τ from Δ = q ∏ (1 − qⁿ)²⁴; the neighbours of E₈ ⊕ E₈ that are D₁₆⁺ (CountCL) and Lehmer as the window's centre
{ const N = 32, c = new Array(N + 1).fill(0n); c[0] = 1n;
  for (let n = 1; n <= N; n++) for (let r = 0; r < 24; r++) for (let k = N; k >= n; k--) c[k] -= c[k - n];
  const tau = p => c[p - 1], P = BigInt, rows = [2, 3, 5, 7, 11, 13, 17, 19, 23].map(p => { const q = P(p), t = tau(p), s = 1n + q + q * q + q * q * q, cl = q ** 4n * (q ** 7n - 1n) / (q - 1n) + q ** 7n + t * (q ** 4n - 1n) / (q - 1n),
    mu = t * s + [4n, 5n, 6n, 7n, 8n, 9n, 10n].reduce((a, j) => a + q ** j, 0n) + q ** 7n, num691 = 405n * s * (1n + q ** 11n - t), ok = num691 % 691n === 0n, cnt = num691 / 691n, off = s * (1n + q ** 11n) - 691n * cnt / 405n;
    return `<tr><td>${p}</td><td>${num(t)}</td><td>${num(mu)}${mu === cl ? '' : ' ✗'}</td><td>${ok ? num(cnt) : 'not whole ✗'}</td><td>${off === 0n ? 'on it ✗' : num(off)}</td></tr>`; });
  $('r16').innerHTML = '<tr><th>prime</th><th>τ(p)</th><th>Kneser eigenvalue μ₁₆(p), = Chenevier–Lannes</th><th>neighbours of E₈ ⊕ E₈ that are D₁₆⁺</th><th>centre less 691/405 × that, = (1 + p + p² + p³) τ(p)</th></tr>' + rows.join(''); }
drawStep(); drawFrey();
'''

if __name__ == '__main__':
    main()
