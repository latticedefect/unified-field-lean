#!/usr/bin/env python3
"""scripts/thesis9view.py — write dag/viewer/thesis9.html: the thesis's chapter 9, the strong force, Yang–Mills and the QED ladder, section by section.

Tom 2026-12-30: "Build chapter 9 page. Same framework: the gap floor, root frame, blocked root, AdS thermal, running, every section". The Lean behind it
is Vendor/Whole/Dec30/ThesisCh9 (joins 474, 483, 507): Deligne's floor as the exact infimum over the supersingular tower and the black-hole window, the
critical surface and the joint floor, tiling against AdS, the root frame, the blocked root at q = 2, the AdS side of the thermal test, the root in
physical units against the running coupling, and the arithmetic checks of §9.5. Everything drawn is computed in the page from the closed forms of the
Lean files (checked by need() below). The thermal, large-d and running-horizon comparisons with the lattice are numbers and are marked so.
The frame and the axiom check are scripts/notepage.py; the axioms come from dag/viewer/thesis9.axioms.out (the build of ThesisCh9/Axioms.lean).
Run from the repo root with /usr/bin/python3."""
import notepage as N
from dec25view import need

W, D = N.W, 'Dec30/ThesisCh9/'
CITED = [
    (D + 'GapFloor', ['moments_supersingular', 'gap_ge', 'gap_floor_sharp', 'gap_floor_isGLB', 'floor_is_window', 'tower_gap', 'floor_ratio_gt_three']),
    (D + 'SurfaceGap', ['pair_le', 'surface_gap', 'surface_gap_every_level']),
    (D + 'Joint', ['pair_decouple', 'eig_mem', 'joint_ge', 'jointPlanch_prod', 'joint_floor_sharp']),
    (D + 'Tiling', ['two_cos_int_iff', 'crystallographic_restriction', 'chord_sq_int_iff', 'tiling_iff_ads']),
    (D + 'RootFrame', ['strictRoot_iff_ratio', 'tower_ratio_isLUB', 'netRatio_lt_of_lt', 'netRatio_prime_le', 'prime_root_mass', 'root_q_tendsto_one',
                       'adsDim_tendsto']),
    (D + 'Blocked', ['hasRatio_pow', 'strictRootAt_of_hasRatio', 'blocked_root_two', 'exists_block_two']),
    (D + 'BlockedRunning', ['threshold_pos', 'threshold_eq_logCosh', 'rootTwo_of_time', 'rootTime_bounded_iff', 'flow_block', 'running_block_fixed', 'ricci_root_two',
                            'mk_block_unbounded', 'running_fewer_doublings']),
    (D + 'AdsThermal', ['anomaly_eq', 'at_hawkingPage', 'supercooled_negative', 'heat_pos', 'anomaly_tail', 'tail_over_latent', 'tail_over_latent_ads5', 'anomaly_ads5',
                        'heat_ads5', 'peak_ads5', 'peak_temperature_ads5', 'peak_over_latent_ads5', 'ads5_thermal']),
    (D + 'Checks', ['not_sum_three_sq', 'fcc_parity', 'fcc_empty', 'fcc_shells', 'fcc_cumulative', 'sigma_degrees', 'c2_four', 'c2_six', 'primeFactors_window',
                    'primes_seven', 'fractions_within']),
]

BODY = N.STORY + r'''
<style>:root{--c1:#2a78d6;--c2:#e2711d;--c3:#2e9e6b;--c0:#8a8780;--neg:#e34948;--mid:#f0efec} @media (prefers-color-scheme: dark){:root:not([data-theme="light"]){--c1:#3987e5;--c2:#ef8a3c;--c3:#3fae7c;--c0:#9a978f;--neg:#e66767;--mid:#383835}} :root[data-theme="dark"]{--c1:#3987e5;--c2:#ef8a3c;--c3:#3fae7c;--c0:#9a978f;--neg:#e66767;--mid:#383835}
.story sup,.story sub{line-height:0} table.whole td,table.whole th{text-align:left!important;font-family:inherit;vertical-align:top;line-height:1.5} table.whole td:first-child{white-space:nowrap} table.whole td:nth-child(2){min-width:180px}
@media (max-width:820px){table.whole td:nth-child(2){min-width:0;width:26%} table.whole td:first-child{white-space:normal;width:15%}} #whole+.card{margin:6px 0 26px}
.tag{display:inline-block;font-size:12px;font-weight:600;padding:1px 7px;border-radius:9px;margin-right:6px;white-space:nowrap} .t-p{background:color-mix(in srgb,var(--c3) 22%,transparent)} .t-c{background:color-mix(in srgb,var(--c2) 25%,transparent)} .t-n{background:color-mix(in srgb,var(--c1) 20%,transparent)} .t-r{background:var(--mid)} .t-o{border:1px solid var(--line)}</style>
<section class="story" id="ask">
  <h2>The question</h2>
  <p>Chapter 9 of the thesis is about the strong force. Its first claim is the largest: that the mass gap of Yang–Mills theory, one of the Clay problems, is a theorem of Pierre Deligne’s from 1974. Deligne proved that the eigenvalues of the Hecke operators are at most 2√q in size. On the network of supersingular curves at a prime level, T<sub>q</sub> has one eigenvalue q + 1, the wave that is the same everywhere, and all the others inside [−2√q, 2√q]. So there is a gap, at least (√q − 1)², at every level. The chapter reads this gap as the mass gap.</p>
  <p>The chapter then reads glueballs, the QCD scale, nuclear binding and the coefficients of QED’s perturbation series off the same networks. This page goes through it with the tree’s Lean: what the gap is exactly, what it can and cannot certify for Yang–Mills, where black holes come in, and what the arithmetic of §9.5 tests. At the end there is <a href="#whole">a table with every section of the chapter</a> and where it stands.</p>
</section>

<section class="story" id="floor">
  <h2>The gap floor</h2>
  <p>Deligne’s bound is a floor: every cusp value of T<sub>q</sub> has gap at least (√q − 1)² below q + 1, at every level ({{gap_ge}}). Is it ever reached? At one level no, but along the tower of levels yes. Jean-Pierre Serre proved in 1997 that the eigenvalues spread out with a definite density, the q-Plancherel density drawn below, and that density reaches the edges ±2√q. So for every ε some level has a gap within ε of the floor ({{gap_floor_sharp}}), and (√q − 1)² is the greatest lower bound of the gaps, not just a bound ({{gap_floor_isGLB}}, {{tower_gap}}).</p>
  <p>The chapter noticed, from a scan, that its smallest gaps sit just above the width of a window of black holes, 0.057 at q = 2 and 0.134 at q = 3. The Lean shows these are the same number exactly. Divide the floor by q + 1: (√q − 1)²/(q + 1) = 1 − 2√q/(q + 1). That is 1 − T<sub>min</sub>/T<sub>HP</sub>, the fraction of temperatures where an anti-de Sitter black hole exists but does not yet win, for the hole whose Hecke factor has degree q ({{floor_is_window}}). Its boundary has dimension d = 2q/(q − 1): 4 at q = 2, 3 at q = 3.</p>
  <p>The chapter’s “colour factor” Δ(T₃)/Δ(T₂) = 1.76 ≈ √3 is a ratio at level 167 only. The floors themselves have ratio (√3 − 1)²/(√2 − 1)², more than 3 ({{floor_ratio_gt_three}}).</p>
</section>
<div class="fig"><div class="controls"><span class="muted">the prime q:</span> <span id="qpick"></span></div>
  <div class="two"><div class="chart"><h4>Where the eigenvalues lie</h4><div class="cap">The q-Plancherel density on [−2√q, 2√q], Serre’s law. Orange: the wave that is the same everywhere, at q + 1. The gap between is at least (√q − 1)²</div><div id="c-planch"></div></div>
  <div class="chart"><h4>The floor and the window</h4><div class="cap">Computed in the page</div><div id="c-floorkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="surface">
  <h2>Several primes on one surface</h2>
  <p>§9.3.7 puts several Hecke operators on one network at once, with weights z<sub>q</sub>, on the surface Σ z<sub>q</sub>(q + 1) = 1 where the wave that is the same everywhere stands still. The cusp waves then see 1 − Σ z<sub>q</sub> a<sub>q</sub>. Is that a gap for all of them together?</p>
  <p>It is, at every level, as an operator bound with no joint diagonalisation: 1 − Σ z<sub>q</sub>T<sub>q</sub> ≥ Σ z<sub>q</sub>(√q − 1)² on the cusp space ({{surface_gap_every_level}}, {{pair_le}}). And the bound is the best one. Along the tower two different primes decouple: the normalised trace of T<sub>q</sub>T<sub>r</sub> goes to zero ({{pair_decouple}}), the eigenvalues at q and r become independent, and somewhere both sit at their edges together ({{joint_ge}}, {{joint_floor_sharp}}). The chapter’s equal traces at level 167, 22 = 22 and 16 = 16, are facts of that level, not a law.</p>
  <p>Below, the joint density of the eigenvalues of T₂ and T₃ in the limit, and the point of the surface you choose. The floor is reached at the corner, where both are at their Ramanujan edges.</p>
</section>
<div class="fig"><div class="controls"><label for="zt">point on the surface, share of T₂: <b id="ztv"></b></label> <input id="zt" type="range" min="0" max="100" value="50" style="flex:1;min-width:180px"></div>
  <div class="two"><div class="chart"><h4>The joint law of T₂ and T₃</h4><div class="cap">Across: the eigenvalue of T₂. Up: that of T₃. Shade: the product of the two Plancherel densities. Line: where 1 − z₂λ − z₃μ equals its floor</div><div id="c-joint"></div></div>
  <div class="chart"><h4>On the surface</h4><div class="cap">3z₂ + 4z₃ = 1</div><div id="c-jointkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="tile">
  <h2>Tiling and AdS pick the same primes</h2>
  <p>The chapter assigns glueballs by the crystallographic restriction: a symmetry of a three-dimensional lattice can only turn by 1, 2, 3, 4 or 6 steps to the circle. The thesis’s Lean for it checked that a list does not contain 5. The theorem is here, from Niven’s theorem in Mathlib: 2cos(2π/n) is a whole number only for n = 1, 2, 3, 4, 6 ({{two_cos_int_iff}}), so an integer matrix that turns by 2π/n has n among them ({{crystallographic_restriction}}).</p>
  <p>§9.1.2c and the addendum of §9.3.7 read the primes two ways. The Hecke degree q is the square of the short diagonal of a regular polygon exactly when q = 4cos²(π/n) is whole ({{chord_sq_int_iff}}). It is the degree of an AdS horizon with a whole-number boundary dimension exactly when q(d − 2) = d. For a prime, both happen exactly at q = 2 and q = 3 ({{tiling_iff_ads}}): the square and AdS₅ at 2, the hexagon and AdS₄ at 3. At q = 5 the half-edge √5 is longer than 2 and is the chord of no polygon. So the pentagon of the weak force, φ = 2cos(π/5), belongs to n = 5, not to q = 5, and q = 7, where the chapter puts gravity, has no horizon of whole dimension.</p>
</section>
<div class="fig"><div class="two"><div class="chart"><h4>Degree against dimension</h4><div class="cap">q = d/(d − 2). Dots: the primes. Ringed: a whole-number dimension</div><div id="c-qd"></div></div>
  <div class="chart"><h4>The two polygons</h4><div class="cap">The square and the hexagon, with the chord √q of length √2 and √3</div><div id="c-poly"></div></div></div></div>

<section class="story" id="root">
  <h2>What a prime can certify</h2>
  <p>The open link of the Yang–Mills chain is a gap of the four-dimensional transfer operator that does not close as the box grows (LIVE_PROOF §2, link 5). The tree reads such a gap as a <i>strict root</i>: one q at which every state above the vacuum has ratio below netRatio q = 2√q/(q + 1) ({{strictRoot_iff_ratio}}). The supersingular tower has exactly this form, with one ratio for every level, and its ratio is exactly netRatio q ({{tower_ratio_isLUB}}).</p>
  <p>That number falls as q grows ({{netRatio_lt_of_lt}}), so over the primes it is largest at q = 2, where it is 2√2/3 ({{netRatio_prime_le}}). A strict root at a prime therefore certifies a lattice mass of at least log cosh η<sub>q</sub> per step, 0.0589 at q = 2 ({{prime_root_mass}}). It cannot certify a gap that shrinks in lattice units, and that is what the continuum needs: there the roots go to q → 1 and the dimension of the matching horizon to infinity ({{root_q_tendsto_one}}, {{adsDim_tendsto}}).</p>
  <p class="not"><b>The chapter’s §9.1.2 corrected.</b> “The hard half reduces to Deligne” holds for one lattice step per Hecke step only at a fixed coupling. Deligne’s gap is proved and sharp; the lattice’s is the open link.</p>
</section>
<div class="fig"><div class="two"><div class="chart"><h4>The ratio a prime allows</h4><div class="cap">Across: q. Blue: netRatio q = 2√q/(q + 1). Orange: the lattice mass per step it certifies, log cosh η<sub>q</sub></div><div id="c-net"></div></div>
  <div class="chart"><h4>At the primes</h4><div class="cap">The ratio, the mass per step and the horizon’s dimension</div><div id="c-netkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="block">
  <h2>The root on a block</h2>
  <p>q → 1 is forced only if one Hecke step is one step of the lattice. Let a Hecke step span b steps of time. If the transfer operator has the ratio e<sup>−δ</sup> in every large volume, its b-th power has e<sup>−bδ</sup> ({{hasRatio_pow}}), and as soon as bδ &gt; log(3/(2√2)) the block is a strict root at q = 2, AdS₅, in every large volume ({{blocked_root_two}}, {{exists_block_two}}). The threshold is log cosh(½ log 2), the rapidity of the AdS₅ step ({{threshold_eq_logCosh}}).</p>
  <p>Read in physical units, with spacing a and physical gap m = δ/a, the block has to last log cosh(½ log 2)/m, 0.0589 correlation lengths ({{rootTwo_of_time}}). That time stays bounded exactly when the physical gap stays positive ({{rootTime_bounded_iff}}). So the root at q = 2 on a block of fixed physical time is the continuum gap, no more and no less: the physical dimension 4 and the prime 2 agree, and the open input is unchanged.</p>
</section>
<div class="fig"><div class="controls"><label for="dl">the gap per step δ = <b id="dlv"></b></label> <input id="dl" type="range" min="0" max="100" value="55" style="flex:1;min-width:180px"></div>
  <div class="two"><div class="chart"><h4>The ratio of a block of b steps</h4><div class="cap">Across: b. Up: e<sup>−bδ</sup>. Dashed: 2√2/3, below which the block is a root at q = 2</div><div id="c-block"></div></div>
  <div class="chart"><h4>The smallest block</h4><div class="cap">Its length in steps and in correlation lengths</div><div id="c-blockkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="run">
  <h2>Against the running coupling</h2>
  <p>The tree has its own running coupling. One block step of scale b toward the coarse lattice is the Ricci flow of the gauge group for the time (11/12π²) log b (Tom’s <span class="mono">YangMills.RicciFlow.hatBeta_coarse</span>); on SU(2) = S³ that flow lowers the coupling by the one-loop slope ({{flow_block}}). The flow is a homothety: along the exact running the block that carries any coupling β to a fixed one has one physical size ({{running_block_fixed}}), and from any β it lands at 11/25, where the gap is proved and a block of time steps is a root at q = 2 ({{ricci_root_two}}).</p>
  <p>The Migdal–Kadanoff step loses against it. It lowers β by C/32 per doubling, less than the running’s 11C log 2/(24π²) ({{running_fewer_doublings}}): 3% more doublings, and a block that outgrows every physical length ({{mk_block_unbounded}}). If the blocked theory were the theory at 11/25 up to a bounded loss, the root would come back to every β at one physical time. That is the open input, RH.WeakCoupling.OneStepAbove, in one place for all three frames.</p>
</section>
<div class="fig"><div class="two"><div class="chart"><h4>The block in physical units</h4><div class="cap">Across: the coupling β of SU(2), from the edge 11/25. Up: log₂ of the block’s physical size over the running’s. Blue: the exact running, flat. Orange: Migdal–Kadanoff</div><div id="c-run"></div></div>
  <div class="chart"><h4>Doublings to reach 11/25</h4><div class="cap">At the coupling marked</div><div class="controls" style="margin:6px 0"><input id="rb" type="range" min="60" max="1200" value="300" style="flex:1"></div><div id="c-runkv" class="kv"></div></div></div></div>

<section class="story" id="ads">
  <h2>The AdS side</h2>
  <p>The gap floor is the window of an anti-de Sitter black hole, so the hole was set against deconfinement on the lattice. The tree has the hole in every boundary dimension d: temperature dρ + (d − 2)/ρ, free energy ρ<sup>d−2</sup>(1 − ρ²), energy (d − 1)(ρ<sup>d</sup> + ρ<sup>d−2</sup>). Its trace anomaly ε − (d − 1)p is 2(d − 1)ρ<sup>d−2</sup> ({{anomaly_eq}}). At the Hawking–Page point the pressure vanishes and the anomaly is the latent heat ({{at_hawkingPage}}); below it the hole that survives has negative pressure ({{supercooled_negative}}).</p>
  <p>Over T<sup>d</sup> the anomaly falls as T<sup>−2</sup> ({{anomaly_tail}}); in units of the latent heat the coefficient is (2(d − 1)/d)<sup>d−2</sup>, 9/4 at d = 4 ({{tail_over_latent}}, {{tail_over_latent_ads5}}). At d = 4 the anomaly over T⁴ peaks at ρ² = 3/2 ({{peak_ads5}}), at T/T<sub>c</sub> = 8/(3√6) = 1.089 ({{peak_temperature_ads5}}), with height 2187/2048 of the latent heat ({{peak_over_latent_ads5}}, {{ads5_thermal}}). The hole exists down to T<sub>min</sub>/T<sub>c</sub> = √(d(d − 2))/(d − 1), which at d = 4 is 2√2/3, the network’s ratio at q = 2.</p>
  <p class="not"><b>Against the lattice: numbers, not Lean.</b> Large-N SU(N) gives the tail 1.13 [0.92, 1.40] against 9/4, the peak at 1.01 T<sub>c</sub> against 1.089, the height 0.94 against 1.068. The structure agrees (first order, p = 0 at T<sub>c</sub>, negative pressure supercooled, the T<sup>−2</sup> tail); the tail is about twice the lattice’s. A first try to fix the factor with a running dilaton (improved holographic QCD) matched the lattice, but its coupling does not run like Yang–Mills: its β-function is 11 to 249 times the two-loop one over 0.01 ≤ λ ≤ 3, and its two parameters were fitted to lattice data. That match tests nothing of ours.</p>
</section>
<div class="fig"><div class="controls"><label for="dd">boundary dimension d = <b id="ddv"></b></label> <input id="dd" type="range" min="3" max="8" value="4"></div>
  <div class="two"><div class="chart"><h4>The trace anomaly over its latent heat</h4><div class="cap">Across: T/T<sub>c</sub>. Solid: the large hole. Dashed: supercooled, down to T<sub>min</sub>. Dotted: the tail. At d = 4, grey: the large-N lattice (numbers)</div><div id="c-anom"></div></div>
  <div class="chart"><h4>Free energy against temperature</h4><div class="cap">Small holes, the supercooled branch and the large holes. The large hole wins where its free energy drops below zero, at T<sub>c</sub></div><div id="c-free"></div></div></div></div>

<section class="story" id="check">
  <h2>What the arithmetic of §9.5 tests</h2>
  <p>§9.5.10b finds the FCC lattice empty at squared distance 28 and calls it the gauge gap. No point has x² + y² + z² = 4<sup>a</sup>(8b + 7) ({{not_sum_three_sq}}), the easy half of Legendre’s three-square theorem, and an integer point of even norm has even coordinate sum ({{fcc_parity}}), so the FCC shells at 28, 60, 92, 112, 124, 156 and 188 are empty ({{fcc_empty}}, {{fcc_shells}}). The empty shell is Legendre’s, not a gauge gap. The degrees the section reads as dim E₇ or |PSL(2, 7)| are divisor sums σ₁(n) ({{sigma_degrees}}).</p>
  <p>§9.5.4 reads the leading coefficients 3360 and 10103940 of the four- and five-loop terms as carrying the first framework primes, and predicts 13 next. Both are n<sup>n</sup>(n + 1)⋯(2n − 1) over a power of two ({{c2_four}}, {{c2_six}}), and the primes of that number are exactly the primes below 2n, for every n ({{primeFactors_window}}). So 13 at n = 7 is forced ({{primes_seven}}). §9.5.7 corrects the five-loop coefficient by 2/13; seventeen small fractions land in the same error window ({{fractions_within}}).</p>
</section>
<div class="fig"><div class="chart"><h4>The FCC shells</h4><div class="cap">Across: the squared distance. Up: the number of lattice points. Red: an empty shell, of the form 4ᵃ(8b + 7)</div><div id="c-fcc"></div></div></div>

<section class="story" id="whole">
  <h2>Every section of the chapter</h2>
  <p><span class="tag t-p">Proved</span> in Lean, on the standard axioms, for what the words in the row say. <span class="tag t-n">Numbers</span> computed or compared, not in Lean. <span class="tag t-c">Corrected</span> the chapter’s reading has to change. <span class="tag t-r">Reading</span> an identification. <span class="tag t-o">Not here</span> this page does not touch it.</p>
</section>
<div class="card" style="overflow-x:auto"><table class="n whole"><tr><th>Section</th><th>What it is about</th><th>Where it stands</th></tr>
<tr><td>9.0</td><td>The question</td><td><span class="tag t-r">Reading</span> The Yang–Mills gap as Deligne’s.</td></tr>
<tr><td>9.1.1</td><td>Existence of the gap, Deligne 1974</td><td><span class="tag t-p">Proved</span> the floor (√q − 1)² at every level and its sharpness along the tower ({{gap_ge}}, {{gap_floor_isGLB}}); normalised it is the AdS window ({{floor_is_window}}).</td></tr>
<tr><td>9.1.2</td><td>The hard half reduces to Deligne</td><td><span class="tag t-c">Corrected</span> A prime certifies at most log cosh η<sub>q</sub> per lattice step ({{prime_root_mass}}); on a block the root sits at q = 2, and a block of bounded physical time is the continuum gap itself ({{blocked_root_two}}, {{rootTime_bounded_iff}}). Link 5 is open.</td></tr>
<tr><td>9.1.2b</td><td>One Deligne theorem, four outputs</td><td><span class="tag t-r">Reading</span></td></tr>
<tr><td>9.1.2c</td><td>The weak force is the golden ramification</td><td><span class="tag t-c">Corrected</span> The pentagon’s φ is the chord of n = 5; at q = 5 the half-edge √5 is the chord of no polygon ({{tiling_iff_ads}}).</td></tr>
<tr><td>9.1.2d</td><td>Gravity at q = 7</td><td><span class="tag t-c">Corrected</span> q = 7 has no AdS horizon of whole dimension (d = 7/3).</td></tr>
<tr><td>9.1.3</td><td>What is proved</td><td>The floor and the window, proved; the gap of Yang–Mills, not.</td></tr>
<tr><td>9.2.1–9.2.3</td><td>Glueballs 8, 11, 12, 7; the crystallographic restriction</td><td><span class="tag t-p">Proved</span> the restriction itself, from Niven ({{crystallographic_restriction}}). <span class="tag t-n">Numbers</span> the integers are assigned, not derived; against the lattice (Athenodorou–Teper 2021) the ratios are right to 5% and the exact 8 : 11 : 12 is excluded.</td></tr>
<tr><td>9.2.4</td><td>The 7–11 harmonic cap</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>9.3.1–9.3.4</td><td>The QCD scale, α<sub>s</sub>, the β-function, Λ<sub>QCD</sub></td><td><span class="tag t-o">Not here</span> The tree’s running is the Ricci flow of the group ({{flow_block}}).</td></tr>
<tr><td>9.3.5–9.3.6</td><td>Nuclear binding, magic numbers</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>9.3.7</td><td>Four condensates on one surface; the colour factor √3</td><td><span class="tag t-p">Proved</span> the surface gap at every level and its sharpness ({{surface_gap_every_level}}, {{joint_floor_sharp}}). <span class="tag t-c">Corrected</span> the floors’ ratio is above 3 ({{floor_ratio_gt_three}}); 1.76 is a ratio at level 167.</td></tr>
<tr><td>9.3.8</td><td>The four-force trace-squared table</td><td><span class="tag t-c">Corrected</span> pair traces of different primes vanish along the tower ({{pair_decouple}}); the equal traces at 167 are facts of that level.</td></tr>
<tr><td>9.4</td><td>The lepton–glueball duality</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>9.5.1–9.5.3</td><td>The QED engine, the loop hierarchy, C₃</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>9.5.4</td><td>Picard–Fuchs structure; the cross-loop primes</td><td><span class="tag t-c">Corrected</span> the primes of n<sup>n</sup>(n + 1)⋯(2n − 1) are the primes below 2n for every n ({{primeFactors_window}}); 13 next is forced.</td></tr>
<tr><td>9.5.5–9.5.6d</td><td>Polylogs, the C₃ dictionary, four loops</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>9.5.7</td><td>The C₅ correction 2/13</td><td><span class="tag t-c">Corrected</span> 17 small fractions land in the same window ({{fractions_within}}).</td></tr>
<tr><td>9.5.8–9.5.10</td><td>The denominator rule; bound states</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>9.5.10b</td><td>FCC shells; the empty shell at 28; composite degrees</td><td><span class="tag t-p">Proved</span> the empty shells are Legendre’s ({{not_sum_three_sq}}, {{fcc_empty}}); the degrees are σ₁ ({{sigma_degrees}}). <span class="tag t-c">Corrected</span> “gauge gap” and the Lie readings.</td></tr>
<tr><td>9.6</td><td>The Osterwalder–Schrader axioms</td><td><span class="tag t-o">Not here</span> Existence of Yang–Mills is OpenAI’s submission, identified with the tree’s lattice in RH.OpenaiLawBridge.</td></tr>
<tr><td>9.3.7 add.</td><td>Black-hole rungs at q = 2, 3</td><td><span class="tag t-p">Proved</span> the AdS₅ side: anomaly, latent heat, the 9/4 tail, the peak ({{ads5_thermal}}). <span class="tag t-n">Numbers</span> against the lattice the tail is twice too big.</td></tr>
<tr><td>9.9</td><td>Open problems</td><td>The gap of Yang–Mills at weak coupling stays open at one input: the way back from 11/25 at the running’s rate.</td></tr>
</table></div>

<section class="story" id="open-s">
  <h2>What is proved, and what is our way of speaking</h2>
  <p class="not"><b>Proved in Lean.</b> Deligne’s floor at every level and its sharpness along the tower; the floor over q + 1 as the AdS window; the surface gap and the joint floor; the restriction and the primes 2 and 3 where tiling and AdS meet; the root frame and the mass a prime certifies; the root at q = 2 on a block, in lattice and in physical units; the block against the Ricci-flow running and against Migdal–Kadanoff; the AdS₅ thermal numbers; the empty FCC shells, the divisor sums, the forced primes, the 17 fractions.</p>
  <p class="not"><b>Computed in this page.</b> The Plancherel densities and their joint law, the floors and windows, the ratios and masses at the primes, the blocks, the doublings, the hole’s curves, the FCC shells.</p>
  <p class="not"><b>Numbers, not Lean.</b> The thermal comparison with the large-N lattice; the large-d test (it fails: large d is only weak bare coupling); the improved holographic test and its correction.</p>
  <p class="not"><b>Our way of speaking.</b> That Deligne’s gap is the mass gap; that the black-hole window is a physical window of Yang–Mills; which force sits at which prime.</p>
  <p class="not"><b>Not here.</b> The gap of Yang–Mills at weak coupling; the QCD scale; the glueball masses; the QED coefficients themselves.</p>
  <details class="card"><summary>The theorems on this page</summary><p class="note">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>, or fewer.</p><table class="thm">__ROWS__</table></details>
</section>
'''

SCRIPT = N.STORY_JS + r'''
// chapter 9: the gap floor, the root frame, the block, the running, the AdS hole, the FCC shells (scripts/thesis9view.py)
const gcd = (a, b) => b ? gcd(b, a % b) : a, dimTxt = q => { const g = gcd(2 * q, q - 1); return (q - 1) / g === 1 ? String(2 * q / g) : `${2 * q / g}/${(q - 1) / g}`; }, PRIMES = [2, 3, 5, 7, 11, 13], net = q => 2 * Math.sqrt(q) / (q + 1), floorQ = q => (Math.sqrt(q) - 1) ** 2, dimQ = q => 2 * q / (q - 1);
const planch = (q, x) => Math.abs(x) >= 2 * Math.sqrt(q) ? 0 : (q + 1) * Math.sqrt(4 * q - x * x) / (2 * Math.PI * ((q + 1) ** 2 - x * x));
const frac = (v, d = 4) => num(v, d);

// ---------- the Plancherel density and the floor ----------
let QP = 2;
function drawPlanch(){ const q = QP, e = 2 * Math.sqrt(q), W = 460, H = 300, lo = -e - .6, hi = q + 1 + .8, X = x => 30 + (x - lo) / (hi - lo) * (W - 50), pts = []; for (let i = 0; i <= 400; i++){ const x = -e + 2 * e * i / 400; pts.push([x, planch(q, x)]); } const top = Math.max(...pts.map(p => p[1])) * 1.12, Y = y => H - 40 - y / top * (H - 80);
  let s = `<g class="ax"><line x1="24" x2="${W - 14}" y1="${H - 40}" y2="${H - 40}"/></g><path d="${line(pts, X, Y)}L${X(e)},${Y(0)}L${X(-e)},${Y(0)}Z" fill="var(--c1)" fill-opacity=".22" stroke="var(--c1)" stroke-width="2"/>`;
  s += `<line x1="${X(q + 1)}" x2="${X(q + 1)}" y1="${Y(0)}" y2="34" stroke="var(--c2)" stroke-width="3"/>` + txt(X(q + 1), 26, 'q + 1 = ' + (q + 1), 'text-anchor="middle" style="fill:var(--c2);font-weight:600"');
  s += `<path d="M${X(e)},${Y(0) - 16}H${X(q + 1)}" stroke="var(--ink)" stroke-width="1.6" marker-end="url(#ar)" marker-start="url(#ar)"/>` + txt(X(q + 1) - 8, Y(0) - 26, 'gap ≥ (√q − 1)² = ' + frac(floorQ(q), 3), 'text-anchor="end" style="fill:var(--ink)"');
  [-e, 0, e].forEach(x => { s += txt(X(x), Y(0) + 14, x === 0 ? '0' : (x < 0 ? '−' : '') + '2√' + q, 'text-anchor="middle"'); });
  svg('c-planch', W, H, 'The q-Plancherel density and the trivial eigenvalue', '<defs><marker id="ar" viewBox="0 0 10 10" refX="5" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M0,0L10,5L0,10z" fill="var(--ink)"/></marker></defs>' + s);
  let mass = 0; for (let i = 0; i < 4000; i++){ const x = -e + 2 * e * (i + .5) / 4000; mass += planch(q, x) * 2 * e / 4000; }
  kv('c-floorkv', [['q', q], ['band', `[−${frac(e, 3)}, ${frac(e, 3)}]`], ['floor (√q − 1)²', frac(floorQ(q))], ['floor/(q + 1)', frac(floorQ(q) / (q + 1))], ['1 − 2√q/(q + 1)', frac(1 - net(q))], ['T_min/T_HP = netRatio q', frac(net(q))], ['horizon’s dimension d = 2q/(q − 1)', frac(dimQ(q), 3)], ['mass of the density', frac(mass, 4)]]);
  $('qpick').innerHTML = PRIMES.map(p => `<button class="btn sm${p === QP ? ' on' : ''}" data-q="${p}">${p}</button>`).join(' '); $('qpick').querySelectorAll('[data-q]').forEach(b => b.onclick = () => { QP = +b.dataset.q; drawPlanch(); });
  $('c-planch').dataset.ok = Math.abs(mass - 1) < 2e-3 && PRIMES.every(p => Math.abs(floorQ(p) / (p + 1) - (1 - net(p))) < 1e-12); }

// ---------- the joint law of T2 and T3 on the surface 3 z2 + 4 z3 = 1 ----------
function drawJoint(){ const t = +$('zt').value / 100, z2 = t / 3, z3 = (1 - t) / 4, e2 = 2 * Math.SQRT2, e3 = 2 * Math.sqrt(3), W = 460, H = 400, X = l => 56 + (l + e2) / (2 * e2) * (W - 150), Y = m => H - 50 - (m + e3) / (2 * e3) * (H - 130); $('ztv').textContent = num(t);
  const n = 46; let heat = '', mx = 0; const G = []; for (let i = 0; i < n; i++) for (let j = 0; j < n; j++){ const l = -e2 + (i + .5) * 2 * e2 / n, m = -e3 + (j + .5) * 2 * e3 / n, v = planch(2, l) * planch(3, m); G.push([l, m, v]); mx = Math.max(mx, v); }
  G.forEach(([l, m, v]) => { heat += `<rect x="${X(l - e2 / n).toFixed(1)}" y="${Y(m + e3 / n).toFixed(1)}" width="${(X(e2 / n) - X(-e2 / n) + .6).toFixed(1)}" height="${(Y(-e3 / n) - Y(e3 / n) + .6).toFixed(1)}" fill="var(--c1)" fill-opacity="${(.04 + .94 * (v / mx) ** 1.6).toFixed(3)}"/>`; });
  const fl = z2 * floorQ(2) + z3 * floorQ(3), c = 1 - fl; let over = `<rect x="${X(-e2)}" y="${Y(e3)}" width="${X(e2) - X(-e2)}" height="${Y(-e3) - Y(e3)}" fill="none" stroke="var(--line)"/>`;
  if (z3 > 1e-9){ const l0 = -e2 * .2, l1 = e2 + 1.6, m = l => (c - z2 * l) / z3; over += `<line x1="${X(l0)}" y1="${Y(m(l0))}" x2="${X(l1)}" y2="${Y(m(l1))}" stroke="var(--c2)" stroke-width="2.4"/>`; } else over += `<line x1="${X(e2)}" y1="${Y(-e3)}" x2="${X(e2)}" y2="${Y(e3 + 1.4)}" stroke="var(--c2)" stroke-width="2.4"/>`;
  over += `<circle cx="${X(e2)}" cy="${Y(e3)}" r="6.5" fill="var(--c2)" stroke="var(--panel)" stroke-width="2" data-tip="both at their Ramanujan edges: 2√2 and 2√3"/>` + txt(X(e2) - 12, Y(e3) + 22, 'the floor: both at their edges', 'text-anchor="end" style="fill:var(--panel);font-weight:600;paint-order:stroke;stroke:var(--c2);stroke-width:5px"');
  [-e2, 0, e2].forEach(l => { over += txt(X(l), Y(-e3) + 16, l === 0 ? '0' : (l < 0 ? '−' : '') + '2√2', 'text-anchor="middle"'); }); [-e3, 0, e3].forEach(m => { over += txt(X(-e2) - 6, Y(m) + 4, m === 0 ? '0' : (m < 0 ? '−' : '') + '2√3', 'text-anchor="end"'); });
  over += txt(X(0), H - 12, 'eigenvalue of T₂', 'text-anchor="middle"') + txt(14, Y(0), 'of T₃', 'text-anchor="middle" transform="rotate(-90 14 ' + Y(0).toFixed(1) + ')"');
  svg('c-joint', W, H, 'The joint Plancherel law of T2 and T3 with the floor line', '<defs><clipPath id="jc"><rect x="' + X(-e2) + '" y="' + Y(e3) + '" width="' + (X(e2) - X(-e2)) + '" height="' + (Y(-e3) - Y(e3)) + '"/></clipPath></defs><g clip-path="url(#jc)">' + heat + '</g>' + over);
  kv('c-jointkv', [['z₂ · z₃', `${num(z2, 4)} · ${num(z3, 4)}`], ['3z₂ + 4z₃', num(3 * z2 + 4 * z3, 6)], ['floor z₂(√2 − 1)² + z₃(√3 − 1)²', num(fl, 5)], ['1 − z₂·2√2 − z₃·2√3', num(1 - z2 * e2 - z3 * e3, 5)]]);
  $('c-joint').dataset.ok = Math.abs((1 - z2 * e2 - z3 * e3) - fl) < 1e-12; }
$('zt').addEventListener('input', drawJoint);

// ---------- degree against dimension, and the two polygons ----------
function drawQD(){ const W = 460, H = 320, X = d => 50 + (d - 2) / 6.5 * (W - 70), Y = q => H - 40 - (q - 1) / 13 * (H - 70); let s = '<g class="ax">' + [1, 3, 5, 7, 9, 11, 13].map(q => `<line x1="44" x2="${W - 16}" y1="${Y(q)}" y2="${Y(q)}"/>` + txt(38, Y(q) + 4, q, 'text-anchor="end"')).join('') + '</g>';
  const pts = []; for (let i = 0; i <= 300; i++){ const d = 2.08 + 6.4 * i / 300; pts.push([d, d / (d - 2)]); } s += `<path d="${line(pts.filter(p => p[1] <= 14), X, Y)}" fill="none" stroke="var(--c1)" stroke-width="2.2"/>`;
  PRIMES.forEach(q => { const d = dimQ(q), whole = Math.abs(d - Math.round(d)) < 1e-9; if (d > 8.5) return; s += `<circle cx="${X(d)}" cy="${Y(q)}" r="${whole ? 9 : 5}" fill="${whole ? 'none' : 'var(--c0)'}" stroke="${whole ? 'var(--c2)' : 'none'}" stroke-width="2.4" data-tip="q = ${q}: d = ${dimTxt(q)}"/>` + (whole ? `<circle cx="${X(d)}" cy="${Y(q)}" r="4" fill="var(--c2)"/>` : '') + txt(X(d) + 12, Y(q) - 6, `q = ${q}, d = ${dimTxt(q)}`, ''); });
  [3, 4, 5, 6, 7, 8].forEach(d => { s += txt(X(d), H - 18, 'd = ' + d, 'text-anchor="middle"'); }); svg('c-qd', W, H, 'Hecke degree against boundary dimension', s);
  const poly = (cx, cy, r, n, lab) => { const P = [...Array(n)].map((_, k) => [cx + r * Math.cos(Math.PI / 2 + 2 * Math.PI * k / n), cy - r * Math.sin(Math.PI / 2 + 2 * Math.PI * k / n)]); let q = `<polygon points="${P.map(p => p.map(v => v.toFixed(1)).join(',')).join(' ')}" fill="var(--c1)" fill-opacity=".12" stroke="var(--c1)" stroke-width="2"/>`; q += `<line x1="${P[0][0].toFixed(1)}" y1="${P[0][1].toFixed(1)}" x2="${P[2][0].toFixed(1)}" y2="${P[2][1].toFixed(1)}" stroke="var(--c2)" stroke-width="3"/>`; return q + txt(cx, cy + r + 26, lab, 'text-anchor="middle" style="fill:var(--ink)"'); };
  const side4 = 100 * Math.SQRT2, r6 = side4; svg('c-poly', 460, 320, 'The square and the hexagon with their short diagonals', poly(120, 140, 100, 4, 'n = 4: chord √2, q = 2, d = 4') + poly(340, 140, 80, 6, 'n = 6: chord √3, q = 3, d = 3'));
  const chordSq = n => 4 * Math.cos(Math.PI / n) ** 2; $('c-qd').dataset.ok = Math.abs(chordSq(4) - 2) < 1e-12 && Math.abs(chordSq(6) - 3) < 1e-12 && PRIMES.filter(q => Number.isInteger(Math.round(dimQ(q) * 1e9) / 1e9)).join() === '2,3'; }

// ---------- the ratio a prime allows ----------
function drawNet(){ const W = 460, H = 320, X = q => 50 + (q - 1) / 13 * (W - 70), Y = v => H - 40 - v * (H - 70); let s = '<g class="ax">' + [0, .25, .5, .75, 1].map(v => `<line x1="44" x2="${W - 16}" y1="${Y(v)}" y2="${Y(v)}"/>` + txt(38, Y(v) + 4, num(v), 'text-anchor="end"')).join('') + '</g>';
  const a = [], b = []; for (let i = 0; i <= 300; i++){ const q = 1 + 13 * i / 300; a.push([q, net(q)]); b.push([q, Math.min(1, -Math.log(net(q)))]); }
  s += `<path d="${line(a, X, Y)}" fill="none" stroke="var(--c1)" stroke-width="2.4"/><path d="${line(b, X, Y)}" fill="none" stroke="var(--c2)" stroke-width="2.4"/>`;
  PRIMES.forEach(q => { s += `<circle cx="${X(q)}" cy="${Y(net(q))}" r="5" fill="var(--c1)" data-tip="q = ${q}: ratio ${num(net(q), 4)}"/><circle cx="${X(q)}" cy="${Y(-Math.log(net(q)))}" r="5" fill="var(--c2)" data-tip="q = ${q}: mass per step ${num(-Math.log(net(q)), 4)}"/>` + txt(X(q), H - 20, q, 'text-anchor="middle"'); });
  s += txt(X(1), H - 20, '1', 'text-anchor="middle"') + txt(X(1.25), Y(.82), 'q → 1: ratio → 1, mass → 0', ''); svg('c-net', W, H, 'netRatio and the lattice mass it certifies', s);
  kv('c-netkv', PRIMES.slice(0, 4).map(q => [`q = ${q}`, `ratio ${num(net(q), 4)}, mass ${num(-Math.log(net(q)), 4)}, d = ${Number.isInteger(dimQ(q)) ? dimQ(q) : num(dimQ(q), 3)}`]));
  $('c-net').dataset.ok = Math.abs(net(2) - 2 * Math.SQRT2 / 3) < 1e-12 && Math.abs(-Math.log(net(2)) - Math.log(Math.cosh(Math.log(2) / 2))) < 1e-12 && PRIMES.every((q, i) => i === 0 || net(q) < net(PRIMES[i - 1])); }

// ---------- the block ----------
const THR = Math.log(3 / (2 * Math.SQRT2));
function drawBlock(){ const dl = 10 ** (-3 + 2.5 * +$('dl').value / 100), bstar = Math.floor(THR / dl) + 1, B = Math.max(12, Math.min(bstar * 2, 400)), lo = Math.min(.86, Math.exp(-B * dl)) - .02, W = 460, H = 300, X = b => 50 + b / B * (W - 70), Y = v => H - 40 - (v - lo) / (1 - lo) * (H - 70); $('dlv').textContent = num(dl, 4);
  let s = '<g class="ax">' + [lo, (lo + 1) / 2, 1].map(v => `<line x1="44" x2="${W - 16}" y1="${Y(v)}" y2="${Y(v)}"/>` + txt(38, Y(v) + 4, num(v), 'text-anchor="end"')).join('') + '</g>';
  const pts = []; for (let b = 0; b <= B; b++) pts.push([b, Math.exp(-b * dl)]); s += `<path d="${line(pts, X, Y)}" fill="none" stroke="var(--c1)" stroke-width="2.2"/><line x1="44" x2="${W - 16}" y1="${Y(net(2))}" y2="${Y(net(2))}" stroke="var(--c2)" stroke-width="2" stroke-dasharray="6 4"/>`;
  s += `<circle cx="${X(bstar)}" cy="${Y(Math.exp(-bstar * dl))}" r="6" fill="var(--c2)" stroke="var(--panel)" stroke-width="2" data-tip="b = ${bstar}"/>` + txt(W - 18, Y(net(2)) - 7, '2√2/3', 'text-anchor="end" style="fill:var(--c2)"');
  [0, B / 2, B].forEach(b => { s += txt(X(b), H - 18, Math.round(b), 'text-anchor="middle"'); }); svg('c-block', W, H, 'The ratio of a block of b steps against the root line at q = 2', s);
  kv('c-blockkv', [['smallest root block b', bstar], ['b·δ, in correlation lengths', num(bstar * dl, 4)], ['threshold log(3/(2√2))', num(THR, 5)], ['= log cosh(½ log 2)', num(Math.log(Math.cosh(Math.log(2) / 2)), 5)], ['ratio of the block', num(Math.exp(-bstar * dl), 5) + ' < ' + num(net(2), 5)]]);
  $('c-block').dataset.ok = bstar * dl > THR && (bstar - 1) * dl <= THR && Math.abs(THR - Math.log(Math.cosh(Math.log(2) / 2))) < 1e-12; }
$('dl').addEventListener('input', drawBlock);

// ---------- the block against the running ----------
const SL = 11 / (3 * Math.PI ** 2), EDGE = 11 / 25, nMK = b => 4 * (b - EDGE), nRun = b => (b - EDGE) / (SL * Math.log(2));
function drawRun(){ const bm = +$('rb').value / 100, W = 460, H = 300, X = b => 50 + (b - EDGE) / (12 - EDGE) * (W - 70), Y = v => H - 40 - v / 1.5 * (H - 70); let s = '<g class="ax">' + [0, .5, 1, 1.5].map(v => `<line x1="44" x2="${W - 16}" y1="${Y(v)}" y2="${Y(v)}"/>` + txt(38, Y(v) + 4, num(v), 'text-anchor="end"')).join('') + '</g>';
  const mk = [], rn = []; for (let i = 0; i <= 200; i++){ const b = EDGE + (12 - EDGE) * i / 200; mk.push([b, nMK(b) - nRun(b)]); rn.push([b, 0]); }
  s += `<path d="${line(rn, X, Y)}" fill="none" stroke="var(--c1)" stroke-width="2.4"/><path d="${line(mk, X, Y)}" fill="none" stroke="var(--c2)" stroke-width="2.4"/>`;
  s += `<line x1="${X(bm)}" x2="${X(bm)}" y1="20" y2="${H - 40}" stroke="var(--ink)" stroke-opacity=".4"/>` + [2, 4, 6, 8, 10, 12].map(b => txt(X(b), H - 18, b, 'text-anchor="middle"')).join('') + txt(X(EDGE), H - 18, '11/25', 'text-anchor="start"');
  svg('c-run', W, H, 'The physical size of the block: running against Migdal-Kadanoff', s);
  kv('c-runkv', [['β', num(bm, 2)], ['running: doublings', num(nRun(bm), 2)], ['Migdal–Kadanoff: doublings', num(nMK(bm), 2)], ['ratio', num(nMK(bm) / nRun(bm), 4) + ' = 44 log 2/(3π²)'], ['MK block over running block', '2^' + num(nMK(bm) - nRun(bm), 3)]]);
  $('c-run').dataset.ok = Math.abs(nMK(5) / nRun(5) - 44 * Math.log(2) / (3 * Math.PI ** 2)) < 1e-12 && nMK(5) > nRun(5); }
$('rb').addEventListener('input', drawRun);

// ---------- the AdS hole: heat dρ + (d−2)/ρ, free energy ρ^{d−2}(1 − ρ²), anomaly 2(d − 1)ρ^{d−2} ----------
const heat = (d, r) => d * r + (d - 2) / r, freeE = (d, r) => r ** (d - 2) * (1 - r * r), anom = (d, r) => 2 * (d - 1) * r ** (d - 2);
function drawAds(){ const d = +$('dd').value, Tc = heat(d, 1), rmin = Math.sqrt((d - 2) / d), tmin = heat(d, rmin) / Tc, yv = r => (anom(d, r) / heat(d, r) ** d) / (anom(d, 1) / Tc ** d), tail = (2 * (d - 1) / d) ** (d - 2); $('ddv').textContent = d;
  const W = 460, H = 320, X = t => 46 + (t - .85) / 2.15 * (W - 64), top = 2.6, Y = v => H - 40 - v / top * (H - 64); let s = '<g class="ax">' + [0, .5, 1, 1.5, 2, 2.5].map(v => `<line x1="40" x2="${W - 14}" y1="${Y(v)}" y2="${Y(v)}"/>` + txt(34, Y(v) + 4, num(v), 'text-anchor="end"')).join('') + '</g>';
  const big = [], sup = [], tl = []; for (let i = 0; i <= 300; i++){ const r = 1 + 4 * i / 300, t = heat(d, r) / Tc; if (t <= 3) big.push([t, yv(r)]); } for (let i = 0; i <= 100; i++){ const r = rmin + (1 - rmin) * i / 100; sup.push([heat(d, r) / Tc, yv(r)]); } for (let i = 0; i <= 100; i++){ const t = 1.05 + 1.95 * i / 100; tl.push([t, tail / t ** 2]); }
  if (d === 4){ let band = ''; const hiB = [], loB = []; for (let i = 0; i <= 60; i++){ const t = 1.1 + 1.9 * i / 60; hiB.push([t, 1.40 / t ** 2]); loB.push([t, .92 / t ** 2]); } band = `<path d="${line(hiB, X, Y)}L${loB.slice().reverse().map(p => X(p[0]).toFixed(1) + ',' + Y(p[1]).toFixed(1)).join('L')}Z" fill="var(--c0)" fill-opacity=".18"/>`; const lt = loB.map(p => [p[0], 1.13 / p[0] ** 2]); s += band + `<path d="${line(lt, X, Y)}" fill="none" stroke="var(--c0)" stroke-width="2" stroke-dasharray="5 4"/><circle cx="${X(1.01)}" cy="${Y(.94)}" r="6" fill="var(--c0)" data-tip="large-N lattice peak: 1.01 Tc, 0.94 (numbers)"/>`; }
  s += `<path d="${line(tl, X, Y)}" fill="none" stroke="var(--c1)" stroke-width="1.6" stroke-dasharray="2 4"/><path d="${line(sup, X, Y)}" fill="none" stroke="var(--c1)" stroke-width="2.2" stroke-dasharray="7 4"/><path d="${line(big, X, Y)}" fill="none" stroke="var(--c1)" stroke-width="2.6"/>`;
  const rp = Math.sqrt(1.5); if (d === 4) s += `<circle cx="${X(heat(4, rp) / Tc)}" cy="${Y(yv(rp))}" r="5.5" fill="var(--c2)" data-tip="peak: T/Tc = 8/(3√6), height 2187/2048"/>`;
  s += `<line x1="${X(tmin)}" x2="${X(tmin)}" y1="${Y(0)}" y2="${Y(top)}" stroke="var(--c2)" stroke-dasharray="3 4"/>` + txt(X(tmin) + 4, Y(top) + 12, 'T_min', 'style="fill:var(--c2)"') + [1, 1.5, 2, 2.5, 3].map(t => txt(X(t), H - 18, num(t), 'text-anchor="middle"')).join('');
  svg('c-anom', W, H, 'The trace anomaly of the AdS hole over its latent heat', s);
  const fp = []; for (let i = 0; i <= 600; i++){ const r = .2 + 1.6 * i / 600, t = heat(d, r) / Tc, f = freeE(d, r); if (t <= 1.45 && f >= -1.2) fp.push([t, f, r]); }
  const tx0 = Math.min(...fp.map(p => p[0])) - .02, tx1 = 1.45, fl = Math.min(...fp.map(p => p[1])), fh = Math.max(...fp.map(p => p[1])) + .08, Xf = t => 50 + (t - tx0) / (tx1 - tx0) * (W - 70), Yf = v => H - 40 - (v - fl) / (fh - fl) * (H - 64);
  const small = fp.filter(p => p[2] < rmin), large = fp.filter(p => p[2] >= rmin);
  let q = '<g class="ax">' + [fl, 0, fh].map(v => `<line x1="44" x2="${W - 16}" y1="${Yf(v)}" y2="${Yf(v)}"/>` + txt(38, Yf(v) + 4, num(v), 'text-anchor="end"')).join('') + '</g>';
  q += `<line x1="44" x2="${W - 16}" y1="${Yf(0)}" y2="${Yf(0)}" stroke="var(--c0)" stroke-width="2"/>` + txt(Xf(tx0) + 4, Yf(0) + 16, 'thermal AdS, F = 0', '');
  q += `<path d="${line(small, Xf, Yf)}" fill="none" stroke="var(--c1)" stroke-width="2" stroke-dasharray="6 4"/><path d="${line(large, Xf, Yf)}" fill="none" stroke="var(--c1)" stroke-width="2.6"/>`;
  q += `<circle cx="${Xf(1)}" cy="${Yf(0)}" r="6" fill="var(--c2)" data-tip="Hawking–Page: the large hole's free energy crosses zero"/>` + txt(Xf(1) + 8, Yf(0) + 18, 'T_c', 'style="fill:var(--c2)"') + `<circle cx="${Xf(tmin)}" cy="${Yf(freeE(d, rmin))}" r="5" fill="var(--c2)" data-tip="T_min: the smallest temperature of a hole"/>` + txt(Xf(tmin) + 8, Yf(freeE(d, rmin)) - 8, 'T_min', 'style="fill:var(--c2)"');
  q += [1, 1.1, 1.2, 1.3, 1.4].filter(t => t > tx0).map(t => txt(Xf(t), H - 18, num(t), 'text-anchor="middle"')).join('') + txt(Xf(1.3), Yf(small.length ? small[0][1] : 0) - 10, 'small holes', 'text-anchor="middle"') + txt(Xf(1.12), Yf(fl) + 4, 'large holes', 'text-anchor="middle"');
  svg('c-free', W, H, 'Free energy of the AdS hole against temperature', q);
  $('c-anom').dataset.ok = (d !== 4 || Math.abs(yv(rp) - 2187 / 2048) < 1e-9) && (d !== 4 || Math.abs(heat(4, rp) / Tc - 8 / (3 * Math.sqrt(6))) < 1e-12) && Math.abs(tmin - Math.sqrt(d * (d - 2)) / (d - 1)) < 1e-12 && (d !== 4 || Math.abs(tmin - net(2)) < 1e-12) && Math.abs(yv(400) * (heat(d, 400) / Tc) ** 2 - tail) < 1e-2; }
$('dd').addEventListener('input', drawAds);

// ---------- the FCC shells: points of Z^3 with even coordinate sum at squared distance N ----------
function drawFcc(){ const C = []; for (let N = 2; N <= 64; N += 2){ let c = 0; const r = Math.floor(Math.sqrt(N)); for (let x = -r; x <= r; x++) for (let y = -r; y <= r; y++){ const z2 = N - x * x - y * y; if (z2 < 0) continue; const z = Math.round(Math.sqrt(z2)); if (z * z !== z2) continue; [z, -z].forEach((zz, k) => { if (k && zz === 0) return; if ((x + y + zz) % 2 === 0) c++; }); } C.push([N, c]); }
  const isEmpty = N => { let n = N; while (n % 4 === 0) n /= 4; return n % 8 === 7; }, W = 940, H = 240, mx = Math.max(...C.map(p => p[1])), bw = (W - 80) / C.length, X = i => 60 + i * bw, Y = c => H - 34 - c / mx * (H - 60);
  let s = ''; C.forEach(([N, c], i) => { const e = c === 0; s += e ? `<rect x="${(X(i) + 2).toFixed(1)}" y="${Y(mx * .08).toFixed(1)}" width="${(bw - 4).toFixed(1)}" height="${(H - 34 - Y(mx * .08)).toFixed(1)}" fill="var(--neg)" fill-opacity=".85" data-tip="N = ${N}: empty, ${N} = 4^a(8b + 7)"/>` : `<rect x="${(X(i) + 2).toFixed(1)}" y="${Y(c).toFixed(1)}" width="${(bw - 4).toFixed(1)}" height="${(H - 34 - Y(c)).toFixed(1)}" rx="2" fill="var(--c1)" data-tip="N = ${N}: ${c} points"/>`; s += txt(X(i) + bw / 2, H - 18, N, 'text-anchor="middle" font-size="10.5"'); });
  svg('c-fcc', W, H, 'The FCC shells and the empty ones', s);
  $('c-fcc').dataset.ok = C.slice(0, 15).map(p => p[1]).join() === '12,6,24,12,24,8,48,6,36,24,24,24,72,0,48' && C.every(([N, c]) => (c === 0) === isEmpty(N)); }

drawPlanch(); drawJoint(); drawQD(); drawNet(); drawBlock(); drawRun(); drawAds(); drawFcc();
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { drawPlanch(); drawJoint(); drawQD(); drawNet(); drawBlock(); drawRun(); drawAds(); drawFcc(); });
'''


def main():
    need('Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean', 'def heat (d ρ : ℝ) : ℝ := d * ρ + (d - 2) / ρ', 'def freeEnergy (d ρ : ℝ) : ℝ := ρ ^ (d - 2) * (1 - ρ ^ 2)')
    need('Vendor/Whole/Dec30/HotHole/HotHole.lean', 'def mass (d ρ : ℝ) : ℝ := (d - 1) * (ρ ^ d + ρ ^ (d - 2))')
    need('Vendor/Whole/Dec27/PastExtremal/CarryOver.lean', 'def netRatio (q : ℝ) : ℝ := 2 * √q / (q + 1)')
    need(W + D + 'GapFloor.lean', 'def adsDim (q : ℝ) : ℝ := 2 * q / (q - 1)')
    N.build('thesis9', 'The strong force, Yang–Mills and QED (thesis chapter 9)', CITED, BODY, SCRIPT,
            [('floor', 'The gap floor'), ('surface', 'One surface'), ('tile', 'Tiling and AdS'), ('root', 'What a prime certifies'), ('block', 'The block'),
             ('run', 'The running'), ('ads', 'The AdS side'), ('check', 'The arithmetic'), ('whole', 'Every section'), ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
