#!/usr/bin/env python3
"""scripts/thesis9view.py — write dag/viewer/thesis9.html: the thesis's chapter 9, the strong force, Yang–Mills and the QED ladder, section by section.

Tom 2026-12-30: "Build chapter 9 page. Same framework: the gap floor, root frame, blocked root, AdS thermal, running, every section". The Lean behind it
is Vendor/Whole/Dec30/ThesisCh9 (joins 474, 483, 507): Deligne's floor as the exact infimum over the supersingular tower and the black-hole window, the
critical surface and the joint floor, tiling against AdS, the root frame, the blocked root at q = 2, the AdS side of the thermal test, the root in
physical units against the running coupling, and the arithmetic checks of §9.5. The loops of QED (Tom 2026-12-31: "Record it", "see how it lines up") are numbers
from the thesis's own receipts (new-physics, thesis_final ch. 9 §9.5.6 to 9.5.6d); the bubble chains are integrated in the page from the tree's loop_eq.
The three-colour hop (Tom 2026-12-31: "I think we have d3 as the action 3 colour", "it has to coset move"): D1(s)^2 of C4 against the walk sum of the
twelve hops, equal as power series in s over Q to order 90 (Sage); the density of states is counted in the page.
The weights (Tom 2026-12-31: "Derive the weights ... from the hop's spin and magnetic term; numbers first"): (s - 9/5) D1^2 ds is Eisenstein, D1^2 ds is the cusp form
(q-series, Sage); the moments M(1,5,1), M(1,5,3) against I and mu with mpmath, 45 digits.
One photon ("Add one photon ... test it against the first logarithm"): 216 L(f,4)/pi^4 = ln 3 + (5/3) sum chi, and the spectrum-w average S1 = (36/5)(216 L(f,4)/pi^4 - ln 3)
- 156/5 + (512/5) I - 4 I2, I2 = int lam^2 rho dchi (PSLQ at 42 digits); through the velocity, 30 int chi sinh chi lam rho dchi = 84 - 368 I + 15 I2: no logarithm.
Two photons ("Test two photons on the hop against the terms with two logarithms"), averages with (5/3)s - 3, 100 digits: <y> = 7 zeta(3)/(2 pi^2); 8 pi <y>_{D1^2} = 24 <ln^2|f|> + pi^2,
<ln^2|f|> = (24 Li4(1/2) - 18 zeta(4) + 21 ln2 zeta(3) - pi^2 ln^2 2 + ln^4 2)/pi^2; 18 <ln^2(lam+4)> = -192 <y^2> - 72 <y ln s> - 27 <ln^2 s> + 384 <ln^2|f|> - 14 pi^2.
The last two ("Look for hop counts for the two integrals still missing, with polarisation in"): 4 pi <ln s>_{D1^2; 1,9} = 6 pi <ln s>_{D1^2; 0,1} + pi^2;
120 <y^2> = 15 <E A^2> + 12 <O chi A> - 12 <O b A> - 5 pi^2, E = 5 cosh chi - 3, O = 5 sinh chi, A = ln(lam+4), b = ln((9-s)/(3(s-1))). Polarised strength sum_e |J.e|^2 = 24 (1 - lam lam'/144).
Three photons ("Test the hop's counts against the last block"): 37 averages at 330 digits, LLL, ten relations; one of them is for the cubics, r = 20A^3+24A^2u+15Au^2+2u^3. Beside D1^2:
zeta(2) [15029/82944 (256/9 y^2 + 4 u ln s - 5 ln^2 s) + 1105/81 (4/9) y^2].
The last integral ("Look for a hop count with two and three photons given off"): the honeycomb layer s = |1+x+y|^2, density D1/pi^2, real part ReD2/pi above 1 and -2 ReD2/pi below;
<F>_(1,9) - 2 <F>_(0,1) is in the span of pi <..>_{D1^2; 0,1}, pi <..>_{ReD2^2; 0,1} and constants for F = u^3, y u^2, y^3 (39 numbers, 335 digits, LLL, 22 relations).
The seven numbers ("Trace the elliptic part's seven rational numbers to the graphs they come from"; "we have it know the derivation"): 891 vertex graphs generated and contracted onto Fig. 3 (a)-(e) of
arXiv:1704.06996; class pattern against arXiv:2001.02739 eqs (26)-(36); the derivation is thesis_final ch. 9 par. 9.5.7 with ch. 10's D4_MASSIVE_DIAGRAM_LIMIT and D4_POLE_MAGNETIC_MATCHING. Everything drawn is computed in the page from the closed forms of the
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
    ('Dec26/ScratchAlpha/RunningElectron', ['loop_eq']),
    ('Dec29/SpinSlip/SeaRunning', ['running_proved', 'running_whole']),
    ('Dec29/SpinSlip/EmitReturn', ['kick_integral']),
    ('Dec30/ThesisDirac/FccDirac', ['hop_is_dirac', 'extra_point', 'extra_line']),
    ('Dec30/WaysJoins/Crosses', ['cross_iff', 'triangle_crosses']),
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

<section class="story" id="loops">
  <h2>The loops of QED</h2>
  <p>An electron is a small magnet, and its own light makes it slightly stronger than Dirac’s equation says. The excess (g − 2)/2 is a series in α/π, and the coefficient C<sub>n</sub> adds up every Feynman graph with n loops. §9.5.6 computes these coefficients from the graphs of the chapter’s own action. The calculation is standard QED, so the published values are its check.</p>
  <p>The chapter derives every C<sub>n</sub> in the same three steps. One action, with a charged electron hopping on the D₄ lattice and light on its links, generates every graph: its inverse gives the open lines, its determinant the closed loops. At each loop order the lattice spacing goes to zero and the graphs become those of QED. Then C<sub>n</sub> is read off as the magnetic response over the kinetic one, C<sub>n</sub> = b<sub>n</sub> − Σ<sub>k=1</sub><sup>n</sup> a<sub>k</sub>C<sub>n−k</sub>, with C₀ = 1. The limit is argued on paper for a uniform lattice, at real Euclidean momenta and with a mass kept for the photon. That the electron keeps an isolated pole, and that the photon’s mass can then go to zero, is assumed. What differs from one order to the next is how much has been worked out.</p>
  <p>C₂ and C₃ are worked out in full. For three loops that means all 72 graphs, each with its own numerator and reduction, the counterterms, and every master integral. No published value goes in, the poles cancel to 10<sup>−157</sup>, and C₃ agrees with the closed form of Laporta and Remiddi (1996) to 156 digits.</p>
  <p>C₄, the number Stefano Laporta published in 2017, is not worked out in full yet. One class of its graphs is, and it matches every digit he prints. The whole number has been rebuilt to 35 digits, but with his rational weights and six of his master integrals put in.</p>
</section>
<div class="card" style="overflow-x:auto"><table class="n whole"><tr><th>Loops</th><th>Coefficient</th><th>What the thesis has</th></tr>
<tr><td>1 (1 graph)</td><td>½</td><td><span class="tag t-n">Numbers</span> Derived; Schwinger’s value.</td></tr>
<tr><td>2 (7 graphs)</td><td>−0.328478965579…</td><td><span class="tag t-n">Numbers</span> Derived; Petermann’s closed form exactly.</td></tr>
<tr><td>3 (72 graphs)</td><td>1.181241456587…</td><td><span class="tag t-n">Numbers</span> Derived; 156 digits of Laporta and Remiddi’s closed form.</td></tr>
<tr><td>4 (891 graphs)</td><td>−1.912245764926…</td><td><span class="tag t-n">Numbers</span> The triple bubble chain is derived: all 36 digits printed for Laporta’s set 17. The whole is rebuilt to 35 digits from his weights and six of his integrals. The other classes, among them the 518 graphs with no closed electron loop, are still to do.</td></tr>
</table></div>

<section class="story" id="chain">
  <h2>One family at every order</h2>
  <p>In one family of graphs, the light an electron gives off and takes back turns into an electron and a positron n times on the way. The chapter has this family in closed form through twelve loops. Each turn is the vacuum polarisation, the same function that makes α run, and that function the tree has in Lean: in closed form ({{loop_eq}}), and proved from Dirac’s filled sea, first in a box and then with the cut taken away ({{running_whole}}, {{running_proved}}).</p>
  <p>The two fit together exactly. Write the Feynman parameter of the vertex as 1 − e<sup>−η</sup>. Then η is the change in the electron’s rapidity, which the tree calls a kick, and the graph with n bubbles is</p>
  <p style="text-align:center">∫<sub>0</sub><sup>∞</sup> e<sup>−2η</sup> (2 loop(η/2))<sup>n</sup> dη.</p>
  <p>With no bubble this is Schwinger’s ½. One bubble gives 119/36 − π²/3, two give the double bubble inside C₃, and three give Laporta’s set 17 inside C₄. So, order by order, the family is one average: the running coupling α(η), weighted by e<sup>−2η</sup>, over π. The value of α does not enter.</p>
  <p>The same integral shows how the coefficients come to depend on the particle. Put an electron in the bubble of a muon’s graph and the electron’s loop sees a harder kick, by the ratio of the masses. The result is 1.0942583, the published value, about seventy times the electron’s own.</p>
  <p class="not"><b>Numbers, not Lean.</b> The loop and the running are proved. The weight e<sup>−2η</sup> is the textbook one-loop vertex and is put in, and the integrals are done in this page. The family is also a small part of the whole: its size is 4.8% of C₂, 0.2% of C₃ and 0.05% of C₄.</p>
</section>
<div class="fig"><div class="controls"><span class="muted">bubbles n:</span> <span id="npick"></span> <span class="muted" style="margin-left:10px">the magnet is:</span> <span id="lpick"></span></div>
  <div class="two"><div class="chart"><h4>Where the integral comes from</h4><div class="cap">Across: the kick η. Blue: e<sup>−2η</sup>(2 loop(η/2))<sup>n</sup>. Dashed: the weight e<sup>−2η</sup>. Orange: the loop. Each is drawn over its largest value in the window</div><div id="c-chain"></div></div>
  <div class="chart"><h4>The graph with n bubbles</h4><div class="cap">Integrated in the page from the tree’s closed form</div><div id="c-chainkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="lines-up">
  <h2>How the loops line up with the rest</h2>
  <p><b>The tiling orders.</b> Through four loops the polylogarithms found in the coefficients sit only at turns of order 2, 3, 4 and 6 (ln 2 and Li₄(½); then e<sup>iπ/3</sup>, e<sup>2iπ/3</sup> and i). That is the list of {{two_cos_int_iff}}, the turns a lattice allows. The pentagon’s 5 never occurs. The two lists agree; no theorem here says why.</p>
  <p><b>The golden ratio.</b> C₄ is close to −φC₃, but C₄ + φC₃ = −0.000957. It is a near miss of 0.05% between numbers known to far more digits, and it comes from a cancellation between the graphs with closed electron loops and those without.</p>
  <p><b>The levels.</b> The elliptic part of C₄ belongs to level 6. The chapter looked for levels 167 and 197 in its constants and found neither. Level 6 is where the lattice comes in, below.</p>
</section>

<section class="story" id="colour-hop">
  <h2>The three-colour hop inside C₄</h2>
  <p>The new thing in C₄, which no lower coefficient has, is its elliptic part: an integral over s from 1 to 9 of products of two periods, D₁(s) and Re D₂(s). Those products belong to the chapter’s own lattice.</p>
  <p>The tree’s Dirac operator is a hop to the twelve neighbours in the face-centred lattice ({{hop_is_dirac}}). The twelve are four in each of the three coordinate planes, the chapter’s three colours. Write λ for the sum of the twelve cosines, the number inside its Wilson term. Then with</p>
  <p style="text-align:center">λ = 6 − s − 9/s</p>
  <p>D₁² is the sum over the closed walks of that hop, up to a simple factor, and D₁ · Re D₂ is its density of states: ρ(λ) = (2/π³) s D₁ Re D₂. The range fits too. As s goes from 1 through 3 to 9, λ goes from −4 up to 0 and back, and those are the two energies where the hop has its unwanted copies ({{extra_line}}, {{extra_point}}).</p>
  <p>Each hop is a move to the neighbouring coset and back: λ + 4 = |f|², with f the sum over the four bonds to the other half of the diamond lattice. In four dimensions the three colours are cosets themselves, three crosses of eight ways ({{cross_iff}}), and the three hops round a triangle always take one of each ({{triangle_crosses}}).</p>
  <p><b>What multiplies them.</b> In C₄ the two products come with weights, and part of those comes from the hop as well. Put s = 3e<sup>χ</sup>, so that λ = 6 − 6 cosh χ. Every logarithm in the weights carries the same factor, 5s − 9. It is not a free choice. D₁² ds is the cusp form (η(τ)η(2τ)η(3τ)η(6τ))² of level 6, and among the factors linear in s, 5s − 9 is the only one in which that form cancels and an Eisenstein series is left. On the hop it weighs the states by 5 cosh χ − 3, and their total over the range is 1, to 40 digits.</p>
  <p>The part of the weights without logarithms is two averages over the hop’s states in the same range: I = ∫ρ dχ = 6L(f, 2)/π², and μ, the same average of its magnetic term λ<sub>11</sub>λ<sub>22</sub> − λ<sub>12</sub><sup>2</sup>. The two Bessel moments in that part, ∫I₀K₀⁵ t dt and ∫I₀K₀⁵ t³ dt, are π⁴I/12 and π⁴(256 I + 15 μ − 36)/24192.</p>
  <p><b>One photon.</b> The first logarithm in C₄ is ln s. It stands alone in its block, and its integral is a multiple of L(f, 4). On the hop that number is</p>
  <p style="text-align:center">216 L(f, 4)/π⁴ = ln 3 + (5/3) Σ χ,</p>
  <p>the sum of |χ| over the hop’s states with λ &lt; 0, for each site. The same sum is half of ∫N(λ) dχ over the range, with N(λ) the number of states below the energy λ. That is what one photon counts if it is given off at one place and may leave the electron in any lower state.</p>
  <p>Give the photon the spectrum it has in space, growing with its energy, and each state counts with 12 sinh χ (χ coth χ − 1). The bracket is the light a charge gives off when it is kicked by χ ({{kick_integral}}). The average is (36/5)(216 L(f, 4)/π⁴ − ln 3) and constants of the part without logarithms. A photon of long wavelength, which meets only the hop’s velocity, gives those constants and no logarithm.</p>
  <p><b>Two photons.</b> Laporta’s terms with two logarithms hold only two rational numbers, as he grouped them himself in 2019 and 2020. Beside D₁ · Re D₂ they are, up to one common factor,</p>
  <p style="text-align:center">(270433/18225) y² − (943/972) ln s (ln(s − 1) − ⅜ ln s − (3/2) ln 2), &nbsp; y = ln(s − 1) − ¾ ln s,</p>
  <p>and beside D₁² there is ln s alone, with 943 again. The average of y, taken with the factor 5s − 9 as before, is 7ζ(3)/2π². On the hop that is Smyth’s number, the average of ln|f| over all the states: what one photon counts if the electron at the bottom of the band gives it off and takes it back. With both photons taken back the count is ln²|f|. Its average holds Li₄(½), in the combination C₃ has, and it is the average of y beside D₁², times π/3, less π²/24.</p>
  <p>If both are taken back inside the range of C₄, the count is ln²(λ + 4), and it ties the two terms of the block together: its average is −(32/3) y² − 4 ln s (ln(s − 1) − ⅜ ln s), averaged, with (64/3) of the average of ln²|f| and −7π²/9. That leaves two integrals of the block: y², and ln s beside D₁².</p>
  <p><b>The last two.</b> While its photon is out, the electron has an energy below the band, λ &lt; −4, which is s between 0 and 1. The average of ln s beside D₁², times π, is 3π/2 times the same average over that range, plus π²/4. And y² is</p>
  <p style="text-align:center">⟨y²⟩ = ⅛ ⟨ln²(λ + 4)⟩ + ⅙ Σ (|χ| + |b|) ln(λ + 4) − π²/24, &nbsp; |b| = 8 ∫<sub>0</sub><sup>|χ|</sup> dχ′/(λ′ + 4),</p>
  <p>with the sum over the states with λ &lt; 0. The first term is both photons taken back. The second is one taken back and one given off, once as before and once with the electron’s propagator 1/(λ′ + 4). Each of the two alone brings in ln(9 − s), which the block does not have; together it cancels. So every integral of the block is a count on the hop, and with Laporta’s two rational numbers the counts give his block to 32 digits.</p>
  <p>Two pairs give nothing new here. Two photons given off at one place give only the first logarithm again. Two given off one after the other, with a stop in a state of the hop between them, match nothing.</p>
  <p><b>Three photons.</b> Write A = ln(λ + 4) for a photon taken back and u = χ − b = ln(s(s − 1)/(9 − s)) for one given off. Laporta’s terms with three logarithms again hold only two rational numbers, his grouping too. In A, u and y, beside D₁ · Re D₂, they are, up to the common factor,</p>
  <p style="text-align:center">(15029/82944) [(u³ − 12u²y − 128y³)/9 + r/81 + 11 ζ(2) ln s]<br>+ (1105/81) [A²(5A + 6u)/360 + r/3240 − y² ln 2],</p>
  <p>with r = 20A³ + 24A²u + 15Au² + 2u³. That is exact algebra. The average of r is fixed by the averages beside D₁², and all of those follow from the electron below the band.</p>
  <p>The part with 1105 is a count of the kind found before. One photon has 5A + 2u, whose average is 20 times that of ln|f| over all the states; two have A(5A + 4u), with the average 40y² + 5π²/3; three have A²(5A + 6u). In each, every photon is taken back, or all but one. The part with 15029 is not: u³ − 12u²y − 128y³ needs two and three photons given off, and none of the counts so far gives its average. It is the last integral in the elliptic part of C₄.</p>
  <p><b>The last integral.</b> The variable s is itself the energy of a hop: s = |1 + x + y|², one honeycomb layer, with three bonds from each site. Its band is 0 &lt; s &lt; 9. Its density of states is D₁/π² on all of it, and its real part is Re D₂/π above s = 1 and −2 Re D₂/π below. So C₄ uses the states above s = 1, and its three logarithms are measured from the layer’s special energies, 0, 1 and 9.</p>
  <p>Take density times real part over the whole band instead. Then u³, yu² and y³ each become simple: their averages follow from the squares of the density and of the real part below s = 1, and from numbers already met. For u³ − 12u²y − 128y³ the whole band gives −280.1604, the states below s = 1 give −6.8931, and what is left is C₄’s, −273.2673. So this integral is a count too, but one over the layer’s lower states. No relation was found that reduces it to the earlier counts.</p>
  <p><b>Polarisation.</b> A photon given off by the links, summed over its directions, takes the hop from λ to λ′ with the strength 24(1 − λλ′/144). The part with λλ′ adds no new pair of logarithms. It adds single ones, and logarithms beside the cusp form, which C₄ does not have; that they cancel among the graphs is not shown.</p>
  <p class="not"><b>Numbers, not Lean.</b> The walk sum agrees with D₁² as a power series to order 90, the Eisenstein series to order 54, both exactly; the two moments and the first logarithm agree to more than 40 digits, the relations for two photons to 95 or more, those for three to 320, and the states are counted below. The last integral was also summed over the layer’s states, to ten digits. That these lattices meet Feynman integrals is known (Bailey, Borwein, Broadhurst and Glasser, 2008). <b>Still Laporta’s:</b> the rational numbers in front, seven for the elliptic part. The polylogarithms of C₄ and its six other master integrals are not touched here. <b>Found by matching:</b> which counts go together, and their small coefficients. They come from a search for relations between numbers, not yet from the action.</p>
</section>
<div class="fig"><div class="controls"><label for="ss">s = <b id="ssv"></b></label> <input id="ss" type="range" min="101" max="899" value="180" style="flex:1;min-width:180px"></div>
  <div class="two"><div class="chart"><h4>The energies of the three-colour hop</h4><div class="cap">Across: λ. Bars: states counted in the page on a grid of wave vectors. Orange: (2/π³) s D₁ Re D₂, the function in C₄, drawn on the range C₄ uses</div><div id="c-hop"></div></div>
  <div class="chart"><h4>At this s</h4><div class="cap">Wilson’s term in units of r/a</div><div id="c-hopkv" class="kv" style="margin-top:14px"></div></div></div></div>

<section class="story" id="seven">
  <h2>Where the seven numbers come from</h2>
  <p>Seven rational numbers are left in the elliptic part of C₄. Each belongs to one shape of integral, and adds up what is put in front of it by the graphs that shrink to that shape when lines are contracted. All 891 graphs were generated for this and tested. Only 344 can carry an elliptic term: the ones that can be cut through five electron lines at once.</p>
</section>
<div class="card" style="overflow-x:auto"><table class="n whole"><tr><th>Numbers</th><th>Shape, in Laporta’s Fig. 3</th><th>Graphs that contain it</th></tr>
<tr><td>27550138/48600, 35725423/48600</td><td>(a), (a′): five electron lines between two points</td><td>344: 175 with no closed loop, 70 with one vacuum loop, 6 with two, 93 with light scattering off light</td></tr>
<tr><td>483913/129600</td><td>(b), (c): six and seven electron lines</td><td>the same 344 for (b), 160 of them for (c)</td></tr>
<tr><td>270433/18225</td><td>(d): six electron lines and a photon</td><td>272: 147, 35, none with two vacuum loops, 90</td></tr>
<tr><td>943/972, 15029/82944, 1105/81</td><td>(e): five electron lines and three photons</td><td>120: 84, none with a vacuum loop, 36</td></tr></table></div>
<section class="story" id="seven-b">
  <p>Which number goes with which shape is read from the classes. Laporta’s 2020 formulas for the electron’s mass and field constants use the same integrals, split by class. There the graphs with one vacuum loop have y² and nothing else beyond the first logarithm, those with two have not even that, and those with three have no elliptic term. The table has the same gaps, in shapes (e) and (d).</p>
  <p class="not"><b>What this leaves to work out.</b> The seven weights themselves. Each needs only the reductions that keep its shape uncontracted, and for three of the seven that is 120 graphs and eight fixed lines. That is a much smaller calculation than the whole of C₄. It has not been done.</p>
</section>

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
<tr><td>9.5.5</td><td>The polylog-argument test</td><td><span class="tag t-o">Not here</span></td></tr>
<tr><td>9.5.6–9.5.6b</td><td>C₂ and C₃ from the graphs</td><td><span class="tag t-n">Numbers</span> Derived from all 72 graphs with the thesis’s own master integrals; C₃ to 156 digits (<a href="#loops">the loops</a>).</td></tr>
<tr><td>9.5.6c–9.5.6d</td><td>Four loops</td><td><span class="tag t-n">Numbers</span> One class derived to all 36 printed digits; the whole of C₄ rebuilt to 35 digits on Laporta’s weights and six of his integrals; its own evaluation is not finished. Its seven elliptic numbers are traced to <a href="#seven">their graphs</a>. The bubble chains are integrals of the tree’s proved loop (<a href="#chain">one family</a>, {{loop_eq}}); the elliptic part runs over the energies of the lattice’s <a href="#colour-hop">three-colour hop</a>.</td></tr>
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
  <p class="not"><b>Computed in this page.</b> The Plancherel densities and their joint law, the floors and windows, the ratios and masses at the primes, the blocks, the doublings, the hole’s curves, the bubble chains, the density of the three-colour hop and its totals, the FCC shells.</p>
  <p class="not"><b>Numbers, not Lean.</b> The thermal comparison with the large-N lattice; the large-d test (it fails: large d is only weak bare coupling); the improved holographic test and its correction; C₂ and C₃ from their graphs, the bubble chains, and where C₄ stands, and the count of its graphs.</p>
  <p class="not"><b>Our way of speaking.</b> That Deligne’s gap is the mass gap; that the black-hole window is a physical window of Yang–Mills; which force sits at which prime.</p>
  <p class="not"><b>Not here.</b> The gap of Yang–Mills at weak coupling; the QCD scale; the glueball masses; the full evaluation of C₄, and a Lean proof of any QED coefficient.</p>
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
  if (z3 > 1e-9){ const l0 = e2 - 1.3, l1 = e2 + 1.3, m = l => (c - z2 * l) / z3; over += `<line x1="${X(l0)}" y1="${Y(m(l0))}" x2="${X(l1)}" y2="${Y(m(l1))}" stroke="var(--c2)" stroke-width="2.4"/>`; } else over += `<line x1="${X(e2)}" y1="${Y(-e3)}" x2="${X(e2)}" y2="${Y(e3 + 1.4)}" stroke="var(--c2)" stroke-width="2.4"/>`;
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

// ---------- the bubble chains: the integral of e^{-2 eta} (2 loop(eta/2))^n, loop the tree's closed form (loop_eq) ----------
const loopF = f => { const s = Math.sinh(f) ** 2; if (s < .003) return 2 / 15 * s - 2 / 35 * s ** 2 + 32 / 945 * s ** 3 - 16 / 693 * s ** 4; const c = 1 / Math.tanh(f); return ((f * c - 1) * (1 - c * c / 3) + 1 / 9) / 2; };
const Z3 = 1.2020569031595942, MU = 206.768283, CHAIN = [[1 / 2, '½, Schwinger'], [119 / 36 - Math.PI ** 2 / 3, '119/36 − π²/3'], [-943 / 324 - 4 * Math.PI ** 2 / 135 + 8 * Z3 / 3, '−943/324 − 4π²/135 + 8ζ(3)/3'], [151849 / 40824 - 2 * Math.PI ** 4 / 45 + 32 * Z3 / 63, '151849/40824 − 2π⁴/45 + 32ζ(3)/63']], WHOLE = [1 / 2, -.328478965579194, 1.1812414565872, -1.912245764926446];
const chainAt = (n, r) => h => Math.exp(-2 * h) * (n ? (2 * loopF(r === 1 ? h / 2 : Math.asinh(r * Math.sinh(h / 2)))) ** n : 1), simpson = (f, a, b, N) => { let s = f(a) + f(b); for (let i = 1; i < N; i++) s += (i % 2 ? 4 : 2) * f(a + (b - a) * i / N); return s * (b - a) / N / 3; }, whole = f => simpson(f, 0, .2, 4000) + simpson(f, .2, 4, 4000) + simpson(f, 4, 30, 4000);   // fine steps near 0, where a muon's loop rises within η ~ 1/200
let CN = 1, CL = 1;
function drawChain(){ const n = CN, r = CL, W = 460, H = 300, xm = 6, X = h => 40 + h / xm * (W - 60), Y = v => H - 40 - v * (H - 76), g = chainAt(n, r), w = chainAt(0, 1), l = h => 2 * loopF(r === 1 ? h / 2 : Math.asinh(r * Math.sinh(h / 2))), hs = [...Array(601).keys()].map(i => xm * i / 600), top = Math.max(...hs.map(g)), lt = l(xm), at = hs.reduce((a, h) => g(h) > g(a) ? h : a, 0);
  let s = `<g class="ax"><line x1="36" x2="${W - 14}" y1="${Y(0)}" y2="${Y(0)}"/></g><path d="${line(hs.map(h => [h, g(h) / top]), X, Y)}L${X(xm)},${Y(0)}L${X(0)},${Y(0)}Z" fill="var(--c1)" fill-opacity=".22" stroke="var(--c1)" stroke-width="2.4"/>`;
  s += `<path d="${line(hs.map(h => [h, w(h)]), X, Y)}" fill="none" stroke="var(--c0)" stroke-width="2" stroke-dasharray="6 4"/>` + (n ? `<path d="${line(hs.map(h => [h, l(h) / lt]), X, Y)}" fill="none" stroke="var(--c2)" stroke-width="2"/>` : '') + [0, 1, 2, 3, 4, 5, 6].map(h => txt(X(h), H - 22, h, 'text-anchor="middle"')).join('') + txt(X(xm), H - 6, 'the kick η', 'text-anchor="end"');
  svg('c-chain', W, H, 'The integrand of the bubble chain against the kick', s);
  const v = whole(g), all = [0, 1, 2, 3].map(k => whole(chainAt(k, 1))), mu = whole(chainAt(1, MU)), rows = [['loops', n + 1], ['the integral', num(v, 12)]];
  if (r === 1 || n === 0) rows.push(['exact', CHAIN[n][1]], ['which is', num(CHAIN[n][0], 12)]); else if (n === 1) rows.push(['published', '1.0942583']);
  if (r === 1) rows.push([`all of C${'₁₂₃₄'[n]}`, num(WHOLE[n], 12)]); rows.push(['largest at', 'η = ' + num(at, 2)]); kv('c-chainkv', rows);
  $('npick').innerHTML = [0, 1, 2, 3].map(k => `<button class="btn sm${k === n ? ' on' : ''}" data-n="${k}">${k}</button>`).join(' '); $('npick').querySelectorAll('[data-n]').forEach(b => b.onclick = () => { CN = +b.dataset.n; drawChain(); });
  $('lpick').innerHTML = [[1, 'an electron'], [MU, 'a muon, with electrons in the bubbles']].map(([k, t]) => `<button class="btn sm${k === r ? ' on' : ''}" data-r="${k}">${t}</button>`).join(' '); $('lpick').querySelectorAll('[data-r]').forEach(b => b.onclick = () => { CL = +b.dataset.r; drawChain(); });
  $('c-chain').dataset.ok = all.every((x, k) => Math.abs(x - CHAIN[k][0]) < 1e-10) && Math.abs(mu - 1.0942583) < 1e-7; }

// ---------- the three-colour hop: the twelve neighbours of the face-centred lattice, four in each coordinate plane, against the periods of C4 ----------
const cubicM = v => { let a = 1, b = Math.cbrt(v); for (let i = 0; i < 40 && Math.abs(a - b) > 1e-15 * a; i++){ const c = (a + 2 * b) / 3; b = Math.cbrt(b * (a * a + a * b + b * b) / 3); a = c; } return 1 / a; };   // 2F1(1/3, 2/3; 1; 1 - v), Borwein's cubic mean
const hopE = s => 6 - s - 9 / s, hopD = s => { const u = s * (s - 9) ** 2 / (s + 3) ** 3; return 2 * Math.sqrt(3) / Math.PI * s * cubicM(27 * (s - 1) ** 2 / (s + 3) ** 3) * cubicM(u) / (s + 3) ** 2; }, sOf = l => ((6 - l) - Math.sqrt((6 - l) ** 2 - 36)) / 2;
let SUMX = 0, SUMF = 0, SUMY = 0; const HOP = (() => { const n = 200, c = [...Array(n).keys()].map(i => Math.cos((i + .5) * Math.PI / n)), B = new Float64Array(64); for (let i = 0; i < n / 2; i++) for (let j = 0; j < n; j++){ const a = 4 * (c[i] + c[j]), b = 4 * c[i] * c[j]; for (let k = 0; k < n; k++) { const l = a * c[k] + b; B[Math.min(63, Math.floor((l + 4) * 4))]++; if (l < 0) SUMX += Math.acosh((6 - l) / 6); SUMF += Math.log(l + 4) / 2; if (l < 0){ const q = Math.acosh((6 - l) / 6), t = 3 * Math.exp(-q); const uu = q + Math.log((9 - t) / (3 * (t - 1))), al = Math.log(l + 4); SUMY += uu * al; } } } SUMX /= n ** 3 / 2; SUMF /= n ** 3 / 2; SUMY /= n ** 3 / 2; return B.map(x => x / (n ** 3 / 2) * 4); })();
const overRange = g => { let t = 0; const n = 20000; for (let i = 0; i < n; i++){ const v = (i + .5) / n, s = 1 + 8 * Math.sin(Math.PI * v / 2) ** 2; t += g(s) * hopD(s) / s * 4 * Math.PI * Math.sin(Math.PI * v) / n; } return t; }, HOPI = overRange(() => 1), HOPE = overRange(s => 5 * (s / 3 + 3 / s) / 2 - 3), HOPA = overRange(s => (5 * (s / 3 + 3 / s) / 2 - 3) * Math.log((s - 1) * (9 - s) / s) ** 2), CUB = s => { const a = Math.log(s), b = Math.log(Math.abs(s - 1)), y = b - .75 * a, u = b + a - Math.log(9 - s); return (5 * s / 3 - 3) * (u ** 3 - 12 * u * u * y - 128 * y ** 3); }, HOPN = overRange(CUB), HOPL = (() => { let t = 0; const n = 20000; for (let i = 0; i < n; i++){ const v = (i + .5) / n, s = Math.sin(Math.PI * v / 2) ** 2; t += CUB(s) * -4 / Math.PI * Math.sqrt(3) / (s + 3) ** 2 * cubicM(27 * (1 - s) ** 2 / (s + 3) ** 3) * cubicM(s * (9 - s) ** 2 / (s + 3) ** 3) * Math.PI / 2 * Math.sin(Math.PI * v) / n; } return t; })(), HOPQ = overRange(s => { const a = Math.log((s - 1) * (9 - s) / s); return (5 * s / 3 - 3) * a * a * (5 * a + 6 * Math.log(s * (s - 1) / (9 - s))); }), HOPY = overRange(s => (5 * s / 3 - 3) * (Math.log(s - 1) - .75 * Math.log(s)) ** 2);   // d chi = ds/s
const LF4 = 216 * .860649272702797 / Math.PI ** 4;
function drawHop(){ const s0 = +$('ss').value / 100, l0 = hopE(s0), W = 460, H = 300, top = .26, X = l => 40 + (l + 4) / 16 * (W - 60), Y = v => H - 40 - Math.min(v, top) / top * (H - 76); $('ssv').textContent = num(s0, 2);
  let s = `<rect x="${X(-4)}" y="${Y(top)}" width="${X(0) - X(-4)}" height="${Y(0) - Y(top)}" fill="var(--c2)" fill-opacity=".08"/><g class="ax"><line x1="36" x2="${W - 14}" y1="${Y(0)}" y2="${Y(0)}"/></g>` + [...HOP].map((v, i) => `<rect x="${(X(-4 + i / 4) + .5).toFixed(1)}" y="${Y(v).toFixed(1)}" width="${((W - 60) / 64 - 1).toFixed(1)}" height="${(Y(0) - Y(v)).toFixed(1)}" fill="var(--c1)" fill-opacity=".45"/>`).join('');
  const pts = [...Array(200).keys()].map(i => { const l = -3.985 + 3.98 * i / 199; return [l, hopD(sOf(l))]; }).filter(p => p[1] < top); s += `<path d="${line(pts, X, Y)}" fill="none" stroke="var(--c2)" stroke-width="2.6"/><circle cx="${X(l0)}" cy="${Y(hopD(s0))}" r="5.5" fill="var(--c2)"/>`;
  s += [-4, 0, 4, 8, 12].map(l => txt(X(l), H - 22, num(l), 'text-anchor="middle"')).join('') + txt(X(12), H - 6, 'λ', 'text-anchor="end"') + txt(X(-2), 28, 'the range of C₄', 'text-anchor="middle" style="fill:var(--c2)"');
  svg('c-hop', W, H, 'The density of states of the three-colour hop and the function in C4', s);
  kv('c-hopkv', [['λ = 6 − s − 9/s', num(l0, 4)], ['|f|² = λ + 4', num(l0 + 4, 4)], ['Wilson’s term (12 − λ)/8', num((12 - l0) / 8, 4)], ['density (2/π³) s D₁ Re D₂', num(hopD(s0), 5)], ['the same at 9/s = ' + num(9 / s0, 3), num(hopD(9 / s0), 5)], ['I = ∫ρ dχ', num(HOPI, 6)], ['total of (5 cosh χ − 3)ρ', num(HOPE, 6)], ['ln 3 + (5/3) Σ χ, counted', num(Math.log(3) + 5 / 3 * SUMX, 5)], ['216 L(f, 4)/π⁴', num(LF4, 5)], ['ln|f| over all states, counted', num(SUMF, 4)], ['7ζ(3)/2π²', num(7 * Z3 / 2 / Math.PI ** 2, 4)], ['y², from the counts', num(HOPA / 8 + SUMY / 6 - Math.PI ** 2 / 24, 3)], ['y², the integral', num(HOPY, 3)], ['last integral, above s = 1', num(HOPN, 2)], ['below s = 1', num(HOPL, 2)], ['the whole band', num(HOPN + HOPL, 2)]]);
  const err = [...Array(14).keys()].map(i => { const a = -3.75 + i / 4 + .0; let m = 0; for (let k = 0; k < 20; k++) m += hopD(sOf(a + (k + .5) / 80)) / 20; return Math.abs(HOP[i + 1] / m - 1); });
  $('c-hop').dataset.ok = Math.max(...err) < .02 && hopE(1) === -4 && hopE(3) === 0 && hopE(9) === -4 && Math.abs(hopD(2) - hopD(4.5)) < 1e-12 && Math.abs(Math.log(3) + 5 / 3 * SUMX - LF4) < 1e-4 && Math.abs(HOPA / 8 + SUMY / 6 - Math.PI ** 2 / 24 - HOPY) < 1e-3 && Math.abs(HOPY + .3710826186) < 1e-5 && Math.abs(HOPQ - 38.870455) < 1e-3 && Math.abs(HOPN + 273.267302) < .02 && Math.abs(HOPL + 6.893106) < .01 && Math.abs(SUMF - 7 * Z3 / 2 / Math.PI ** 2) < 1e-3 && Math.abs(HOPE - 1) < 1e-6 && Math.abs(HOPI - .3098667804621) < 1e-6; $('c-hop').dataset.err = Math.max(...err).toFixed(4); }
$('ss').addEventListener('input', drawHop);

// ---------- the FCC shells: points of Z^3 with even coordinate sum at squared distance N ----------
function drawFcc(){ const C = []; for (let N = 2; N <= 64; N += 2){ let c = 0; const r = Math.floor(Math.sqrt(N)); for (let x = -r; x <= r; x++) for (let y = -r; y <= r; y++){ const z2 = N - x * x - y * y; if (z2 < 0) continue; const z = Math.round(Math.sqrt(z2)); if (z * z !== z2) continue; [z, -z].forEach((zz, k) => { if (k && zz === 0) return; if ((x + y + zz) % 2 === 0) c++; }); } C.push([N, c]); }
  const isEmpty = N => { let n = N; while (n % 4 === 0) n /= 4; return n % 8 === 7; }, W = 940, H = 240, mx = Math.max(...C.map(p => p[1])), bw = (W - 80) / C.length, X = i => 60 + i * bw, Y = c => H - 34 - c / mx * (H - 60);
  let s = ''; C.forEach(([N, c], i) => { const e = c === 0; s += e ? `<rect x="${(X(i) + 2).toFixed(1)}" y="${Y(mx * .08).toFixed(1)}" width="${(bw - 4).toFixed(1)}" height="${(H - 34 - Y(mx * .08)).toFixed(1)}" fill="var(--neg)" fill-opacity=".85" data-tip="N = ${N}: empty, ${N} = 4^a(8b + 7)"/>` : `<rect x="${(X(i) + 2).toFixed(1)}" y="${Y(c).toFixed(1)}" width="${(bw - 4).toFixed(1)}" height="${(H - 34 - Y(c)).toFixed(1)}" rx="2" fill="var(--c1)" data-tip="N = ${N}: ${c} points"/>`; s += txt(X(i) + bw / 2, H - 18, N, 'text-anchor="middle" font-size="10.5"'); });
  svg('c-fcc', W, H, 'The FCC shells and the empty ones', s);
  $('c-fcc').dataset.ok = C.slice(0, 15).map(p => p[1]).join() === '12,6,24,12,24,8,48,6,36,24,24,24,72,0,48' && C.every(([N, c]) => (c === 0) === isEmpty(N)); }

drawPlanch(); drawJoint(); drawQD(); drawNet(); drawBlock(); drawRun(); drawAds(); drawChain(); drawHop(); drawFcc();
matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { drawPlanch(); drawJoint(); drawQD(); drawNet(); drawBlock(); drawRun(); drawAds(); drawChain(); drawHop(); drawFcc(); });
'''


def main():
    need('Vendor/Whole/Dec14/HorizonHecke/HorizonHecke.lean', 'def heat (d ρ : ℝ) : ℝ := d * ρ + (d - 2) / ρ', 'def freeEnergy (d ρ : ℝ) : ℝ := ρ ^ (d - 2) * (1 - ρ ^ 2)')
    need('Vendor/Whole/Dec30/HotHole/HotHole.lean', 'def mass (d ρ : ℝ) : ℝ := (d - 1) * (ρ ^ d + ρ ^ (d - 2))')
    need('Vendor/Whole/Dec27/PastExtremal/CarryOver.lean', 'def netRatio (q : ℝ) : ℝ := 2 * √q / (q + 1)')
    need(W + 'Dec26/ScratchAlpha/RunningElectron.lean', 'loop φ = ((φ * coth φ - 1) * (1 - coth φ ^ 2 / 3) + 1 / 9) / 2', 'def invAlpha (a η : ℝ) : ℝ := a - 2 / π * loop (η / 2)')
    need(W + 'Dec30/ThesisDirac/FccDirac.lean', 'def wil (a r : ℝ) (k : Fin 3 → ℝ) : ℝ := r / (8 * a) * ∑ v ∈ cuboct, (1 - cos (a * pair k v))')
    need(W + D + 'AdsDim.lean', 'def adsDim (q : ℝ) : ℝ := 2 * q / (q - 1)')
    N.build('thesis9', 'The strong force, Yang–Mills and QED (thesis chapter 9)', CITED, BODY, SCRIPT,
            [('floor', 'The gap floor'), ('surface', 'One surface'), ('tile', 'Tiling and AdS'), ('root', 'What a prime certifies'), ('block', 'The block'),
             ('run', 'The running'), ('ads', 'The AdS side'), ('loops', 'The loops'), ('check', 'The arithmetic'), ('whole', 'Every section'), ('open-s', 'What is proved')], {})


if __name__ == '__main__':
    main()
