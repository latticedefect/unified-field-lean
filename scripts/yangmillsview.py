#!/usr/bin/env python3
"""scripts/yangmillsview.py — write dag/viewer/yangmills.html: what the tree proves about the Yang–Mills gap, and what it does not.

Tom 2026-12-28: "what about all my YM is there not a page for it". The definitions first, in Lean; the couplings at which the gap is proved; the
two-dimensional theory, solved, with its numbers made here; the one-box criterion; and what is missing. The frame, the reading of the Lean and the
check of the axioms are scripts/notepage.py. Run from the repo root with /usr/bin/python3; `--axioms` asks Lean again."""
import notepage as N
from dec25view import need

W = N.W
KG, LG = W + 'Dec23/TransferOperator/KernelGap.lean', W + 'Dec23/TransferOperator/LatticeGap.lean'
SK, BT, OB = W + 'Dec23/TransferOperator/SliceKernel.lean', W + 'Dec23/OneBox/BoxTorus.lean', W + 'Dec23/OneBox/OneBox.lean'
CITED = [('Dec23/TransferOperator/LatticeGap', ['transfer_spectrum_nonneg', 'transfer_hasRatio']),
         ('Dec24/OpenaiLawBridge/Lattice', ['wilsonAction_eq']), ('Dec24/OpenaiLawBridge/Slice', ['periodZ_eq_boxZ']),
         ('Dec29/GapStrip/Time', ['gap_iff_strip', 'strip_su2']), ('Dec29/GapStrip/Lattice', ['strip_sites', 'noZeros_base']), ('Dec29/ZeroFree/Coupling', ['gap_of_noZeros']), ('Dec29/FractalFabric/Cell', ['cell_exact']), ('Dec29/FractalFabric/Forget', ['forgets_all', 'area_law', 'light_remembers', 'flip_heat']), ('Dec29/FractalFabric/Ring', ['ring_le', 'ring_light']), ('Dec29/FractalFabric/GiveBack', ['ringed_stiffer', 'ring_gives_144']), ('Dec29/FractalFabric/Walls', ['walls_le']), ('Dec29/FractalFabric/Grid', ['heavy_le', 'whole_le']), ('Dec29/FractalFabric/Count', ['off_sheet_split', 'taken_gt', 'balance_iff']), ('Dec29/FractalFabric/Words', ['below_iff', 'one_glug', 'word_same', 'code_drift', 'dual_drift', 'drift_zero_iff']), ('Dec29/FractalFabric/Settle', ['settles', 'rest_faces', 'area_le', 'light_holds']), ('Dec29/FractalFabric/Clog', ['clog_floor', 'floor_of_point']), ('Dec29/FractalFabric/ClogCost', ['clog_between', 'both_price', 'clog_weight']), ('Dec29/FractalFabric/ClogString', ['string_is_parity', 'coins', 'string_area', 'string_cost']), ('Dec29/FractalFabric/ClogStringGrid', ['grid_string', 'string_price']), ('Dec29/GapToStrip/Strip', ['noZeros_su2']), ('Dec29/GapToStrip/Su2', ['mix_su2']), ('Dec29/GapToStrip/Region', ['strip_of_mix']),
         ('Dec29/PatchWide/Gap', ['uniformGap_wide', 'smallBox_wide']), ('Dec25/PatchGap/SlabSU2', ['uniformGap_two_fifths']), ('Dec25/PatchGap/LastDoubling', ['plaquette_decay_two_fifths']),
         ('Dec25/SpectralWeight/SlabRatio', ['uniformGap_fourteenth']), ('Dec25/ToricCode/CentreArea', ['wilson_area_strong_su']),
         ('Dec24/TwoDTransfer/WilsonSlice', ['sliceKer_ratio_attained', 'uniformGap2D']), ('Dec18/SethWilsonNotes/MigdalJoin', ['migdal_torus']),
         ('Dec25/FixedBox/TwoDDoubling', ['doubling2D_iff']), ('Dec22/YangMillsTheta/LatticeZeta', ['lattice_yangMills_zeta']),
         ('Dec23/OneBox/OneBox', ['uniformGap_of_smallBox']), ('Dec23/OneBox/BoxFlux', ['boxDefect_two']),
         ('Dec25/SpectralWeight/SmallBoxTwo', ['smallBox_two_eighth']), ('Dec25/SpectralWeight/DoublingDefect', ['smallBox_fourteenth']),
         ('Dec25/YmChainJoins/FixedBox', ['fixed_box_fails']), ('Dec25/YmChainJoins/RateBox', ['fixed_box_fails_N']), ('Dec25/YmChainJoins/PhysicalBox', ['gap_of_physicalBox']),
         ('Dec25/YmChainJoins/ChainOpen', ['jointExistenceWithGap_of_chainOpen']),
         ('Dec25/WeakCoupling/BlockGap', ['mk_uniformGapW']), ('Dec25/WeakCoupling/BlockedArea', ['blocked_flux_area']), ('Dec25/WeakCoupling/OneStep', ['uniformGap_weak_of_oneStep']),
         ('Dec25/HurwitzGauge/HurwitzFourD', ['hurwitz_fourD_gap']), ('Dec25/HurwitzGauge/ObsHurwitz', ['hurwitz_loop_fourD']),
         ('Dec28/FreeTurns/LightAndGluons', ['light_and_gluons']),
         ('Dec28/BoundedExcess/BoundedExcess', ['boundedExcess_of_passage', 'uniformGap_of_boundedExcess', 'window_of_boundedExcess']),
         ('Dec28/BoundedExcess/TheirLattice', ['cubeZ_su_eq_boxZ', 'cubeBoundAt_iff_theirs']), ('Dec28/BoundedExcess/CubeGap', ['cubeDefect_le_of_cubeBoundAt', 'gap_of_passage']), ('Dec28/OneTorusChain/ChainSU3', ['chain_su3']), ('Dec28/OneTorusChain/Family', ['far_iff_periodRate']),
         ('Nov17/YmGapNewer/CurrentMoment', ['current_moment']), ('Dec28/CarriedColour/CurrentTails', ['current_tails', 'light_tails']), ('Dec28/CarriedColour/Round', ['light_balanced', 'balanced_round']),
         ('Dec28/CarriedColour/Deficit', ['swap_price']), ('Dec28/CarriedColour/TwoCycles', ['deficit_floor', 'balanced_pair_iff']),
         ('Dec25/WeakCoupling/BlockTwist', ['flat_drop_unit_flux']), ('Dec28/CurvatureBite/Flat', ['light_stays']), ('Dec28/CurvatureBite/SharpStep', ['steps_sharp']),
         ('Dec29/YMLight/Gap', ['physicalBox_of_passageAlong', 'ym_mass_gap_su3', 'physical_gap_of_passage']),
         ('Dec29/YMLight/Fluctuation', ['cubeDefect_le_of_split', 'exists_coarse_side', 'physicalBox_of_split', 'ym_mass_gap_su3_of_fluctuation', 'physical_gap_of_fluctuation']),
         ('Dec29/YMLight/Descent', ['near_of_peak', 'descentSteps_le', 'descent_flat', 'boxDefect_le_of_descent', 'physicalBox_of_descent', 'physical_gap_of_descent']),
         ('Dec29/YMLight/Junction', ['junction_identity', 'junction_iff', 'junction_of_perSite', 'slack_of_sandwich', 'compression_of_slack', 'box_at_passage', 'uniformGap_at_passage', 'physicalBox_of_compression', 'physical_gap_of_compression']),
         ('Dec29/YMLight/Steps', ['chain_to', 'mk_outruns_iff', 'not_purer_of_rates', 'not_purer_strong', 'not_purityStep_of_rates', 'box_of_stop', 'uniformGap_of_stop', 'physical_gap_of_stop']),
         ('Dec29/YMLight/Bridge', ['partW_time', 'boxW_cube', 'defB_eq_defW', 'eventually_defB_small']),
         ('Dec29/YMLight/Entry', ['defB_renorm', 'uniformGap_of_steps_to_entry']),
         ('Dec29/YMLight/Collapse', ['near_conv', 'near_mkStep', 'near_mkIter', 'eventually_not_purer_chain', 'not_wilsonDescent_of_mass']),
         ('Dec29/YMLight/PatchLocal', ['slab_forget_one', 'slab_forget_poly', 'trace_doubling_gen', 'defB_le_of_forget']),
         ('Dec29/YMLight/PatchEnds', ['end_forget_one', 'endForget_of_endLoss', 'eventually_defB_small_of_endLoss', 'uniformGap_of_steps_endLoss']),
         ('Dec29/YMLight/EndLossWilson', ['loss_spaceJ', 'loss_timeJ', 'endLoss_wilson', 'smallBox_two_fifths']),
         ('Dec29/YMLight/WilsonChain', ['good_at_passage', 'physical_gap_of_run', 'physicalBox_of_passage_box', 'smallBox_passage_of_bound']),
         ('Dec29/YMLight/WilsonCompression', ['compression_of_chain', 'physical_gap_of_matched', 'twoLoop_exponent_su2', 'fixed_rate_unbounded', 'not_matched_oneLoop'])]

BODY = r'''
<section>
  <h2>The gap</h2>
  <p class="lede">Yang–Mills theory describes the strong force. By its equations its waves should be massless, like light. Nothing massless is seen: the lightest particle of the theory has a definite mass. The Clay problem asks for a proof, in two halves.
  The theory has to exist in continuous space-time, and it has to have that gap.</p>
  <p class="lede">OpenAI's submission of 28 October 2026 is a Lean proof of existence. The gap is not part of it. The tree takes up the gap on the same lattice: its action and its partition function are proved equal to theirs
  ({{wilsonAction_eq}}, {{periodZ_eq_boxZ}}).</p>
  <p class="not"><b>The gap in the continuum is not proved here.</b> It is proved on the lattice when the coupling constant β is small. The continuum is the other end, β → ∞.</p>
</section>

<section id="def-s">
  <h2>What a gap is, on a lattice</h2>
  <p class="lede">Space-time becomes a periodic grid with four directions. Each link carries a matrix U from the gauge group SU(N). Going round one small square multiplies four of them, and the action charges the square for how far that product is from 1.</p>
  <div class="two"><div class="card"><pre class="lean">__PLAQ4__</pre><pre class="lean">__PLAQ__</pre><pre class="lean">__ACT4__</pre></div>
    <div class="card"><dl class="f"><dt>plaq4</dt><dd>the product round the square at x in the directions μ, ν</dd><dt>plaq</dt><dd>the charge for one square: 0 when the product is 1, at most 2</dd><dt>act4</dt><dd>the action: the sum over all squares. A field has weight
      exp(−β · action), so a small β lets the field do almost anything and a large β holds every square close to flat</dd></dl></div></div>
  <p class="lede">One step of time is then an operator T on functions of a slice of space. Its largest eigenvalue belongs to the vacuum. The next ones are the particles, and the ratio of the second to the first is e to the minus the lightest mass. All the eigenvalues are at
  least 0, and the sum of their L-th powers is the partition function ({{transfer_spectrum_nonneg}}).</p>
  <div class="two"><div class="card"><pre class="lean">__RATIO__</pre><pre class="lean">__GAP__</pre></div>
    <div class="card"><dl class="f"><dt>HasRatio T r</dt><dd>there is a vacuum Ω with a positive eigenvalue λ, and T shrinks everything orthogonal to it by at least r</dd><dt>UniformGap N β</dt><dd>one ratio, below 1, that serves every large enough side L</dd></dl>
      <p class="note" style="margin:12px 0 0">On one finite box there is always a gap ({{transfer_hasRatio}}). The whole question is whether it closes as the box grows, so the δ comes before the L.</p></div></div>
</section>

<section id="where-s">
  <h2>Where it is proved</h2>
  <p class="lede">For SU(2) the gap is uniform in the volume for every β from 0 to 11/25 ({{uniformGap_wide}}; to 2/5 first, {{uniformGap_two_fifths}}), and up to 2/5 the correlation of two squares is proved to die off exponentially in time ({{plaquette_decay_two_fifths}}). For every SU(N) it holds from 0 to 1/14
  ({{uniformGap_fourteenth}}). Wilson loops obey an area law, which is how quarks are held together, but only for β below about 0.0004, and for loops whose sides are the side of the box over a power of two ({{wilson_area_strong_su}}).</p>
  <div class="chart"><div id="map"></div>
    <div class="key"><span><svg viewBox="0 0 12 12"><rect y="3" width="12" height="6" rx="3" fill="var(--s1)"/></svg>Wilson's theory in four dimensions</span><span><svg viewBox="0 0 12 12"><rect y="3" width="12" height="6" rx="3" fill="var(--s2)"/></svg>a different theory</span></div></div>
  <p class="lede" style="margin-top:12px">Everything to the right of the blue bars is open. The dashed line is not Lean: near β = 2.2 is where computer simulations of SU(2) begin to behave like the continuum. The orange bars reach every β, but they are not the theory in question. One lives in two
  dimensions. The other is what remains of Wilson's theory after enough doublings of the lattice spacing by an approximate rule (Migdal's and Kadanoff's); it has a gap from every starting β ({{mk_uniformGapW}}) and an area law for the flux ({{blocked_flux_area}}).</p>
</section>

<section id="two-s">
  <h2>Two dimensions, solved</h2>
  <p class="lede">In two dimensions a link borders two squares, and the squares can be integrated out one after another. The whole theory then comes down to one number, the average of ½ tr U over a single square, I₂(β)/I₁(β) for SU(2), with I₁ and I₂ Bessel functions.
  A Wilson loop round A squares is that number to the power A. The gap on a circle of L links is L times its minus logarithm ({{sliceKer_ratio_attained}}), so there is a gap at every coupling ({{uniformGap2D}}).</p>
  <div class="controls"><label for="b2">β</label> <input id="b2" type="range" min="-1" max="2" step="0.01" value="0.6"> <span id="b2v" class="mono"></span></div>
  <div class="two"><div class="chart"><h4>The tension, −log(I₂/I₁)</h4><div class="cap">It falls as the coupling weakens and never reaches zero</div><div id="tens"></div></div>
    <div class="chart"><h4>A Wilson loop round A squares</h4><div class="cap">A straight line on this scale is an area law</div><div id="loop"></div></div></div>
  <p class="lede">The partition function of a periodic sheet with A squares is a sum of A-th powers ({{migdal_torus}}). In the continuum limit it is a theta series, and its transform is Γ(s)ζ(2s) ({{lattice_yangMills_zeta}}); the page <a href="torus.html">Holes, tori and ζ</a> draws that.
  In four dimensions none of this works: a link borders six squares, and integrating it out ties them all together.</p>
  <div class="chart" style="max-width:560px"><div id="six"></div></div>
</section>

<section id="box-s">
  <h2>One box is enough</h2>
  <p class="lede">A gap is a statement about every volume. It follows from one inequality on one box ({{uniformGap_of_smallBox}}). Take a box of side 2L₀ and compare its partition function with that of the same box at half the time:</p>
  <div class="two"><div class="card"><pre class="lean">__DEFECT__</pre><pre class="lean">__SMALL__</pre></div>
    <div class="card"><dl class="f"><dt>boxDefect</dt><dd>the share of the box that is not the vacuum. It is 0 when only the vacuum is left</dd><dt>SmallBox</dt><dd>some box has a defect below 1/80</dd></dl>
      <p class="note" style="margin:12px 0 0">For SU(2) the defect is small when two things hold: electric flux through the box is rare, and the states with no flux have a gap ({{boxDefect_two}}). The first is confinement.</p></div></div>
  <p class="lede">The inequality is proved for β up to 1/8 for SU(2) and up to 1/14 for every SU(N) ({{smallBox_two_eighth}}, {{smallBox_fourteenth}}). Past that the box has to grow: whatever side is fixed, the test fails for SU(2) once β is large enough ({{fixed_box_fails}}), and for SU(N) up to N = 12 ({{fixed_box_fails_N}}). In two dimensions the same quantity can be
  computed exactly, and it shows what growing means.</p>
  <div class="controls"><label for="b3">β</label> <input id="b3" type="range" min="0" max="3" step="0.01" value="1"> <span id="b3v" class="mono"></span></div>
  <div class="two"><div class="chart"><h4>The defect of a box of side 2L₀, in two dimensions</h4><div class="cap">It passes below the line at 1/80</div><div id="def"></div></div><div class="card" id="deff"></div></div>
  <p class="lede">In two dimensions the side has to grow like √β. In four it is expected to grow exponentially in β, because the coupling runs with the scale. No theorem here gives a box in four dimensions beyond the range above.</p>
</section>

<section id="weak-s">
  <h2>Weak coupling, up to one constant</h2>
  <p class="lede">The gap at every large β would follow from one number. The finite-size correction log Z(L⁴) − L⁴ f(β) has to be below 1/1280 on one torus of side at most e<sup>cβ</sup>, an open
  statement of the chain. On 28 December the tree took up Alpöge and Sussman's cube bound, proved in their repository through a renormalisation-group flow and not built here. Their partition
  function at SU(N), restated from their files word for word, is our boxZ on every torus (ℤ/L)⁴ and at every β ({{cubeZ_su_eq_boxZ}}). The identity is not definitional: the two sides integrate over
  different types and meet through the uniqueness of Haar measure. So their bound at SU(N) is a statement about our lattice ({{cubeBoundAt_iff_theirs}}).</p>
  <p class="lede">With one constant K at every large β, their bound limits the correction to K n⁴ on a torus of side at most e<sup>cβ</sup> ({{boundedExcess_of_passage}}). The proof lets a larger torus grow and
  uses the infinite-volume limit, where the free energies cancel exactly. If the constant is below 1/1280 the gap holds at every large β ({{uniformGap_of_boundedExcess}}). Otherwise, at each large β, either
  the gap holds or the correction lies in [1/1280, D] ({{window_of_boundedExcess}}).</p>
  <p class="lede">The same bound feeds the one-box test directly. Their inequality at twice the side is exactly the two-cube defect 16 log Z(L⁴) − log Z((2L)⁴) of the tree's criterion on cubes, with no
  infinite volume ({{cubeDefect_le_of_cubeBoundAt}}). So with one constant K at every large β and K n⁴ below 1/1280, the transfer operator has a mass m per block of ℓ(β) sites, with the same m at every large β
  ({{gap_of_passage}}). Their block ℓ(β) is where their running coupling reaches a fixed level, a fixed physical length, so read with their passage scale that mass is a gap of fixed physical size. That
  reading is not Lean.</p>
  <p class="lede"><b>The light layer</b> (2026-12-29) joins this to the chain. The outside theorems enter as named statements: their cube bound read along a family whose lattice spacing follows their running coupling (PassageAlong), and Tom's door from ym_gap (TomDoor₃). Their bound then puts one box of bounded physical size on the family, with defect at most 16 K n⁴ ({{physicalBox_of_passageAlong}}). That is the SU(3) input, so existence with a mass gap at SU(3) follows from one inequality on their constant, K n⁴ &lt; 1/1280 ({{ym_mass_gap_su3}}). For every SU(N), with no door, it is a gap in physical units along the family ({{physical_gap_of_passage}}). These modules compile in 23 seconds.</p>
  <p class="lede"><b>Their constant, and the input restated.</b> Read in their proof, the cube constant is 2B + (log 2 + 2E) + H(1 + log x) per coarse block, with E ≥ 1. 2B/n⁵ compares the two tori at the trivial connection and decays. The other terms bound the last stage's fluctuation integral by its value there, from above on one torus and from below on the other, so they do not cancel and grow like n⁴. So K n⁴ &lt; 1/1280 is out of reach of their proof. Split log Z at the passage as theirs splits it, vacuum plus fluctuation. With the vacuum part's n⁻⁵ decay kept, the two-cube defect is at most 32B/n + 16 n⁴ ε(n) ({{cubeDefect_le_of_split}}), where ε is the fluctuation part's settling rate between two tori, and one coarse side fixed independently of β makes it small whenever n⁴ ε(n) → 0 ({{exists_coarse_side}}, {{physicalBox_of_split}}). So existence with a mass gap at SU(3) follows from the fluctuation part settling faster than n⁻⁴ ({{ym_mass_gap_su3_of_fluctuation}}), and every SU(N) has a gap in physical units ({{physical_gap_of_fluctuation}}). At the passage the coupling is still weak, so that rate is the finite-size correction of the blocked theory: its own gap.</p>
  <p class="lede"><b>The descent from the passage.</b> For SU(2) the tree's Migdal–Kadanoff machinery takes over at the passage coupling P. Each step lowers the curvature bound of a plaquette weight and its clock 4K + 8 log K by at least one. A curvature bound K puts the weight within e<sup>−Kπ²</sup> of constant ({{near_of_peak}}). From P, at most 4P + 8 log P + 118 steps reach the flat end K ≤ 2⁻²¹, where the box defect of the weight is below 1/100 ({{descentSteps_le}}, {{descent_flat}}). Of these, 36 already reach the region where the weight's own gap is proved; the last 82 are the small-K tail, where each step keeps 7/8 of K. With SameTable's chain, a junction comparison at the passage and one comparison at each step give a box of side 2<sup>n+1</sup> passage blocks, of bounded physical size ({{boxDefect_le_of_descent}}, {{physicalBox_of_descent}}), and a gap in physical units for SU(2) ({{physical_gap_of_descent}}). Started at the bare coupling instead, the count grows like 4β, which outruns asymptotic freedom (4 log 2 = 2.77 against 2.69 per unit of β); started at the passage, it is fixed. What is open is the comparisons.</p>
  <p class="lede"><b>The junction.</b> The descent starts from a plaquette weight of curvature P, which the true theory at the passage has to be compared with. Write F for the free energy of the true theory at bare β, on a box of ℓ times the side, minus that of the weight on the box itself. Then 1 − P<sub>β</sub>(ℓs) = e<sup>F(2s) − 2F(s)</sup> (1 − defect of the weight) ({{junction_identity}}). So the junction holds exactly when F is superadditive in the period ({{junction_iff}}). A free energy per site cancels ({{junction_of_perSite}}). Bounds by a free energy per site on each side leave a slack of 16(c₊ − c₋)s⁴, the volume ({{slack_of_sandwich}}), so Alpöge and Sussman's pointwise bounds on their blocked density cannot give the junction. Wilson's own weight at the passage coupling has curvature P, and with it the junction is a compression of Wilson's theory by the passage block, P<sub>β</sub>(ℓs) ≤ P<sub>P</sub>(s) + η ({{compression_of_slack}}). The hypothesis then splits. One part is that compression along the family. The other is at most 4P + 8 log P + 118 comparisons at the one coupling P, which give the four-dimensional lattice's gap there ({{box_at_passage}}, {{uniformGap_at_passage}}). Together they give a box of bounded physical size and a gap for SU(2) ({{physicalBox_of_compression}}, {{physical_gap_of_compression}}). Matching between scales is blind to the gauge group; the confinement sits at the one coupling.</p>
  <p class="lede"><b>The steps at the passage coupling have a window.</b> A plaquette weight with fundamental coefficient a has a true box defect of about 6(2L₀)³a<sup>4L₀</sup>, from tubes of four plaquettes winding once round the period. A Migdal–Kadanoff step sends a to 256a⁴. So the small table's defect falls faster than the big table's exactly when a &lt; 1/16 ({{mk_outruns_iff}}). There the step's comparison fails at every large box, and ym_gap's purity step fails with any constant ({{not_purer_of_rates}}, {{not_purer_strong}}, {{not_purityStep_of_rates}}, with the leading tubes as named rates). Below the line Migdal–Kadanoff collapses doubly exponentially while a four-dimensional blocking only doubles the mass. The descent's flat end is far below it, so run to the end the steps are false. Above the line Migdal–Kadanoff is the slower flow and the step has the right sign. The chain therefore stops at the crossover, with any end box ({{chain_to}}, {{box_of_stop}}, {{uniformGap_of_stop}}, {{physical_gap_of_stop}}). What is left is the steps above the line and the box of one weight of influence below 1/4; the tree proves that box below 1/14.</p>
  <p class="lede"><b>Both edges of the window, in Lean.</b> SameTable's box defect and PurityStep's are the same number for every plaquette weight ({{defB_eq_defW}}). The proof redoes the tree's time-slicing with the weight in place of Wilson's action ({{partW_time}}, {{boxW_cube}}). So the strong-coupling box bound applies to the chain, and the end of the descent is proved at the tree's own entry. The gap at the passage coupling follows from the steps alone, at most 4P + 8 log P + 36 of them, with the box enlarged ({{eventually_defB_small}}, {{defB_renorm}}, {{uniformGap_of_steps_to_entry}}). At the other edge, convolution squares a weight's deviation from constant ({{near_conv}}), so one Migdal–Kadanoff step sends ε to 2¹⁷ε⁴ and the flow collapses doubly exponentially ({{near_mkStep}}, {{near_mkIter}}). A theory with a finite mass loses its box defect only like e<sup>−M·2<sup>K</sup></sup>, so every long chain of steps into the collapse is false ({{eventually_not_purer_chain}}, {{not_wilsonDescent_of_mass}}). Between the entry and the crossover the box needs one more estimate: the slab-loss forgetting in a form that does not see the volume.</p>
  <p class="lede"><b>The slab-loss forgetting, made local.</b> PatchGap's slab-loss criterion counts fewer neighbours than Dobrushin's and reaches β = 2/5 for Wilson's weight, but its forgetting changed the whole first slice at once, and so saw the volume. Changed one link at a time, the constant is 2c⁻² per link ({{slab_forget_one}}), and any change costs a factor 3L³ ({{slab_forget_poly}}). The box chain needs nothing but a forgetting rate ({{trace_doubling_gen}}, {{defB_le_of_forget}}). The slab with both ends held supplies one from the losses of its cells ({{end_forget_one}}, {{endForget_of_endLoss}}). So slab losses with 2δt + 4δs &lt; 1 make the box pure ({{eventually_defB_small_of_endLoss}}), and the descent can stop at that criterion ({{uniformGap_of_steps_endLoss}}). What is left is to compute those losses, with the last slice frozen, for the weights near the crossover.</p>
  <p class="lede"><b>The one box up to β = 2/5.</b> For Wilson's SU(2) weight the slab losses are computed: 18/100 for a spatial cell and 1395/10000 for a time cell. Their proofs see only which links are free, and freezing the last slice only removes links from cells, so the same losses hold with both ends held ({{loss_spaceJ}}, {{loss_timeJ}}, {{endLoss_wilson}}). With the local forgetting that gives the box: the one-box criterion holds for every 0 ≤ β ≤ 2/5 ({{smallBox_two_fifths}}), the range of the gap. Before, it stopped at β = 1/8.</p>
  <p class="lede"><b>The descent, Wilson to Wilson.</b> The TwistedTorus session's step compares Wilson's theory at a coupling with Wilson's theory at a lower one on a box half as large. It needs to hold only on the window from β = 2/5 to the passage coupling P to give a good box at P ({{good_at_passage}}), and with the passage compression a gap in physical units ({{physical_gap_of_run}}). The compression needs nothing more than one small box at P ({{physicalBox_of_passage_box}}). So below the passage there is a single statement, the one-box criterion at one coupling, and the step on the window or the ActionBound inequality there ({{smallBox_passage_of_bound}}) reach it from the proved box at 2/5. Unlike the Migdal–Kadanoff descent, nothing fails at the strong-coupling end.</p>
  <p class="lede"><b>The compression is a chain that must run.</b> Above the passage the compression is the same Wilson chain run upward: a chain of doublings from the passage coupling to the bare coupling carries a good box at P to a good box 2<sup>k</sup> times as large ({{compression_of_chain}}), and with the window below it one chain gives the gap ({{physical_gap_of_matched}}). What the compression adds is pacing. A family that follows the running coupling has spacing proportional to β<sup>51/121</sup>e<sup>−(3π²/11)β</sup> for SU(2) ({{twoLoop_exponent_su2}}). At a fixed rate up to 11 log 2/(3π²) ≈ 0.2575 per doubling, the block then grows in physical units ({{fixed_rate_unbounded}}, {{not_matched_oneLoop}}); at a faster fixed rate the steps compare boxes that shrink in correlation lengths. The fall has to run with the two-loop coupling, which is what Alpöge and Sussman's renormalisation group carries.</p>
  <p class="not">So the constant is the whole question, and their bound does not make it small. Their flow needs the running coupling above its floor, while the correction can only become small on tori
  many correlation lengths across, past where the flow reaches. Their bound also grows like n⁴ with the coarse side. Reading their flow as one constant at the passage scale is the hypothesis, not a Lean theorem.</p>
  <p class="lede">The same day put the open link of the chain for SU(3) in one place. If on each large torus, at its own coupling, time slices half a period apart are nearly independent, there is a gap in physical units ({{chain_su3}}). That hypothesis is equivalent to the one ym_gap's theorem takes: the defect at one period falls exponentially in the period ({{far_iff_periodRate}}). One more route was tested and set aside, in NumPy and not in Lean: a curvature bound on
  the space of fields with the frames divided out stays positive only up to a coupling of order ½ on periodic lattices, which the gap at 2/5 already reaches.</p>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <p class="lede"><b>The gap is a strip.</b> Read the partition functions of the boxes n × L³ as one function of the length n, with a complex time. The vacuum puts a pole in it. The gap is the width of the strip beside that pole that holds no other: this is exact, at every coupling and for every SU(N) ({{gap_iff_strip}}), and for SU(2) up to 11/25 one strip serves every volume ({{strip_su2}}).
  There is a second strip, in the coupling. If the partition functions of the boxes have no zeros near the real couplings, the gap at strong coupling is carried along to every coupling ({{gap_of_noZeros}}). That strip is proved for |Re β| below 1/18, one width for every SU(N) and every volume ({{strip_sites}}, {{noZeros_base}}), and for SU(2) up to every β below 11/25, as far as the gap is known, in every large box ({{noZeros_su2}}).
  What proves the gap there is that far links are nearly independent, in every region and with every boundary ({{mix_su2}}), and that gives the strip back ({{strip_of_mix}}). The width it gives is tiny. Past 11/25 the strip is open.</p>
  <p class="lede"><b>The fabric of flips.</b> There is a lattice, the same at every size, on which the doubling is not an approximation: a cell is two by two tiles, and each tile is four smaller cells side by side on one edge ({{cell_exact}}). There SU(2) forgets the edge of a large cell at every coupling, with an area law and nothing assumed ({{forgets_all}}, {{area_law}}), and light on a line never does ({{light_remembers}}).
  What decides is the heat of a flip. A stiff link still wanders by its temperature, and where turns do not commute that wander has a price, the same at every doubling ({{flip_heat}}). This is not the ordinary four-dimensional grid. There cubes close, and by a calculation on paper a screening gives about a tenth of the price back; no theorem here bounds it.</p>
  <p class="lede"><b>Closing cubes.</b> A closed surface that carries the turn of a loop takes some of the stiffness. Walls that carry none of it give some back. A ring of four closed cubes round a loop is the clean case: light does not see it ({{ring_light}}), and for SU(2) it is largest where the loop does not turn, at every coupling ({{ring_le}}), so it never helps the fabric to forget ({{ringed_stiffer}}).
  To leading order at weak coupling one such ring gives back 1/144 of a unit ({{ring_gives_144}}). With more than 144 of them on every tile the fabric would, to that order, grow stiffer with size and not forget. So turns that do not commute are not enough for a gap by themselves.</p>
  <p class="lede"><b>The count on the grid.</b> On the four-dimensional grid a turn lies in one sheet, and two of the four directions point off it. The links along one direction weigh most where the other links do not turn, for SU(2), at every coupling and in every volume ({{heavy_le}}); the same holds on any finite graph ({{walls_le}}). So links off a sheet give stiffness back and never take any.
  To leading order at weak coupling they are free charges ({{off_sheet_split}}), and the sheet takes more than 24 times what one direction gives back ({{taken_gt}}). The grid has two such directions, which is the known ratio of 12 to 1; it would take 22 more to leave nothing ({{balance_iff}}). How much they give back at a finite coupling is not bounded here.</p>
  <p class="lede"><b>A steady flux does not stay steady.</b> On the amplituhedron's cell four copies choose between two ways, and the sixteen words of four letters are the states that can go round. In a steady flux only one of them, 0000, has a level below zero ({{below_iff}}), and every code of states holds that word ({{one_glug}}). On a closed sheet there is one such level for each unit of flux (computed).
  Each of the fourteen words that are not constant gives back in the flux exactly what it weighs on the cell ({{word_same}}). So the drift of a code of states is the weight of the words it lacks ({{code_drift}}), it can be read off the dual code ({{dual_drift}}), and it is zero only when all sixteen are there ({{drift_zero_iff}}).</p>
  <p class="lede"><b>One unit of flux at rest.</b> Left to itself a steady flux drains. There is a path down on which the action never rises and every face turns alike at every moment ({{settles}}), so the flux does not gather into a lump. An odd number of units leaves a sign, &minus;1 on one face of each parallel sheet ({{rest_faces}}), and no field can do with fewer ({{area_le}}); an even number leaves nothing. A flux of light cannot drain ({{light_holds}}).
  The field that is left has two lines round the sheet that do not commute. Round it no colour can stand still, and that is the gap of the small twisted torus. What the sign costs at a finite coupling on a large block is open.</p>
  <p class="lede"><b>Two crossed units.</b> One unit through each of two sheets that cross cannot drain. The least it can cost lies between 2 and &pi;&sup2; on every block, whatever its side ({{clog_between}}): a block never makes the clog cheaper than a single site does ({{floor_of_point}}, {{clog_floor}}), and the steady flux in both sheets costs a little less than &pi;&sup2; ({{both_price}}). So at the coupling &beta; its weight is at most e<sup>&minus;2&beta;</sup> at every size ({{clog_weight}}).
  Computed, the least cost is 7.84, 9.66 and 9.80 at the sides 2, 3 and 4, and on a long block the clog is a lump as wide as the short sides. That the cost tends to &pi;&sup2;, and that such clogs make the gap, are open.</p>
  <p class="lede"><b>Clogs make the string.</b> Take a closed block with any four sides. A clog of the thinnest kind is a sign on all faces over one place of the long sheet. The share of the flux string is the mean of (&minus;1) to the number of clogs, and nothing else enters ({{string_is_parity}}). With the links held the places are independent coins ({{coins}}), so the share falls with the area the string sweeps ({{string_area}}): at every coupling it costs at least e<sup>&minus;2&beta;A</sup> for each unit of that area, A the area across the string ({{string_cost}}; for the box of the gap criterion {{grid_string}}). With one unit of flux in the box the cost closes at a rate between 2 and &pi;&sup2; ({{string_price}}).
  Measured on long blocks two sites thick, the lumps can be counted, their parity is the sign of the string, and the cost is twice their number where they are rare. The bound falls away as A grows, so this is not yet a string on the whole grid.</p>
  <ul class="open">
    <li><b>The gap at weak coupling.</b> For Wilson's theory in four dimensions it is not proved at any β above 11/25; the section above has it up to one constant. The tree has it in several forms, each a theorem with the open statement as its hypothesis. One is the box: if along a family of couplings going to the continuum one box of bounded physical size passes the
      test, the family has a gap in physical units ({{gap_of_physicalBox}}). Another is a single doubling of the lattice spacing, compared with the theory it came from ({{uniformGap_weak_of_oneStep}}).</li>
    <li><b>The open part of the chain for SU(N) is one statement with three clauses,</b> and for SU(3) one input. With it, with a theorem of ym_gap that is proved in ym_gap's own build and is a hypothesis in this one, and with the other simple groups treated, existence and gap follow together ({{jointExistenceWithGap_of_chainOpen}}). That is a reduction. It makes the problem no smaller.</li>
    <li><b>The simplified theories are no substitute.</b> Two dimensions has no running coupling: one doubling there is exact ({{doubling2D_iff}}). The blocked theory bounds Wilson's partition function from above, and bounds from above on two numbers say nothing about their ratio.</li>
    <li><b>Light has to be told apart from gluons.</b> The same lattice with U(1) in place of SU(2) is the theory of light, and at weak coupling it has no gap (Guth; Fröhlich and Spencer; not in the tree). So a proof has to use something that U(1) does not have. The tree has one such difference: a sheet of links can be turned by any
      element of U(1) at no cost, and in SU(2) only by 1 and −1 ({{light_and_gluons}}, drawn on the <a href="dec28.html#gauge">page for 28 December</a>). That is a statement about energy, one field at a time. It is not a gap.</li>
    <li><b>What does not tell them apart, and what does.</b> The size of a twist's current does not: ym_gap bounded its second moment for every gauge group ({{current_moment}}), all its exponential moments have the same bound ({{current_tails}}), and U(1) is one of the groups ({{light_tails}}).
      The deficit of colour does. When two neighbouring links turn alike, the plaquette between them changes by the commutator of the turn with their relative colour and by nothing else ({{swap_price}}); in light that is always 1 ({{light_balanced}}). Round a closed path the relative colours can all be made 1 exactly when the
      holonomy is 1 ({{balanced_round}}), so the deficit is the curvature. In SU(2), two cycles through a point with holonomies A and B leave a deficit at least as large as their commutator, whatever colour is carried round them ({{deficit_floor}}), and one colour goes round both free exactly when AB = BA ({{balanced_pair_iff}}).
      That the deficit is a mass is not proved. The floor is for one field. Added up over the whole four-dimensional grid, the cost of a spread deficit does not change with the size of the grid (on paper; in Lean, for a flat twist, each doubling's loss has a bound that does not depend on the size, {{flat_drop_unit_flux}}).
      What changes is the coupling in front of it. In the simplified unfolding it stays put for light ({{light_stays}}) and falls for SU(2) ({{steps_sharp}}); for Wilson's own theory that fall is the open part.</li>
  </ul>
  <p class="lede"><b>With primes put in.</b> Wilson's weight can be replaced by a walk on the Hurwitz quaternions of norm p, many steps to each square. The four-dimensional theory then has a gap in every volume ({{hurwitz_fourD_gap}}), and its thinnest Wilson loops are, up to an explicit error, powers of normalised sums of Hecke eigenvalues
  ({{hurwitz_loop_fourD}}). With that many steps it is again the strong-coupling end, and the eigenvalues are there because the weight was built from them.</p>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the Yang–Mills page (scripts/yangmillsview.py)
// I_n(x) e^{−x}: Simpson on (1/π) ∫ e^{x(cos t − 1)} cos nt dt over [0, π]; the integrand is smooth and even at both ends
const BM = {};
function bess(n, x){ const key = n + ',' + x; if (key in BM) return BM[key]; const M = 1200, h = Math.PI / M; let s = 0; for (let i = 0; i <= M; i++) s += (i === 0 || i === M ? .5 : 1) * Math.exp(x * (Math.cos(i * h) - 1)) * Math.cos(n * i * h); return BM[key] = s * h / Math.PI; }
const w = (k, b) => bess(k + 1, b) / bess(1, b), tension = b => -Math.log(w(1, b)), g3 = v => v >= 100 ? v.toFixed(0) : String(+v.toPrecision(3));

// where the gap is proved: the end of each range is the theorem's own number
{ const rows = [['a gap, SU(2)', .44, 's1', 'proved for 0 ≤ β ≤ 11/25', '11/25'], ['a gap, every SU(N)', 1 / 14, 's1', 'proved for 0 ≤ β ≤ 1/14', '1/14'], ['one box is enough, SU(2)', .44, 's1', 'proved for 0 ≤ β ≤ 11/25', '11/25'],
    ['area law, every SU(N)', -Math.log(1 - 1 / 1152) / 2, 's1', 'proved while 576 (1 − e^(−2β)) ≤ ½', '0.00043'], ['two dimensions, SU(2)', Infinity, 's2', 'a gap at every β > 0', 'every β'], ['blocked theory, SU(2)', Infinity, 's2', 'a gap from every β ≥ 0, after enough doublings', 'every β']];
  const draw = () => { const nar = innerWidth < 640, W = nar ? 420 : 860, l = nar ? 10 : 190, r = 16, t = 34, rh = nar ? 44 : 32, H = t + rows.length * rh + 36, lo = -4, hi = 2, X = b => l + (Math.log10(b) - lo) / (hi - lo) * (W - l - r); let s = '<g class="ax">';
    for (let k = lo; k <= hi; k++) s += `<line x1="${X(10 ** k)}" y1="${t}" x2="${X(10 ** k)}" y2="${H - 36}"/><text x="${X(10 ** k)}" y="${H - 20}" text-anchor="middle">${10 ** k}</text>`; s += `<text class="lab" x="${(l + W - r) / 2}" y="${H - 4}" text-anchor="middle">β (strong coupling on the left, the continuum far to the right)</text></g>`;
    s += `<line x1="${X(2.2)}" y1="${t - 6}" x2="${X(2.2)}" y2="${H - 36}" stroke="var(--muted)" stroke-dasharray="4 4"/><text x="${X(2.2) - 6}" y="${t - 12}" text-anchor="end" font-size="12.5" fill="var(--muted)">simulations: continuum behaviour from here</text>`;
    rows.forEach(([n, b, c, tip, lab], i) => { const y = t + i * rh + rh / 2 + (nar ? 8 : 0), x1 = b === Infinity ? W - r : X(b); s += nar ? `<text x="${l}" y="${y - 11}" font-size="13" fill="var(--ink)">${n}</text>` : `<text x="${l - 12}" y="${y + 4}" text-anchor="end" font-size="13" fill="var(--ink)">${n}</text>`;
      s += `<path d="M${l},${y - 6}H${x1 - 4}q4,0 4,4v4q0,4 -4,4H${l}Z" fill="var(--${c})" data-tip="${n}: ${tip}"/>` + (b === Infinity ? '' : `<text x="${x1 + 8}" y="${y + 4}" font-size="12.5" fill="var(--muted)">${lab}</text>`); });
    $('map').innerHTML = `<svg viewBox="0 0 ${W} ${H}" role="img" aria-label="the couplings at which each statement is proved">${s}</svg>`; }; draw(); addEventListener('resize', draw); }

function drawTwo(){ const b = 10 ** +$('b2').value; $('b2v').textContent = g3(b); const pts = []; for (let i = 0; i <= 60; i++){ const x = Math.min(100, 10 ** (i / 20 - 1)); pts.push([x, tension(x)]); }
  plot($('tens'), {aria: 'string tension against β', x: {min: .1, max: 100, log: true, label: 'β'}, y: {min: .01, max: 10, log: true, label: 'tension per square'}, series: [{pts, line: true, r: 0, color: 'var(--s1)'}, {pts: [[b, tension(b), `β = ${g3(b)}: ${g3(tension(b))}`]], r: 5, color: 'var(--s2)'}]});
  const A = [], ww = w(1, b); for (let a = 0; a <= 40; a += 2) A.push([a, Math.max(ww ** a, 1e-30), `A = ${a}: ${(ww ** a).toExponential(2)}`]);
  plot($('loop'), {aria: 'Wilson loop against its area', x: {min: 0, max: 40, label: 'squares enclosed, A'}, y: {min: 1e-12, max: 1, log: true, label: '⟨½ tr U⟩'}, series: [{pts: A, line: true, r: 3, color: 'var(--s1)'}]}); }
$('b2').addEventListener('input', drawTwo);

// a link and the squares on it, seen from the front: 2 in the plane, 6 in four dimensions (three planes hold the link, two squares in each)
{ const link = (cx, dirs) => { const y0 = 40, y1 = 170; let s = ''; dirs.forEach(([dx, dy]) => { s += `<path d="M${cx},${y0}L${cx + dx},${y0 + dy}L${cx + dx},${y1 + dy}L${cx},${y1}Z" fill="var(--s1)" fill-opacity=".14" stroke="var(--s1)" stroke-width="1.4"/>`; }); return s + `<path d="M${cx},${y0}V${y1}" stroke="var(--s2)" stroke-width="5" stroke-linecap="round"/>`; };
  $('six').innerHTML = `<svg viewBox="0 0 520 222" role="img" aria-label="a link borders two squares in two dimensions and six in four">${link(120, [[74, 0], [-74, 0]])}${link(380, [[-52, -26], [16, -30], [78, -4], [-78, 6], [-16, 30], [52, 26]])}<text x="120" y="214" text-anchor="middle" font-size="13" fill="var(--muted)">two dimensions: 2 squares on a link</text><text x="380" y="214" text-anchor="middle" font-size="13" fill="var(--muted)">four dimensions: 6</text></svg>`; }

// the box in two dimensions: Z of A squares is Σ_k w_k^A (migdal_torus), so 1 − Z(2L, 2L)/Z(L, 2L)² = 1 − Σ w_k^{4L²}/(Σ w_k^{2L²})²
function zsum(b, A){ let s = 0; for (let k = 0; k < 400; k++){ const t = Math.exp(A * Math.log(Math.max(w(k, b), 1e-300))); s += t; if (t < 1e-16) break; } return s; }
const defect = (b, L) => { const e = zsum(b, 2 * L * L) - 1, f = zsum(b, 4 * L * L) - 1; return (2 * e + e * e - f) / ((1 + e) * (1 + e)); };
function side(b){ let L = 2; while (defect(b, L) >= 1 / 80) L++; return L; }
function drawBox(){ const b = 10 ** +$('b3').value; $('b3v').textContent = g3(b); const L0 = side(b), top = Math.max(8, Math.ceil(L0 * 1.6)), st = Math.max(1, Math.floor(top / 24)), pts = []; for (let L = 2; L <= top; L += st) pts.push([L, defect(b, L), `L₀ = ${L}: ${defect(b, L).toPrecision(3)}`]);
  plot($('def'), {aria: 'box defect against the side', x: {min: 0, max: top, label: 'L₀'}, y: {min: 1e-6, max: 1, log: true, label: 'defect'}, hlines: [{y: 1 / 80, label: '1/80', color: 'var(--muted)'}], series: [{pts: pts.filter(p => p[1] > 1e-6), line: true, r: 3.4, color: 'var(--s1)'}]});
  $('deff').innerHTML = `<table class="n"><tr><th>β</th><th>smallest L₀ that passes</th><th>L₀/√β</th></tr>` + [1, 10, 100, 1000].map(x => { const L = side(x); return `<tr><td>${x}</td><td>${L}</td><td>${(L / Math.sqrt(x)).toFixed(2)}</td></tr>`; }).join('') + `<tr><td><b>${g3(b)}</b></td><td><b>${L0}</b></td><td><b>${(L0 / Math.sqrt(b)).toFixed(2)}</b></td></tr></table><p class="note" style="margin:10px 0 0">L₀ starts at 2, as in the theorem.</p>`; }
$('b3').addEventListener('input', drawBox);
drawTwo(); drawBox();
'''


def main():
    need(OB, '1 - boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2')
    need(W + 'Dec25/ToricCode/OddSheets.lean', 'def sheetBase : ℕ := 576')
    need(W + 'Dec25/ToricCode/CentreArea.lean', '(sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2')
    need(W + 'Dec25/PatchGap/SlabSU2.lean', '(hβ2 : β ≤ 2 / 5) : UniformGap 2 β')
    need(W + 'Dec29/PatchWide/Gap.lean', '(hβ2 : β ≤ 11 / 25) : UniformGap 2 β')
    need(W + 'Dec29/GapStrip/Lattice.lean', '(hB : B < 1 / 18)')
    need(W + 'Dec29/FractalFabric/Forget.lean', '(k : ℝ) ≤ 4 * β + 8 * Real.log β + 59')
    need(W + 'Dec29/GapToStrip/Strip.lean', '(hB : B < 11 / 25) : ∃ δ : ℝ, 0 < δ ∧ NoZeros 2 (-(1 / 20)) B δ')
    need(W + 'Dec29/GapStrip/Time.lean', 'UniformGap N β ↔ ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Strip N β L δ')
    need(W + 'Dec29/PatchWide/Gap.lean', '(hβ2 : β ≤ 11 / 25) : RH.OneBox.SmallBox 2 β')
    need(W + 'Dec25/SpectralWeight/SlabRatio.lean', '(h : β ≤ 1 / 14) : UniformGap N β')
    need(W + 'Dec25/SpectralWeight/SmallBoxTwo.lean', '(h : β ≤ 1 / 8) : RH.OneBox.SmallBox 2 β')
    code = {'__PLAQ4__': N.block(BT, 'def plaq4'), '__PLAQ__': N.block(SK, 'noncomputable def plaq '), '__ACT4__': N.block(BT, 'noncomputable def act4'), '__RATIO__': N.block(KG, 'def HasRatio'),
            '__GAP__': N.block(LG, 'def UniformGap'), '__DEFECT__': N.block(OB, 'noncomputable def boxDefect'), '__SMALL__': N.block(OB, 'def SmallBox')}
    N.build('yangmills', 'The Yang–Mills gap', CITED, BODY, SCRIPT, [('def-s', 'What a gap is'), ('where-s', 'Where it is proved'), ('two-s', 'Two dimensions'), ('box-s', 'One box'), ('weak-s', 'Weak coupling'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
