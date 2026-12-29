#!/usr/bin/env python3
"""scripts/densityview.py — write dag/viewer/density.html: density functional theory's shape, on the primes.

Tom 2026-12-28: "All four, BSD first", "line it up with our chemical potentials and also our fabric energy"; 2026-12-24: "I sort of applied densitry
function theomr what we use in chemsitry to this and it sort of worked".
The density of a prime; Hohenberg and Kohn's theorem for the Hecke waves; the rank as a residue of the densities, drawn for four curves; the Legendre
transform between a charge and its potential; the density, the chemical potential's gas and the fabric's hole as one formula (DensityFabric.lean),
drawn on one denominator; and what is missing. The frame, the reading of the Lean and the check of the axioms are
scripts/notepage.py. Run from the repo root with /usr/bin/python3; `--axioms` asks Lean again."""
import notepage as N
from dec25view import need

W = N.W
DF = W + 'Dec24/DensityFunctional/'
HK, RK, LG, CG = DF + 'HohenbergKohn.lean', DF + 'Rank.lean', DF + 'Legendre.lean', W + 'Dec23/ChemicalPotential/ChargedGas.lean'
CITED = [('Dec24/DensityFunctional/HohenbergKohn', ['density_moments', 'eigenvalue_of_density', 'hohenberg_kohn', 'hohenberg_kohn_rp', 'wave_functional']),
         ('Dec24/DensityFunctional/Rank', ['hasDerivAt_logL', 'rank_residue']), ('Dec24/DensityFunctional/RankJoins', ['wave_rank_residue', 'waveRank_spec']),
         ('Dec24/DensityFunctional/WeakBSDProof', ['rank_density_curve_unconditional']),
         ('Dec24/DensityFunctional/Legendre', ['exists_potential', 'meanCharge_strictMonoOn', 'free_isGreatest', 'grand_isGreatest', 'hasDerivAt_free', 'hasDerivAt_potentialOf', 'free_strictConvexOn', 'free_min', 'hyFactor_legendre']),
         ('Dec23/ChemicalPotential/ChargedGas', ['ramanujan_iff_imaginary', 'potential_temps', 'charge_law', 'photon_condenses']),
         ('Dec28/DensityFabric/DensityFabric', ['density_charge', 'pairZ_real', 'density_pairZ', 'one_gas', 'poissonK_exp', 'density_temps', 'density_entropies', 'density_fabric', 'attractor_angle',
                                               'exp_grand_cosh', 'meanCharge_cosh', 'meanCharge_temps', 'factor_temps', 'gap_pos_of_ramanujan', 'summable_iff_colder', 'mermin', 'mermin_eq_iff', 'grand_hecke', 'grand_offShell', 'mermin_fabric']),
         ('Dec28/DensityFabric/CriticalLine', ['tempered_factor_eq_zero_iff', 'tempered_gap_eq_zero_iff', 'tempered_real_zero_iff', 'real_potential_zero_iff', 'extremal_at_line',
                                              'poissonK_exp_tendsto_zero', 'poisson_delta', 'density_tendsto_delta']),
         ('Dec28/DensityFabric/AllPrimes', ['zetaShift_order', 'order_eq_of_eq_on_ray', 'hasProd_density', 'densityL_order', 'curve_density_product', 'wave_density_product',
                                           'density_product_tendsto_delta']),
         ('Dec28/DensityFabric/TorusLaw', ['jointLaw_torus', 'primeLaw_far_le', 'jointLaw_integral_tendsto', 'jointLaw_tendsto_dirac']),
         ('Dec28/DensityFabric/GibbsDensity', ['extPot_eq_pairZ', 'grandFunctional_poisson', 'grandFunctional_ge', 'grandFunctional_eq_iff', 'density_minimizes', 'density_zero_split',
                                              'minima_hasProd']),
         ('Dec28/DensityFabric/KohnSham', ['famDensity_marginal_left', 'ks_equation', 'ks_minimizer', 'ksPot_le_mean', 'connected_correlation', 'covariance_eq_response',
                                          'network_interaction_vanishes'])]
DFB = W + 'Dec28/DensityFabric/DensityFabric.lean'

BODY = r'''
<style>:root{--s3:#00b894;--s4:#f2a600} @media (prefers-color-scheme: dark){:root:where(:not([data-theme="light"])){--s3:#00a888;--s4:#d28e05}} :root[data-theme="dark"]{--s3:#00a888;--s4:#d28e05} table.n.dict th,table.n.dict td{text-align:left;vertical-align:top}</style>
<section>
  <h2>An idea from chemistry</h2>
  <p class="lede">A molecule with a hundred electrons has a wavefunction in three hundred variables. In 1964 Hohenberg and Kohn showed that one does not need it. The density of the electrons, a function of three variables, already determines the forces acting on them, and with that everything else about the ground state. Most of computational chemistry rests on this.</p>
  <p class="lede">This page has the same shape of argument with primes in place of points in space. The system is a wave on the modular surface or an elliptic curve. The potential is its list of eigenvalues, one for each prime. The density is a curve on a circle, one for each prime. The tree proves that the densities determine the wave, that a rank can be read off them, and that charge and
  potential are exchanged by a Legendre transform.</p>
  <p class="lede"><b>New on 28 December: the density, the chemical potential and the fabric's black holes are one formula.</b> The density of a prime is the tree's charged gas evaluated at an imaginary chemical potential ({{density_pairZ}}). It is also a right temperature over a gap of left temperatures between two of the fabric's holes ({{density_temps}}, {{density_fabric}}). The mean charge of the chemical potential's gas is the same formula, with the right temperature taken from the other hole
  ({{meanCharge_temps}}). At a real potential, Mermin's minimum principle holds, and its minimum is the logarithm of the force of the fabric's off-shell free energy ({{mermin_fabric}}). <a href="#one-s">The section below</a> lines the three up.</p>
  <p class="not"><b>These theorems are not about electrons, and the likeness is a likeness.</b> The heart of the method in chemistry is an energy that the true density minimises. Here it holds for each prime separately, at both kinds of potential (<a href="#gibbs-s">below</a>). In a family of states the primes interact, and Kohn and Sham's construction holds there too (<a href="#ks-s">below</a>).</p>
</section>

<section id="dens-s">
  <h2>The density of a prime</h2>
  <p class="lede">An eigenvalue λ at the prime p, if it satisfies Ramanujan's bound |λ| ≤ 2√p, is an angle: λ = 2√p cos θ<sub>p</sub>. The density is Poisson's kernel on the circle, turned to that angle. At a large σ it is almost flat. As σ goes down to 0 it sharpens to a spike at θ<sub>p</sub>. In the limit it is a point mass there: for every continuous periodic f, the integral of f against the density tends to 2π f(θ<sub>p</sub>) ({{density_tendsto_delta}}, {{poisson_delta}}). Away from θ<sub>p</sub> it tends to 0 ({{poissonK_exp_tendsto_zero}}). In Hartnoll and Yang's variable s = σ + ½, the limit σ → 0 is the line Re s = ½. Every tempered local factor has its zeros on that line, and it is ζ's critical line in that variable, since the photon's L-function is ζ(s)ζ(s − 1). The centre of the wave's or the curve's own L-function is σ = ½, which is s = 1.</p>
  <div class="two"><div class="card"><pre class="lean">__POI__</pre><pre class="lean">__ANG__</pre><pre class="lean">__DEN__</pre></div>
    <div class="card"><dl class="f"><dt>poissonK r θ</dt><dd>positive, with average 1 round the circle</dd><dt>angle</dt><dd>the angle of the eigenvalue at p</dd><dt>density</dt><dd>the kernel of radius p<sup>−σ</sup>, turned by that angle. Its total is 2π, and the average of e<sup>iθ</sup> under it is p<sup>−σ</sup> e<sup>iθₚ</sup> ({{density_moments}})</dd></dl></div></div>
  <p class="lede">So the eigenvalue is the first moment of its density ({{eigenvalue_of_density}}). For an elliptic curve the eigenvalue is p + 1 minus the number of points modulo p, which the page can count:</p>
  <div class="controls"><label>curve <select id="dc" class="btn"></select></label> <label>prime <select id="dp" class="btn"></select></label> <label for="ds">σ</label> <input id="ds" type="range" min="0.05" max="1.5" step="0.01" value="0.35"> <span id="dsv" class="mono"></span></div>
  <div class="two"><div class="chart"><div id="den"></div></div><div class="card" id="denf"></div></div>
</section>

<section id="hk-s">
  <h2>The densities determine the wave</h2>
  <p class="lede">Take two waves of the kind studied by Hartnoll and Yang: odd Maass forms on the modular surface that are eigenfunctions of every Hecke operator. Suppose both satisfy Ramanujan's bound at every prime, and that at every prime they have the same density. Then they have the same eigenvalues and the same energy, and one is a multiple of the other
  ({{hohenberg_kohn}}).</p>
  <div class="card"><pre class="lean">__HK__</pre></div>
  <p class="lede">Ramanujan's bound for these waves is a famous open conjecture. It enters as the two hypotheses c₁ and c₂. If the conjecture is true they can be dropped ({{hohenberg_kohn_rp}}).</p>
  <p class="lede"><b>One functional.</b> In chemistry the second half of the theorem says that there is one functional of the density, the same for every molecule. Here the L-function of a wave is ζ(2σ) times the product over the primes of the densities at θ = 0, for σ &gt; 1 ({{wave_functional}}). The product takes a family of densities and nothing else. It is the same for every wave.</p>
</section>

<section id="rank-s">
  <h2>The rank is a residue of the densities</h2>
  <p class="lede">In chemistry the integral of the density is the number of electrons. Here too a whole number comes out. Add up over the primes log p times the density at θ = 0, less its average 1. This sum, the excess, is minus the logarithmic derivative of the product ({{hasDerivAt_logL}}). It converges only for σ &gt; 1, but it has a continuation, and at the centre the continuation has a
  pole. Its residue there is minus the order to which the L-function vanishes ({{rank_residue}}).</p>
  <p class="lede">For an elliptic curve over ℚ that order is the rank, by OpenAI's theorem on the <a href="bsd.html">BSD page</a>. So the number of independent rational points is minus the residue of the excess of the densities, with no hypothesis ({{rank_density_curve_unconditional}}). For a wave the same number is always at least 1 ({{wave_rank_residue}}, {{waveRank_spec}}).</p>
  <p class="lede"><b>The product itself.</b> The excess counts the order of L. The product of the densities, ∏<sub>p</sub> ρ<sub>p</sub>(0), counts one more. It converges only for σ &gt; 1, where it is the Euler product over ζ(2σ) ({{hasProd_density}}). It continues to a meromorphic function on the plane, and every such continuation vanishes at the centre σ = ½ to order exactly rank + 1. This holds for every elliptic curve over ℚ, with no hypothesis ({{curve_density_product}}). The extra 1 is the simple pole of ζ(2σ) at σ = ½, the squares of the primes ({{zetaShift_order}}, {{densityL_order}}). The order does not depend on which continuation is taken ({{order_eq_of_eq_on_ray}}). For a wave the order is waveRank + 1, which is at least 2 ({{wave_density_product}}). A curve of rank 0 makes the product vanish to first order at the centre, and a curve of rank r to order r + 1.</p>
  <div class="chart"><h4>(s − 1) times the logarithmic derivative of L(E, s), and of the product of the densities</h4><div class="cap">Solid: at s = 1 each curve arrives at its rank. This is minus (s − 1) times the excess, up to terms that vanish at s = 1. Dashed: the same for the product of the densities, L(s)/ζ(2s − 1), which arrives at rank + 1. The finite factor G of the presentation is left out; it is analytic and nonzero at s = 1, so it changes nothing there</div><div id="res"></div><div class="key" id="resk"></div></div>
  <p class="lede" style="margin-top:14px">To the right of s = 3/2 the sum over the primes converges, and the two sides can be compared. At s = 5/2, with the primes up to 5,000:</p>
  <div class="card" style="overflow-x:auto"><table class="n" id="cmp"></table></div>
</section>

<section id="leg-s">
  <h2>Charge and potential</h2>
  <p class="lede">Elliott Lieb put the theory in its cleanest form: energy as a function of the potential, and energy as a function of the density, are Legendre transforms of each other. The tree has this for one prime. Its gas has two kinds of quanta, with charges +1 and −1 and the same energy ε. The more the potential μ favours one kind, the larger the mean charge q.</p>
  <p class="lede">Every charge belongs to exactly one potential below ε ({{exists_potential}}, {{meanCharge_strictMonoOn}}). The free energy F(q) is the greatest value of μq − Ω(μ), where Ω is the logarithm of the partition function ({{free_isGreatest}}), and the other way round ({{grand_isGreatest}}). The slope of F at q is the potential ({{hasDerivAt_free}}). F is convex and lowest at zero charge
  ({{free_strictConvexOn}}, {{free_min}}).</p>
  <p class="lede">In the language of conceptual density functional theory, the slope μ = ∂F/∂q is Parr's chemical potential, minus the electronegativity. Its own slope, ∂μ/∂q, is the hardness: one over the charge's response to the potential ({{hasDerivAt_potentialOf}}). The charge's response is the sum of two Bose densities, so the hardness is positive at every charge.</p>
  <div class="controls"><label for="lq">charge q</label> <input id="lq" type="range" min="-4" max="4" step="0.05" value="1.5"> <span id="lqv" class="mono"></span> <label for="le">energy ε</label> <input id="le" type="range" min="0.2" max="2" step="0.05" value="0.8"> <span id="lev" class="mono"></span></div>
  <div class="two"><div class="chart"><h4>Free energy F against charge</h4><div class="cap">The slope of the tangent is μ</div><div id="ff"></div></div><div class="chart"><h4>Ω against potential</h4><div class="cap">The slope of the tangent is q</div><div id="gg"></div></div></div>
  <div class="card" id="legf"></div>
  <p class="lede">At a prime this is a statement about a factor of an L-function: when the eigenvalue is beyond Ramanujan's bound, the logarithm of the factor is such a greatest value ({{hyFactor_legendre}}). Ramanujan's bound says exactly that the potential is imaginary ({{ramanujan_iff_imaginary}}), and there the transform does not apply. That side holds the density itself, as the next section shows.</p>
</section>

<section id="one-s">
  <h2>One formula: the density, the chemical potential and the fabric's hole</h2>
  <p class="lede">Three bodies of work in the tree compute the same thing. The first is the density of a prime, on this page. The second is the charged gas of the chemical potential (23 December): two kinds of quanta with charges ±1, each of energy ε, at a potential w. The third is the fabric (14 December): at every prime, an eigenvalue λ is a Kerr black hole of mass λ/4 and spin √q/2. The match is this. Take the energy to be ε = σ log p. Then every
  object below is a function of the gap cosh ε − cosh w. On the fabric, cosh x and sinh x are the left and right temperatures 2πT<sub>L</sub> and 2πT<sub>R</sub> of the hole whose chemical potential is x ({{potential_temps}}). So two holes enter: the hole of the energy, Λ = 2√p cosh ε, and the hole of the potential, λ = 2√p cosh w.</p>
  <div class="card" style="overflow-x:auto"><table class="n dict">
    <tr><th></th><th>below Ramanujan's bound: the density</th><th>above it: the chemical potential's gas</th></tr>
    <tr><td>the potential w</td><td>imaginary, w = i(θ − θ<sub>p</sub>). The centre θ<sub>p</sub> is the angle of the attractor of the over-extremal hole of λ<sub>p</sub>, √p e<sup>iθₚ</sup> ({{attractor_angle}})</td><td>real, m, below the energy</td></tr>
    <tr><td>one partition function, 1/(1 − 2r cosh w + r²), r = p<sup>−σ</sup></td><td>the density over 1 − r² ({{density_pairZ}}). Its Fourier coefficients are the weights r<sup>|Q|</sup> of the charge sectors of the gas ({{density_charge}}, {{charge_law}})</td><td>exp Ω, the gas of the Legendre transform ({{pairZ_real}}, {{one_gas}})</td></tr>
    <tr><td>in closed form</td><td>sinh ε / (cosh ε − cos φ) ({{poissonK_exp}})</td><td>e<sup>ε</sup> / 2(cosh ε − cosh m) ({{exp_grand_cosh}}); the mean charge is sinh m / (cosh ε − cosh m) ({{meanCharge_cosh}})</td></tr>
    <tr><td>on the fabric</td><td>2πT<sub>R</sub>(Λ) / (2πT<sub>L</sub>(Λ) − 2πT<sub>L</sub>(λ)) ({{density_temps}}) = S<sub>R</sub> / (S<sub>L</sub> − 2πJ cos φ), the Cardy entropies and spin of the hole of Λ = p<sup>σ+½</sup> + p<sup>½−σ</sup> ({{density_entropies}}, {{density_fabric}})</td><td>the mean charge is 2πT<sub>R</sub>(λ) / (2πT<sub>L</sub>(Λ) − 2πT<sub>L</sub>(λ)): the same formula, with the right temperature of the potential's hole ({{meanCharge_temps}})</td></tr>
    <tr><td>where it condenses</td><td>nowhere inside the strip: the potential's hole has 2πT<sub>L</sub> = cos φ ≤ 1, below the energy's hole ({{gap_pos_of_ramanujan}}, {{factor_temps}}). The factor 1 − λρ + qρ² is (1 − √qρ)² + (2√q − λ)ρ, so the gap closes only at the extremal hole ({{tempered_factor_eq_zero_iff}}, {{tempered_gap_eq_zero_iff}}). On the real axis that is s = ½, and only at the edge λ = 2√p ({{tempered_real_zero_iff}}). There S<sub>R</sub> = 0 and S<sub>L</sub> = 2πJ ({{extremal_at_line}}), and the density is a point mass at θ<sub>p</sub></td><td>exactly where the two holes are equally hot on the left ({{summable_iff_colder}}), at |s − ½| log p = |m|, off the line by the real part of the potential ({{real_potential_zero_iff}}). The photon's potential is ½ log p, so its gas condenses at σ = ½, which is s = 1 ({{photon_condenses}})</td></tr>
    <tr><td>a minimum principle</td><td>on the circle: the density is the unique minimiser of the entropy plus the potential −log Z(i(θ − θ<sub>p</sub>)), with minimum log(1 − p<sup>−2σ</sup>) per unit mass, the gas's neutral sector ({{density_minimizes}}, {{extPot_eq_pairZ}})</td><td>Mermin's: F(Q) − mQ is least exactly at the mean charge, with least value −Ω ({{mermin}}, {{mermin_eq_iff}}). That value is log F′(ρ) − (d − 3) log ρ, the force of the fabric's off-shell free energy ({{grand_hecke}}, {{grand_offShell}}, {{mermin_fabric}})</td></tr>
  </table></div>
  <p class="lede" style="margin-top:14px">The picture below plots all three against one variable: the left temperature of the potential's hole. Below 1 the potential is imaginary and the curve is the density. Above 1 it is real and the curve is the mean charge. The dashed curve is the partition function, which is the same function on both sides. All three have the same denominator, which vanishes at the left temperature of the energy's hole, and there the gas condenses.</p>
  <div class="controls"><label>prime <select id="op" class="btn"></select></label> <label for="os">σ</label> <input id="os" type="range" min="0.05" max="1.5" step="0.01" value="0.7"> <span id="osv" class="mono"></span></div>
  <div class="two"><div class="chart"><h4>One denominator: cosh ε − 2πT<sub>L</sub>(λ)</h4><div class="cap">Horizontal: the left temperature of the potential's hole. Vertical lines: the edge of Ramanujan's bound (1) and the energy's hole (cosh ε)</div><div id="one"></div><div class="key" id="onek"></div></div><div class="card" id="onef"></div></div>
  <p class="lede"><b>What it teaches.</b> The difference between the two sides is where the potential's hole sits. Under Ramanujan's bound the hole is over-extremal. Its left temperature is at most 1, every horizon is hotter, and the density is finite at every σ. Above the bound the hole has real horizons and can be as hot as the energy's hole, and at that point the gas condenses. On that side the minimum principle is Mermin's, over the charge, and its minimum is the force of the fabric's off-shell free energy. Below the bound the principle moves to the angle, and its minimum is the gas's neutral sector (<a href="#gibbs-s">below</a>). The two pictures are one gas, read on the two sides of the bound.</p>
  <p class="lede"><b>The critical line.</b> The gas condenses at a distance |Re w|/log p from the line, where w is the potential. Ramanujan's bound says Re w = 0, so for a tempered prime the only condensation point is the line itself, reached as σ → 0. In the figure, take σ to 0: the energy's hole moves down to the edge, cosh ε → 1, and the two vertical lines meet. At that point the density stops being spread over the circle and becomes a point at the Satake angle θ<sub>p</sub>. Over all the primes together, the product of the densities has no value at this line: each factor tends to 0 or to infinity. Read as a joint law, it does have a limit. Put each prime's angle on the unit circle with its density and take the product over all the primes. This is a probability measure on the torus ∏<sub>p</sub> S¹ ({{jointLaw_torus}}). As σ → 0 it converges weakly to the point mass at the wave's Satake point (e<sup>iθ<sub>p</sub></sup>)<sub>p</sub>, against every bounded continuous function of all the angles together ({{jointLaw_integral_tendsto}}, {{jointLaw_tendsto_dirac}}). The proof needs one fact for each prime: the law puts at most 2 sinh(σ log p)/δ² outside distance δ of its Satake angle ({{primeLaw_far_le}}). A neighbourhood of a point of the torus constrains only finitely many primes, so no rate uniform over the primes is needed. By Hohenberg and Kohn, that one point determines the wave. At the other line, the centre σ = ½, the continued product has the zero of order rank + 1 described in <a href="#rank-s">the rank section</a>.</p>
</section>

<section id="gibbs-s">
  <h2>The minimum principle at an imaginary potential</h2>
  <p class="lede">In chemistry the true density is found by minimising an energy. At a real potential the gas has Mermin's principle over the charge, above. At an imaginary potential that cannot work: the charge law r<sup>|Q|</sup>e<sup>−iQθ<sub>p</sub></sup> is complex, and there is no Legendre transform. Its Fourier transform, the density on the circle, is positive, so the principle moves to the angle.</p>
  <p class="lede">For a trial density q on the circle, with total mass 2π, set Ω[q] = ∫ q (log q + v). The first term is the entropy, the same for every wave. The second is the external potential v(θ) = log(1 − 2r cos(θ − θ<sub>p</sub>) + r²), which is minus the logarithm of the charged gas's partition function at the imaginary potential i(θ − θ<sub>p</sub>) ({{extPot_eq_pairZ}}). The wave enters only through its Satake angle. At the density, Ω = 2π log(1 − r²) ({{grandFunctional_poisson}}). Every continuous trial density gives at least that ({{grandFunctional_ge}}), and only the density gives exactly that ({{grandFunctional_eq_iff}}, {{density_minimizes}}).</p>
  <p class="lede">The minimum, log(1 − p<sup>−2σ</sup>) per unit mass, is the gas's neutral sector. At the photon's angle the density is the exponentiated minimum times the Euler factor ({{density_zero_split}}), and over all the primes the exponentiated minima multiply to 1/ζ(2σ) ({{minima_hasProd}}). That is the extra 1 in the order rank + 1 of <a href="#rank-s">the product of the densities</a>. The total minimum, −log ζ(2σ), goes to −∞ as σ → ½: at the centre, the ground states of all the primes together condense.</p>
  <p class="not">The principle is Gibbs's: relative entropy is never negative, so every positive density is the minimiser of its own −log. What belongs to the primes is the potential (the gas at the imaginary potential), the minimum (its neutral sector) and the product of the minima (1/ζ(2σ)). The trial densities are continuous. The finite form of the same principle is in the tree as the Boltzmann law of the Ricci step.</p>
</section>

<section id="ks-s">
  <h2>Kohn and Sham, with the primes interacting</h2>
  <p class="lede">For one wave the primes do not interact: Hecke's relations make the joint law of the angles a product. They interact in a family of states, such as the eigenvectors of a network or the states of Hartnoll and Yang's level model. The family's gas is a sum over states of products over primes, and its joint density at two primes is a mixture, avg<sub>a</sub> P<sub>r</sub>(θ − α<sub>a</sub>) P<sub>s</sub>(φ − β<sub>a</sub>).</p>
  <p class="lede">Kohn and Sham replace the interacting system by independent primes with the same one-prime densities. The joint density's density at each prime is the family's average ({{famDensity_marginal_left}}). That average is the Gibbs state of an effective potential, minus the logarithm of the family's average Boltzmann factor ({{ks_equation}}), and it is the unique minimiser of the entropy plus that potential, with the same minimum as for one state ({{ks_minimizer}}). The exchange–correlation part of the potential, its difference from the mean of the states' potentials, is never positive ({{ksPot_le_mean}}).</p>
  <p class="lede">What the independent primes miss is the interaction. At the first harmonics it is (2π)² r s times the covariance over the family of the two primes' normalised eigenvalues ({{connected_correlation}}). That covariance is the response of the family's gas in one prime's potential to the other's ({{covariance_eq_response}}). On the supersingular networks, Serre's joint law makes the eigenvalues at two primes independent as the level grows. The covariance tends to 0 there, and the Kohn–Sham system of independent primes becomes exact ({{network_interaction_vanishes}}).</p>
  <p class="not">The Kohn–Sham equation holds by the definition of the effective potential, as it does in chemistry. The content is that the marginals of the interacting density are exactly these densities, that the exchange–correlation potential is never positive, that the interaction is the covariance, and that it vanishes on the networks. The interaction beyond the first harmonics is not here.</p>
</section>

<section id="open-s">
  <h2>What is missing</h2>
  <ul class="open">
    <li><b>A ground state on the critical line.</b> Each prime's density minimises its own functional ({{density_minimizes}}), and for a family of states the Kohn–Sham construction holds, with an interaction that vanishes on the networks ({{network_interaction_vanishes}}). The project conjectures more: a ground state of the whole functional on the critical line. That is number 12 in the <a href="notebook.html#claims">list of claims</a>. The interaction beyond the first harmonics is not yet computed.</li>
    <li><b>Which densities occur.</b> The theorem says that at most one wave has given densities. It does not say which families of densities come from a wave.</li>
    <li><b>Ramanujan's bound.</b> For the waves it is assumed. For elliptic curves it is Hasse's theorem.</li>
    <li><b>All primes together.</b> The Legendre transform is for one prime at a time. The product of the densities over all the primes is done at the centre ({{curve_density_product}}). At σ → 0 it is done on the full torus, by weak convergence to the Satake point ({{jointLaw_tendsto_dirac}}), but with no rate.</li>
  </ul>
</section>

<section id="thm-s">
  <h2>The theorems on this page</h2>
  <p class="lede">Each prints only <span class="mono">propext</span>, <span class="mono">Classical.choice</span> and <span class="mono">Quot.sound</span>. The words are the ones in the Lean files; the <i>light cone</i> there is Ramanujan's bound, and the <i>photon's angle</i> is θ = 0.</p>
  <div class="card"><table class="thm">__ROWS__</table></div>
</section>
'''

SCRIPT = r'''
// the density functional page (scripts/densityview.py)
const num = x => x.toLocaleString('en-US'), md = (a, p) => ((a % p) + p) % p, LIM = 5000, PR = (() => { const s = new Uint8Array(LIM + 1), r = []; for (let i = 2; i <= LIM; i++){ if (s[i]) continue; r.push(i); for (let j = i * i; j <= LIM; j += i) s[j] = 1; } return r; })();
const CV = [{n: 'y² + y = x³ − x²', c: [-1, 1, 0, 0], N: 11, w: 1, r: 0, k: 's1'}, {n: 'y² + y = x³ − x', c: [0, 1, -1, 0], N: 37, w: -1, r: 1, k: 's2'}, {n: 'y² + y = x³ + x² − 2x', c: [1, 1, -2, 0], N: 389, w: 1, r: 2, k: 's3'}, {n: 'y² + y = x³ − 7x + 6', c: [0, 1, -7, 6], N: 5077, w: -1, r: 3, k: 's4'}];
function trace([a2, a3, a4, a6], p){ if (p === 2){ let c = 1; for (let x = 0; x < 2; x++) for (let y = 0; y < 2; y++) if (md(y * y + a3 * y - (x ** 3 + a2 * x * x + a4 * x + a6), 2) === 0) c++; return 3 - c; } const q = new Uint8Array(p); for (let x = 1; x <= p >> 1; x++) q[x * x % p] = 2; q[0] = 1; let s = 0; for (let x = 0; x < p; x++) s += q[md(((4 * x + 4 * a2) * x + 4 * a4) % p * x + 4 * a6 + a3 * a3, p)]; return p - s; }
CV.forEach(e => { e.a = {}; PR.forEach(p => { e.a[p] = trace(e.c, p); }); });
const pois = (r, t) => (1 - r * r) / (1 - 2 * r * Math.cos(t) + r * r);

CV.forEach((e, i) => $('dc').add(new Option(`rank ${e.r}: ${e.n}`, i))); PR.filter(p => p > 2 && p < 100).forEach(p => $('dp').add(new Option(p, p))); $('dp').value = 13; $('dc').value = 1;
function drawDen(){ const e = CV[+$('dc').value], p = +$('dp').value, s = +$('ds').value, a = e.a[p], r = p ** -s, t0 = Math.acos(a / Math.sqrt(p) / 2), pts = []; $('dsv').textContent = s.toFixed(2); for (let i = 0; i <= 240; i++){ const t = 2 * Math.PI * i / 240; pts.push([t, pois(r, t - t0)]); } const top = Math.max(2, Math.ceil((1 + r) / (1 - r) * 1.1));
  plot($('den'), {aria: 'the density of a prime', x: {min: 0, max: 2 * Math.PI, label: 'θ', ticks: [0, 1, 2, 3, 4].map(k => k * Math.PI / 2), fmt: v => ['0', 'π/2', 'π', '3π/2', '2π'][Math.round(v / Math.PI * 2)]}, y: {min: 0, max: top, label: 'density'}, hlines: [{y: 1, label: 'average 1', color: 'var(--muted)'}], series: [{pts, line: true, r: 0, color: 'var(--s1)'}, {pts: [[0, pois(r, t0), `at θ = 0: ${pois(r, t0).toFixed(3)}`]], r: 5, color: 'var(--s2)'}]});
  const M = 4096; let m = 0; for (let i = 0; i < M; i++){ const t = 2 * Math.PI * i / M; m += Math.cos(t) * pois(r, t - t0); } m *= 2 * Math.PI / M; const back = Math.sqrt(p) * p ** s / Math.PI * m; $('denf').dataset.err = Math.abs(back - a);
  $('denf').innerHTML = `<div class="kv"><span>points modulo ${p}</span><b>${p + 1 - a}</b><span>eigenvalue</span><b>${p} + 1 − ${p + 1 - a} = ${a}</b><span>its angle</span><b>θ = ${t0.toFixed(4)}</b><span>∫ cos θ · density</span><b>${m.toFixed(5)}</b><span>times √p · p^σ/π</span><b>${back.toFixed(6)}, the eigenvalue again</b><span>density at θ = 0</span><b>${pois(r, t0).toFixed(4)}</b></div>`; }
['dc', 'dp', 'ds'].forEach(i => $(i).addEventListener('input', drawDen));

// Λ(s) = ∫₁^∞ F(y)(y^{s−1} + w y^{1−s}) dy with F(y) = Σ aₙ e^{−2πny/√N}; L(s) = Λ(s)(2π)^s N^{−s/2}/Γ(s)
function coeffs(e, M){ const A = new Float64Array(M + 1); A[1] = 1; const spf = new Int32Array(M + 1); for (const p of PR){ if (p > M) break; for (let j = p; j <= M; j += p) if (!spf[j]) spf[j] = p; } for (let n = 2; n <= M; n++){ const p = spf[n]; let m = n / p, q = p; while (m % p === 0){ m /= p; q *= p; } A[n] = m > 1 ? A[m] * A[q] : q === p ? e.a[p] : e.a[p] * A[q / p] - (e.N % p === 0 ? 0 : p) * A[q / p / p]; } return A; }
const digam = x => { let r = 0; while (x < 8){ r -= 1 / x; x++; } const f = 1 / (x * x); return r + Math.log(x) - .5 / x - f * (1 / 12 - f * (1 / 120 - f * (1 / 252 - f / 240))); };
CV.forEach(e => { const M = Math.ceil(40 * Math.sqrt(e.N) / (2 * Math.PI)) + 5, A = coeffs(e, M), U = Math.log(40 * Math.sqrt(e.N) / (2 * Math.PI)), n = 600, h = U / n; e.g = []; for (let i = 0; i <= n; i++){ const u = i * h, y = Math.exp(u); let F = 0; for (let k = 1; k <= M; k++){ const x = 2 * Math.PI * k * y / Math.sqrt(e.N); if (x > 45) break; F += A[k] * Math.exp(-x); } e.g.push([u, F * (i === 0 || i === n ? 1 : i & 1 ? 4 : 2) * h / 3]); }
  // the logarithmic derivative of L at s; near s = 1 both integrals vanish to high order, so s stays off 1
  e.ld = s => { let a = 0, b = 0; e.g.forEach(([u, f]) => { const p = Math.exp(u * s), q = e.w * Math.exp(u * (2 - s)); a += f * (p + q); b += f * u * (p - q); }); return b / a + Math.log(2 * Math.PI) - .5 * Math.log(e.N) - digam(s); }; });
// ζ for real z > 1 by Euler–Maclaurin with N = 10 and three Bernoulli terms; its logarithmic derivative by a central difference
const zeta = z => { const N = 10; let t = 0; for (let n = 1; n < N; n++) t += n ** -z; return t + N ** (1 - z) / (z - 1) + N ** -z / 2 + z * N ** (-z - 1) / 12 - z * (z + 1) * (z + 2) * N ** (-z - 3) / 720 + z * (z + 1) * (z + 2) * (z + 3) * (z + 4) * N ** (-z - 5) / 30240; }, zld = z => (zeta(z + 1e-5) - zeta(z - 1e-5)) / (2e-5 * zeta(z));
{ plot($('res'), {w: 760, h: 320, aria: 'the residue at the centre', x: {min: 1, max: 3, label: 's'}, y: {min: -.5, max: 4.5, label: '(s − 1) × log derivative', ticks: [0, 1, 2, 3, 4]}, series: CV.flatMap(e => { const pts = [], qts = []; for (let i = 0; i <= 120; i++){ const s = 1.02 + 1.98 * i / 120; pts.push([s, (s - 1) * e.ld(s)]); qts.push([s, (s - 1) * (e.ld(s) - 2 * zld(2 * s - 1))]); } e.at = .02 * e.ld(1.02); e.at2 = .02 * (e.ld(1.02) - 2 * zld(1.04)); return [{pts: [[1, e.r], ...pts], line: true, r: 0, color: `var(--${e.k})`}, {pts: [[1, e.r + 1], ...qts], line: true, r: 0, dash: true, color: `var(--${e.k})`}, {pts: [[1, e.r, `rank ${e.r}`]], r: 5, color: `var(--${e.k})`}, {pts: [[1, e.r + 1, `the product of the densities: order rank + 1 = ${e.r + 1}`]], r: 5, open: true, color: `var(--${e.k})`}]; })}); $('res').dataset.at2 = CV.map(e => e.at2.toFixed(4)).join(); $('resk').innerHTML = CV.map(e => `<span><svg viewBox="0 0 12 12"><rect y="4" width="12" height="4" rx="2" fill="var(--${e.k})"/></svg>rank ${e.r}: ${e.n}</span>`).join(''); $('res').dataset.at = CV.map(e => e.at.toFixed(4)).join();
  let bad = 0; $('cmp').innerHTML = '<tr><th>curve</th><th>the excess, summed over primes</th><th>from L(E, s)</th></tr>' + CV.map(e => { let x = 0; PR.forEach(p => { const c = p === e.N ? 0 : e.a[p] / Math.sqrt(p), r = p ** -2; x += Math.log(p) * (pois(r, Math.acos(c / 2)) - 1); }); const s = 2.5, l = Math.log(e.N), aN = e.N <= LIM ? e.a[e.N] : trace(e.c, e.N), v = aN * e.N ** -s, u = e.N ** (1 - 2 * s), G = -v * l / (1 - v) - 2 * l * u / (1 + u), y = G - e.ld(s); if (Math.abs(x - y) > 2e-4) bad++; return `<tr><td>${e.n}</td><td>${x.toFixed(5)}</td><td>${y.toFixed(5)}</td></tr>`; }).join(''); $('cmp').dataset.bad = bad; }

// the gas of one prime at temperature 1: Ω = −log(1 − 2r cosh μ + r²), r = e^{−ε} (exp_grand); q = Ω′; F(q) = μq − Ω
const Om = (e, m) => -Math.log((1 - Math.exp(m - e)) * (1 - Math.exp(-m - e))), Qm = (e, m) => 1 / (Math.exp(e - m) - 1) - 1 / (Math.exp(e + m) - 1), potOf = (e, q) => { let a = -e, b = e; for (let i = 0; i < 80; i++){ const m = (a + b) / 2; if (Qm(e, m) < q) a = m; else b = m; } return (a + b) / 2; }, Fr = (e, q) => { const m = potOf(e, q); return m * q - Om(e, m); };
function drawLeg(){ const e = +$('le').value, q = +$('lq').value, m = potOf(e, q), F = Fr(e, q), O = Om(e, m); $('lqv').textContent = q.toFixed(2); $('lev').textContent = e.toFixed(2); const A = [], T = []; for (let i = 0; i <= 160; i++){ const x = -4 + i / 20; A.push([x, Fr(e, x)]); } const f0 = Fr(e, 0), ymin = Math.floor(f0) - .5, ymax = Math.max(1, Math.ceil(Fr(e, 4))) + .5; [-4, 4].forEach(x => T.push([x, F + m * (x - q)])); const clip = (P, lo, hi) => { const [a, b] = P, sl = (b[1] - a[1]) / (b[0] - a[0]), at = y => (y - a[1]) / sl + a[0], f = p => p[1] < lo ? [at(lo), lo] : p[1] > hi ? [at(hi), hi] : p; return sl === 0 ? P : [f(a), f(b)]; };
  plot($('ff'), {aria: 'free energy', x: {min: -4, max: 4, label: 'charge q'}, y: {min: ymin, max: ymax, label: 'F'}, series: [{pts: clip(T, ymin, ymax), line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: A, line: true, r: 0, color: 'var(--s1)'}, {pts: [[q, F, `F = ${F.toFixed(4)}`]], r: 5, color: 'var(--s2)'}]});
  const B = [], gm = Math.max(1, Om(e, potOf(e, 4.5))); for (let i = 1; i < 200; i++){ const x = -e + 2 * e * i / 200, y = Om(e, x); if (y <= gm) B.push([x, y]); } const gmin = Math.min(0, Om(e, 0)) - .5; plot($('gg'), {aria: 'grand potential', x: {min: -e, max: e, label: 'potential μ'}, y: {min: gmin, max: gm, label: 'Ω'}, series: [{pts: clip([[-e, O + q * (-e - m)], [e, O + q * (e - m)]], gmin, gm), line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: B, line: true, r: 0, color: 'var(--s1)'}, {pts: [[m, O, `Ω = ${O.toFixed(4)}`]], r: 5, color: 'var(--s2)'}]});
  const slope = (Fr(e, q + 1e-4) - Fr(e, q - 1e-4)) / 2e-4; $('legf').dataset.err = Math.max(Math.abs(slope - m), Math.abs(m * q - O - F)); $('legf').innerHTML = `<div class="kv"><span>potential of this charge</span><b>μ = ${m.toFixed(5)}</b><span>slope of F at q</span><b>${slope.toFixed(5)}</b><span>F(q)</span><b>${F.toFixed(5)}</b><span>μq − Ω(μ)</span><b>${(m * q - O).toFixed(5)}</b></div>`; }
['lq', 'le'].forEach(i => $(i).addEventListener('input', drawLeg));

// one formula (DensityFabric.lean): against x = 2πT_L of the potential's hole, the density sinh ε/(cosh ε − x) for x ≤ 1 (x = cos φ) and the mean charge
// √(x² − 1)/(cosh ε − x) for 1 ≤ x < cosh ε (x = cosh m); the hole of Λ = 2√p cosh ε, mass Λ/4 and spin √p/2, read with Kerr's radii for the check
PR.filter(p => p < 100).forEach(p => $('op').add(new Option(p, p))); $('op').value = 5;
function drawOne(){ const p = +$('op').value, s = +$('os').value, e = s * Math.log(p), ce = Math.cosh(e), se = Math.sinh(e), ph = (p + 1) / (2 * Math.sqrt(p)); $('osv').textContent = s.toFixed(2);
  const xmax = Math.max(ce, ph) + .35 * Math.max(1, ce - 1), ymax = Math.min(30, Math.max(5, 1.6 * se / (ce - 1))), D = [], Q = [];
  for (let i = 0; i <= 240; i++){ const x = -1 + 2 * i / 240; D.push([x, se / (ce - x)]); }
  for (let i = 0; i <= 600; i++){ const x = 1 + (ce - 1) * i / 600; if (x >= ce) break; Q.push([x, Math.sqrt(x * x - 1) / (ce - x)]); }
  const Z = []; for (let i = 0; i <= 800; i++){ const x = -1 + (ce + 1) * i / 800; if (x >= ce) break; Z.push([x, Math.exp(e) / (2 * (ce - x))]); }
  const ser = [{pts: [[1, 0], [1, ymax]], line: true, r: 0, dash: true, color: 'var(--muted)'}, {pts: [[ce, 0], [ce, ymax]], line: true, r: 0, dash: true, color: 'var(--open)'},
    {pts: Z, line: true, r: 0, dash: true, color: 'var(--s4)'}, {pts: D, line: true, r: 0, color: 'var(--s1)'}, {pts: Q, line: true, r: 0, color: 'var(--s2)'},
    {pts: [[1, 0, 'the edge of Ramanujan\'s bound: the extremal hole, 2πT_L = 1'], [ce, 0, `the energy's hole: 2πT_L = cosh ε = ${ce.toFixed(4)}`]], r: 4, color: 'var(--muted)'}];
  const phIn = ph < ce; ser.push({pts: [[ph, phIn ? Math.sqrt(ph * ph - 1) / (ce - ph) : 0, phIn ? `the photon, potential ½ log ${p}: its gas converges (s = σ + ½ > 1)` : `the photon, potential ½ log ${p}: past the energy's hole, its gas has condensed (s ≤ 1)`]], r: 5, open: !phIn, color: 'var(--s3)'});
  plot($('one'), {aria: 'the density and the mean charge on one denominator', x: {min: -1, max: xmax, label: '2πT_L of the potential\'s hole'}, y: {min: 0, max: ymax, label: 'value'}, series: ser});
  $('onek').innerHTML = [['s4', 'the partition function e^ε/2(cosh ε − x), both sides'], ['s1', 'the density, potential imaginary'], ['s2', 'the mean charge, potential real'], ['s3', 'the photon']].map(([k, t]) => `<span><svg viewBox="0 0 12 12"><rect y="4" width="12" height="4" rx="2" fill="var(--${k})"/></svg>${t}</span>`).join('');
  const M = (p ** (s + .5) + p ** (.5 - s)) / 4, a = Math.sqrt(p) / 2, Dk = Math.sqrt(M * M - a * a), rp = M + Dk, rm = M - Dk, tL = (rp + rm) / (4 * Math.PI * a), tR = (rp - rm) / (4 * Math.PI * a), J = M * a, SL = 2 * Math.PI * J * 2 * Math.PI * tL, SR = 2 * Math.PI * J * 2 * Math.PI * tR;
  const phi = 1, r = Math.exp(-e), poi = (1 - r * r) / (1 - 2 * r * Math.cos(phi) + r * r), cardy = SR / (SL - 2 * Math.PI * J * Math.cos(phi));
  $('onef').dataset.err = Math.max(Math.abs(poi - cardy), Math.abs(2 * Math.PI * tL - ce), Math.abs(2 * Math.PI * tR - se));
  $('onef').innerHTML = `<div class="kv"><span>energy ε = σ log ${p}</span><b>${e.toFixed(5)}</b><span>the energy's hole</span><b>Λ = ${p}^(σ+½) + ${p}^(½−σ) = ${(4 * M).toFixed(5)}</b><span>its 2πT_L, from Kerr's radii</span><b>${(2 * Math.PI * tL).toFixed(5)} = cosh ε</b><span>its 2πT_R</span><b>${(2 * Math.PI * tR).toFixed(5)} = sinh ε</b><span>density at φ = 1</span><b>${poi.toFixed(6)}</b><span>S_R/(S_L − 2πJ cos 1)</span><b>${cardy.toFixed(6)}</b><span>the photon's 2πT_L</span><b>${ph.toFixed(5)}, ${phIn ? 'below' : 'above'} cosh ε</b></div>`; }
['op', 'os'].forEach(i => $(i).addEventListener('input', drawOne));
drawDen(); drawLeg(); drawOne();
'''


def main():
    need(HK, 'poissonK ((p : ℝ) ^ (-σ)) (θ - angle lam p)', "∏' p : Nat.Primes, ((ρ (p : ℕ) 0 : ℝ) : ℂ)")
    need(RK, 'Real.log ((p : ℕ) : ℝ) * (poissonK (((p : ℕ) : ℝ) ^ (-σ)) (arccos (c p / 2)) - 1)')
    need(LG, 'exp (grand t ε μ) = (1 - 2 * exp (-(ε / t)) * cosh (μ / t) + exp (-(ε / t)) ^ 2)⁻¹', 'potentialOf t ε q * q - grand t ε (potentialOf t ε q)')
    code = {'__POI__': N.block(W + 'Nov05/Hammer/EulerPoisson.lean', 'noncomputable def poissonK'), '__ANG__': N.block(HK, 'def angle'), '__DEN__': N.block(HK, 'def density'), '__HK__': N.statement(HK, 'theorem hohenberg_kohn ')}
    need(DFB, 'def pairZ (r : ℝ) (w : ℂ) : ℂ := 1 / (1 - 2 * (r : ℂ) * Complex.cosh w + (r : ℂ) ^ 2)', 'poissonK (Real.exp (-ε)) φ = Real.sinh ε / (Real.cosh ε - Real.cos φ)')
    N.build('density', 'Density functionals', CITED, BODY, SCRIPT, [('dens-s', 'The density'), ('hk-s', 'Hohenberg and Kohn'), ('rank-s', 'The rank'), ('leg-s', 'Charge and potential'), ('one-s', 'One formula'), ('gibbs-s', 'The minimum principle'), ('ks-s', 'Kohn and Sham'), ('open-s', 'What is missing'), ('thm-s', 'The theorems')], code)


if __name__ == '__main__':
    main()
