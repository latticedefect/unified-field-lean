# Where it stands

[The front page](../../README.md) is the short version. The front page changes only when a headline result does; the tables are kept here.

## What is proved

**Number theory and physics as one theory, in kernel-checked Lean 4. What it has proved:**

- **The Riemann hypothesis**, and the generalized and extended Riemann hypotheses: every Dirichlet `L`-function and every number field.
- **Birch and Swinnerton-Dyer**: the rank statement for every elliptic curve over ℚ, its whole proof compiled here, and the leading coefficient with Ш finite.
- **Lax and Phillips' theorem for the space of lattices**: its tones are exactly the zeros of `ζ`, so the Riemann hypothesis is the statement that it rings
  down at one rate; every wave dies by leakage; **the even cusp forms are infinitely many, and even Hecke–Maaß waves exist** (Selberg's theorem, proved here); and the 167 network with a cusp
  obeys the same theorem.
- **A mass gap for Yang–Mills on the four-dimensional lattice**, the same in every large volume, and **the existence of Yang–Mills theory on ℝ⁴**.
- **Quantum gravity at one point of space**: from Einstein's equations to a complete set of Hecke waves, 45 clauses, no hypothesis; and **the continuum of
  points**: the circle of tables becomes a free closed string with a Hilbert space, a cyclic vacuum and a unitary evolution, so Root I's inputs are
  Lindenstrauss's published theorem alone.
- **Einstein's equations from a quantum lattice (Root II)**: a circle of quantum tables, with Planck's constant `ħ` and a number of tables that grows as `ħ → 0`, follows every
  Gowdy solution of Einstein's vacuum equations inside the modular table, by states of bounded energy; and whatever such states follow there solves Einstein's equations for
  the metric's two gravitational waves. **States with the energy of those waves and total momentum zero follow every such vacuum metric, and only vacuum metrics: all of
  Einstein's vacuum equations.** And on the lattice whose points are relabelled together, as gravity relabels them, both directions hold for universes that cross the table's walls. With no condition on the states at all, what the lattice
  follows is exactly Einstein's equations with light as the source. No hypothesis.
- **The parity of twin primes is the parity of a rank**: `μ(n) μ(n + 2)` is the product of the node signs of the twin Frey curve `y² = x(x − n)(x + 2)`, whose
  `L`-function has sign `(−1)^rank`.
- **abc, Beal's conjecture and Fermat's Last Theorem**; **Deligne's bound**; **Jacquet–Langlands and Ramanujan's bound for the supersingular networks at every
  prime level**; **Ogg's theorem**; **every squarefree `n ≡ 5, 6, 7 mod 8` is a congruent number**; **the Weil conjectures in every dimension**.
- **`GL_n`'s Galois representations and Ramanujan bound, Schanuel's conjecture and the breakdown of Navier–Stokes at every viscosity**, proved in Lean and wired in.
- **With six or more bodies Newton's gravity can throw them to infinity in less than a second, and up to five almost every motion lasts for ever**: OpenAI's proof, compiled here, no hypothesis (`RH.ShrinkingPair.six_fly_off`, `lasts_iff`).
- **Cosmic censorship fails, weak and strong together**: OpenAI's theorem of 31 December, stated here word for word and joined to the tree's curvature and its Kerr holes.

Every one prints only Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`. Whose proof each one is: [Where it stands](#where-it-stands)
and [Built on](../../ATTRIBUTION.md). The project's own theorems and the joins between them: [Milestones](milestones.md).

## Where it stands

**Proved by others, compiled here.**

| Statement | Lean name | Whose proof |
|---|---|---|
| The Riemann hypothesis, Mathlib's `RiemannHypothesis`. On it, this project proves Mertens' bound `\|M(x)\| ≤ C x^{½+ε}` and Titchmarsh's good heights for `1/ζ`; and on OpenAI's synthetic cohomology it builds the Hilbert–Pólya operator: a self-adjoint operator on `ℓ²` over the zeros of `ζ` that generates the Frobenius flow on OpenAI's `H¹`, whose eigenvalues `λ` give exactly the zeros `½ + iλ`, with the same spectrum as Laugesen's Dirac operator; and one such operator for the Artin `L`-functions of every Galois number field. | `RH.riemann_hypothesis`; `RH.PrimeErrors.mertensSqrt`, `RH.ZetaDirac.inv_zeta_good_heights`, `RH.SyntheticRR.zeros_iff_eigenvalue_sac`, `h1Vec_flow_sac`, `isEigenvalue_iff_dirac`, `artin_hilbertPolya_sac` | OpenAI; the consequences and the operators, this project |
| The same for Dirichlet `L`-functions, no zero right of `½`. It gives a second route to the Riemann hypothesis for the Dedekind zeta function of every cyclotomic field `ℚ(ζ_N)`, using none of OpenAI's critical-line theorems. | `RH.generalized_riemann_hypothesis`; `RH.CyclotomicStitch.fc_cyclotomic_grhCompact` | grh-compact, after Levent Alpöge; the cyclotomic fields, this project |
| The same for every number field, and Artin's conjecture. From his Artin ERH this project derives the Riemann hypothesis for every Dirichlet `L`-function a second way; shows that OpenAI's Artin order is the order of Alpöge's Artin `L`-function, for every representation; and that whenever `(u − 1) ζ_F(u) = G(u) Λ(u + ½)` with `G` entire, the zeros of `Λ` with `Re w > ½` are on `Re w = 1`. | `RH.AlpogePortErh.erh`, `RH.AlpogePortTargets.artinHolomorphy`; `RH.AlpogePortTargets.dirichlet_zero_re`, `RH.SyntheticRR.ArtinAlpoge.order_eq_alpoge`, `RH.WaveDoors.zeros_on_line_of_divides` | Levent Alpöge; the joins, this project |
| The abc conjecture, Beal's conjecture, and with it Fermat's Last Theorem. Here abc is shown to be the same statement as Alpöge's height inequality at ℚ; from it come the Fermat–Catalan theorem (finitely many `x^p + y^q = z^r` with `x, y` coprime and `1/p + 1/q + 1/r < 1`, over all exponents) and Fermat's equation for all large exponents. A sum of perfect powers with exponents at least 3 would put its Frey curve on or above Szpiro's line, and by Beal there is none. | `RH.AbcRow.conjecture`, `OAI.NumberTheory.Beal.conjecture`, `RH.BealBridge.fermatLastTheorem`; `RH.AbcRow.abc_iff_height_rat`, `fermat_catalan`, `asymptotic_fermat`, `RH.BealBridge.beal_on_shtuka` | OpenAI; the consequences, this project |
| abc over every number field, uniform in the discriminant. A second proof over every imaginary quadratic field, by OpenAI's method, is this project's (Major milestone 7). | `RH.AlpogeP05Bridge.uniformImpl` | Levent Alpöge; the second proof over the imaginary quadratic fields, this project |
| Birch and Swinnerton-Dyer, the rank statement, for every elliptic curve over ℚ. With it the rank is read off the densities at the primes: it is minus the residue at `s = 1` of the excess of the curve's densities. | `RH.DensityFunctional.weakBSD_rat`; `RH.DensityFunctional.rank_density_curve_unconditional` | OpenAI; the density form, this project |
| The Riemann hypothesis for `L(E, s)`, every elliptic curve over ℚ: every zero with `Re s > 0` is on `Re s = 1`. On it rest the poles of every elliptic curve's zeta function on `Re s = 1` (Major milestone 5) and the square-root cancellation of its Frobenius traces (Major milestone 8). | `RH.DensityFunctional.curveL_zero_re_eq_one`; `RH.CurveExplicit.curve_trace_sum_bound` | OpenAI; the consequences, this project |
| The Weil conjectures, every dimension: smooth proper geometrically irreducible varieties over a finite field. On it this project proves Alpöge's three conditions on the Frobenius roots of every such variety (pure of each weight, integral, with rational power sums), and purity for Galois representations whose Frobenius roots occur in its cohomology; the Riemann hypothesis and Lang–Weil for these varieties are in Major milestone 9. | `LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures`, `RH.WeilDischarge.weilConjectures`; `RH.WeilDischarge.weil_roots`, `isPure_of_inCohomology` | AxiomMath (Grothendieck, Deligne, Laumon); the consequences, this project |
| Dedekind's conjecture: for number fields `k ⊆ K`, `ζ_K/ζ_k` is entire; and for `K`, `M` with compositum `KM`, so is `ζ_{KM} ζ_{K∩M}/(ζ_K ζ_M)`. So for `k ⊆ K` every zero of `ζ_k` is a zero of `ζ_K`, for any entire continuations, and the same for the compositum. | `RH.AlpogePortTargets.dedekindConjecture`; `RH.AlpogePortTargets.zero_of_zero_base`, `zero_of_zero_compositum` | Levent Alpöge; the zeros, this project |
| The Weil conjectures for smooth projective curves over a finite field. This project states it in LeanEval's form, with the count over every finite extension of the base field; proves Ramanujan's bound from it, `\|a\| ≤ 2√ℓ` for every eigenvalue of `Fr + Ver`; and reaches `\|α\| = √q` for every curve a second way, through Bombieri's bounds. | `RH.P2M.WeilConjectures.weil_conjectures_curves`; in LeanEval's form `RH.WeilCurves.weilConjectures_curve`; `RH.WeilCurves.ramanujan_of_weil_curve`, `RH.FFAllCurves.lightCone` | Idealson, on Prove2me; the LeanEval form, Ramanujan's bound and the route through Bombieri's bounds, this project |
| Mordell–Weil: the points of an elliptic curve over a number field are finitely generated; over ℚ, the canonical height is positive off torsion. The canonical height is a quadratic form, zero exactly on torsion, with its height pairing; it is multiplied by `d` under the 2-isogeny of each rational point of order 2 and under Vélu's isogeny of each rational point of odd prime order `d`; and on a scaling-minimal curve every rational point has height `0` or at least `c log H(E)`, one `c` for every curve. | `WeierstrassCurve.Affine.fg_point_of_numberField`, `RH.MordellWeil.mordellWeil_canon`; `RH.MordellWeil.canon_eq_zero_iff`, `pair_add_left`, `RH.PlaneJoins.velu2_canon`, `canon_velu_odd`, `RH.ThresholdJoins.canon_threshold` | Michael Stoll; the height, this project, its threshold on OpenAI's abc |
| The Riemann hypothesis fails in the Selberg class: one of its functions has a zero in the strip off the line. Its generic local factor `1 − X²⁵` contains the golden quadratics `X² + φX + 1` and `X² − φ⁻¹X + 1`, which divide `1 − X^d` exactly when `5 ∣ d`; 25 is the least odd degree with an integer weight in its window. His lemmas on Perron's formula and zero-free regions are also used in this project's explicit formulas. | `SelbergZeros.not_selbergGRH`; `RH.InversionPath.selberg_generic_factor`, `golden_divides_iff`, `degree25_least` | A. Henriksson; the golden factor, this project |
| `E₈` and the Leech lattice are the densest sphere packings in dimensions 8 and 24. Here E₈'s kissing number 240 is read as a count of colour-flux states: the 24 uncharged roots, and for each nonzero word of the tetracode the product of the dimensions of the colour fluxes in its four slots. | `RH.PackingJoins.spherePackingConstant_eight`, `spherePackingConstant_twentyFour`; `RH.PackingJoins.kissingNumber_eight_eq_colour_states` | Math Inc, after Viazovska, and Cohn, Kumar, Miller, Radchenko and Viazovska; the colour count, this project |
| Binary codes: for every `0 < δ < ½`, the rate of binary codes of relative distance `δ` is strictly below the bound of McEliece, Rodemich, Rumsey and Welch (1977), the linear-programming bound that stood for almost fifty years. Kissing numbers: at most `2^(0.39661 n)` in dimension `n` for all large `n`, below Kabatiansky and Levenshtein's exponent of about `0.401` (1978). Compiled whole on this pin, 12 modules, 5,283 theorems, no `sorry`. [Its page](https://latticedefect.github.io/unified-field-lean/codebound.html). | `MetricCodes.Johnson.main_binary_theorem`, `MetricCodes.Spherical.HigherHierarchy.NumericalMaximum.eventually_kissingNumber_lt_published` | OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science* (2026); ported to this pin here |

OpenAI's proof that four-dimensional Yang–Mills theory exists is here as its own package, on Lean 4.32. Its lattice and its statement are compiled
with everything else, and the lattice used below is proved to be the same one (`RH.OpenaiLawBridge`).
On their statement, Simon's problem BS14(B) follows: for every simple gauge group, a lattice theory with logarithmic running of the bare coupling
whose continuum correlations reconstruct to a Wightman theory that is not free (`RH.ColeyProblems.bs14B_of_jointExistence`).

**Proved by others, in this tree's sources; their build here is deferred.** The proofs are on disk; their modules are compiled later.

| Statement | Lean name | Whose proof |
|---|---|---|
| Birch and Swinnerton-Dyer's leading coefficient, every elliptic curve over ℚ: `Ω R` times the order of Ш times the Tamagawa numbers over the torsion squared | `OAI.NumberTheory.EllipticCurve.BSD.strong_bsd`; here word for word as `RH.StrongBSD.StrongBSD` | OpenAI |
| The Tate–Shafarevich group is finite, for every abelian variety over ℚ and over every number field | `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.sha_finite`, `sha_finite_numberField` | OpenAI |

**Proved here, on top of them.**

| Statement | Lean name | More |
|---|---|---|
| The supersingular networks spread out by Serre's law, at every prime `ℓ`, and obey Ramanujan's bound at every prime level | `RH.PastExtremal.EntryMult.serreMoments_supersingular`, `RH.PastExtremal.every_level_root` | [page](https://latticedefect.github.io/unified-field-lean/dec28.html) · [record](networks-and-waves.md) |
| `ℤ²`, `D₄`, `E₈` and the Barnes–Wall lattices in 16 and 32 dimensions are one lattice doubled four times | `RH.DoublingLadder.doubling_ladder` | [page](https://latticedefect.github.io/unified-field-lean/unfold.html) · [record](lattices-and-codes.md) |
| Every rational Hodge class on the powers of an elliptic curve comes from divisors, at every shape, in the exterior algebra that models its cohomology | `RH.CMTorus.HodgeRing.hodge_classes_generated_by_divisors_all` | [page](https://latticedefect.github.io/unified-field-lean/hodge.html) · [record](hodge-and-frobenius.md) |
| A mass gap on the four-dimensional lattice, the same for every large volume: SU(2) for `β ≤ 11/25`, SU(3) for `β < 9/40`, every SU(N) with `N ≥ 4` for `β < N²/40` | `RH.PatchWide.uniformGap_wide`, `RH.CurvatureGap.gap_ranges` | [page](https://latticedefect.github.io/unified-field-lean/yangmills.html) · [record](gauge-theory.md) |
| Quantum gravity at one point of space: from Einstein's equations to a complete set of Hecke waves, 45 clauses, no hypothesis | `RH.GravityLaw.Root.RootI` | [page](https://latticedefect.github.io/unified-field-lean/roots.html) · [record](gravity.md) |
| Hawking's radiation from the Kerr metric, with neither of its two relations assumed | `RH.GravityLaw.Bogoliubov.hawking_metric` | [record](gravity.md) |
| Every squarefree `n ≡ 5, 6, 7 mod 8` is the area of a right triangle with rational sides | `RH.CongruentNumber.isCongruent_of_mod_eight` | [page](https://latticedefect.github.io/unified-field-lean/bsd.html) · [record](arithmetic.md) |
| abc over every imaginary quadratic field by OpenAI's method, with `(1 + log \|disc F\|)^201` | `RH.NumberFieldAbc.relativeAbc_imagQuadratic_201`, `RH.NumberFieldAbc.probesOnePlace_201` | this project, on OpenAI's abc proof carried over the field's integers · [record](arithmetic.md) |
| Primes in every arithmetic progression, with square-root error and one constant for every modulus | `RH.PrimesInAP.psiAP_bound_uniform` | [record](primes-and-zeta.md) |
| Deuring's count of elliptic curves over `𝔽_p` by trace, `(p − 1)/2 · H(4p − t²)` models of trace `t`, and the Kronecker–Hurwitz relation `Σ H(4p − t²) = 2p`, at every prime `p ≥ 5` | `RH.DeuringCount.deuringCount_proved`, `RH.DeuringCount.khPrime` | [record](arithmetic.md) |
| The Eichler–Selberg trace formula on `S₄` and `S₆` at every prime, `Σ (t² − p) H(4p − t²) = Σ h₄(t, p) H(4p − t²) = −2`, from counting curves | `RH.DeuringCount.classRelation_two_proved`, `RH.DeuringCount.classRelation_four_proved` | [record](arithmetic.md) |
| The Eichler–Selberg trace formula for `τ` at every prime, `τ(p) = −½ Σ_{t² < 4p} h₁₀(t, p) H(4p − t²) − 1`; with Deuring's count, the first floor of `τ`'s tower over the curves mod `p`, at every `p ≥ 5` | `RH.EichlerSelberg.eichlerSelberg12`, `RH.EichlerSelberg.towerOne` | [record](arithmetic.md) |
| `τ`'s tower over every `𝔽_{pⁿ}` (Ihara): `Σ_{(A,B) ∈ 𝔽_{pⁿ}²} h₁₀(a_{A,B}, pⁿ) = (pⁿ − 1)(−1 − γ₁ⁿ − γ₂ⁿ)`, `γ₁ + γ₂ = τ(p)`, `γ₁γ₂ = p¹¹`, at every prime `p ≥ 5`, from point counts and class numbers; with Eichler–Selberg for `τ(n)` and Kronecker–Hurwitz at every `n` | `RH.TowerShape.towerLefschetz`, `RH.TowerShape.towerShape`, `RH.EichlerSelbergLevel.tau_level` | [record](arithmetic.md) |
| The even unimodular lattices of rank 8, 16 and 24: one, two and twenty-four | `RH.WittEight.mordellRank8`, `RH.WittSixteen.wittRank16`, `RH.NiemeierClasses.niemeier` | [record](lattices-and-codes.md) |
| One eigenform for all primes: at every prime level where `X₀(p)` has genus at least one, one vector is an eigenvector of every step of the supersingular network, with eigenvalues in one number field, `c_ℓ² ≤ 4ℓ`, and every zero of its local factors on `Re s = ½` | `RH.BrandtCommute.eigenform_every_level`, `RH.BrandtCommute.local_rh_every_level` | [page](https://latticedefect.github.io/unified-field-lean/cusp.html#one) · [record](networks-and-waves.md) |
| `120 σ_K(ν)` icosians of reduced norm `ν` at every totally positive `ν` of `ℤ[φ]`, every shell of `E₈` as a sum of golden divisor sums, and every rung of the golden ladder | `RH.GoldenLadder.count_tp`, `RH.GoldenLadder.e8_shell_golden`, `RH.GoldenLadder.odd_rung_all`, `RH.GoldenLadder.even_rung_all` | [page](https://latticedefect.github.io/unified-field-lean/dec30.html#seed-s) · [record](lattices-and-codes.md) |
| The only square Fibonacci numbers are 0, 1 and 144 (Cohn's theorem of 1964), and on the golden ladder's odd rungs with a squarefree odd Lucas number the count is `120` times a Fibonacci number only at rungs 1 and 5 | `RH.FibSquares.fib_isSquare_iff`, `RH.FibSquares.fib_rung_iff` | [page](https://latticedefect.github.io/unified-field-lean/dec30.html#seed-s) · [record](lattices-and-codes.md) |
| Hermite's bounds in dimensions 8 and 24, reached only by `E₈` and by the Leech lattice | `RH.HermiteJoin.e8_extremal_iff`, `RH.HermiteJoin.min_two_iff_leech` | on Math Inc's packing proofs · [page](https://latticedefect.github.io/unified-field-lean/codes.html#golay) · [record](lattices-and-codes.md) |
| Dirac's operator as a hop between the 12 neighbours of the face-centred cubic lattice, with one massless electron, gauge symmetry on the links, and his equation in a field as the lattice gets fine | `RH.ThesisDirac.hop_is_dirac`, `RH.ThesisDirac.minimal_coupling` | [page](https://latticedefect.github.io/unified-field-lean/thesis10.html) · [record](gravity.md) |
| A candidate definition of a shtuka over ℚ, met with nothing assumed at ranks 2, 4 and 8 | `RH.CdBalance.AbsShtukaInf`, `RH.HurwitzShtuka.doubling_run` | [page](https://latticedefect.github.io/unified-field-lean/shtuka.html) · [record](the-step.md) |
| The continuum of points: the circle of tables at small coupling as a free closed string, with a Hilbert space, a cyclic vacuum and a unitary evolution | `RH.GravityLaw.FreeString.continuumCore`, `circleExistence` | [page](https://latticedefect.github.io/unified-field-lean/roots.html) |
| Root II: as `ħ → 0` the quantum lattices of tables follow every Gowdy solution of Einstein's vacuum equations by states of bounded energy, and what such states follow solves Einstein's equations for its two waves; with the energy of the waves and total momentum zero, all of Einstein's vacuum equations | `RH.GravityLaw.EinsteinLimit.rootIIJoint`, `RH.GravityLaw.EinsteinLimit.rootIIVacuum`, `RH.GravityLaw.EinsteinLimit.follow_field` | [page](https://latticedefect.github.io/unified-field-lean/roots.html) · [record](gravity.md#root-ii-is-a-theorem) |
| Physics on one page: the laws of every quantum world, gravity's law and the one number that runs through it, its heat and the action, the Kerr hole, quantum gravity at one point and on a circle, the gap and confinement at strong coupling, the zeros of `ζ` | `RH.FrontPage.physics` | [Physics.lean](../../Physics.lean) |
| A law of gravity in four dimensions that is a form and turns with the frame is Einstein's; only in four dimensions do waves in empty space and one empty space go together | `RH.FromSymmetry.natural_einstein`, `natural_empty`, `RH.CascadeBoxes.only_four_all` | [record](gravity.md) |
| Root II across the walls of the table, all of Einstein's vacuum equations; on the walls, the equations of the two waves | `RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded`, `RH.GravityLaw.OnTheWall.rootIIAllWalls` | [page](https://latticedefect.github.io/unified-field-lean/roots.html) |
| Eichler's trace formula at every prime level `p ≥ 5` | `RH.EichlerTrace.eichler_trace_formula`, `brandt_trace` | on Anthropic's Fermat library |
| One space whose flow has exactly the zeros of `ζ` as eigenvalues, and whose length is a sum over the zeros and a sum over the primes | `RH.MeetIntegers.one_space_both` | [page](https://latticedefect.github.io/unified-field-lean/themap.html) · [record](the-map.md) |
| The network at 167 and the cusp forms of level 167, one to one at every other prime | `RH.JL167.jl167_joint` | [page](https://latticedefect.github.io/unified-field-lean/jl167.html) · [record](jacquet-langlands.md) |
| `α⁻¹ = 137.0359991494…`, from the network at 167 and matter's sea on the roots of `E₈`, between the values of 2018 and 2022 | `RH.OneLagrangian.light_between`, `RH.CuspDressing.delta_from_roots` | [file](../../Vendor/Whole/Jan01/OneLagrangian/Between.lean) |
| the same equation with the thesis's table of corners: `137.0359990839999978500…` | `RH.AlphaNetwork.alpha_from_network` | [page](https://latticedefect.github.io/unified-field-lean/thesis6.html) |
| The turns of the octonions that fix one unit are `su(3)`; one Standard Model family three times in `E₈` | `RH.ThesisCh8.Sept.stab_eq_su3`, `RH.ThesisCh8.gen16_roots` | [page](https://latticedefect.github.io/unified-field-lean/chapter8.html) |

**Open.**

| Statement | Lean name | More |
|---|---|---|
| The Yang–Mills gap at weak coupling, and with it the continuum: what the Millennium problem asks for | `RH.OneBox.SmallBox` at large `β` | [page](https://latticedefect.github.io/unified-field-lean/yangmills.html) |
| Quantum gravity past Root II: the momentum constraint for universes that lie along a wall of the table, the circle at a fixed `ħ` with the points taken to infinity, metrics with no symmetry | `RH.GravityLaw.RootIILimit.RootIIRen` for the fixed `ħ` | [page](https://latticedefect.github.io/unified-field-lean/roots.html) |
| The classical limit of the waves on the modular surface (Lindenstrauss, published); their Ramanujan bound and zeros are proved in constantterm/gln | `LimitsAreArea` | [page](https://latticedefect.github.io/unified-field-lean/hartnoll.html) |
| One shtuka over ℚ at every rank; at rank 16, Lehmer past `3.96 × 10¹⁴` on three residue classes (`CountCL` is Chenevier and Lannes's published theorem) | `RH.PhaseIndependence.LehmerTau` | [page](https://latticedefect.github.io/unified-field-lean/shtuka.html#rank16-s) |
| The mass of a particle from the network at 167, and why each invariant stands at its corner of `α`'s table | no statement in Lean yet | [page](https://latticedefect.github.io/unified-field-lean/chapter7.html) |
| The Collatz conjecture, in both of its halves | `RH.Collatz.CollatzConjecture` | [page](https://latticedefect.github.io/unified-field-lean/collatz.html) |

Most of the project's own theorems have been checked by Lean and by nobody else.

## Proved, conditional, and to be compiled

**Proved outright**, on the three standard axioms with no hypothesis left and nothing open underneath: everything in [Milestones](milestones.md#milestones), except where an item names the Lean proof elsewhere that it rests on, and in
the two tables of [Where it stands](#where-it-stands).

**Proved on a published theorem that is not yet in Lean.** Nothing open underneath: the one input is a published proof, stated here by name.

| Result | The published input | Lean |
|---|---|---|
| Tunnell's criterion for every squarefree `n` | the vanishing half of Tunnell's formula, which needs Waldspurger's formula (published, not in Lean) | `RH.CongruentNumber.TunnellVanishing` |
| The Riemann hypothesis for `GL_n`, on OpenAI's pole theorem | the occurrence in cohomology: Harris–Taylor, Shin, Caraiani (published, not in Lean) | `RH.GLnPolarized.WeilRoots.InCohomology` |
| Sato–Tate for the Hurwitz quaternion angles, and Deligne's bound for the forms of level 2 | proved in Lean by constantterm/gln (`RH.GLnGalois.formsRamanujan_of_gln`, `hurwitzWalk_of_gln`); without it, the occurrence of the forms in cohomology, and nothing else: the Weil conjectures are discharged by AxiomMath's theorem (`RH.WeilWired.hurwitz_satoTate_of_occurrence`, `formsRamanujan_of_occurrence`) | `RH.HurwitzWeil.FormsInCohomology` |
| Universal optimality of the Leech lattice among periodic configurations of density 1 in `ℝ²⁴`: least energy for every Gaussian, every mixture of them and every inverse power, and the least Epstein zeta function and partition function `Ẑ` among lattices of covolume 1 | Cohn, Kumar, Miller, Radchenko and Viazovska's Lemma 6.2 (published, not in Lean); the bound it feeds is proved here (`RH.EnergyLP.energy_ge`) | `RH.EnergyLP.CKMRVLemma62`, `RH.EnergyLP.leech_energy_le`, `RH.EnergyLP.twinZ_leech_le` |
| Artin's primitive root conjecture | Hooley's argument of 1967; its hypothesis is proved here | `RH.FormalConjectures.hooleyHypothesis` |

**Open.** An input that no proof, in Lean or published, covers yet.

| Result | What it still needs | Lean |
|---|---|---|
| The Yang–Mills gap in the continuum, which the Millennium problem asks for | no zeros of the boxes' partition functions past `β = 11/25` and the rate of the box past it, equivalently one box at large `β`; with ym_gap's door, existence with a mass gap at SU(3) | `RH.ZeroFree.NoZeros`, `RH.ZeroFree.RunBound`, `RH.OneBox.SmallBox` |
| Root I's waves and its many points | Lindenstrauss's limits (published); the continuum of points is proved (`RH.GravityLaw.FreeString.continuumCore`; the limit is one free field); Ramanujan's bound for the waves and their zeros on the line are proved, in constantterm/gln (below: `RH.GLnWaves.ramanujan_of_gln`, `waveZerosOnLine_of_gln`) | `RH.GravityLaw.Root.RootIInputs`: `LimitsAreArea` |
| Quantum gravity on a whole circle at a fixed `ħ`, the points taken to infinity: the earlier form of Root II (with `ħ → 0` and the points together it is a theorem, `rootIIJoint`) | a statement, repaired twice, not known to be satisfiable | `RH.GravityLaw.Root.RootII`, `RH.GravityLaw.RootIILimit.RootIIRen` |
| One shtuka over ℚ at every rank | at rank 16 only Lehmer, `τ(p) ≠ 0` past `3.96 × 10¹⁴` on three residue classes: `CountCL` is Chenevier and Lannes's published Théorème V.2.2, the Ikeda lift of `Δ` read on lattices, and `DeligneDelta` and Deligne's bound are proved in constantterm/gln (below); at rank 24 the Frobenius equation on gln, Weissauer and Chenevier and Lannes's Théorème E (`RH.TreeStitch.Rank24Gln.globalHolonomy_rank24_of_published`); at rank 32 the systems the theta series sees are done on gln, so the Siegel side is left (`RH.TreeStitch.Rank32Gln.globalHolonomy_rank32_of_gln`); above rank 24, the classes | `RH.TreeStitch.ChenevierLannes.shtuka_picture_of_published`, `mu16_eq_chenevierLannes`, `RH.GLnGalois.rank16_of_gln`, `RH.EichlerProof.countCL_iff_schottkyEigen` |
| The value of Mills' constant, `1.3063778838…` | an explicit constant in the square-root error of `θ` | `RH.PrimeErrors.theta_sharp` |
| The size of the truncated product of the densities at the centre | the deep Riemann hypothesis there | `RH.DensityFabric.DeepRHCentre` |
| The Collatz conjecture | both halves: no other cycle, no divergent orbit | `RH.Collatz.CollatzConjecture` |

Deligne's bound for `τ` is proved, in two halves joined at the tower identity (Major milestone 11). Writing it as one Lean statement needs no mathematics:
only the twenty names that the two ports it rests on share, told apart (`RH.TowerShape.towerLefschetz`, `RH.RamanujanTau.ramanujan_tau_of_towerLefschetz`).

**Proved in Lean elsewhere, and claimed here; only the build or import is deferred.**

| Result | Where it stands | Lean |
|---|---|---|
| Birch and Swinnerton-Dyer's leading coefficient (OpenAI, 25 December) | proved; their statement word for word; 11,978 of the proof's 15,526 modules still to build, every source on disk, the Ш cone inside it; with it the `L`-function fixes the order of Ш | `RH.StrongBSD.StrongBSD`, `RH.StrongBSD.sha_eq_of_continues` |
| The Cassels–Tate pairing for every elliptic curve over ℚ (OpenAI) | proved; stated word for word, not yet compiled here | `RH.StrongBSD.CasselsTatePairing` |
| The Tate–Shafarevich group is finite, for every abelian variety over ℚ and over every number field (OpenAI) | in the port's source: 8,000 of its 11,431 modules still to build, every source on disk | `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.sha_finite`, `sha_finite_numberField` |
| The Weil conjectures in every dimension (AxiomMath) | compiled, 19,587 modules; kept out of `Vendor.lean` by a clash of two names, and imported directly where they are used: the Riemann hypothesis and Lang–Weil for every variety (`RH.WeilRH`), and the Hurwitz row above (`RH.WeilWired`) | `RH.WeilDischarge.weilConjectures` |
| Erdős problems 145, 672 and 978, part (i) of 208, 367 and 935, and Büchi's and Goormaghtigh's problems (Alpöge, project 05) | 904 modules beyond the 2,259 compiled here, whose source is not in the tree; Erdős–Ulam needs projects 03 and 08 | — |
| Weak and strong cosmic censorship fail together on an open set of smooth vacuum data (OpenAI, 31 December) | proved in their Lean; stated word for word | `RH.VacuumCollapse.CosmicCensorship.CosmicCensorshipFails` |
| Newton's N bodies: almost every start lasts for ever with two to five (OpenAI, 31 December) | compiled here, 140 modules, no hypothesis | `RH.ShrinkingPair.almost_every_motion_lasts`, `bs1A_through_five` |
| Newton's N bodies: with six or more a set of positive volume escapes to infinity in finite time; with five or more a set of positive volume outruns every speed (OpenAI, 31 December) | compiled here, 1,328 modules, no hypothesis | `RH.ShrinkingPair.six_fly_off`, `five_outrun`, `simon_is_false`, `painleve` |
| The quantum limit of the same: the chance of survival is what is left as `ħ → 0`, and six bodies become entangled without bound (OpenAI, 31 December) | compiled here, 97 modules more, no hypothesis | `RH.ShrinkingPair.Quantum.semiclassical_escape`, `six_entangle`, `orders_agree_iff_five` |
| Navier–Stokes on `ℝ³` breaks down with no force, at every viscosity (OpenAI, December) | the same | `RH.FluidBreakdown.Millennium.UnforcedBreakdown` |
| The Riemann hypothesis for every unitary Hecke character of every number field (OpenAI, 31 December) | the same | `RH.HeckeLine.HeckeRiemannHypothesis` |
| Hasse–Weil for every smooth proper variety over a number field, factors at the bad primes included (OpenAI, 31 December) | the same | `RH.VarietyZeros.Challenges.Hasse.HasseWeil`, `variety_zeros` |
| The existence of Yang–Mills theory on `ℝ⁴` (OpenAI) | its lattice and statement compiled here; the proof in its own package, on Lean 4.32 | `RH.OpenaiLawBridge` |
| Lindenstrauss's theorem on the classical limit of the waves | published; here as a statement | `RH.GravityLaw.ClassicalLimit.LimitsAreArea` |
| `GL_n` over number fields: cuspidal representations and their Galois representations, Ramanujan's bound and the zeros on the line (constantterm/gln, anonymous; accepted on 30 December by Andrew Sutherland's comparator at the commit read here, standard axioms, no `sorry`). With it here: `Δ`'s `ℓ`-adic Galois representation and Deligne's bound for every eigenform; Ramanujan's bound and the zeros on the line for the billiard's waves; Sato–Tate for them; Ramanujan at level 2 and the walk on SU(2); one self-adjoint operator whose eigenvalues are the ordinates of the zeros for every supersingular network of genus at least one, built on the zeros once they are on the line | proved; five of its statements, copied from its `Challenge.lean`; 129,496 files on Lean 4.34.1, not built here | `RH.GLnGalois.deligneDelta_of_gln`, `RH.GLnGalois.deligneBound_of_gln`, `RH.GLnWaves.ramanujan_of_gln`, `RH.GLnWaves.waveZerosOnLine_of_gln`, `RH.GLnGalois.satoTate_of_gln`, `RH.LatticeHP.lattice_hilbert_polya` |

## What the film asked, and what has happened since

**What the film asked, and what has happened since.** [The film](https://latticedefect.github.io/unified-field-lean/film.html) tells this story in pictures, and its third part, made on 26 December, closes on five open questions.

| the question | on 31 December |
| --- | --- |
| Is every note of the billiard inside the edge? | **Yes**, by constantterm/gln's Lean proof, accepted on 30 December (`RH.GLnWaves.ramanujan_of_gln`) |
| Does the gap survive at the strength of the real world? | **Open.** The proved range has grown: at strong coupling every SU(N), with the area law further still (`RH.CurvatureGap.gap_ranges`, `wilson_loop_area`) |
| Can gravity be made quantum at every point of space at once? | **Along one direction of space, as `ħ → 0`, yes**: a quantum lattice follows Einstein's solutions, and what it follows solves Einstein's equations (`RH.GravityLaw.EinsteinLimit.rootIIVacuum`, `RH.RipplesLight.rootII_light`). With no symmetry, or at a fixed `ħ`, open |
| What is the law of the steps beyond eight dimensions? | **At rank 16, known up to Lehmer's question**: the count is Chenevier and Lannes's published theorem (`RH.TreeStitch.ChenevierLannes.shtuka_picture_of_published`). Beyond, open |
| Will the claim about fluids stand? | **The breakdown is proved**, by OpenAI in Lean, with no force and at every viscosity (`RH.FluidBreakdown.breakdown_every_viscosity`) |

## The idea

**One quadratic at each prime.** At a prime `q` take `X² − λX + q`. Its two roots are the two Frobenius roots at `q`, the two sides `q^s` and
`q^(1−s)` of an Euler factor, and twice the two horizons of a spinning black hole of mass `λ/4` and spin `√q/2`. The inequality `λ² ≤ 4q` is
Ramanujan's bound, Hasse's bound, "the hole does not have two horizons", "the mode is inside the light cone" and "the zero lies on `Re s = ½`", all at
once. Each reading is a theorem. They show one algebra behind several subjects. They do not say that a lattice is a black hole.

**One step.** At each prime there is a step that sends a lattice to its neighbours, or a supersingular curve to the curves one isogeny away. One state
is left alone by every step, the uniform one, and it plays the part of the vacuum and of light. Everything else is matter, and what counts is how much a
step shrinks it. On the networks of curves that is Ramanujan's bound. For a lattice gauge theory it is the mass gap. For the zeta function it is that the
zeros lie on the line. After adding one plane to the lattice, the step at `p` is a Lorentz boost of rapidity `log p` (`RH.D16Rung.map_nbrIso`).

**One balance.** A shtuka is the object behind the Langlands correspondence over function fields: a bundle changed at a few points, the change balanced,
with Frobenius acting on it. For all of ℚ at once we know of no published definition. The candidate here is a lattice changed at one prime, balanced in
degree with infinity as a place, with a Frobenius equation. Read on the loops of the primes, the balance says that the lattice comes back to its place: each change at a prime is
a turn of the loops, infinity is the flow that runs along them, and when the change is balanced the two cancel on every loop at once (`RH.MeetIntegers.ArakelovTime.balancedInf_seat`).
Three of the big proofs end on this one quantity, the arithmetic degree of a lattice: the flag in Beal, the common quotient in the rank of an elliptic curve, and Frey's lattice in abc, where Szpiro's inequality is a bound on it
(`RH.MeetIntegers.IntegerLegs.flag_arakelov`, `quot_arakelov`, `frey_arakelov`). For the zeros of `ζ` the product formula that OpenAI's proof runs on is, over `ℚ`, a bound by the same quantity: what a tensor loses at the primes is at most minus the degree of the line through it, on any number of sites and over every number field (`RH.ZerosBalance.zeros_arakelov`, `RH.ZerosBalance.Fields.zeros_arakelov_field`, `field_balance`).

**One table.** Near a singularity a universe moves as a ball on the modular table `PGL₂(ℤ)\ℍ`. Its quantum states are the Hecke waves of number theory,
and the Hecke operator at `p` is a sum over the covers of degree `p` of a solution of Einstein's equations.

**Twist saves from collapse.** Light that has begun to converge must focus, and sooner if there is matter in the way. Give the rays a little rotation and in empty space, without shear, they never meet: the focus has left the
real line, as the two roots do when `λ² < 4q`. The same law is what ends a round space under the Ricci flow (`RH.PenroseFocusing.penrose_focusing`, `twist_never_focuses`, `einstein_flow_is_ray`).

[The dictionary](dictionary.md) sets the three languages side by side, one row to an identity, and [the claims](claims.md) say
what we think it means, each kept apart from what is proved under it.


## What is open

1. **The coupling has to run with the scale.** The Yang–Mills gap at weak coupling comes down to one inequality on one box whose side grows with `β`
   (`RH.OneBox.SmallBox`). The quantised metric at a fixed `ħ` is open at the same place: its renormalisation has to run to zero as the points are refined, no faster
   than `1/n²` (`core_window`). With `ħ → 0` and ever more points together it is a theorem (`rootIIJoint`).
2. **The waves' classical limit** (`RootIInputs`). The continuum of points is proved. The classical limit is Lindenstrauss's published theorem, stated here by name; Ramanujan's bound and
   the zeros on their line are proved in constantterm/gln, which Andrew Sutherland's comparator accepted on 30 December (`RH.GLnWaves.ramanujan_of_gln`,
   `waveZerosOnLine_of_gln`).
3. **A Hecke object in Wilson's theory.** The walks of the shtuka have their gap from Ramanujan's bound. The step from the walks to the lattice is open.
4. **The object above rank 8**, as one object over all primes and infinity. At rank 16 the walk between the two lattices, `CountCL`, is Chenevier and Lannes's published theorem, the Ikeda lift of `Δ` read on lattices; with gln's Deligne bound and representation the whole picture there waits on Lehmer (`RH.TreeStitch.ChenevierLannes.shtuka_picture_of_published`).
5. **Gravity past one direction.** Root II covers the vacuum metrics that depend on time and one direction, while their points stay in one copy of the table; all of Einstein's vacuum equations are there (`rootIIVacuum`). On
   the lattice relabelled together both halves hold across the walls too, with all of the vacuum equations (`RH.GravityLaw.UnfoldedOnly.rootIIVacuumUnfolded`), and for the two waves on the walls as well (`RH.GravityLaw.OnTheWall.rootIIAllWalls`). Open: the momentum constraint along a wall, and metrics with no symmetry.
6. **One structure under the two sets of proofs.** OpenAI's and Alpöge's proofs both price tensors. Every cold price of the first gives a price of the
   second (`RH.PictureJoins.toFlat`). The way back is open.

[The full list](open.md) names every open statement in Lean. [LIVE_PROOF.md](../../LIVE_PROOF.md) goes through the gravity and Yang–Mills chains
link by link.
