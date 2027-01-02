# ASTERISM swept whole: what is in it that this tree can use

2027-01-01. Tom: "serach the whole thing you'll miss a bnuch fo shit". Every source, every subject, no pin filter. Searched and read by this session, with no reader agents.
Nothing was ported, downloaded or built, and nothing was submitted, attested, voted on or published. Queries were public mathematical words and Lean names only.

**How far to trust a row.** I read the statements as the index prints them, not the proof files. "Full body" means the index marks a proof with no `sorry` in that declaration. It does not say what the theorem
rests on: for none of the rows below does the index give an axiom list, and almost none has been replayed. So the first step for any row is `#print axioms` in its own repository. Joins marked *on paper* are mine and are not Lean.

## 1. The ones that matter most

| | what it proves | what it does here |
|---|---|---|
| **A** | **Lerch's formula, whole** (OpenAI): the regularised determinant of `z, z+1, z+2, …` is `√(2π)/Γ(z)`, for every `Re z > 0` | Supplies what `OddLerch` lacks, a listed open item (join 830), up to a short translation. Three small files |
| **B** | **Cheeger's inequality for every reversible Markov kernel on a finite space** (DeepMind): `Φ²/2 ≤ gap ≤ 2Φ` | Turns Yang–Mills link 5 into a statement with no spectrum in it: the vacuum has no bottleneck, in any volume. An equivalence, not a proof |
| **C** | **The Barnes–Wall lattice at every rank `2^l`**, self-dual at odd `l`, with its group; `l = 3` is `E₈` (Anthropic) | The target object of the open item "the rank-`8·4ⁿ` tower is the Barnes–Wall tower". The isometry is still to be proved |
| **D** | **Log-Sobolev on `SU(N)`** with the constant of its curvature (DeepMind) | The step after our Poincaré inequality. We have no log-Sobolev theorem in Lean. It does not by itself widen the range of `β` |
| **E** | **Cohn–Kumar: a sharp configuration on the sphere has the least energy for every completely monotone potential** (DeepMind) | The 240 roots of `E₈` and the 196560 vectors of Leech, each as the best arrangement of its number of points. The two designs it asks for are already theorems here |

**On the two open Yang–Mills items, nothing in the index proves either.** OpenAI's Yang–Mills repository is not indexed: `YangMills`, `wilsonAction`, `HasMassGap` return nothing. So there is nothing at all on the transport along their family.
B is the only row that touches the weak-coupling gap itself.

**The nearest solved relative, from OpenAI's catalogue and not from the index** (`intake/raw/openai_bridge/CONTENTS.md`, family 215, found while following row F): for the two-dimensional `O(4)` model, the full transfer gap at weak coupling is
`m(β) ~ 32 e^{π/4 − 1/2} √β e^{−πβ}`. We have the two-dimensional gap at every coupling (`RH.RotorGap.rotorGap2D`), and its notes say that nothing there tells how the rate depends on `β`. This is that rate, and the two-dimensional counterpart of our open `RunBound`.
In the index I found only the decay theorem of that family, `OAI.ClassicalON.main` ([Main.lean#L19](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Probability/ClassicalON/Main.lean#L19)), and not the rate. Whether the rate is in Lean is to be checked; the paper is named in the catalogue.

**Done the same day (Tom: "port Lerch and Cheeger, then join them").** A: `RH.Lerch.oddLerch` is a theorem (`Jan01/LerchPort`, join 981). B: `RH.Bottleneck.uniformGap_iff_noBottleneck` (`Jan01/Bottleneck`, join 987), on any measurable space. From A, on 2 January: Chowla–Selberg in Gamma values at every discriminant below `−4` (`Jan02/GammaPeriods`, join 988).
**Corrected:** DeepMind's Cheeger theorem is for finite spaces only. The index prints the statement without its section line `[Fintype S]`, and this list had said "on any space". Section hypotheses can be hidden in the same way in any row below.
**Settled on 2 January: what DeepMind's theorems rest on.** A `megatheorem` is an axiom (`PaperLib/Meta/Megatheorem.lean`), and whatever depends on one must carry `@[megatheorem_corollary]`, which their linter enforces. Rows D, D′, E, H, J, K, L, N, O, R, U and V carry no tag, so by that rule they use the standard axioms only. RH and GRH are two of their axioms; here both are theorems.
**Done on 2 January (Tom: "do both please").** J: `RH.PrimeClusters.maynard_tao` (`Jan02/PrimeClusters`, join 1020), `#print axioms` standard, with no hypothesis. D and D′: `RH.LogSobolev` (`Jan02/LogSobolev`, join 1021), `#print axioms` standard, and carried to one link of the lattice.

## 2. The found-table

Repositories and revisions: `openai/math` at `a2bbc6fd79ca`; `google-deepmind/formal-papers`, items at `1e485778ff71`; `anthropics/formal-math` at `6bb031d7ecd6`; `tamnd/riemann-lean` (Alpöge) at `54f24d40f22d`.
Lean and Mathlib there: OpenAI and Anthropic 4.34.1, DeepMind 4.36.0, Alpöge 4.33.1 (our pin). "Have" is the result of searching this tree by the mathematics on 2027-01-01.

### Yang–Mills

| | theorem | hypotheses | body | have? | joins |
|---|---|---|---|---|---|
| B | `ProbabilityTheory.Kernel.IsReversible.cheeger_inequality`: `Φ(κ)²/2 ≤ gap(κ) ≤ 2Φ(κ)`, `Φ` the least chance, in one step, of leaving a set of weight at most ½. [CheegerMixing.lean#L538](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Probability/MarkovChain/CheegerMixing.lean#L538) | a **finite** space; `κ` a Markov kernel, reversible for a probability `π` | full | not Cheeger; **the step before it, yes** (corrected): `slice_gap_iff_poincare` | `RH.TransferOperator.UniformGap`, link 5. See §3 |
| D | `PaperLib.Probability.specialUnitaryHaar_logSobolev_matPoly`: `Ent(p) ≤ (1/m) ∫ Γ(p)/p` on `SU(m)`. [SpecialUnitarySobolev.lean#L965](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Probability/Concentration/SpecialUnitarySobolev.lean#L965) | Haar measure; `p` a positive polynomial in the matrix entries | full, 490 lines | no; ours is Poincaré | `RH.CurvatureGap.poincare_every_box` |
| D′ | `suGamma2_ge_half_card_mul_suGamma`: `Γ₂ ≥ (m/2) Γ` on `SU(m)`. [SpecialUnitaryGamma2.lean#L403](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Probability/Concentration/SpecialUnitaryGamma2.lean#L403) | three derivatives | full | the same curvature `N/2` is in `CurvatureGap` | as D |
| F | `OAI.Laughlin.mainTarget_proved`, `uniform_fock_gap`: for every `γ < γ*`, `γ ⟨H⟩ ≤ ‖Hx‖²` for all large systems: a gap above Laughlin's states that does not close with the size. [UniformGap.lean#L10](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Analysis/Laughlin/UniformGap.lean#L10) | none; its named input `HaldaneKernelInput` is proved there | full | no | No join. The same form as ours: `H² ≥ γH` with one `γ` for all volumes (`RH.VolumeRoot.exchange_fails`). To be read for its method |
| G | `OAI.Heisenberg.spontaneous_magnetization`: the quantum Heisenberg ferromagnet in `d ≥ 3` is magnetised at low temperature, every spin. [Main.lean#L60](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/Heisenberg/Main.lean#L60) | none | full | no | Its `exists_KMS` ([GibbsLimits.lean#L119](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/Heisenberg/GibbsLimits.lean#L119)) is the infinite-volume case beside `RH.ThermalFlow.kms_iff`. It proves order, the opposite of a gap |
| H | `logSobolevInequality_tilted_of_fderiv2_ge` (Bakry–Émery on `ℝⁿ`) and the version with a bounded perturbation. [BakryEmery.lean#L964](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Probability/LogSobolev/BakryEmery.lean#L964) | Hessian at least `λ > 0` | full | no | Weak coupling near one classical field, in flat coordinates. The constant of the perturbed version worsens with the volume |
| I | `OAI.LeanBlast.KLS.brascamp_lieb`. [BrascampLieb.lean#L55](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Analysis/KLS/Spectral/BrascampLieb.lean#L55) | convex potential | full | no | as H |

### Number theory

| | theorem | hypotheses | body | have? | joins |
|---|---|---|---|---|---|
| A | `OAI.NumberTheory.Langlands.EulerData.ZetaReg.lerch`. [Lerch.lean#L115](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/EulerData/ZetaReg/Lerch.lean#L115), with `Binomial.lean` and `Reg.lean` beside it | `0 < Re z` | full, 23 lines | the even half only | `RH.Lerch.OddLerch`, `KummerOdd`, `lerch_of_odd` (`Vendor/Whole/Jan01/Lerch/`). See §3 |
| U | `PaperLib.Goldbach.vinogradov_three_primes`: every large odd number is a sum of three primes; also of three different ones. [Vinogradov.lean#L219](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/NumberTheory/Prime/Goldbach/Vinogradov.lean#L219) | none shown | check first: a short last step, its base not shown | **mostly, as a named statement** (corrected): calr3's theorem, every odd `n ≥ 10²⁷`, from Platt's GRH (`RH.GoldbachInput`, `Nov22/ScratchHeckeTouch/EvenFour.lean`) | A second source, with no hypothesis shown but no explicit bound |
| V | `Nat.green_tao_theorem`, and `green_tao_relative_szemeredi` for any set of primes of positive upper density. [GreenTao.lean#L323](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Dynamics/NilfactorGowers/GreenTao.lean#L323) | none shown | check first, for the same reason | no | Progressions in the primes: one shape of prime tuple, of every length, with the common difference free. `RH.BoundedGaps`, `Jan01/PrimeTuples` |
| J | `Nat.maynard_tao_admissible_prime_clusters`: for every `m` there is `k` so that every admissible `k`-tuple has `m` primes infinitely often; also in a progression ([#L965](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/NumberTheory/CongruentPrimes/ProgressionClusters.lean#L965)). [MaynardTao.lean#L61](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/NumberTheory/BoundedPrimeGaps/MaynardTao.lean#L61) | none shown | **check first**: the proof is under 12 lines and I did not find the sieve it must rest on | pairs only (246, 600) | `RH.BoundedGaps`, `exists_polignac_le_246` |
| K | `PaperLib.NumberTheory.SelbergZeta.selbergZeta_entire_continuation_and_functionalEquation`, `selberg_resolvent_trace_formula`, `exists_automorphicSpectrum`. [AnalyticContinuation.lean#L853](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/NumberTheory/LSeries/SelbergZeta/AnalyticContinuation.lean#L853), [TraceFormula.lean#L1099](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/NumberTheory/LSeries/SelbergZeta/TraceFormula.lean#L1099) | the surface is compact, with no cone points | full | the modular surface's product, not the compact case | `RH.WaveSystem`, and `SelbergProduct` in `Dec24/GravityLaw/ClassicalLimit`. Ours has a cusp, so this is the companion, not a replacement |
| L | `HilbertBasis.exists_density_one_quantum_ergodicity`: if the mean square of the errors tends to 0, all waves outside a set of density zero spread out. [QuantumErgodicity.lean#L871](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Analysis/Spectral/QuantumErgodicity.lean#L871) | the variance tends to 0 on a dense set; a count of the spectrum | full, abstract | no | Beside `VagueLimitsAreArea`, Root I's classical limit. It gives almost every wave and not every wave, and the variance is still to be proved |
| M | `Dynamics.eq_univ_of_isClosed_dilation_smul_of_unitInterval_horocycle`: a closed set on `SL₂(ℝ)/SL₂(ℤ)` kept by the flow and holding one unit of horocycle is everything. [BananaTrick.lean#L860](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Dynamics/Homogeneous/BananaTrick.lean#L860) | as said | full | no | The flow on Root I's table. Sets, not measures |
| N | `bulk_two_point_pair_correlation_universality`: eigenvalue pairs of random matrices follow one law. [BulkUniversality.lean#L143](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Probability/RandomMatrixUniversality/BulkUniversality.lean#L143) | section hypotheses not shown | check first | no | The matrix side of Montgomery's law. Nothing here joins it to the zeros |

### Lattices

| | theorem | hypotheses | body | have? | joins |
|---|---|---|---|---|---|
| C | `QL.BW.mem_lat`, `sharp_lat`, `bw_group`, `IsBW.exists_isometry`, `BW.isIsometry_E8`. [BarnesWall.lean#L553](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Twostep/BarnesWall.lean#L553), [BWGroup.lean#L235](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Twostep/BWGroup.lean#L235), [Isometries.lean#L166](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P01/Claims/Isometries.lean#L166) | none (`1 ≤ l` or `2 ≤ l` in places) | full | ranks 16 and 32 only | `docs/record/open.md` §4; `RH.InversionPath.e8_tower_min`, `RH.DoublingLadder.doubling_ladder`. See §3 |
| E | `Quadrature.cohn_kumar_sharp_universal_optimality`. [UniversalOptimality.lean#L1357](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/NumericalAnalysis/SphericalDesign/UniversalOptimality.lean#L1357) | a sharp configuration: `m` inner products and a `(2m − 1)`-design | full | Leech in space, from one named input (`CKMRVLemma62`); not this theorem on the sphere | `RH.EnergyLP` (join 496), the 240 and the 196560 |
| O | `specialUnitary_exists_prod_mem_conjClass_iff_mem_locus` and the quantum Horn form: when conjugacy classes of `SU(n)` can multiply to a given class. [Belkale.lean#L468](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/AlgebraicGeometry/FlagVariety/MultiplicativeHorn/Belkale.lean#L468) | none in the first; the Horn property is a hypothesis of the second | full | no | Plaquettes of `SU(N)` glued round a loop: which holonomies can meet |

### Gravity, matter, and shtukas

| | theorem | hypotheses | body | have? | joins |
|---|---|---|---|---|---|
| P | `OAI.HardSphere.condensation_all_ground_states`: a dilute gas of hard spheres condenses, in infinite volume. [Main.lean#L22](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Analysis/HardSphere/Main.lean#L22) | `ρa³ < ε₀` | full | no | No object here to join it to |
| Q | `OAI.Yamabe.Dirac.matter_lichnerowicz`: Dirac's operator squared, for spinors with a gauge field on a curved four-manifold. [MatterCurvature.lean#L102](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Yamabe/Dirac/MatterCurvature.lean#L102) | smooth metric and connection, Levi-Civita compatible | full | no | The missing join "Yang–Mills on a dynamical metric", classical side, next to `RH.GaugeUniverse.isGaugeUniverse_iff`. The metric is given, not dynamical, and it is not quantum |
| R | `hamilton_ricci_flow_converges_to_einstein_three`. [FlowConvergence.lean#L962](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Geometry/GeometricFlowsMinMax/FlowConvergence.lean#L962); also short-time existence and the spherical space form | three dimensions, positive Ricci curvature, a flow with its maximal time | check first | no | The tree's Ricci-flow reading of the block step; a comparison |
| S | `PaperLib/Analysis/ODE/SpinTeukolsky/`: the spin-`s` radial equation on Kerr, `teukolsky_schwarzian_stretching_eq`. [RadialSeparation.lean#L686](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Analysis/ODE/SpinTeukolsky/RadialSeparation.lean#L686) | outside the horizon | full | separation and mode stability are here | `Dec24/GravityLaw/{KerrWave, Greybody}`. Adds the Starobinsky–Teukolsky constants |
| T | `PaperLib/AlgebraicGeometry/Moduli/Shtuka/UntiltChart.lean`: a chart of the `B_dR` affine Grassmannian, `LoopGL`, `arcGL`. [UntiltChart.lean#L134](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/AlgebraicGeometry/Moduli/Shtuka/UntiltChart.lean#L134) | the ring isomorphisms are hypotheses | full; several of its lemmas were replayed by the host | `B_dR` is in `Ports/AlpogeRow0b` and `Ports/GrhCompact`; the chart is not | `RH.GlobalShtuka`, one leg. I found no definition of a shtuka in it, only the chart |

## 3. The three worth doing, and exactly what is left in each

**A. Lerch.** `RH.Lerch.OddPart` says what is missing: the continuation of `ζ(s, y)` to near `s = 0`, or Kummer's series. Their `ZetaReg` has that continuation (`Reg.lean`, `HasZeta.reg`).
1. Port `Binomial`, `Reg` and `Lerch`. I have not read their imports.
2. Show that their `zeta` of `n ↦ a + n` is Mathlib's `hurwitzZeta a` near 0, for `0 < a < 1`.
3. Their `det` is an exponential, so first `exp` of the two sides agree. Both sides are real, which removes the multiple of `2πi`.
4. `OddLerch a` follows by subtracting the even half, which is proved. Stark's value at 0 for odd characters follows.

**B. Cheeger** (*on paper*). The transfer operator `T` has a positive kernel (`transferKernel_pos`) and is a positive operator (`transfer_nonneg`). Let `Ω > 0` be its vacuum and `λ` its top eigenvalue.
1. `P f = T(Ωf)/(λΩ)` is a Markov kernel on the slice, reversible for `π = Ω² · Haar`.
2. Its gap is `1 − r`, with `r` the best ratio in `HasRatio`.
Steps 1 and 2 are in Lean in ym_gap already, on OpenAI's slice: `sliceEnergy_eq`, `slice_gap_iff_poincare` (`.lake/ym_gap/YMGap/SpectralTriple.lean`) say that the gap is Poincaré's inequality for the jump energy in the measure `Ω²`. So the port has to add only Cheeger's inequality.
3. So `UniformGap N β` holds exactly when there are `c > 0` and `L₀` with `Φ_L ≥ c` for every `L ≥ L₀`. Here `Φ_L` is the least chance that one time step leaves a set of vacuum weight at most ½.

What it gives: link 5 with no eigenvalue, no partition function and no box; and a test, since any one set gives an upper bound on the gap. What it does not give: the bound `Φ_L ≥ c` at weak coupling. Their definitions of the variance and the energy
have to be matched with `L²` first.

**C. Barnes–Wall.** Rank `8·4ⁿ` is `2^l` with `l = 2n + 3`, odd, and there `sharp_lat` says the lattice is self-dual.
1. The tower by doubling (`tower m`, `Dec27/DoublingLadder/Shells.lean`) is defined for every `m` and already agrees at ranks 16 and 32. Joining it to `BW.lat` is an induction on the coordinates. I expect this to be the short one.
2. The open item is about the other tower, `e8Rung.iter n`. Its isometry with `BW.lat (2n + 3)` is still to be proved, and nothing in the index does it.

**E. Ready to join.** `E₈` has 4 inner products and needs a 7-design: `RH.PackingJoins.e8_isDesign_seven`. Leech has 6 and needs an 11-design: `RH.LeechDesigns.minQ_isDesign`. What is left is the port and matching the two definitions of a design. **Not quick (measured the same day):** their theorem's imports are 22 files of `PaperLib`, 20,420 lines, and modules of a second library, `TauCeti`, that is not in that repository. By hand, for these two configurations only, it needs the Hermite interpolation of the potential at the inner products and the positivity of the Gegenbauer polynomials.

## 3a. Twin primes, prime tuples, Goldbach (Tom, 2027-01-01: "anything on prime tublles or twin primes golback")

**No proof of twin primes, of the prime tuples conjecture or of binary Goldbach is in the index.** What there is:

| | what it says | status |
|---|---|---|
| J | Maynard–Tao: `m` primes in every large admissible tuple, for every `m` | new here; we have pairs at 246 and 600. Axioms to be checked |
| U | Vinogradov: three primes | we have it with the explicit bound `10²⁷`, as calr3's named theorem from GRH (`RH.GoldbachInput.four_of_ternaryFrom`); I first marked this new, wrongly |
| V | Green–Tao, with its relative form | new here. Axioms to be checked |
| W | OpenAI, large gaps: a positive share of prime gaps exceed `C log p`, for every `C` (catalogue, family 026). The index shows the last step, `OAI.Problem344.positive_lower_density_prime_ratio_increases_of_large_gaps`, with the gaps as its hypothesis ([RatioDensity.lean#L25](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/PrimeGaps/RatioDensity.lean#L25)) | in the catalogue we read before; the opposite side from twins |
| X | OpenAI, binary corrected Elliott, and with it two-point Chowla ([BinaryCorrectedElliott.lean#L37](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/OrdinaryCorrelations/Elliott/BinaryCorrectedElliott.lean#L37)) | **already used**: `RH.TwinParity.twinParityZ` (join 838) |
| | Bombieri–Vinogradov | already ours, from GRH |
| | Twin primes from Schinzel's hypothesis H; Goldbach and twin primes from Dubner's conjecture; eight forms of Goldbach's conjecture as equivalents (DeepMind) | conditional, or restatements |

J and V sit beside `RH.BoundedGaps` and `Jan01/PrimeTuples`; neither reaches a gap of 2, for the reason in `2027-01-01_twin_primes_next.md`. Searched with nothing of use: Polignac, Elliott–Halberstam, Chen's theorem, singular series, Brun's constant, almost primes, exceptional set.

## 4. Already here

| found | ours |
|---|---|
| Bombieri–Vinogradov (DeepMind, `exists_bombieri_vinogradov_primeCountingMod`) | `RH.BoundedGaps.bombieriVinogradov`, from GRH |
| Chowla–Selberg (Alpöge, `GlobalTheory.chowla_selberg`) | `Ports/AlpogeRow0b/…/DedekindZetaEqSumRealEisenstein.lean`, same file |
| OpenAI's cosmic censorship, six bodies, Navier–Stokes, Langlands | `dag/plans/2026-12-31_openai_dec31_list.md`, same commit `a2bbc6fd` |


## 5. What the index is, and its limits

- **Sources:** Alpöge's RH, Anthropic's formal-math, DeepMind's formal-papers, OpenAI's math, Mathlib, and a small `research` set. **Not in it:** constantterm/gln, OpenAI's Yang–Mills submission, AxiomMath, Math Inc, grh-compact.
- **DeepMind's repository is the new ground.** No file of this tree cited it before today, and most of the table comes from it.
- The index covers a fraction of the source it counts (OpenAI: 350,790 indexed of 7.2 million), and its guide says an empty page is not proof of absence.
- All the words of a query have to match a name, a statement or a module, so phrases mostly return nothing.
- Its dependency graph matches bare names (`Q`, `a`, `C` go to Mathlib's test files), so it does not show how a proof works. I could not read the method of F or G from it. OpenAI's catalogue gives F's form: `H² ≥ γH` with some `γ > 1/25`, on the whole Fock space, for every number of particles.
- Community proofs: none, accepted or pending.
- DeepMind marks some theorems `megatheorem_corollary`. I did not find what those rest on. Eskin–Mirzakhani–Mohammadi is one, and is left out of the table for that reason. For Goldfeld–Gross–Zagier I found only numerical test lemmas, not the theorem.
- I used about 60 graph calls of 3000. Some messages carried three or four requests at once, past the two in flight that the guide asks for; none was refused. One plain web request without sign-in was refused (401) and not repeated.

## 6. Searched

**With hits worth following:** log-Sobolev, special unitary, spectral gap, Cheeger, Brascamp–Lieb, KMS, Heisenberg, Laughlin, hard spheres; Selberg trace and zeta, quantum ergodicity, horocycles; Lerch, Maynard, Bombieri–Vinogradov, Chowla, pair correlation;
E₈, Leech, Barnes–Wall, universal optimality; Goldbach, Vinogradov, Green–Tao, Elliott, prime gaps, Brun–Titchmarsh; classical `O(n)`, BFSS; Kerr, Teukolsky, vacuum Einstein, Ricci flow, Dirac, Lichnerowicz, Yamabe; shtuka, affine Grassmannian.

**Hits, none of use found in the few I saw:** Dobrushin, Ising, percolation, correlation decay, Wasserstein contraction, curvature-dimension, Hubbard, PEPS, holonomy; Ihara, Brandt (the semigroup), supersingular, Eichler, Chebotarev, Szpiro, Kloosterman, Rankin–Selberg, Arakelov, Jacquet, Gross–Zagier, Kudla, explicit formula;
sphere packing, Siegel theta, mass formula, Lehmer (Lucas's test); Virasoro, Bianchi, semiclassical, microlocal, Penrose, Hawking, Kepler, Lorentzian, Sato–Tate (the integral on `SU(2)`), hypercontractivity.

**Nothing returned:**
- *Yang–Mills:* YangMills, Yang–Mills mass gap, HasMassGap, wilsonAction, Wilson loop area law, lattice gauge weak coupling, transfer matrix spectral gap, exponential clustering, Wightman, Osterwalder, reflection positivity, polymer expansion, Lee–Yang, zero-free partition functions, Asano, Barvinok, Holley–Stroock as a phrase, Lieb–Robinson, infrared bound, long-range order, AKLT, Knabe, frustration-free, Glauber, Kosterlitz, instanton, Chern–Simons, Seiberg–Witten, Atiyah–Singer, Peter–Weyl, Krein–Rutman.
- *Waves and networks:* Maass, unique ergodicity, Ratner, Einsiedler, Katok, Kuznetsov, Kim–Sarnak, subconvexity, Ramanujan graph, Alon–Boppana, Kesten–McKay.
- *Arithmetic:* Kuo–Murty, Tunnell, congruent number (as a theorem), ternary form, Waldspurger, Siegel modular form with Hecke, Silverman specialisation, Elkies, Mordell–Weil rank, Serre uniformity, Hardy–Littlewood tuples, Katz monodromy, Niemeier, Schottky, Kneser neighbour, de Bruijn–Newman.
- *Physics:* Gowdy, Kasner, superradiance, surface gravity, amplituhedron, positive geometry, positroid, conformal bootstrap, moonshine, Koide, Maxwell, Kardar–Parisi–Zhang as a phrase, Anderson localisation, stability of matter.

So for these open items the index offered nothing: `NoZeros`, `RunBound`, the Conrad condition for `L(E, s)`, `TunnellNeighbours`, `SchottkyEigen`, Lehmer's `τ(p) ≠ 0`, a fixed `ħ`, Gowdy metrics with no symmetry, the amplituhedron's form, and the mass of a particle.
