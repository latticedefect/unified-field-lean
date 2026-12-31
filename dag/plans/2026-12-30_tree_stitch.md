# The tree stitched: a sweep for Lean that is not connected, 2026-12-30

Tom: "we have a lot of lean but a lot of stuff not connected, you have to serach properly but I feel you can go through the entire tree and start sitching
stuff together please and list them keep going and keep a record please"; then "even if they are dishcarged", "we have like 2-3 things of math that are the
same thing".

Lean: `Vendor/Whole/Dec30/TreeStitch/` (`RH.TreeStitch`). Records: joins §573 to §575, §580 to §583, §585, §588, §597, §603, §606, §610, §611 and §614; this file is the running list.

## How the sweep was done

1. **Which folders nothing uses.** From `dag/graph.jsonl` (2026-12-30 20:15, every theorem with its edges), each December folder of `Vendor/Whole`
   was given its edges to and from the other folders. Of 382 folders, **80 were used by no other December folder**, and **6 used nothing from any other
   folder**: `Dec12/ScratchPoincareEm`, `Dec13/TwinGoldFqt`, `Dec28/GhostField`, `Dec30/ThesisCh8`, `Dec24/JensenHyperbolic`, `Dec29/CircuitPrice`.
2. **Hypotheses proved elsewhere.** From `dag/routes.jsonl` (each theorem's hypotheses and conclusion): a hypothesis whose type is word for word the
   conclusion of a theorem with no hypothesis in another folder, with no theorem anywhere using both. 109 distinct statements; on December's folders
   all of them are supplied (§573), and the November road's doors too (§582).
3. **One object defined twice.** The bodies of every `def` and `abbrev` of December were compared across folders: 77 bodies sit in two to four folders
   (the six planes of the 4D lattice in four, the Haar measure on links in three, the theta series in four port copies, …).
4. **Read-only scouts**, one per subject (gravity, gauge theory, number theory, lattices and codes), each over the folders nothing used, each told to
   search the whole tree by every name and to return a table of joins with both Lean names, the statement and whether any Lean already held it. Their
   tables were checked here before any Lean was written; their "not joined" claims were checked by `rg` for the two names together.

The tool: `supply src using p₁ … pₙ as tgt` (`TreeStitch/Supply.lean`) puts proved statements in for a theorem's hypotheses, the kernel checking the
result; `same_statement A B as n` proves two theorems are one statement by `rfl`.

## Done

| module | what it joins | theorems |
|---|---|---|
| `Supply` | the commands `supply`, `same_statement` | 0 |
| `FltCopies` | `RH.KroneckerFill`'s 27 statements with the 24 Fermat inputs of `RH.FltInputs` supplied; 23 are `rfl` the same as `RH.FltInputs`' applied forms | 27 + 23 |
| `ErhCopies` | the ERH doors of `OpenAIERH`, `AlpogeStatements`, `PhaseIndependence.Shtuka`, `ERHBridge`, `CyclotomicStitch`, `HeckeEulerStitch`, `RankCircuitsRH`, `WeilShtuka` with OpenAI's, Alpöge's and the stitches' proofs supplied | 26 |
| `ArithCopies` | Frey–Szpiro and modularity into `FreyStitch`; `FourRows` into Alpöge's Mordell–Weil corollaries; Selberg's Theorem 11; `hasse_3375` from `Cm7Split`; the number-field abc certificates | 9 + 1 |
| `LatticeCopies` | Witt's rank 16 into the spectral shtuka; `nbrClause16` and the frame identifications into `WittRoots`; the four shells into `FamilyNodes` | 11 |
| `WaveCopies` | Soundararajan's no escape into the classical limit; Ogg and `OggRings` into `KroneckerSupplied` | 4 |
| `WeilCopies` | AxiomMath's Weil conjectures into `GLnPolarized.WeilRoots` | 6 |
| `HoleJoins` | Landen = twist share squared; the torsion bounce = the clog's Kerr turn; the clog's pull = Seth's softest lattice mode; Fricke's touch = Kneser's boost; one Polyakov loop in ConfinedPeak and HalfBoost; HotHole's plasma = HalfBoost's hole; OpenAI's band = twice the rapidity; the triality input under Ramanujan–Petersson | 13 |
| `GaugeJoins` | the widest gaps (`11/25`, `3/20`, `1/6`) into `PastExtremal`'s root, `ColourClimb`, `StateAction`'s lowest bound, `ColourMorph`'s held gaps; SU(3)'s floor on Loeffler's form | 14 |
| `ChainJoins` | the proved strips (`GapToStrip.noZeros_su2`, `SU3Floor.noZeros_su3`) as `ZeroFree`'s named input `NoZeros`; and the chain from strong coupling to the mass gap needing no zero-free input at all for `β₂ ≤ 11/25` (SU(2)), `3/20` (SU(3)): only `RunBound` and the door | 7 |
| `RoadCopies` | 78 conditional doors of the November road with their inputs supplied by the December fills; Door4's Hankel route on SorryFill's proof | 79 + 1 |
| `SorryLinks` | 16 of the tree's 22 `sorry`s tied by `rfl` to the theorem that proves the same statement (`RH.SorryFill`, `RH.PrimeErrors`) | 16 |
| `NumberJoins` | Klein's quartic at every prime; `towerLefschetz` into the `j`-line; the two twin Frey curves as one (sign and weak BSD carried over); TwinGoldFqt's pole argument = RamanujanTau's lemma (`rfl`); PhaseJoin's Gaussian phase = Frobenius of `y² = x³ − x`; WeilShtuka's count matrix = the wave system's `BR` with the Eichler feeds; Weil for curves into `FamilyEichler`; Lehmer at `p` spreading to `pᵏ` | 16 |
| `FeedJoins` | CircleTime's two uniform bounds as CircleBox's two hypotheses (`ContinuumCore`); WallDrop's flat fields giving the cube bound with `K = ℓ⁴(72 + 6 log β)` | 4 |
| `HoleJoins2` | Turok's two moduli as one hole at `iy` and `2iy`, 2-isogenous; Penrose's spin cost as `M(cosh y* − 1)` | 3 |
| `NumberJoins2` | Deuring's exact count over every `𝔽_{pⁿ}`, exported; de Bruijn's strip at width zero as Laguerre–Pólya; the two `StripApprox` as one | 4 |
| `CodeJoins` | CircuitPrice's Hadamard over `𝔽₃` = the tetracode's vertex (and OpenAI's code tensor); Turyn's `A` = Lisi's doubled `E₈`; the seed's twist a pinned standing wave of DrumWalls; BW32's Paulis commute iff the symplectic form vanishes; the Bell pair = a Lagrangian's stabilizer state; the twelve-crystal code punctured is the perfect ternary Golay code; the fan's boundary word; the rank-16, plane, Haar, kernel and Kerr-rapidity copies | 58 |
| `LightJoins` | the island `PoincareEM`: the beam's Hecke value is `√p · Φ_p(2s − 1)`, and a vanishing Hecke value is trapped light | 2 |
| `IslandJoins` | the island `ThesisCh8`: its 24 Hurwitz units and their split are ym_gap's quaternion ladder's | 3 |
| `CopiesAlpoge`, `CopiesMisc`, `CopiesWeil`, `CopiesBsd` | 36 definitions written in two or three folders, each proved one by `rfl` | 36 |
| `SameGauge`, `SameNumber` | 34 theorems proved in two or three folders, each checked one statement by `rfl` (list below) | 34 |
| `TwistJoins` | a hard twist never outweighs its soft class, class by class; `TwistedTorus.Z0`, `Z1` = Seth's twisted tori; Loeffler's class at 2 in no held-colour block; ym_gap's eight vacua = the fabric's `ℤ/2` sum, with Wegner's duality | 9 |
| `LinksDef` | JensenHyperbolic, ThesisCh8, TrialityJoin joined through their theorems: Jensen's theorem for every even real entire function of small growth with real zeros; ym_gap's units are `F₄`'s short roots; the triality input on gln | 5 |
| `LinksGauge` | FluxSpectrum, ThresholdJoins (with LehmerMahler), HalfBalance, CarriedColour, SwapGrowth: the swap = the clog's rate; Klein's star carries both minima; RH = every zero balances BSD's leg; cube flux sectors | 17 |
| `LinksCodes` | SlotCycle, LeechIsometry, ShellTwoAdic, RungPrice, DoublingLadder, AmplituhedronParity, PositroidBoundary, KissingSlope: Turyn's slot cycle in Leech; BW₁₆ a slice of Leech; kissing numbers from one slope; Henry's permutations = positroid cells | 23 |
| `LinksGravity` | GeneratorSquare, FreeBoundary, GhostField, VeiledTable, HeckeUnfolded, LightMass, DiracHands, HoleStretch, LightTravel: Hecke operators preserve the quantised constraint; the photon's weight `m_c/83`; the cheapest clog self-dual | 19 |
| `LinksNumber` | RhTieOut, VertexWalks, GaussianLadder, TwistHasse, TwoClassGenus, CurveExplicit, EichlerProof, OneFrobenius, CollatzWindow, FormalConjectures, LehmerMahler, WeilSums, ThesisCh5: `τ(p)` from point counts; SU(2) characters of every curve; RH for the golden field in the whole plane | 17 |
| `LinksGlnShtuka` | gln's Deligne bound and `Δ`'s representation into the shtuka picture (from `CountCL` and Lehmer), rank 16's gap, `Δ`'s spin circle, inner horizon, touch and phases, the potential, Lehmer's spread to prime powers | 13 |
| `LinksGlnWaves` | gln's Ramanujan bound for the waves into ten folders: Hohenberg–Kohn for the waves, Born positivity at every rung, the exponent `1/6`, Hartnoll–Yang's glued phase, Collatz's root classes, the Frobenius window | 14 |
| `LinksGlnCounts` | the whole shtuka picture of the rank-16 lattices from their neighbour counts alone | 2 |
| `ChenevierLannes` | `CountCL` is Chenevier–Lannes's Théorème V.2.2 (published; the tree's `μ₁₆(p)` is their eigenvalue term for term); the shtuka picture of rank 16 on gln, Chenevier–Lannes and Lehmer | 7 |
| `PictureButPhases` | the fifteen fields of the rank-16 shtuka picture other than the phases, as one theorem with no Lehmer hypothesis; the picture is those and the phases | 4 |
| `Rank32Gln` | Deligne's representation of `E₄Δ` from gln, fed to the rank-32 node: every eigen-system a rank-32 genus's theta series sees; the Siegel side is left | 8 |
| `Rank24Gln` | the Frobenius equation of the rank-24 genus on gln, Weissauer and Chenevier–Lannes's Théorème E; the five `GL₂` constituents from one gln lemma and `Sym² Δ` built here | 10 |

**In all**: 36 modules, about 539 theorems, every one with standard axioms (or fewer) and no `sorry`, each module built alone under `scripts/memguard.sh`. `WeilCopies` and `CopiesWeil` are not in `Vendor.lean`: they import AxiomMath's Weil port (`RH.WeilDischarge`), whose root-level `reprMap` clashes with TowerShape's cone, which `Vendor.lean` imports; like `WeilDischarge` itself they are built alone.

**Measured on the statement graph** (`scripts/graph_update.py --only Vendor.Whole.Dec30.TreeStitch`, 2026-12-30 22:30): 412 TreeStitch statements, using
theorems of 151 folders. December folders used by no other December folder: **80 before, 42 after**. Folders that used nothing and were used by nothing:
**6 before, 3 after** by the graph's count; the graph counts edges to theorems only, so `ThesisCh8` (joined through its definition `hurw`) and
`JensenHyperbolic` (through `WRR`) still show as islands, and only `GhostField` is unjoined. The 42 left are listed by
`dag/graph.jsonl`; most were read by the scouts and had no join that teaches anything, or only joins through definitions.

All `#print axioms` standard, no `sorry`, each module built alone under `scripts/memguard.sh` and `scripts/lean_queue.sh`.

## Still to do (from the scouts, checked new)

| from | join | size |
|---|---|---|
| islands | `RH.GhostField`: its Krein index is `RH.IndexFlow`'s `HasNeg` in other words; a join would teach nothing | not done, on purpose |
| copies | WavePrimeDoor's Satake products against CurveExplicit's: private in WavePrimeDoor | needs the `private` removed |

## One theorem proved in two or more folders

From `dag/routes.jsonl`: 120 statements of December's Lean (hypotheses and conclusion, word for word) are proved in two or more folders with no
theorem using another copy; 36 of them are helper lemmas the sphere-packing port copied once per dimension. The other 84 are listed here;
`SameGauge` and `SameNumber` check 34 of them by `rfl` (`same_statement`). Root I's three forms (`RH.GravityLaw.Root.root`, `RootI_quantised`,
`RH.FiveProved.rootI_flow`) print alike and are not `rfl`; nor are the rank-16 sum-of-squares counts (`HurwitzShtuka`, `D16Rung`, `RungCount`).

| statement | proved as |
|---|---|
| `RH.OpenAIERH.DirichletCriticalLine` | `RH.ProofStitch.dirichletCriticalLine_of_alpoge`, `RH.BilliardBound.dirichletCriticalLine_openai`, `RH.AlpogePortErh.dirichletCriticalLine`, `RH.AlpogePortTargets.dirichletCriticalLine`, `RH.CyclotomicStitch.Artin.dirichletCriticalLine_artin`, `RH.CyclotomicStitch.dirichletCriticalLine_dedekind_openai` |
| `Real.goldenRatio⁻¹ = Real.goldenRatio - 1` | `RH.InversionPath.inv_goldenRatio_eq`, `RH.OneRule.inv_phi`, `RH.TwinLink.inv_phi`, `RH.Connect.H4Fold.inv_gold_eq`, `RH.JitterbugStates.inv_gold_eq` |
| `RH.OpenAIERH.CriticalLine` | `RH.OpenAIERH.dedekindZeta_criticalLine`, `RH.OpenAIERH.Under.criticalLine_of_nodes`, `RH.ProofStitch.criticalLine_openai`, `RH.AlpogePortErh.criticalLine` |
| `Continuous (RH.BoostRotation.su2Char k)` | `RH.ClassGaugeBridge.continuous_su2Char`, `RH.PrimeLayer.continuous_su2Char`, `RH.PositiveGeometry.continuous_char`, `RH.SpinCharacters.continuous_su2Char'` |
| `DirichletCharacter.LFunction χ s ≠ 0` | `RH.BilliardBound.generalizedRH_openai`, `RH.AlpogePortErh.generalized_riemann_hypothesis`, `RH.AlpogePortTargets.generalized_riemann_hypothesis`, `RH.CyclotomicStitch.Artin.generalizedRH_artin` |
| `RH.Thesis.Xi.xi (1 - s) = RH.Thesis.Xi.xi s` | `RH.Plans.Hammer.XiLine.xi_one_sub`, `RH.Plans.Hammer.XiReflect.xi_one_sub'`, `RH.Bridge.KappaRH.xi_symm`, `RH.Letter.xi_one_sub` |
| `WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ = WeierstrassCurve.Affine.Point.some x₂ y₂ h₂` | `RH.FreyCollapse.some_eq_some`, `RH.AeonCurve.some_eq`, `RH.DeuringCount.pt_congr` |
| `Continuous (RH.HeckeAngleLaw.plancherel q)` | `RH.PrimonAverage.continuous_plancherel`, `RH.PastExtremal.plancherel_continuous`, `RH.OpenEnd.SerreExchange.plancherel_cont` |
| `0 ≤ RH.HeckeAngleLaw.plancherel q θ` | `RH.PrimonAverage.plancherel_nonneg`, `RH.PastExtremal.plancherel_nonneg`, `RH.OpenEnd.SerreExchange.plancherel_nonneg` |
| `{x \| x ⬝ᵥ x = 0}.card = {v \| v.1 ⬝ᵥ v.2 = 0}.card` | `RH.HurwitzShtuka.card_sumSq_eq_hyp`, `RH.D16Rung.card_sumSq16_eq_hyp`, `RH.RungCount.card_sumSqN_eq_hyp` |
| `0 < RH.BoostRotation.rapidity q` | `RH.WilsonHecke.rapidity_pos`, `RH.YangMillsTheta.rapidity_pos'`, `RH.JitterbugPhase.rap_pos` |
| `MeasureTheory.MeasurePreserving (StatementsV3.configShift z) (StatementsV3.latticeHaar N L) (StatementsV3.latticeHaar…` | `R35.Block.Reflected.measurePreserving_configShift`, `YMCentre.Reflection.measurePreserving_configShift`, `RH.OSFields.measurePreserving_configShift` |
| `StatementsV3.wilsonAction N L β (StatementsV3.configShift z U) = StatementsV3.wilsonAction N L β U` | `R35.Block.Reflected.wilsonAction_configShift`, `YMCentre.Reflection.wilsonAction_configShift`, `RH.OSFields.wilsonAction_configShift` |
| `(StatementsV3.wilsonExpectation N L β fun U => F (StatementsV3.configShift z U)) = StatementsV3.wilsonExpectation N L…` | `R35.Block.Reflected.wilsonExpectation_configShift`, `YMCentre.Reflection.wilsonExpectation_configShift`, `RH.OSFields.wilsonExpectation_configShift` |
| `MeasureTheory.Integrable f μ` | `YMCentre.Unrestricted.uCont_integrable`, `RH.TwoDTransfer.integrable_cont`, `RH.HurwitzGauge.integrable_cpt` |
| `MeasureTheory.Integrable f (StatementsV3.sunHaar 2)` | `YMCentre.Toy2D.integrable_sunHaar`, `RH.FixedBox.integrable_link`, `RH.WeakCoupling.int_c` |
| `RH.TransferOperator.plaq 2 g = 1 - YMCentre.Compactified.halfReTr g` | `RH.RotorLeeYang.plaq_eq`, `RH.HeckeCoupling.plaq_two`, `RH.FixedBox.plaq_two` |
| `RH.PhotonSector.Leta0 s ≠ 0` | `RH.FieldLines.Eisenstein.leta0_ne_zero`, `RH.FieldLines.Eisenstein.leta0_ne_zero_openai`, `RH.FieldWeilLevels.leta0_ne_zero_levels` |
| `DifferentiableAt ℂ Complex.Gammaℝ s` | `RH.FieldWeilLevels.ArchWeld.differentiableAt_Gammaℝ`, `RH.ZetaDirac.differentiableAt_Gammaℝ_of_re_pos`, `RiemannHypothesis.ArchWeld.differentiableAt_Gammaℝ` |
| `HasDerivAt (fun w => P w * Complex.exp (c * ↑w)) ((P' w + c * P w) * Complex.exp (c * ↑w)) w` | `RH.FieldWeilLevels.GuinandWeil.deriv_Pcexp`, `RH.FieldWeilLevels.GuinandWeil.deriv_Pcexp2`, `RiemannHypothesis.GuinandWeil.deriv_Pcexp2` |
| `∫ (w : ℝ), F w * Complex.exp (↑τ * ↑w * Complex.I) = -(1 / (↑τ * Complex.I)) * ∫ (w : ℝ), F' w * Complex.exp (↑τ * ↑w…` | `RH.FieldWeilLevels.GuinandWeil.ibp_step`, `RH.FieldWeilLevels.GuinandWeil.ibp_step2`, `RiemannHypothesis.GuinandWeil.ibp_step2` |
| `((starRingEnd ℂ) s).Gammaℝ = (starRingEnd ℂ) s.Gammaℝ` | `RH.FieldWeilLevels.Assembly.Gammaℝ_conj_comm`, `RiemannHypothesis.Xi.Gammaℝ_conj`, `RH.ShotScratch.Gammaℝ_conj` |
| `((∀ (p : Fin 3 → ℝ), RH.GravityLaw.IsVacuum (RH.GravityLaw.Kasner.kasnerMetric p) RH.GravityLaw.Kasner.future ↔ p = 0…` | `RH.GravityLaw.Root.root`, `RH.GravityLaw.Root.RootI_quantised`, `RH.FiveProved.rootI_flow` |
| `s * Real.exp (-Real.pi * s * y) ≤ 2 / (Real.pi * y) * Real.exp (-Real.pi * s * (y / 2))` | `RH.NiemeierClasses.Harm.mul_exp_le`, `RH.WittSixteen.Harm.mul_exp_le`, `RH.WittSixteen.Harm8.mul_exp_le` |
| `RH.Thesis.Xi.xi 0 = 1 / 2` | `RH.ZetaDirac.xi_zero_val`, `RH.ConnectLeeYang.XiHub.xi_zero`, `RH.Plans.Hammer.XiLine.xi_zero_val` |
| `RH.Thesis.Polya.H 0 z = 0 ↔ RH.Thesis.IsNontrivialZero (1 / 2 + Complex.I * z)` | `RH.Bridge.DeBruijn.H_zero_eq_zero_iff`, `RH.Plans.FillM13.H_zero_eq_zero_iff`, `RH.Plans.FillDeBruijn.H_zero_eq_zero_iff` |
| `\|ρ.re - 1 / 2\| ≤ θ - 1 / 2` | `RH.Bridge.DeBruijn.near_line_of_zero_free'`, `RH.Plans.FillM13.near_line_of_zero_free`, `RH.Plans.FillDeBruijn.near_line_of_zero_free` |
| `MeasureTheory.Integrable g MeasureTheory.MeasureSpace.volume` | `RH.LevelThree.window_integrable`, `RH.GroundExists.window_integrable`, `RH.HodgeKernel.window_integrable` |
| `q + 1 = 2 * √q * Real.cosh (RH.BoostRotation.rapidity q)` | `RH.BoostRotation.vacuum_eq`, `RH.BrandtLoops.two_sqrt_mul_cosh` |
| `¬∃ c n, ∀ (p : ℕ), Nat.Prime p → Real.log ↑p = c * ↑(n p)` | `RH.PhaseIndependence.no_single_frobenius_of_no_finite`, `RH.GeometricClock.no_single_frobenius` |
| `√(↑p ^ 11) = ↑p ^ (11 / 2)` | `RH.PhaseIndependence.Shtuka.sqrt_pow_eleven`, `RH.WeilDischarge.sqrt_pow_eleven` |
| `∃ ζ, IsPrimitiveRoot ζ 5040` | `RH.ShtukaFamily.exists_zeta5040`, `RH.ShellDoor.exists_zeta` |
| `RH.GapSurvival.BR ^ k = (RH.GapSurvival.P167 * Matrix.diagonal fun i => RH.GapSurvival.spec167 i ^ k) * RH.GapSurviva…` | `RH.AlphaDigits.BR_pow`, `RH.VertexWalks.BR_pow` |
| `ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I` | `RH.CMCorners.S_smul_I`, `RH.HeckeDimension.S_smul_I` |
| `DesertOctavian.V172.hurwitzEmbed (c - d) = DesertOctavian.V172.hurwitzEmbed c - DesertOctavian.V172.hurwitzEmbed d` | `RH.CdBalance.hurwitzEmbed_sub`, `RH.FluxQuaternion.embed_sub` |
| `4 ∣ y ⬝ᵥ y - ↑(RH.CodeLadder.wt ((RH.OpenAIERH.Tensor.redN n) y))` | `RH.CodeLadder.dot_self_sub_wt`, `RH.PlaneJoins.four_dvd_dot_sub_wt` |
| `↑(RH.CodeLadder.wt ((RH.OpenAIERH.Tensor.redN n) y)) ≤ y ⬝ᵥ y` | `RH.CodeLadder.wt_le_dot_self`, `RH.RootlessRungs.wt_le_dot` |
| `W.traceOfFrobenius ^ 2 ≤ 4 * ↑(Nat.card k)` | `RH.FreyStitch.hasse_bound`, `RH.WeilModel.hasse` |
| `RH.GaussianShtuka.gaussModuli.FrobeniusEquation` | `RH.GaussianShtuka.gaussModuli_frobeniusEquation`, `RH.RungSeries.gauss_blocks` |
| `Continuous RH.HeckeAngleLaw.haar` | `RH.HeckeAngleLaw.continuous_haar`, `RH.PrimeLayer.continuous_haar` |
| `RH.BoostRotation.su2Char (k + 2) θ - RH.BoostRotation.su2Char k θ = 2 * Real.cos ((↑k + 2) * θ)` | `RH.HeckeAngleLaw.su2Char_add_two_sub`, `RH.OpenEnd.ShellJoins.char_diff` |
| `Function.Injective RH.LeechLattice.leechVec` | `RH.LeechLattice.leechVec_injective`, `RH.GolayTheta.leechVec_injective` |
| `SPPort.SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.weight w = RH.CodeLadder.wt w` | `RH.LeechLattice.weight_eq_wt`, `RH.NiemeierClasses.weight_eq_wt` |
| `RH.BoostRotation.boostChar k η * Real.sinh η = Real.sinh ((↑k + 1) * η)` | `RH.LucasDiophantine.boostChar_mul_sinh`, `RH.WilsonHecke.boostChar_mul_sinh` |
| `RH.PhaseIndependence.Shtuka.ZerosTouch` | `RH.ProofStitch.zerosTouch`, `RH.RootFill.PhaseIndependence.Shtuka.zerosTouch` |
| `(PowerSeries.coeff 0) (UpperHalfPlane.qExpansion 1 ⇑ModularForm.E₄) = 1` | `RH.Rank24Ladder.E4_coeff_zero`, `RH.ThetaEveryRank.E4_zero` |
| `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.tail t y ≤ OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeas…` | `RH.TensorPhysics.tail_antitone`, `RH.DensityFunctional.tail_anti` |
| `(∀ (u v : RH.TwistLadder.F8), u ≠ 0 → (RH.TwistLadder.walsh 3 u v - 1) ^ 2 ≤ 4 * 2 ^ 3) ∧ (∀ (u v : RH.TwistLadder.F1…` | `RH.TwistLadder.weil_3_to_8`, `RH.TwistHasse.weil_3_to_8_of_hasse` |
| `RH.HurwitzShtuka.d4Moduli.FrobeniusEquation` | `RH.HurwitzShtuka.d4Moduli_frobeniusEquation`, `RH.RungSeries.d4_blocks` |
| `Alpoge.ExtendedRiemannHypothesis.Statement` | `RH.DedekindLine.alpoge_erh`, `RH.AlpogePortErh.erh` |
| `↑(p ^ f) ^ s = (↑p ^ s) ^ f` | `RH.ShtukaRH.natCast_pow_cpow`, `RH.CyclotomicStitch.natCast_pow_cpow` |
| `Complex.exp (↑θ * Complex.I) = ↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I` | `YMCentre.Compactified.exp_ofReal_mul_I_eq`, `RH.TwinLink.exp_eq_cos_add` |
| `YMCentre.Compactified.halfReTr (YMIRBasin.ConcreteHaar.negOne * U) = -YMCentre.Compactified.halfReTr U` | `YMCentre.Toy2D.halfReTr_negOne_mul`, `RH.SpectralWeight.halfReTr_negOne_mul` |
| `YMIRBasin.ConcreteHaar.negOne * YMIRBasin.ConcreteHaar.negOne = 1` | `YMCentre.Twist.ElectricRP.negOne_mul_self`, `RH.OneLinkSphere.negOne_mul_self` |
| `Complex.normSq (↑U 0 0) + Complex.normSq (↑U 1 0) = 1` | `YMIRBasin.ConcreteHaar.normSq_col`, `RH.HiggsTorus.normSq_col` |
| `Fact (∀ (r : ZMod 167), r ^ 2 ≠ -1 + 0 * r)` | `RH.SupersingularJ.factNotSq`, `YangMills.Level167.factNotSquare` |
| `(RH.BsdRank.quotMod hN).degChange = -Real.log ↑N` | `RH.BsdRank.quotMod_degChange`, `RH.FiveProved.quotMod_degChange` |
| `Set.Ioo 0 (1 / 2) ×ˢ Set.Ioi 1 ⊆ RH.BilliardBound.table` | `RH.BilliardBound.strip_subset`, `RH.BilliardBound.strip_subset_table` |
| `(UpperHalfPlane.J • z).im = z.im` | `RH.BilliardBound.J_im`, `RH.WaveSystem.TrackC2.im_J_smul` |
| `Summable fun n => Real.exp (-Real.pi * a * ↑n ^ 2)` | `RH.Paths.Scattering.summable_gauss`, `RH.GravityLaw.SymSqEntireProof.Shimura.Unfold.summable_gaussS` |
| `StatementsV3.latticeShift (StatementsV3.latticeShift x μ) ν = StatementsV3.latticeShift (StatementsV3.latticeShift x …` | `RH.CubeGlue.shift_comm`, `RH.TwinObjects.latticeShift_comm` |
| `WeierstrassCurve.hasseInvariant q (W.map f) = f (WeierstrassCurve.hasseInvariant q W)` | `RH.OggShtuka.hasseInvariant_map`, `RH.SupersingularQ.hasseInvariant_map` |
| `W.twoTorsionPolynomial.toPoly.natDegree ≤ 3` | `RH.OggShtuka.natDegree_twoTorsion_le`, `RH.SupersingularQ.natDegree_twoTorsion_le` |
| `RH.AlpogeStatements.NoZeroRightOfOne` | `RH.ErhFill.AlpogeStatements.noZeroRightOfOne`, `RH.AlpogePortErh.noZeroRightOfOne` |
| `RH.TransferOperator.plaq N g ≤ 2` | `RH.OneBox.plaq_le_two`, `RH.TransferOperator.plaq_le_two` |
| `RH.TransferOperator.UniformGap N β` | `RH.OneBox.uniformGap_of_smallBox`, `RH.GravityLaw.CircleBox.ym_uniformGap` |
| `Real.cos (Real.pi / 5) = Real.goldenRatio / 2` | `RH.QueensKerr.cos_pi_div_five'`, `RH.TwinLink.cos_pi_div_five_gold` |
| `RH.Hammer.DeBruijnWired.RH.Plans.FillM13.LambdaT = 0` | `RH.RootFill.Hammer.DeBruijnWired.RH.Plans.FillM13.lambdaT_eq_zero`, `RH.Physics.de_bruijn_newman_critical` |
| `RH.LeechLock.LeechLockOnLine` | `RH.RootFill.LeechLock.leechLock`, `RH.SixteenEuler.leechLockOnLine` |
| `Continuous (RH.RotorLeeYang.pairE J)` | `RH.RotorGap.continuous_pairE`, `RH.RotorLeeYang.continuous_pairE` |
| `(Complex.cosh s).re = Real.cosh s.re * Real.cos s.im ∧ (Complex.cosh s).im = Real.sinh s.re * Real.sin s.im` | `LeeYang.cosh_re_im`, `YangMills.VitaliDoor.cosh_re_im` |
| `RH.BrandtLoops.ihPow q lam m = RH.ExponentEveryLevel.dk lam q m` | `RH.ColourLattice.ihPow_eq_exponentEveryLevel_dk`, `RH.OpenEnd.EveryLevel.ihPow_eq_dk` |
| `RH.Thesis.Polya.RealRooted t` | `RH.DeBruijnStrip.Bridge.realRooted_of_sevenEighths`, `RH.Plans.FillDeBruijn.realRooted_of_sevenEighths` |
| `RH.Thesis.Polya.RealRooted t` | `RH.DeBruijnStrip.Bridge.realRooted_of_zero_free`, `RH.Plans.FillDeBruijn.realRooted_of_zero_free` |
| `↑↑p ^ (-↑σ) = ↑(↑↑p ^ (-σ))` | `RH.DensityFunctional.natCast_cpow_neg`, `RH.PrimeLayer.cpow_prime_real` |
| `riemannZeta s * DirichletCharacter.LFunction RH.Plans.DedekindGaussian.chiC s ≠ 0` | `RH.FieldLines.Gaussian.gauss_ne_zero`, `RH.FieldWeilLevels.dedekindGaussian_ne_zero_levels` |
| `Real.exp (-(2 * x)) ≤ 1 - x` | `RH.FieldWeilLevels.Xi.exp_neg_two_mul_le_one_sub`, `RiemannHypothesis.Xi.exp_neg_two_mul_le_one_sub` |
| `logDeriv (fun z => Complex.exp (B * z)) s = B` | `RH.FieldWeilLevels.Xi.logDeriv_exp_mul`, `RiemannHypothesis.Xi.logDeriv_exp_mul` |
| `logDeriv (fun z => (z - a) ^ m) s = ↑m / (s - a)` | `RH.FieldWeilLevels.Xi.logDeriv_pow_sub`, `RiemannHypothesis.Xi.logDeriv_pow_sub` |
| `meromorphicOrderAt (fun z => (z - a) ^ m) a = ↑↑m` | `RH.FieldWeilLevels.Xi.meromorphicOrderAt_pow_sub`, `RiemannHypothesis.Xi.meromorphicOrderAt_pow_sub` |
| `Real.exp (-(6 * ‖z‖ ^ 2)) ≤ ‖(1 - z) * Complex.exp z‖` | `RH.FieldWeilLevels.Xi.norm_E1_ge`, `RiemannHypothesis.Xi.norm_E1_ge` |
| `‖(1 - z) * Complex.exp z - 1‖ ≤ 3 * ‖z‖ ^ 2` | `RH.FieldWeilLevels.Xi.norm_E1_sub_one_le`, `RiemannHypothesis.Xi.norm_E1_sub_one_le` |
| `‖a ^ m - 1‖ ≤ ↑m * δ * (1 + δ) ^ m` | `RH.FieldWeilLevels.Xi.norm_pow_sub_one_le'`, `RiemannHypothesis.Xi.norm_pow_sub_one_le'` |
| `∑ n ∈ Finset.Icc n₀ N, (↑n + 1) * (1 / 2) ^ n = (2 * ↑n₀ + 4) * (1 / 2) ^ n₀ - (2 * ↑N + 6) * (1 / 2) ^ (N + 1)` | `RH.FieldWeilLevels.Xi.tail_geom_sum_eq`, `RiemannHypothesis.Xi.tail_geom_sum_eq` |

## The islands

Of the six folders that used no other folder: `ScratchPoincareEm` (LightJoins), `TwinGoldFqt` (NumberJoins), `JensenHyperbolic` (NumberJoins2, then
through its theorems in LinksDef), `CircuitPrice` (CodeJoins), `ThesisCh8` (IslandJoins, then LinksDef) and `GhostField` (LinksGravity, thin) are all joined.

## The 42 folders nothing used (second pass, 2026-12-30 night)

After the first pass 42 December folders were still used by no other folder's theorem. Four builder agents, one per subject, each sent a table of
joins before writing Lean; all were checked here (joins §597). Every one of the 42 is now joined through its theorems, except: MassRule, ThesisDirac,
LeechDesigns and ThesisCh5 were already used by other sessions' newer files (QuarkStaircase, WaysJoins, `RH.WaysJoins.leech_round`, ThesisCh7), which
the graph had not read; WeilWired waits on the AxiomWeil rebuild (its join imports `WeilDischarge`).

**Measured** on the graph refreshed after this pass (96,488 statements, 331,889 edges): of 383 December folders, 4 are used by no theorem of
another folder: WeilWired, LeechDesigns, MassRule and ThesisDirac, and the last three are used by files the graph has not read yet. That is down from 80
before the sweep and 42 after its first pass. 76 folders are used only through TreeStitch. No folder is an island: the 10 that use no other folder and that
nothing else uses (ScratchPoincareEm, RhTieOut, TwinGoldFqt, DeBruijnStrip, JensenHyperbolic, PenroseCollapse, WeilCurves, GhostField, CircuitPrice,
ThesisCh8) are each joined by TreeStitch.

## The sorries

17 of the tree's 22 `sorry` statements have a proof attached (`SorryLinks`; Door1's `noNegPlane_step` added in the second pass). The 5 left are open
statements: `HeckeMatch.geomFibreCount` (and Deuring's matching, which follows from it), Connes–Consani's `sonin_trace_identity`, `eps_form_bound`,
`band_concentration`.

## What the joins change on the open lists (2026-12-30, before the AxiomWeil rebuild)

Tom: "if you have a list of everything you connceted they may be impactful or close open gas". Every TreeStitch theorem's hypotheses were matched
against the theorems that prove them, and against the open lists of `LIVE_PROOF.md` §§1–4 and `dag/STATE.md` "Now".

| open item | what the joins do | Lean |
|---|---|---|
| the shtuka picture of the rank-16 lattices (four inputs since 13 December) | down to `CountCL genusNbr` and Lehmer at the primes; `CountCL` is Chenevier–Lannes's published Théorème V.2.2 (checked against the text, 12-31), so it waits on Lehmer past `396156469247999` alone | `LinksGlnShtuka.shtuka_picture_of_gln`, `ChenevierLannes.shtuka_picture_of_published` |
| rank 16's gap, `Δ` on the spin circle and the inner horizon, the potential of the primes | no hypothesis left beyond gln's (and the genus spectrum for the gap) | `LinksGlnShtuka` |
| Lehmer at prime powers (join 581, recorded as waiting on the rebuild) | `τ(p) ≠ 0` gives `τ(pᵏ) ≠ 0`, on gln | `tau_pow_ne_zero_of_gln` |
| the Yang–Mills chain from strong coupling to the gap | `NoZeros` not needed inside the proved box range; `LowestBound` needed only past `11/25`, `3/20`, `1/6` | `ChainJoins.gap_in_units_su2_wide`, `start_to_finish_su3_box`; `GaugeJoins.gap_of_lowest_wide` (joins 575, 580) |
| Alpöge–Sussman's cube bound, a named hypothesis | holds without it for SU(2) at `β ≥ 1` with `K = ℓ⁴(72 + 6 log β)`; theirs is needed only for a constant that does not grow with `β` | `FeedJoins.cubeBoundAt_log` (join 583) |
| the inputs of the prime-sum door and of the symmetric-power tower | the exponent `1/6` and Born positivity at every rung, on gln | `LinksDef.ramanujanExponent_sixth_of_gln`, `LinksGlnWaves.symPowBorn_of_gln`, `waveExponent_sixth_of_gln` |
| ten folders' theorems on Ramanujan for the waves (DensityFunctional, CMTorus, Collatz, TwinLink, WindowAverage, WaveDoors, …) | proved on gln | `LinksGlnWaves` |
| the tree's `sorry`s | 17 of 22 tied to proofs; 5 open statements left | `SorryLinks` |

Unchanged: Root II (`OnlySolutions`), the gap at weak coupling and its transport, `LimitsAreArea` (published), Lehmer on its classes. `CountCL` at `p ≥ 5`, listed open until 12-31, is Chenevier–Lannes's published theorem (`ChenevierLannes`, join 606).

## Blocked

- **Deligne's bound for `τ` by Weil II, built in one environment**: `RH.TowerShape.towerLefschetz` into `RH.RamanujanTau.deligneBound_of_towerLefschetz`.
  The bound itself is proved in this environment on constantterm/gln (`RH.GLnGalois.deligneBound_of_gln`) and fed to its consumers (`LinksGlnShtuka`,
  join 603); this is the second proof, built in the tree. The two import cones clash on the root-level `reprMap` (`Ports/AxiomWeil/StacksFrontier/RingTheory/CompleteLocalRing/Noetherian/LeadingTerm.lean:173`); it needs that
  name put in a namespace. **Renamed 2026-12-30** (`leadingReprMap`, two port files, Tom: "Rename, build later"): the rebuild of about 2,164
  port modules is pending, left for a quiet time; building any module in AxiomWeil's cone starts it. Further clashes may still surface.
- **Klein's quartic as `E³` at `p ≡ 1 (mod 7)`** (`RH.KleinCount.DeuringE`): needs Frobenius in `ℤ[ω]` for the CM curve, not in the tree.

## Rejected (checked, not joins)

- Already joined, found by the scouts: `golayCoeffs = golayPz` (`RH.TwinObjects.golayPz_eq`), `LTau = tauVals` and `LT24 = leechVals`
  (`RH.TwinObjects.Renamings`), `IsEvenUnimodular = EvenUni` (`RH.ThetaEveryRank.evenUni_iff`), `DeuringQ.ModelF = WeilFamily.Pairs` (joined through
  imports; DeuringQ is DeuringCount generalised), FreyChain to DensityFunctional (`exists_sign`), the theta-series port copies of LeechLattice and
  WittSixteen (opened for Leech in `LeechDesigns/Venkov.lean`).
- Numerology: KerrClog's pull against SU3Floor's `mOdd`; VeiledTable's Kasner `u` as `M/D`; RungPrice into WireGolden (circular through RH).
- No shared object: LehmerMahler (Mahler measure) against LehmerClasses (`τ(p) ≠ 0`).
