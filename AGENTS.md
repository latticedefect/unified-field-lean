# Guide to Unified Field Lean

Number theory and physics as one theory, in Lean 4. This page is for a reader, or an AI agent, arriving for the first time: the one idea, how everything hangs on it, and how to find your way.
The whole project on one page is [the overview](https://latticedefect.github.io/unified-field-lean/overview.html).

## One object: the hole of a prime

At a prime `q` take the quadratic `X² − λX + q`. The repository is about this one object, read in different languages:

- **number theory:** its roots are the two Frobenius roots at `q`, and the two sides `q^s`, `q^(1−s)` of an Euler factor;
- **gravity:** its roots are twice the two horizons of a Kerr black hole with `M = λ/4`, `a = √q/2` ([`RH.RhoDelta.hole_frobenius`](Vendor/Whole/Dec13/RhoDelta/Fabric.lean));
- **gauge theory:** for `λ² ≤ 4q`, `λ = 2√q · Re u` with `u` a unit quaternion, a link of `SU(2)` ([`RH.OneTheory.band_iff_link`](Vendor/Whole/Jan01/OneTheory/CurveRoot.lean)).

So `λ² ≤ 4q` is at once Ramanujan's bound, Hasse's bound, a hole with no two horizons, and a zero on `Re s = ½`. [The dictionary](docs/record/dictionary.md) sets the three languages side by side, one theorem to a row.

**Four things recur wherever you look:**

1. **The quadratic**, as above.
2. **The rapidity `η = ½ log q`.** The vacuum is a boost, `q + 1 = 2√q cosh η`. Everything above it is a rotation, `2√q cos θ`. The gap is the lag between them ([`RH.BoostRotation.gap_eq`](Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean)).
3. **The table `PGL₂(ℤ)\ℍ`.** The billiard a universe plays near a singularity, and the home of the Hecke waves.
4. **The inversion `u ↦ 1/u`.** It swaps the two roots, the two horizons ([`RH.InversionPath.kerr_inversion`](Vendor/Whole/Dec24/InversionPath/HoleJoin.lean)), `s` and `1 − s`, and the two sheets of the universe.

## The step, and the balance

The holes at different primes are tied together by a **step**: a lattice goes to its neighbours at `p`, or a supersingular curve to the curves one isogeny away. Add one hyperbolic plane to the lattice and the step is a Lorentz boost of
rapidity `log p` ([`RH.D16Rung.map_nbrIso`](Vendor/Whole/Dec24/D16Rung/Rank18.lean)).

A lattice changed at a prime, with its degree balanced at infinity and a Frobenius equation, is the repository's **shtuka over `ℚ`**, built at ranks 2, 4 and 8 on `ℤ²`, `D₄` and `E₈`
([`RH.HurwitzShtuka.doubling_run`](Vendor/Whole/Dec15/HurwitzShtuka/HurwitzShtuka.lean)). The **balance** is the product formula, and it is Gauss's law on the network that joins each changed prime to infinity
([`RH.ZerosBalance.Gauss.one_law`](Vendor/Whole/Jan01/ZerosBalance/Gauss.lean)). The closing steps of Beal, abc and the rank of an elliptic curve are changes of this one degree
([IntegerLegs](Vendor/Whole/Dec31/MeetIntegers/IntegerLegs.lean)).

## One statement

Every step leaves one state alone: the uniform one, the vacuum, which is also light. **Every state above the vacuum is in the band `λ² ≤ 4q`.** That is the statement the number theory and the gauge theory share:

| The step | What the statement says | Lean |
|---|---|---|
| supersingular curves | Ramanujan's bound at every prime level | [`RH.PastExtremal.every_level_root`](Vendor/Whole/Dec27/PastExtremal/Root.lean) |
| an elliptic curve over `ℚ` | Hasse's bound at every prime, strictly | [`RH.OneTheory.curve_strictRoot`](Vendor/Whole/Jan01/OneTheory/CurveRoot.lean) |
| the waves of the billiard | Ramanujan's bound for Maass forms | [`RH.OneTheory.wave_root_gln`](Vendor/Whole/Jan01/OneTheory/Everywhere.lean) |
| the four-dimensional `SU(N)` lattice | the mass gap: at strong coupling | [`RH.OneTheory.lattice_root_strong`](Vendor/Whole/Jan01/OneTheory/Everywhere.lean) |
| the same lattice at every coupling | the open gap, exactly | [`RH.OneTheory.open_gap_iff`](Vendor/Whole/Jan01/OneTheory/Everywhere.lean) |

## The table: quantum gravity is Hecke theory

- **One point of space (Root I).** From Einstein's vacuum equations to the billiard on the table, and from the billiard to a complete basis of quantum states, the odd Hecke–Maass forms. One theorem: [`RH.GravityLaw.Root.RootI`](Vendor/Whole/Dec24/GravityLaw/Root/Path.lean).
- **The Hecke operator is a sum over universes.** The degree-`p` covers of a Gowdy solution are solutions again, and summing a wave over them is `T_p`: [`RH.GravityLaw.HoleLattice.coverOp_eq_heckeOp`](Vendor/Whole/Dec24/GravityLaw/CoverJoins.lean).
- **The tones of the table's surface are the zeros of `ζ`, halved:** [`RH.WaveSystem.surface_isEigen_iff_zeta`](Vendor/Whole/Dec30/WaveSystem/ModularSpectrum.lean).
- **A circle of points (Root II).** A quantum lattice of coupled tables follows every Gowdy vacuum metric in the table as `ħ → 0`, and only vacuum metrics: [`RH.GravityLaw.EinsteinLimit.rootIIVacuum`](Vendor/Whole/Dec30/EinsteinLimit/Vacuum.lean).
  At small coupling the circle is a free string, and what survives is light: [`RH.GravityLaw.FreeString.light_on_tables`](Vendor/Whole/Dec30/FreeString/Light.lean).
- **Each rational epoch of the billiard is an elliptic curve,** and its rank is an order of vanishing: [`RH.PictureJoins.epoch_order_eq_rank`](Vendor/Whole/Dec25/PictureJoins/EpochCurve.lean).

## The shadow: four dimensions from ten

Ask of a lattice that it be even and self-dual, with one direction of time and some light. Past two dimensions the least it can have is ten, and there it is `E₈ ⊕ U` ([`RH.LightVortex.forced_shadow`](Vendor/Whole/Jan01/LightVortex/Forced.lean)).
Minkowski space lies in it at an irrational slope, so the projection forgets nothing, and light in the ten casts a mass in the four ([`RH.LightVortex.the_shadow`](Vendor/Whole/Jan01/LightVortex/Shadow.lean)).
The shadows count the primes ([`RH.LightVortex.shadows_count_primes`](Vendor/Whole/Jan01/LightVortex/TimeCount.lean)), and Frobenius at `p` moves the four dimensions as the horizon of a Kerr hole does
([`RH.LightVortex.curve_kerr`](Vendor/Whole/Jan01/LightVortex/FourJoins.lean)).

## The Lagrangian: matter and light

One action on the lattice whose sites have 24 neighbours, the Hurwitz units.

- Vary the electron and it is Dirac's equation; vary light and it is Maxwell's, with the electron's current as source: [`RH.OneLagrangian.dirac_of_action`](Vendor/Whole/Jan01/OneLagrangian/Action.lean),
  [`RH.OneLagrangian.maxwell_of_action`](Vendor/Whole/Jan01/OneLagrangian/Action.lean), and as the spacing goes to zero [`RH.OneLagrangian.maxwell`](Vendor/Whole/Jan01/OneLagrangian/Limit.lean).
- Let the lengths vary too and it is Einstein's weak equation: [OneAction](Vendor/Whole/Jan01/OneAction).
- The strength of light is derived from four premises: `1/α = 137.0359991494…` is the one solution of `1/α = 137 + (the steps on the network at 167) + δ`. The 137 are the patterns light can carry in a cell
  ([`RH.OneLagrangian.light_137`](Vendor/Whole/Jan01/OneLagrangian/Cell.lean)), and `δ` is a hop among the 240 roots of `E₈` times one step of matter's filled sea ([`RH.CuspDressing.rule_is_sea`](Vendor/Whole/Jan01/CuspDressing/Sea.lean)). The theorem:
  [`RH.OneLagrangian.light_between`](Vendor/Whole/Jan01/OneLagrangian/Between.lean), and from its premises to the number in one statement, [`RH.OneLagrangian.alpha_chain`](Vendor/Whole/Jan01/OneLagrangian/Derivation.lean).

## All of it as one theorem

[`RH.OneTheory.theory`](Vendor/Whole/Jan01/OneTheory/Theory.lean) holds the number theory, the physics and the bridges between them, one commented line to a result. **Read its `structure` blocks: they are the list of what is here.**
[Physics.lean](Physics.lean) is the physics line by line, with the open statements under it as named `Prop`s.

It stands on Lean proofs by OpenAI, Levent Alpöge, Anthropic, AxiomMath, constantterm/gln and others, among them the Riemann hypothesis and the rank part of Birch and Swinnerton-Dyer: [Credits](README.md#credits).

**Where the work is now:** the gap at weak coupling, which is one inequality on one box ([`RH.OneBox.SmallBox`](Vendor/Whole/Dec23/OneBox/OneBox.lean)), and its passage to the continuum; a Hecke object inside four-dimensional Wilson theory; quantum
Yang–Mills on a moving metric, where the two targets become one; the shtuka above rank 8. [The open statements by name](docs/record/open.md).

## How the folders work

**The Lean is filed by the day it was written, not by subject.** `Vendor/Whole/Dec24/GravityLaw/` is the gravity work begun on 24 December. The name says the day a piece started and nothing about where it belongs, so one subject is spread over
many dates, and a later folder often finishes what an earlier one began. Go in by the table below, or by search, and never by date.

| Folder | What it is |
|---|---|
| [Vendor/Whole/](Vendor/Whole) | **the project's own Lean.** `<month><day>/<body of work>/`, from October 2026 on. A folder's files are steps of one argument. If one has the folder's own name, open it first; otherwise find the main theorem in [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md) and open its file. `Axioms.lean` prints the axioms. The comment at the top of a file says what it proves |
| [Theorems/](Theorems), [Solutions/](Solutions), [Definitions/](Definitions) | the first phase, October and November: one statement to a file in `Theorems/`, its proof under the same name in `Solutions/` |
| [Ports/](Ports) | proofs by others, carried to this Lean version: OpenAI, Alpöge, AxiomMath, grh-compact. Anthropic's Fermat files are in [Vendor/FLT/](Vendor/FLT) |
| [docs/](docs) | what to read: [ARCHITECTURE.md](docs/ARCHITECTURE.md), [RESULTS.md](docs/RESULTS.md), [record/](docs/record/README.md) by subject, [notes/](docs/notes/README.md), and the author's thesis chapters |
| [dag/viewer/](dag/viewer) | the website's pages, built by the scripts `scripts/*view.py` |
| [dag/](dag), [intake/](intake) | the working maps and the working papers: plans, readings, copies of sources, by date |
| [compute/](compute), [Certificates/](Certificates) | computations, and the data the kernel checks |
| `work_unit*/`, [P2M/](P2M), [blueprint/](blueprint) | workings and tooling of the first phase |

Lean names do not carry the date: `Vendor/Whole/Dec31/CurvatureGap/Gap.lean` is the module `Vendor.Whole.Dec31.CurvatureGap.Gap` and its theorems are `RH.CurvatureGap.…`. `RH` is the project's first name, and every subject is under it.

## Where everything is

| Looking for | Lean, in `Vendor/Whole/` | On the site | In full |
|---|---|---|---|
| the hole of a prime, the quadratic | [RhoDelta](Vendor/Whole/Dec13/RhoDelta) · [HorizonHecke](Vendor/Whole/Dec14/HorizonHecke) · [BoostRotation](Vendor/Whole/Dec13/BoostRotation) · [InversionPath](Vendor/Whole/Dec24/InversionPath) | [The hole of a prime](https://latticedefect.github.io/unified-field-lean/physics.html) · [One minus sign](https://latticedefect.github.io/unified-field-lean/geometry.html) | [record](docs/record/the-step.md) |
| the one statement | [PastExtremal](Vendor/Whole/Dec27/PastExtremal) · [OneTheory](Vendor/Whole/Jan01/OneTheory) · [VolumeRoot](Vendor/Whole/Jan01/VolumeRoot) | [Overview](https://latticedefect.github.io/unified-field-lean/overview.html) | [record](docs/record/networks-and-waves.md) |
| the step and the shtuka | [D16Rung](Vendor/Whole/Dec24/D16Rung) · [HurwitzShtuka](Vendor/Whole/Dec15/HurwitzShtuka) · [GlobalShtuka](Vendor/Whole/Dec15/GlobalShtuka) · [EveryLeg](Vendor/Whole/Dec31/EveryLeg) · [TreeStitch](Vendor/Whole/Dec30/TreeStitch) | [The shtuka over ℚ](https://latticedefect.github.io/unified-field-lean/shtuka.html) | [record](docs/record/the-step.md) |
| the balance, the integers as a flow | [ZerosBalance](Vendor/Whole/Jan01/ZerosBalance) · [MeetIntegers](Vendor/Whole/Dec31/MeetIntegers) | [Meet the integers](https://latticedefect.github.io/unified-field-lean/integers.html) · [The map between two geometries](https://latticedefect.github.io/unified-field-lean/themap.html) · [The balance](https://latticedefect.github.io/unified-field-lean/balance.html) | [record](docs/record/integers.md) |
| Root I: the billiard and its waves | [GravityLaw](Vendor/Whole/Dec24/GravityLaw) · [BilliardBound](Vendor/Whole/Dec21/BilliardBound) · [HartnollAdelic](Vendor/Whole/Dec22/HartnollAdelic) | [Quantum gravity](https://latticedefect.github.io/unified-field-lean/roots.html) · [Hartnoll and Yang](https://latticedefect.github.io/unified-field-lean/hartnoll.html) | [record](docs/record/gravity.md) |
| Root II: a circle of points | [EinsteinLimit](Vendor/Whole/Dec30/EinsteinLimit) · [FreeString](Vendor/Whole/Dec30/FreeString) · [UnfoldedMomentum](Vendor/Whole/Jan01/UnfoldedMomentum) · [OnTheWall](Vendor/Whole/Jan01/OnTheWall) | [Quantum gravity](https://latticedefect.github.io/unified-field-lean/roots.html) | [record](docs/record/gravity.md) |
| Einstein's law and general relativity | [FromSymmetry](Vendor/Whole/Jan01/FromSymmetry) · [OneThread](Vendor/Whole/Jan01/OneThread) · [ShrinkingPair](Vendor/Whole/Jan01/ShrinkingPair) · [PairWaves](Vendor/Whole/Jan01/PairWaves) | [Could gravity have been different?](https://latticedefect.github.io/unified-field-lean/einsteinlaw.html) · [Einstein's equation on a lattice](https://latticedefect.github.io/unified-field-lean/latticegravity.html) | [record](docs/record/gravity.md) |
| black holes | [GravityLaw](Vendor/Whole/Dec24/GravityLaw) · [PenroseProcess](Vendor/Whole/Dec24/PenroseProcess) · [TurningLambda](Vendor/Whole/Jan01/TurningLambda) · [Pauli](Vendor/Whole/Jan01/Pauli) | [The throat](https://latticedefect.github.io/unified-field-lean/kerr.html) · [The last light of a black hole](https://latticedefect.github.io/unified-field-lean/lastlight.html) · [Carter's constant](https://latticedefect.github.io/unified-field-lean/carter.html) | [record](docs/record/gravity.md) |
| the modular surface, the zeros as tones | [WaveSystem](Vendor/Whole/Dec30/WaveSystem) | [The wave on the modular surface](https://latticedefect.github.io/unified-field-lean/surfacewave.html) | [record](docs/record/networks-and-waves.md) |
| the Yang–Mills gap | [CurvatureGap](Vendor/Whole/Dec31/CurvatureGap) · [OneBox](Vendor/Whole/Dec23/OneBox) · [PatchWide](Vendor/Whole/Dec29/PatchWide) · [OneTorusChain](Vendor/Whole/Dec28/OneTorusChain) · [WeakCoupling](Vendor/Whole/Dec25/WeakCoupling) · [OpenaiLawBridge](Vendor/Whole/Dec24/OpenaiLawBridge) | [The Yang–Mills gap](https://latticedefect.github.io/unified-field-lean/yangmills.html) | [record](docs/record/gauge-theory.md) |
| confinement, flux, primes as plaquettes | [ToricCode](Vendor/Whole/Dec25/ToricCode) · [PrimePlaquette](Vendor/Whole/Dec31/PrimePlaquette) · [FoldedLight](Vendor/Whole/Jan01/FoldedLight) | [A prime is a plaquette](https://latticedefect.github.io/unified-field-lean/plaquette.html) · [The flux and the golden ladder](https://latticedefect.github.io/unified-field-lean/flux.html) | [record](docs/record/gauge-theory.md) |
| supersingular curves and Brandt matrices | [FltInputs](Vendor/Whole/Dec23/FltInputs) · [EichlerTrace](Vendor/Whole/Jan01/EichlerTrace) · [JL167](Vendor/Whole/Dec31/JL167) · [JLEveryLevel](Vendor/Whole/Dec31/JLEveryLevel) | [Fifteen curves, fourteen waves](https://latticedefect.github.io/unified-field-lean/jl167.html) · [Counting a walk](https://latticedefect.github.io/unified-field-lean/twocounts.html) | [record](docs/record/networks-and-waves.md) |
| primes and `ζ` | [PrimesInAP](Vendor/Whole/Dec26/PrimesInAP) · [WeilGap](Vendor/Whole/Dec31/WeilGap) · [PrimonGas](Vendor/Whole/Dec31/PrimonGas) · [GasCharge](Vendor/Whole/Jan01/GasCharge) · [DeepLine](Vendor/Whole/Dec31/DeepLine) | [The Weil form in a box](https://latticedefect.github.io/unified-field-lean/weilgap.html) · [The primon gas](https://latticedefect.github.io/unified-field-lean/primongas.html) | [record](docs/record/primes-and-zeta.md) |
| twin primes and prime tuples | [PrimeTuples](Vendor/Whole/Jan01/PrimeTuples) · [TwinParity](Vendor/Whole/Jan01/TwinParity) · [FreyChain](Vendor/Whole/Dec30/FreyChain) · [BoundedGaps](Vendor/Whole/Jan01/BoundedGaps) · [AlmostEveryGap](Vendor/Whole/Jan01/AlmostEveryGap) | [A pair of primes as a black hole](https://latticedefect.github.io/unified-field-lean/pairhole.html) | [record](docs/record/primes-and-zeta.md) |
| elliptic curves, ranks, congruent numbers | [DensityFunctional](Vendor/Whole/Dec24/DensityFunctional) · [CongruentNumbers](Vendor/Whole/Dec25/CongruentNumbers) · [CurveSatoTate](Vendor/Whole/Jan01/CurveSatoTate) | [Birch and Swinnerton-Dyer](https://latticedefect.github.io/unified-field-lean/bsd.html) · [Density functionals](https://latticedefect.github.io/unified-field-lean/density.html) | [record](docs/record/arithmetic.md) |
| abc, Beal, Frey curves | [AbcRow](Vendor/Whole/Dec14/AbcRow) · [NumberFieldAbc](Vendor/Whole/Dec25/NumberFieldAbc) · [BealBridge](Vendor/Whole/Dec14/BealBridge) | [a + b = c](https://latticedefect.github.io/unified-field-lean/frey.html) | [record](docs/record/arithmetic.md) |
| Ramanujan's `τ`, the Weil conjectures, `GL_n` | [TowerShape](Vendor/Whole/Dec29/TowerShape) · [RamanujanTau](Vendor/Whole/Dec29/RamanujanTau) · [WeilDischarge](Vendor/Whole/Dec28/WeilDischarge) · [GLnGalois](Vendor/Whole/Dec29/GLnGalois) · [GLnWaves](Vendor/Whole/Dec29/GLnWaves) | [Ramanujan's τ](https://latticedefect.github.io/unified-field-lean/tau.html) · [Hodge classes](https://latticedefect.github.io/unified-field-lean/hodge.html) | [record](docs/record/hodge-and-frobenius.md) |
| `E₈`, Leech, lattices and codes | [NiemeierClasses](Vendor/Whole/Dec24/NiemeierClasses) · [PackingJoins](Vendor/Whole/Dec24/PackingJoins) · [DoublingLadder](Vendor/Whole/Dec27/DoublingLadder) · [PlaneSeven](Vendor/Whole/Jan01/PlaneSeven) · [LevelTheta](Vendor/Whole/Jan01/LevelTheta) | [Sphere packing](https://latticedefect.github.io/unified-field-lean/spherepacking.html) · [Codes](https://latticedefect.github.io/unified-field-lean/codes.html) | [record](docs/record/lattices-and-codes.md) |
| the shadow, four dimensions from ten | [LightVortex](Vendor/Whole/Jan01/LightVortex) | [The shadows of E₈](https://latticedefect.github.io/unified-field-lean/unfold.html) | [record](docs/record/lattices-and-codes.md) |
| the Lagrangian, Dirac, Maxwell | [OneLagrangian](Vendor/Whole/Jan01/OneLagrangian) · [OneAction](Vendor/Whole/Jan01/OneAction) · [ThesisDirac](Vendor/Whole/Dec30/ThesisDirac) · [SchrodingerJoin](Vendor/Whole/Jan01/SchrodingerJoin) | [The Standard Model Lagrangian](https://latticedefect.github.io/unified-field-lean/thesis10.html) | [record](docs/record/gravity.md) |
| the strength of light | [CuspDressing](Vendor/Whole/Jan01/CuspDressing) · [AlphaNetwork](Vendor/Whole/Dec31/AlphaNetwork) · [ThesisCh6](Vendor/Whole/Dec31/ThesisCh6) | [Why 137?](https://latticedefect.github.io/unified-field-lean/thesis6.html) | [record](docs/record/gravity.md) |
| particles and colour on `E₈` | [FourColours](Vendor/Whole/Jan01/FourColours) · [Leptons](Vendor/Whole/Jan01/Leptons) · [ThesisCh8](Vendor/Whole/Dec30/ThesisCh8) · [ThesisCh7](Vendor/Whole/Dec30/ThesisCh7) | [Why quarks have thirds](https://latticedefect.github.io/unified-field-lean/thirds.html) · [What makes things heavy?](https://latticedefect.github.io/unified-field-lean/chapter7.html) | [record](docs/record/gravity.md) |
| spinning bodies, qubits, epochs as curves | [SpinningTop](Vendor/Whole/Dec31/SpinningTop) | [The tennis racket](https://latticedefect.github.io/unified-field-lean/racket.html) | [record](docs/record/gravity.md) |
| positive geometry | [PositiveGeometry](Vendor/Whole/Dec25/PositiveGeometry) · [ArkaniHamed](Vendor/Whole/Dec28/ArkaniHamed) · [GrassmannCluster](Vendor/Whole/Dec26/GrassmannCluster) | [The amplituhedron](https://latticedefect.github.io/unified-field-lean/amplituhedron.html) | [record](docs/record/positive-geometry.md) |
| the Collatz map | [Collatz](Vendor/Whole/Dec27/Collatz) · [CollatzKnot](Vendor/Whole/Dec29/CollatzKnot) | [The Collatz map](https://latticedefect.github.io/unified-field-lean/collatz.html) | [record](docs/record/collatz.md) |

Every folder by subject is in [docs/ARCHITECTURE.md](docs/ARCHITECTURE.md#by-subject).

## The site

| Page | What it is |
|---|---|
| [Overview](https://latticedefect.github.io/unified-field-lean/overview.html) | everything on one page, each result linked to its Lean |
| [The whole story](https://latticedefect.github.io/unified-field-lean/story.html) | the project for somebody who has never seen it |
| [The gallery](https://latticedefect.github.io/unified-field-lean/gallery.html) | the figures, each tied to a theorem |
| [The notebook](https://latticedefect.github.io/unified-field-lean/notebook.html) | the running record, with the Lean statements it quotes and live figures |
| [The theorem graph](https://latticedefect.github.io/unified-field-lean/graph.html) | every theorem and what it uses |
| [The film](https://latticedefect.github.io/unified-field-lean/film.html) | the explainer, in five parts |
| [Every page](docs/record/pages.md) | the full list, with what each one proves |

## Searching

**A thing usually has several names here.** "Mass gap" and "past extremal" are one statement, and it is Ramanujan's bound on another step. Before deciding that something is absent, look up its other names in [the vocabulary](docs/SEARCH_VOCABULARY.md):

```bash
sh scripts/search_tree.sh find 'sigma model'
```

```bash
sh scripts/search_tree.sh @gap
```

The first finds the entries that mention a word. The second searches every file for all the names of one entry (it needs `ripgrep`).

## Ask the repository: the MCP server

[scripts/guide_mcp.py](scripts/guide_mcp.py) answers from the current pages and Lean, with no clone. With [uv](https://docs.astral.sh/uv/), in Claude Code:

```bash
claude mcp add unified-field-guide -- uv run --no-project https://raw.githubusercontent.com/latticedefect/unified-field-lean/main/scripts/guide_mcp.py
```

In another MCP client the command is `uv`, with the arguments `run`, `--no-project` and that address. `one_theory` gives the results line by line, `find` looks up a topic, `theorem` gives the Lean statement of a name, and `subjects` gives each subject's theorems and folders.

## Checking a theorem

[Verifying a result](README.md#verifying-a-result) has the commands. Build one module, never the whole repository: `lake build +FinalCheck` for the Riemann hypothesis, or the module of any theorem above, then `#print axioms` on its name. Inside Claude Code the repository's hook asks for
builds to go through `scripts/memguard.sh`, which is for macOS; elsewhere, build in your own terminal.
