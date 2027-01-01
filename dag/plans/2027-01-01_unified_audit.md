# Audit of the joins, and the list of what to wire (2027-01-01)

Tom, 2027-01-01: "please start going through the project and auditing and wiring this all up the unifed theory please".

Read from the source at `f893519fb` plus the working tree. Three counts, each from the files themselves:

- **Imports.** 19,162 modules. 192 under `Vendor/Whole` are not reached from `Vendor.lean`; about 130 of them are the AxiomWeil cone (`WeilFamily`, `DeuringCount`, `Sym10Weil`, `TowerShape`, ...), kept out on purpose
  because of the name clash, and some are other sessions' files being written now (`TorsionForms`, `TwinParity`, `LevelTheta`).
- **Folders nothing else imports:** 46. Five of those use nothing of the tree either, only Mathlib: `GoldenTwists`, `EnergyTime`, `VarietyZeros`, `EchoRay`, `Lerch`.
- **Named statements.** 2,757 named propositions; 1,623 are a hypothesis of some theorem. 216 of them have no parameters and have a proof here; **70 of those 216 still have theorems that were never given the proof.**
  This is a text count: it can list a theorem that was filled under another name, so each one is read before anything is written.

## A. Joins that close something (do first)

| # | what waits | what supplies it | state |
|---|---|---|---|
| A1 | `RH.DeepCentre.Centre.SymSquarePNT` (named, "not in the tree"): Birch and Swinnerton-Dyer's product at the centre waits on it | OpenAI's rank proof shows, for every elliptic curve over ℚ, that `log p` and the Frobenius angle are jointly equidistributed (`RADCOM/ST`: `Rotation.Haar`, `G.Full`, `Rotation.Trace`, produced by `C07.Stage.build`). Compiled here, never exported | **done** (join 843): `RH.CurveSatoTate.symSquarePNT`, `deepRHCentre_iff_conrad`, `Vendor/Whole/Jan01/CurveSatoTate/` |
| A2 | the one-link Wilson law sampled by primes, `RH.GLnGalois.wilson_of_wave`, rests on constantterm/gln | the same law of A1, for elliptic curves, with no hypothesis | **done** (join 847): `RH.CurveSatoTate.curve_wilson`, for the curve's angle group |
| A3 | `RH.WaveDoors.Moment`: "the tree has no closed group of the angles and no windowed mean" | A1 gives both, for curves | **done** (join 847): `AngleGroup`, `angleGroup_full`, `curve_second_moment_join` |

## B. Theorems never given a proof that is here

**Done** (join 843), `Vendor/Whole/Jan01/Supplied/`: Weil's and Li's criteria, `Ξ` Laguerre–Pólya, the height zeta's poles, `PsiPow`, the Barnes–Wall lock, `RankinDivisible`, and the two Deligne theorems on gln. Read and found filled already, by the `supply`/`tie_fill` macros or an unconditional form: `DeltaUniverse` (`delta_universes_gln`), `que_of_limits_noEscape` and `isTight_waveP` (`TreeStitch.WaveCopies`), `mertensSqrt_of_thesisRH` (`SorryLinks`), `zeros_time_reversal` (`TieOutFill`), `jensen_hyperbolic` (through `xi_laguerrePolya`). Left: `limitsAreArea_of_line` and `que_of_line` need three open inputs (`EvenWeylDensity`, `SymSqLine`, `CuspPart`) beside the two proved ones.

| statement proved | theorems still waiting |
|---|---|
| `RiemannHypothesis` (`RH.riemann_hypothesis`) | 26, among them `JensenHyperbolic.Polya.xi_laguerrePolya`, `PrimeErrors.mertensSqrt_of_thesisRH`, `SyntheticRR.LaugesenJoin` (13), `FormalConjectures.CriterionDoors` (`fcWeil_of_rh`, `fcLi_of_rh`), `BoundaryPoisson.poles_on_line` |
| `DeligneBound` (on constantterm/gln, accepted) | `DeltaUniverse` (4), `ShannonGravity.MatterFlip` (3), `LightVortex.PrimeReturn` (3) |
| `ExplicitFormulaQuarter` (`RH.DeepLine.explicitFormulaQuarter`) | 13 in `DeepLine` |
| `NoEscape`, `SymSqEntire`, `MellinShift`, `ProfileApprox` | `isTight_waveP`, `que_of_limits_noEscape`, `rankinDivisible_of_symSqEntire`, `limitsAreArea_of_line`, `que_of_line` |
| `ShenZhuZhuEnds` (`RH.CurvatureGap.shenZhuZhuEnds`) | `smallBox_of_szzEnds` and two more |
| `PsiBoundK`, `LcmBoundK`, `HeckeCriticalStrip`, `OverRationals`, `FreySzpiro`, CM and totally real Dedekind zeros | one or two each |

## C. Folders with no link

**Done** (join 847), `Vendor/Whole/Jan01/IslandJoins/`: `Lerch` to `GoldenResidue` (`golden_ends`), `EchoRay` to `LightVortex.ReturnFactor` (`echo_euler_factor`). Left, with the reason: `EnergyTime` (its three constants, `h/2`, `ħ/2` and the flip `h/π`, answer three questions; no theorem here takes one to another), `VarietyZeros` (needs an elliptic curve as one of OpenAI's functors of points), `GoldenTwists` (the twists' Sha is a prediction, join 572).

`EnergyTime` (spread times lifetime) to the one definition of a quantum world, `RH.FrontPage.World`; `EchoRay` to the rays of the tree's metrics; `Lerch` (`L′(χ₅, 0) = log φ`) to the golden surface; `VarietyZeros` to `WeilRH`; `GoldenTwists`.

## D. Records

**Done** (join 847): a STATE row for each of the 11 folders, from its joins-record section and module headers. `PositroidBoundary` is only partly built (`CWLarge`, `CWThreeSix`, `Eulerian` not) and not in `Vendor.lean`; its row says so.

- 11 folders with no row in `dag/STATE.md`: `PositroidBoundary`, `PerfectCodes`, `ComputableEq`, `DedekindGalois`, `EdgeModes`, `GLnHasseWeil`, `GLnLanglands`, `JL167`, `JLEveryLevel`, `ThesisCh10`, `ThesisCh4`.
- `dag/graph.jsonl` is behind by 885 modules. The update runs many Lean processes: for a quiet time.

## Still missing, with no supplier found

A Hecke object in Wilson's theory at weak coupling; quantum Yang–Mills on a dynamical metric; Lindenstrauss's theorem (`VagueLimitsAreArea`), what is left of Root I's inputs; the gap at weak coupling and its transport to `ℝ⁴`.
