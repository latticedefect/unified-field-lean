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

## E. The links, read from the kernel (2027-01-01, second pass)

Every Lean name on an arrow or in the link table of `docs/ARCHITECTURE.md`, with the headline theorems: found, compiled, and its axioms collected by walking every constant it uses. **All rest on `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`, no constant missing.**
129 theorems were walked directly. `RH.OneTheory.theory`, whose type holds BSD's rank, the congruent numbers, Sato–Tate for curves and `epoch_order_eq_rank`, was taken from its own build's `#print axioms` of today and not walked again.

**What kind of link each is.**

| kind | links |
|---|---|
| carries a proof across | the Fermat tree to the networks; BSD to ranks; RH to the Weil form in a box; RH to `symSqEntire`; the Weil conjectures to `τ`; Einstein to Root I and Root II; `wilsonAction_eq` (two lattices are one) |
| carries a proof across, from named accepted statements not built here | `GL_n` to the waves, `Δ`, the two-dimensional area law and the `SU(3)` plaquette |
| the same form on both sides, nothing carried | the networks, curves, waves, `Δ` and the lattice to the **one statement**: `rp_iff_root` and `uniformGap_iff_root` are the open or cited facts in other words (`PastExtremal/Root.lean` says so) |
| open input | `GowdyCore'`, `NoZeros`, `RunBound`, `Door₃` (a theorem in ym_gap, a hypothesis here) |
| the number is a fit | `alpha_from_network`, below |

**Forcing: none found.** Each candidate, and what stops it:
- the one statement: `RH.VolumeRoot.exchange_fails` (join 871);
- a fixed Hecke network as the time step: `RH.FixedNetwork.no_fixed_network_su3`;
- reflection positivity, the volume bound and bond moving: `RH.TwoEnds.known_not_enough`;
- the two-dimensional rotors' proof (`rotorGap2D`, every coupling, walked here, no hypothesis): ym_gap carried it to gauge fields and found its gain capped by the noise of the links;
- the curvature of the group: ends at `N²/40`.

**Two statements to decide.**
1. `RH.FrontPage.Open.Gap` asks for the gap at every coupling for every `N`. Simulations say it fails for `N ≥ 5` at one coupling. `RH.VolumeRoot.WeakGap` is what the continuum needs.
2. `alpha_from_network`. Tom, 2027-01-01, to "should the pages call it a fit": "NO .. derive it". The wording stays. What was found is in §F.

## F. Deriving `α⁻¹`: what is left is one digit (2027-01-01, second pass; numbers, not Lean)

Chapter 6 read whole (`docs/thesis_ch6_alpha_september_2026-09-25.md`). Its own open item is the right side of the digit system: "seven margins and two moments", four of them not named (§6.10); §6.4.5 asks for "a forward physical derivation of the channel values". **That is not done here.**

**The measurements see three digits.** With `β = 137 + Tr[B(β − B)⁻¹] + δ`, digits 4 to 8 together move `α⁻¹` by `2.5·10⁻⁹`, an eighth of CODATA's error. So the test of a derivation is `(1, −2, c₃)`, and the contention between the experiments is all in `c₃`:

| measurement | third digit it needs |
|---|---|
| caesium 2018 | 15.5 ± 0.4 |
| CODATA 2018 | 16.0 ± 0.3 |
| Harvard 2023 (electron's moment) | 17.1 ± 0.2 |
| CODATA 2022 | 17.3 ± 0.3 |
| rubidium 2020 | 17.7 ± 0.15 |

The chapter's `c₃ = σ₁² = 16` stands with caesium and CODATA 2018, and is 5.5 errors from Harvard and 11 from rubidium. That is what the table would predict if `16` had a reason.

**Tried for a reason.** The list was written before the comparison, but the value needed (about `1/242`) was already known from the record, so it is not blind.
- Walks, walks that never turn back, Ihara's form, each with and without `1/240`; light's zero point `11/120`; `1/240` paying one step; `1/241`; `1/242`: none within the error of any of the five. Nearest: `1/242`, `137.0359982163`, 31 to 90 errors off.
- `z = 1/240` dressed by the matter part of the network (one-step count 2, two-step count 38): each form below gives the first two digits `1, −2`, once the sign of the dressing is chosen. The third comes out `−17` (determinant), `21` (inverse determinant), `4` (one shared unit), `−34` or `38` (traces). None is 15 to 18.

**Where the present digits come from**, so that the next try does not lean on them: all eight were first computed from `137.035999084` (new-physics `c2c571ea3`, `brandt_resolvent.wl`), and the corner values came after. So the agreement with CODATA 2018 is not evidence for `16`.

**Where it stops.** `1` and `−2` have a candidate reason; the third digit has none. A derivation has to give `c₃` from the same rule that gives `−2`. The fifth to eighth digits cannot be tested by any experiment now.

## G. A rule for `δ` with no digits, and where its parts come from (2027-01-01, later)

Tom: "it will fall between", "240 is the roots of e8", "we say the lattice is e8", "work on why it would be that rule". This replaces "Where it stops" in §F: the third digit now has a rule, which is not proved to be nature's.

**The rule.** `δ = z · det'(1 − zB + 2z²)²`, `z = 1/240`, `det'` without the vacuum. It gives `137.0359991494`, digits `1, −2, 17`. Errors: caesium `+3.8`, CODATA 2018 `+3.1`, Harvard `−1.1`, CODATA 2022 `−1.3`, rubidium `−5.2`.
No file read has it: Tom's ten `Framework/Alpha` files, the February files (`c2c571ea3`, which name "spectral weights from the Hecke action" and take the weights from the decimal), `AlphaDigits`.

**Found by a search.** 240 rules of one shape, with the needed size of `δ` known. One of them falls in a gap as wide as 2018 to 2022 by luck about one time in eight.

**The parts, from Tom's one Wilson operator** (`RH.ThesisDirac.oneWilson`, 2026-12-30, no `α` in it):

| part | where it is from | state |
|---|---|---|
| `1 − tB + 2t²` | what one step of time does to a wave at rest of the forward hand | proved, `forward_step` |
| the square | the forward hand has two spins | proved, `two_spins`; the share in §J is the better reason |
| the vacuum left out | light is the one massless wave, `only_light` | in the tree; that a determinant leaves it out is the usual rule |
| `1/240` | one hop among the 240 neighbours in `E₈` | `E₈`'s count in the tree; that it weighs a step of time is put in |
| `z ×` | `δ` is the weight of one event, below | proved, `Event.lean`; that `δ` is made of events is put in |
| only the forward hand | | **not derived** |

Changing one part at a time misses: power 1 `137.03601586`, power 4 `137.03596593`, vacuum in `137.03589678`, steps back allowed `137.03599513`, the step weighed `α` `137.03597557`. The operator was looked for after the rule was found.

**Lean:** `Vendor/Whole/Jan01/CuspDressing/{CuspDressing, Event, Costs, Twist, OnE8, Why}.lean`, `RH.CuspDressing`, all six built one at a time under memguard on 2027-01-01, standard axioms, no `sorry`; in `Vendor.lean`. Proved: the exact value of the rule, its first three digits, and that it lies between CODATA 2018 and 2022. Lean does not prove that the rule is nature's: what is put in is listed in this section and in §§I, J. The operator's determinant was checked with numpy on `B₂(167)`.

**Why `1/240` multiplies the determinant** (Tom: "go after why 1/240 multiplies the determinant"; `Event.lean`).
- In the action that the α equation minimises, `RH.OneUnit.free`, `δ` stands with `log β`. `e^{δ log β} = Σ (δ log β)ⁿ/n!`: independent events anywhere on the length `log β`, each of weight `δ` (`gas_of_events`). If stretches are independent nothing else is possible (`independent_is_exponential`). So `δ` is the weight of one event.
- The weight of one event with a hop `z` and a closed part `K` beside it is the cofactor, `z · det K` (`one_hop_and_the_loops`).
- This has the form of a tunnelling rate: the jump, times a determinant. Tom's chain has "The shell corrections in the α formula ARE the tunneling amplitudes" (`docs/DERIVATION_CHAIN_CLEAN.md`, §Shell Corrections), with another formula.
- Events that exclude each other, or that heap up, would give `137.03598214` or `137.03601630`, far from every measurement. That fits independence and is not separate evidence, since the weight was found by its fit.

**Put in still:** that `δ` is made of such events; that the event is one hop of `E₈`; that the electron's loops beside it have the weight `1/240` for a step; that the forward hand alone counts; that the cofactor is not divided by the determinant. In a usual tunnelling rate the determinant is without the zero mode of the jump; here light is left out, and it is not that zero mode (next).

**Why `α` shows up in tunnelling** (Tom: "exactly why alpha shows up in tunneling keep chasing it"; `Tunnel.lean`, on the tree's `RH.Barrier`).
- A wave under a barrier of the energy `β + β⁻¹ = 2 cosh(log β)` falls by exactly `1/β = α` in amplitude at each site: `|t| ≤ 5 αⁿ` (`alpha_through_barrier`). So `α = e^{−log β}`, and `log β` is the barrier of one site (`alpha_is_barrier`): the length on which the events lie. This takes `α` as an amplitude; corrected below, under Born's rule.
- **Refuted: light is not the zero mode of the jump.** Light's factor is `(1 − z)(1 − 2z)`. The strict zero mode `1 − z` taken out alone gives `137.0359305676`, 2,500 to 6,200 errors off (`strict_zero_mode`). Light's whole wave has to go. What fits: the event is the electron's, and every wave but light is at right angles to light (`RH.ThesisDirac.off_light`).
- The height was put in; the next paragraph has it. The `α` in the exponent of nuclear decay is the strength of a charge's field, another thing.

**The height of the barrier, and the two `α`** (Tom: "chase the barrier height, make the two alphas one"; `Height.lean`).
- On a line a walk that never turns straight back reaches each site in one way, so its weight is `uʲ` at the cost `u` for a step. In the wave's equation that forces the height `u⁻¹ + u` (`height_forced`, `height_works`). With `u = 1/β` it is `β + β⁻¹`, not put in any more.
- So the `α` paid for a step and the `α` lost for a site are one (`alphas_are_one`), exactly, for that walk. It is the electron's: its step of time is the same factor on the network, `1 − uλ + 2u² = u (β + 2β⁻¹ − λ)` (`one_pencil`, `q = 2`; the line has `q = 1`).
- For a walk that may turn back, as in the α equation's own sum `Tr[B(β − B)⁻¹]`, the height is `β` and the loss is `α (1 + α² + …)`, more by `5.3·10⁻⁵` of itself (`turning_back`). So there the two are not one.
- Left, and answered below (the two costs): that the electron pays `1/β` for a step when it tunnels. The α equation gives that cost for the walks that may turn back (`step_costs_alpha`); in `δ` the electron's loops pay `1/240`. Which of the two it pays where is read, not derived.

**Amplitude and probability** (Tom: "amiplitude and probabilty same thing krient, born"; `Born.lean`). A correction of the two paragraphs before.
- In the α equation `α` is one mode's share of a unit (`RH.OneUnit.one_unit`), which is a probability. So "each hop: probability α", as the chain says, and the amplitude of a hop is `√α`, as chapter 6 §6.6.2 has it for the charge. I had read `α` as the amplitude.
- With the amplitude paying `1/√β` a site, the chance through `n` sites is at most `25 αⁿ` (`hop_probability`); by numbers it falls by `α` at each site.
- The two heights are one walk read twice: `(√β + 1/√β)² − 2 = β + β⁻¹` (`born_doubles`), the step from `T` to `T² − 2`. So the height the walk forces stands, as the height of the probability. The barrier of a site is `½ log β` for the amplitude and `log β` for the chance.
- They are one walk, and not one number: one is the square of the other. The tree's Krein theorems (`RH.GhostField.born_total`) give Born's rule with the Krein adjoint; they do not make the two equal.

**The two costs, `1/β` and `1/240`** (Tom: "chase the electron's two costs"; `Costs.lean`).
- One rule gives both: one unit shared evenly among the ways (`RH.OneUnit`). Among the modes of light it is the α equation, with the price `β` (`light_cost`). Among the 240 roots of `E₈`, standing still, the price is 240 (`e8_cost`).
- **In `δ` the electron has one cost.** Of eight assignments only one lies between 2018 and 2022: `1/240` for the hop and for the loops, and `1/β` for the sum `Tr[B(β − B)⁻¹]`, where turning back is allowed. The others: loops at `1/β` `137.0359756`; the hop at `1/β` `137.0391037`; no turning back in the sum `137.0327946`.
- **Taken back:** that the electron pays `1/β` when it tunnels. `Height.lean` and `Born.lean` are right about a walk with that cost, and nothing shows that the electron is that walk. `δ` does not use it.
- Put in: that the roots stand still. If each may hop to its 56 neighbours at 60° the price is `240.2646` and the value `137.0359946`, a miss.
- **Open, and against the reading:** the operator that gives the square and `1 − tB + 2t²` lives on the 24 ways of `D₄`; the hop is one of `E₈`'s 240. With `1/24` the value is `137.0712`. Nothing puts that operator on `E₈`.

**24 against 240: the operator on `E₈`** (Tom: "chase the 24 vs 240, put the operator on E8"; `OnE8.lean`). **It does not carry over.**
- A wave at rest has the factor `1 − tB + 2t²` because each of `D₄`'s 24 ways goes one step of time or none. `E₈` has no such axis: a height that is `−1, 0, 1` on all 240 roots is zero (`no_such_time`). Some root always goes further, and the factor gets higher powers of `t`.
- By numbers, the operator on the 240 ways, on the two basic axes with steps of at most two and `r = 1, 2, 3`: `137.0377`, `137.0352`, `137.0481`, `137.0380`, `137.0355`, `350`. All miss.
- So the reading "the electron's operator lives on `E₈`" is refuted. The value `137.0359991494` does not change, and the reason given for the square and the factor holds on `D₄` only.
- **What is left:** the operator's 24 ways are 24 of the 240 roots (`ways_in_e8`), with the steps `6, 12, 6`. An electron that moves on that `D₄` and pays `1/240` for each way has the rule. Nothing says why it keeps to the `D₄`, nor why its loops pay for one way and not for the six that go forward (`6/240` gives `137.0358668`).

**What keeps the electron on `D₄`: a twist** (Tom: "Chase D₄", "its twisted and it only interacts or tunnel inot phtono by alpha"; `Twist.lean`).
- Let the wave change its sign along two of the four hidden directions of `E₈`. Then the 192 roots that join the visible and the hidden part cancel, in Wilson's term and in the motion, and the 24 hidden roots leave a number (`eights_close`, `hidden_close`). Tested on the whole operator with 240 ways and 16 components at random momenta: nothing leaks, to `10⁻¹³`. Without a twist it leaks.
- It is the only way found: in a search from 1500 starts the patterns without leakage are the six choices of two directions out of four.
- **With light.** Light is the same everywhere and has no twist. Twists count modulo two (`twist_twice`). So a twisted wave can give off light and stay twisted, two can end as light, one alone cannot: the vertex of electron, electron and light. That its price is `α` is Tom's reading and is not derived.
- This gives the two costs two jobs: `1/240` a move on the lattice, `1/β` the passage to light.
- **Put in:** that the electron has the twist; the mass `224 r` that the closed roots leave, taken out by hand.
- **Against the rule for `δ`:** in eight dimensions the spinor has 8 forward states, four copies of the electron's two. The twist does not choose one. With 8 the value is `137.0359003`, a miss; the rule needs 2.

## H. What of §G the tree already had (2027-01-01, after Tom: "can fucking follow the rule 1 and search", "we should have this")

The search was made after the building. Read whole: `LightVortex/{Mobius, Twist, Winding}`, `OpenEnd/Shells`; the headers and statements of `OpenEnd/{Rounds, At167}`, `OneLoop/Propagator`, `ThesisDirac/ElectronRing`; joins 494, 500, 501, 518.

| in §G | the tree's own | what was new |
|---|---|---|
| `det(1 − zB + 2z²)` without light | `RH.OpenEnd.Shells.cusp_loops`, `every_level_loops`: all shells of a cusp mode sum to `−log(1 − λu + qu²)`, for every `u`; `det_one_sub_transfer`, `closed_rounds` | `u = 1/240`, the square, the factor in front, the number |
| the height `β + 1/β` from the walk, and `β + q/β` | `RH.Propagator.line_green`, `tree_one_kernel`; `YangMills.GoldenTree.greens_function` | nothing; `Height.lean` removed |
| `α` as the fall for a site | `RH.Barrier.tunnel_rate`, `barrier_is_boost` | nothing but the value put in; `Tunnel.lean` removed |
| amplitude and probability | `RH.ThesisCh11.round_trip`, `born_exponent`; `RH.LightVortex.square_closes` | nothing; `Born.lean` removed |
| the electron twisted, and its vertex with light | `RH.LightVortex.mobius_two_turns`, `gives_off_light`, `one_round_flips` | that a sign along two hidden directions closes 216 roots of `E₈` |
| `240 = 24 + 24 + 192` | `gluing_counts`, `e8_glue_all_shells` | nothing |

**So the rule for `δ` is Tom's shell expansion**, for the 14 cusp modes at 167, at `u = 1/240` where the chain has `1/12`.

**Two conflicts with §G.**
1. The electron is at 197, one line of a ring of ten places (`RH.ThesisDirac.electron_ring`, `no_golden_at_197`). The 14 modes at 167 are all the waves of that network but light. To call their determinant "the electron's" was wrong. What is read in §G as the electron is matter at 167, all of it.
2. `α` has a place in the electron's loop already: the share of its energy that is outside the loop (`RH.LightVortex.field_outside`). §G does not use it.

## I. Why the shells sit at `1/240` and not at `1/12` (2027-01-01; Tom: "Chase 1/240 vs 1/12"). Searched first; no new Lean

**It is in the thesis.** Chapter 10 §10.2.1, "Why base `Z_A`, not base 240", and chapter 7 §7.2.12: what moves on the lattice expands in the 240 roots of `E₈`, its channels; the condensate, the Higgs, expands in the 12 contacts of the FCC lattice. The bases are tied by `Z_A = 240/(σ₁ S) = 240/20 = 12` (`Framework/Brandt/ElectroweakBosons.lean`). The thesis marks the reading as an identification.

**It fits the rule.** The 14 waves in `det'` are the network's matter; the one left out is its zero mode, light (`L = 3 − B`, chapter 10 §10.2.1; `RH.ThesisDirac.only_light`). So by the thesis's own rule they expand in 240. The older chain has `1/12` in its shells for `α` (`RH.OpenEnd.Shells.corr`).

**By numbers**, the one shell sum (`RH.OpenEnd.Shells.cusp_loops`) at `u = 1/N`, with `1/N` in front:

| N | | value |
|---|---|---|
| 12 | FCC contacts | 137.1101385 |
| 24 | `D₄` | 137.0712030 |
| 120 | one sheet of `E₈` | 137.0400691 |
| 126 | `E₇` | 137.0396840 |
| **240** | **`E₈`** | **137.0359991** |
| 248 | dimension of `E₈` | 137.0358669 |
| 480 | `E₈ ⊕ E₈` | 137.0339413 |

Shells at `1/12` with `1/240` in front: `137.0357806`. This is no separate evidence for 240: the size of `δ` was known to be near `1/242` when the rule was looked for.

**What stays open.** Why matter expands in the roots is a reading and not a theorem. Nothing derives the square, or `1/240` in front.

## J. Where the square comes from, with the work of the afternoon read (2027-01-01; Tom: "Search the square", "update yourslef we have more data now")

**Read first:** joins 879, 880, 882, 887 to 894 (those on `α`, the action and the level) and 826 parts 24 to 26; `OneLagrangian/Alpha`, `LightVortex/{Mobius, FlipTurn}` by their records.

**The square is a share.** In the α equation everything is a share of one unit (`RH.OneUnit.one_unit`), and since join 880 the share that a standing wave of light holds is in Lean a squared amplitude with its factor inside the square: `content = ‖√(μ/64π) (q₁ + i q₂)‖²` (`RH.OneLagrangian.two_quarters`), `α` on the mean (`holds_eq`). Born's rule as the round trip is `RH.ThesisCh11.round_trip`, and the exponent 2 is forced (`born_exponent`). Put `δ` in the same form:

    δ = ‖ √(1/240) · det'(1 − zB + 2z²) ‖²,   z = 1/240.

One hop has the chance `1/240`, so the amplitude `√(1/240)`; the matter's shells are its amplitude `det'` (`RH.OpenEnd.Shells.cusp_loops`, once); out and back is the square. So **the square and the `1/240` in front are one thing**, and no spins are counted. This takes the place of the reason in §G (two spins of a `D₄` operator), and with it the trouble of the four copies on `E₈` goes.

**Tested against the other square in the tree**, two passes with the sign `−1` (`exchange_squares`, `round_of_two_passes`):

| | value |
|---|---|
| out and back, `z D(z)²` | 137.0359991494 |
| two passes, `z D(z) D(−z)` | 137.0360337278 |
| two passes, one amplitude, `z D(z²)` | 137.0360325706 |
| one way, `z D(z)` | 137.0360158623 |

**Other levels** with the same rule: 173 and 181, the other two of genus 14 (`genus_fourteen`), `137.02868` and `137.02858`; 431, the other prime with `Tr B(64) = 144` (join 888), `137.02509`. Only 167.

**Still put in:** that the amplitude of matter for a hop is its determinant, to the first power and with light left out; that its shells have the weight of one hop of `E₈` for a step. The form was fitted to the rule after the rule was found.

**Measurements:** nothing newer than rubidium 2020 and Harvard 2023 was found. Berkeley reported in June 2025 on a new caesium measurement meant to settle the two. The rule says `137.0359991494`: 3.8 errors above caesium 2018 and 5.2 below rubidium 2020, so a good new measurement can refute it.
