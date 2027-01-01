# Scout of the cascade repository, 2027-01-01

Source: https://github.com/emad-ii/physics, the local copy (read only, nothing built there). Item 35 of `dag/plans/2026-12-31_emad_physics_list.md`.

**How it was read.** `Reflection/` but `Return`, and the `Eight*`, `Clocks`, `Roots`, `Occupation`, `Pairing`, `Transfer`, `PlaneRead`, `SignedAction`, `FreeFall`, `Mass` files of `Physics/Cascade/`: statements and docstrings. `FrameSigns`, `MetricTime`,
`OccupationRecords`, `OccupationSymmetry`, `ResonantMoments`: the same. The other files named in the order (`Quantum`, `Thermal`, `Scalar`, `Frame`, `Analysis`, `Inference`, `Bridge`, `Determination`, `Formulation`, `Limits`, the rest of `Derivations/`): docstrings,
and the statements where one looked useful; of `Formulation.lean` only the opening. Proofs: read for `Settling`, `PlaneConnection`, `EightGeometry.cone` and `CollisionOrbit.loss`, and not for the rest.

"Not found" is the result of the searches at the end, not a proof of absence. "Checked" is exact arithmetic in Python on the 240 roots or the points, not Lean.

## Real and missing, in order

| | idea | his statement | ours | the theorem for our objects, and why it is not trivial |
|---|---|---|---|---|
| 1 | **A closed world never settles.** Built here | `Derivations/Settling.lean:20` `settles`: a function of a flow with period 4π that has a limit is constant | `gravity_kms`, `primes_kms`, `gravity_clock` (`Dec31/ThermalFlow`), `Steady`, `gravity_not_counted` (`LeadJoins`), `surface_spectrum_vertical` (`Dec30/WaveSystem`). No recurrence found | `Returns.lean`, `Worlds.lean`. His period is exact; gravity's levels and `log n` need have none in common, so the return has to be proved, uniform in the moment and for two-time correlations |
| 2 | **The four colours of `E₈` are family, colour, left and right, and electric charge is the colour digit over three** | `Clocks.lean:229` `cells` (nine cells of 32 and 8 × 27), `:130` `(K + electric − joint) % 3 = 0`; `Grading.lean:101` `universal` | The glue: `RH.ColourGlue.e8_glue`, `roots_states`. The generation: `RH.ThesisCh8.gen16`, `t3`, `hyp`. Not joined. `electric_integral` has the quark charges put in | For every `x` of `E₈` in the coordinates of `gen16`: the digits of `x` on the `A₂` of places 0, 1, 2 (family), of places 5, 6, 7 (colour) and on the two `A₂` orthogonal to both, containing `±(e₃ + e₄)` and `±(e₃ − e₄)`, are a tetracode word, each nonzero word is met by 27 roots, and `3Q ≡` colour digit mod 3, `6Q = 3x₃ − (x₅ + x₆ + x₇)`. So a charge is fractional exactly when the state is coloured. Checked on all 240: `24 + 8·27`, `(digit, 6Q mod 6) = (0,0), (1,2), (2,4)`. The charge half is one line; the content is that the tree's tetracode, moved onto the tree's generation, is the matter table. The isometry to `colourRoot` has to be written |
| 3 | **The static gauge field is the connection of the two lowest waves** | `PlaneConnection.lean:109` `balanced`: constants and the moving pair in equal shares give the field at the midpoint; each alone is flat | `RH.GaugeUniverse.breathing`, `yangMills_iff`. No connection of a bundle of waves found | With shares `1 − a` and `a` of the two planes the projector's connection is `a g dg⁻¹`, so `breathing φ` with `φ = 2a − 1` up to the orientation of the frame: the place in the double well is the share of the moving pair, the two vacua are pure pairs and the static universe is the equal mixture. The shares and the sign were worked out by hand here; his file has equal shares only. Needs the lowest modes of `weyl_count` written out as `g` |
| 4 | **The Euler factor of a prime is light in a closed universe** | `EightGeometry.lean:215` `cone` (light joins two events iff `cos (t − s)` is their overlap), `:254` `denominator`, `det(1 − r U*V) = 1 − 2r cos θ + r²` | `RH.ChemicalPotential.pole_line`, `RH.DensityFabric.tempered_factor_eq_zero_iff`, `RH.TrappedLight.frequency_is_light` (light at a hole), `modes_frequency`, `modes_count`. On the three-sphere not found | `1 − 2cos θ e^{iτ} + e^{2iτ} = 2e^{iτ}(cos τ − cos θ)`: a pole of the factor at height `t` is light from the pole of `S³` reaching the class of Frobenius at the time `τ = t log p`, and `λ(pⁿ)/p^{n/2}` is the wave of frequency `n + 1`. Exact statement: for real `λ`, some real `τ` has `1 − (λ/√q) e^{iτ} + e^{2iτ} = 0` iff `\|λ\| ≤ 2√q`; and `sin θ/(cos τ − cos θ) = ½(cot((θ − τ)/2) + cot((θ + τ)/2))`, the two roots as two rays. Algebra each time; the content is the zonal wave on `lap`. Low: `pole_line` already has the angles |
| 5 | **Fourteen of the 24 ways see everything up to the quadrupole** | `FourteenEvents.lean:185`, `:204`: eight units and six half units, and no fewer | `RH.ThesisDirac.quad_inj`, on all 24 | A polynomial of degree at most 2 that vanishes on `±1, ±i, ±j, ±k` and the six `(1 ± i ± j ± k)/2` with signs not all equal vanishes on the sphere, and 13 points never suffice: `14 = 1 + 4 + 9`. Checked: rank 14 of 14; the 24 have rank 14 in degree 2 and 22 in degree 3. His count is of 8 × 8 matrices, where it is 55 numbers four at a time; that the same fourteen serve here is ours |
| 6 | **Breaking `E₆` to `SO(10)` frees the numbers, not the shape** | `Separation.lean:86` `counterexample`: 46 turns leave a second coupling | `RH.FamilyCoupling.one_coupling`, `masses`, `three_masses_iff` | Checked on all 81³ triples of our roots with the signed turns: those of `A₂ × E₆` leave 1 number, those of `A₂ × D₅` leave 16 (among them `16·16·10`, `10·10·1`, `1·1·1`, `1·16·16`), and in every one of them the three families are all different. The turns among the families are the same as before, so each number still multiplies a matrix that is `ε_abc v_c` up to signs of the fields, and the levels of one such number stay `0, m, m`. Three masses need the family symmetry broken, not `E₆`. In Lean: `Kept` of `Moves.lean` with fewer turns, and the family relations read off by themselves. **Corrected by `Jan01/FourColours/`**: 16 is the count for the finite group of signed turns; `SU(3) × SO(10)` itself leaves 7 (`seven_couplings`). And three masses need the family symmetry broken for the up quarks only; the down quarks have partners (`down_escapes`) |
| 7 | **The number of waves is the square of the frequency less the square of the spin** | `Physics/Cascade/Vacuum.lean:277` `4wₙwₙ₊₁ = 1/((n + 1)(n + 2))` | `modes_count` `ν²`, `weyl_count` `ν² − ¼`, `light_count_hand` `ν² − 1`, each proved alone | `ν² − s²` for one hand of spin `s`. Three cases are theorems; missing is the graviton's `ν² − 4` on the three-sphere, which needs the transverse trace-free tensors counted |

## Everything else

| idea | his statement | ours | verdict |
|---|---|---|---|
| one coupling of the 81; alternating with nothing assumed; 20 partners | `Identifications:114`, `Consequences:45`, `:77` | `one_coupling`, `masses` | ours already |
| squares of the turns force `x + y + z = 0` | `Rigidity:73` | inside `one_coupling` | ours already |
| a sign that no rescaling of the fields removes | `Trade:98` | `massMatrix_vol` | ours already: the signs are signs of the fields |
| additive charges kept by `A₂ × E₆` are one element killed by 3 | `Grading:101` | `e8_glue` | ours already, more exact |
| the clock `K = 5p − q`, levels `1, 1, 27, 27, 1, 27, 80, …` | `Clocks:229`, `Lattice:85` | `RH.ThesisCh8.Sept.design_moments` | ours already: for any clock `v` the moments are `60, 36, 30` times powers of `\|v\|²`. His has `\|v\|² = 42`, his "power 42": `2520 = 60·42`, `63504 = 36·42²` |
| 270 triples, 90 + 60 + 60 + 60 | `Roots:705` | `one_coupling` | nothing for us |
| the 81 as 10 edges, 5 stars, 46 points; kernel `3(10 + 5̄) + 6·1` | `Roots:401`, `SignedAction:140`, `Kernel:73` | `gen16_roots` | nothing for us: his pairing of six modes |
| 66 × 15 map, 30 + 51 | `EightBridge:84`, `Quotient:85` | none | nothing for us |
| transfer `sin²(9t/2)`, first full at `π/9` | `Transfer:445` | none | nothing for us: two levels 9 apart |
| half filling, `n = 4k` | `Sectors:52`, `Conservation:67` | with the `Return` agent | not looked at again |
| 64 = 55 + 9, the pulse, nine coordinates | `EightCurrent:440`, `EightPulse:118` | none | nothing for us: his eight modes |
| hypercharge and electric circles meet in three elements | `EightCircle:220` | `RH.CascadeBoxes.commutes_iff`, `six` | not found, small: the centre of colour |
| three moving and five fixed places | `Occupation:694` | `gen16_roots` | nothing for us |
| one representation of the exclusion rules | `Occupation:869`, `Quantum/Occupation` | `actualExteriorRootContraction_anticommute` | nothing for us |
| complex structure fixed up to sign by one reflection | `Occupation:310` | the two hands, `hands_curvature` | nothing for us |
| a spinor comes back after 4π and not before | `Spectrum:267`, `:379` | `weyl_count`; RestClock | small: the frequencies are half odd |
| `D² − 9/4 = n(n + 3)` | `Spectrum:46`, `Mass:27` | `weyl_count` | in row 7 |
| temperature on a free fall, no other | `FreeFall:466` | `balanced_iff`, `temperature` | ours already |
| thermal states, work, KL, uniqueness, limits | `Physics/Thermal` | `kms_iff`, `gibbs_eq_iff`, `gowdy_work_identity` | ours already |
| free field on the sphere, one pole, rotations | `Physics/Scalar` | `sphere_positive`, `sphere_one_pole` | ours already |
| the mirror `x − 2 mean(x)`; scores; answer patterns | `Physics/Frame`, `Inference`, `Opening`, `Alike`, `Opposite`, `Weights` | with the `Return` agent | nothing for us beyond that |
| polynomials on the sphere are dense | `Physics/Analysis` | completeness in `RadiationEntropy` | ours already |
| the same law in two codings | `Bridge`, `Determination`, `Formulation`, `Entries`, `Corollaries`, `LawReturn`, `PairReturn` | none | nothing for us: packaging |
| Newton, Lorentz, `c → ∞` | `Limits` | `newton_of_isGeodesic`, `hamilton_iff_lorentz`, `turn_to_rest` | ours already |
| reversing axes keeps the metric; 16 = 10 + 6 | `FrameSigns:90`, `:140` | the signs in `across_iff`; no frame count found | nothing for us |
| one slice does not know the sign of the rate | `MetricTime:149` | none looked for | nothing for us: a special metric |
| symmetric rule with one answer is the thermal state | `OccupationSymmetry:328` | `counts_iff`, `steady_known` | ours already, by the levels |
| pairs fix all moments when three gaps make a gap | `ResonantMoments:193` | `primes_counted`, `primes_settled` | nothing for us: needs his spectrum |
| counts of single places do not fix their own rate | `CollisionOrbit:446` | `gravity_not_counted` | the same lesson, on other objects |
| two clocks, `P/Q² = A/4`; no area law at one temperature; every coefficient occurs | `HorizonFlow:626`, `HorizonModes:226`, `:566` | `entropy_forced`, `area_is_shannon` | nothing for us |
| mass read from tides at a horizon | `Horizons:69` | with the closed-universe agent | not looked at again |
| a frame from a transition probability | `GravityFlow`, `QuantumSource`, `FrameTrace`, `ThermalSource`, `StepSix*` | `yangMills_iff`, `pulse_same_universe` | nothing for us: a source put in by hand |
| trace-free source from nine light tests | `NullData`, `NullInverse`, `NullEinstein`, `MatterDuality`, `Stress` | `einstein_from_light`, `quad_inj`, `across_iff` | ours already |
| hidden coordinates carried along, boosted, in time | `Hidden*`, `Moments`, `SecondTrace`, `EventMoments`, `RelativeFlow` | none | nothing for us |
| a kernel with the right moments that is not positive | `SplitMoments:197` | `born_negative`, `ghost` | ours already |
| charged doublet, its mass and precession | `SpinOrbit`, `Chiral`, `Signed*`, `Precession`, `Dirac`, `Rotation` | `minimal_coupling`, `turn_to_rest` | nothing for us |
| an `SU(2)` potential of degree 4 is `a + b\|z\|² + c\|z\|⁴` | `Higgs:133` | not found | nothing for us: no potential is used here |
| the root that joins colour to weak is one; `−1296` without the exchange | `ChargeLink:56`, `:83` | `charges_cancel` | nothing for us: ours cancels as it stands |
| spectra as limits of beats | `BeatSpectrum`, `BeatMass`, `AdvectedFlow` | with the friction agent | not looked at again |
| whole proper time is less than one turn | `Settling:118` | `@lightreach`: `conformalLength`, `life_of_lt`, `aeon_length` | ours already |

## Searches

`scripts/search_tree.sh find` (propagator), and `rg` over `Vendor`, `Ports`, `intake`, `docs`, `dag/plans`, some over `Vendor` and `docs` only, for: tetracode, `A₂⁴`, trinification, triality, 7-design, almost periodic, recurrence, settle, antipode, Green–Schwarz, ternary Golay, Eisenstein integers, Berry,
fractional and integral charge, `det(U − V)`, conformal time, conformally coupled, `E₈/(A₂ ⊕ E₆)`, Jacobi form, tetrad, sphaleron, arrow of time, form factor, information paradox, `5p − q`, `55 + 9`, `66 × 15`, `14 = 1 + 4 + 9`, `ν² − ¼`, `ν² − s²`, graviton on the sphere, Hopf, zonal, propagator and Euler factor,
Satake with light, quartic potential, 27 lines. For row 1 the nearest hit was `zeta_almost_periodic` (`Vendor/P2M`), a statement about the heat-flowed `ζ_t` at `t < 0`.
