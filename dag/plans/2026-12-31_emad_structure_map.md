# His cascade, our theorems: the map

Tom, 2026-12-31: "I like his structure of breaking down physics so its good to go through his stuff and link".

His structure is https://github.com/emad-ii/physics at `d4ce3d181` (Emad Mostaque): six steps to one law, then physics by subject. This goes through it in his order and puts our Lean beside each step. The list of what to mine is `2026-12-31_emad_physics_list.md`; this is the map.

**How to read it.** "Who has more" compares the two statements and not the proofs. *His only* and "not found" mean that a search by object on 2026-12-31 found nothing here; they are not proofs of absence. His links are to his commit, ours to the line in this tree. His Lean was read and not built here; his CI passes on that commit. Every name of ours below was looked up in its file by script when this was written.

**What is good in his structure.** One spine, each step using only the ones before it; every subject has its place on it; and each box says what it needs. Ours has more theorems in most boxes, and no such spine.

**What his headline does and does not say.** "One consistent inference entails one law" uses the inference only for the fact that something exists. The six equations are put in, and the content is that they have one solution. So the spine is an order of subjects. It does not derive physics from logic.

## The spine

| His step | His Lean | Ours | Who has more |
|---|---|---|---|
| 1. Every finite pattern of yes and no | [Physics/Inference/Context.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Inference/Context.lean#L42-L49) | No counterpart. It carries the word "inference" into the system and no physics. | *his only* |
| 2. A pairing and a reflection, which give the Lorentz metric | [Physics/Cascade/Opening.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Opening.lean#L18-L40) | Light cone of the hop between the twelve neighbours: [`light_cone`](../../Vendor/Whole/Dec30/ThesisDirac/FccDirac.lean#L101). His comes from symmetry of a score, ours from the lattice. | different roads |
| 3. Four dimensions | [Derivations/FourDimensions.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Derivations/FourDimensions.lean#L899-L900) | Below four a vacuum is flat: [`flat_of_isVacuum_three`](../../Vendor/Whole/Dec24/GravityLaw/Identities/LowDim.lean#L114). In four alone light feels no pull as it is shrunk: [`dimension_pull`](../../Vendor/Whole/Dec29/SpinSlip/PullSource.lean#L106). | both (2026-12-31): [`only_four`](../../Vendor/Whole/Dec31/CascadeBoxes/OnlyFour.lean), for the two first tensors of Lovelock by their formulas; for every response that is a form: [`only_four_all`](../../Vendor/Whole/Dec31/CascadeBoxes/OnlyFourAll.lean); his class has also torsion |
| 4. Einstein's vacuum equations | [Equations](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Equations.lean#L378-L390) | Spinning holes solve them: [`kerr_isVacuum`](../../Vendor/Whole/Dec24/GravityLaw/KerrVacuum/Vacuum.lean#L110). They follow from light and a source that is kept: [`einstein_from_light`](../../Vendor/Whole/Dec30/WaysJoins/LightEinstein.lean#L99); from the 24 ways of the lattice: [`ways_give_einstein`](../../Vendor/Whole/Dec30/ThesisDirac/WaysEinstein.lean#L321). A quantum lattice follows them as ħ → 0: [`rootIIVacuum`](../../Vendor/Whole/Dec30/EinsteinLimit/Vacuum.lean#L232). | **ours** |
| 5. Scalar field correlations | [Physics/Scalar/Selection.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Scalar/Selection.lean#L418-L427) | The negative half: a second pole is a ghost, [`krein_index`](../../Vendor/Whole/Dec28/GhostField/GhostField.lean#L200), [`born_negative`](../../Vendor/Whole/Dec28/GhostField/GhostField.lean#L302). Reflection positivity we have for the lattice: [`wilsonExpectation_reflection_nonneg`](../../Vendor/Whole/Dec24/OpenaiLawBridge/Slice.lean#L331). The free field on the sphere is not found. | both (2026-12-31): [`sphere_positive`](../../Vendor/Whole/Dec31/CascadeBoxes/SphereField.lean), every dimension and mass, by the mirror, and only one pole: [`sphere_one_pole`](../../Vendor/Whole/Dec31/CascadeBoxes/OnePole.lean) |
| 6. One curvature scale, Λ = 3H² | [Derivations/FixedLambda.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Derivations/FixedLambda.lean#L214-L217) | Λ is constant in every dimension from three: [`schur`](../../Vendor/Whole/Dec24/GravityLaw/Identities/LowDim.lean#L166); with a source: [`source_conserved`](../../Vendor/Whole/Dec24/GravityLaw/Identities/Bianchi.lean#L393). | **ours** |

## Spacetime, curvature, waves

| His step | His Lean | Ours | Who has more |
|---|---|---|---|
| Newton, Poisson | [Limits.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Limits.lean) | [`newton_of_isGeodesic`](../../Vendor/Whole/Dec24/GravityLaw/Linearised/Newton.lean#L385), [`einstein_dust_iff_poisson`](../../Vendor/Whole/Dec24/GravityLaw/Linearised/Newton.lean#L247), [`inverse_square_law`](../../Vendor/Whole/Dec24/GravityLaw/Linearised/Newton.lean#L476) | ours has all ten components and the inverse square law; his has error bounds |
| Friedmann | [Derivations.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Derivations.lean#L209-L215) | [`einstein_iff_turning`](../../Vendor/Whole/Dec24/GravityLaw/Friedmann.lean#L40), [`static_universe_iff_extremal`](../../Vendor/Whole/Dec24/GravityLaw/Friedmann.lean#L110) | **ours** |
| Hole with Λ > 0 (Kottler) | [Derivations/Gravity.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Derivations/Gravity.lean#L148-L158) | Λ < 0, every dimension: [`isEinstein_hole`](../../Vendor/Whole/Dec24/GravityLaw/AdsHole/Einstein.lean#L176). With spin, Λ = 0: [`kerr_isVacuum`](../../Vendor/Whole/Dec24/GravityLaw/KerrVacuum/Vacuum.lean#L110). Λ > 0 with no mass: [`deSitter_flat_isEinstein`](../../Vendor/Whole/Dec24/GravityLaw/Friedmann/Solutions.lean#L256), [`deSitter_closed_isEinstein`](../../Vendor/Whole/Dec24/GravityLaw/Friedmann/Solutions.lean#L279). **Λ of either sign, with a mass, in every dimension** (2026-12-31): [`isEinstein_hole`](../../Vendor/Whole/Dec31/DeSitterHole/Metric.lean#L86), [`lapse_forced`](../../Vendor/Whole/Dec31/DeSitterHole/Metric.lean#L118); its two horizons: [`static_iff`](../../Vendor/Whole/Dec31/DeSitterHole/Horizons.lean#L51), [`two_horizons`](../../Vendor/Whole/Dec31/DeSitterHole/Horizons.lean#L65), [`hole_is_hotter`](../../Vendor/Whole/Dec31/DeSitterHole/Horizons.lean#L121) | **ours**; his also has a charge |
| Two polarisations | [Derivations/Polarization.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Derivations/Polarization.lean#L250-L250) | [`spin_two`](../../Vendor/Whole/Dec24/GravityLaw/Linearised.lean#L57) (helicity ±2, modulo gauge) | both |
| An exact wave, and what one observer cannot know | [Derivations/VacuumWave.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Derivations/VacuumWave.lean#L331-L331) | The wave is ours. An exact vacuum wave written out (one shape, `Q = 0`), each point of the circle different: [`wavy_isVacuum`](../../Vendor/Whole/Dec24/GravityLaw/Gowdy/Example.lean#L217); the quantum lattice follows every Gowdy vacuum metric in the table, both shapes: [`everyVacuum_rate`](../../Vendor/Whole/Dec30/EinsteinLimit/Vacuum.lean#L161). His one-way wave is the case of constant `k` of [`ricci_ks_eq_zero`](../../Vendor/Whole/Dec24/GravityLaw/MyersPerryVacuum/KerrSchild.lean#L244), where only `□H = 0` is left (read off the hypotheses, not written as its own theorem). Weak waves: [`planeWave_vacuum_iff`](../../Vendor/Whole/Dec24/GravityLaw/Linearised/PlaneWave.lean#L154). Crossed pulses focus like matter: [`waves_focus_as_matter`](../../Vendor/Whole/Dec25/PenroseFocusing/Lens.lean#L126). Waves on the lattice: [`waves_part`](../../Vendor/Whole/Dec30/WaysJoins/WaveSpeed.lean#L296). What a past light cone holds: [`coneRegion_closed`](../../Vendor/Whole/Dec24/GravityLaw/HoleLimit.lean#L110). Not found: two vacua equal along an observer's whole past and different after. | both (2027-01-01): [`one_observer`](../../Vendor/Whole/Dec31/CascadeBoxes/OneObserver.lean) |
| Twenty numbers of curvature, ten of them tidal | [Derivations/TidalObservers.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Derivations/TidalObservers.lean#L113-L125) | In three dimensions Ricci is all: [`riemann_three_determined`](../../Vendor/Whole/Dec24/GravityLaw/Identities/LowDim.lean#L100). In every dimension the symmetries that make the count: [`riemann_antisymm`](../../Vendor/Whole/Dec24/GravityLaw/Identities/Riemann.lean#L46), [`riemann_bianchi_first`](../../Vendor/Whole/Dec24/GravityLaw/Identities/Riemann.lean#L146). The count of twenty and the reading by observers are not found. | both (2026-12-31): [`twenty`](../../Vendor/Whole/Dec31/CascadeBoxes/TwentyNumbers.lean), `vacuum_ten`, `tides`; his has the boosted observers |
| Curvature's own evolution | [Derivations/BianchiEvolution.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Derivations/BianchiEvolution.lean#L66-L66) | The identity it rests on: [`riemann_bianchi_second`](../../Vendor/Whole/Dec24/GravityLaw/Identities/Bianchi.lean#L107) | both (2027-01-01): any dimension, [`evolution`](../../Vendor/Whole/Dec31/CascadeBoxes/CurvatureEvolution.lean), `no_source` |
| Temperature of the vacuum, T = H/2π | [Determination.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Determination.lean#L771-L774) | Accelerated observer: [`unruh`](../../Vendor/Whole/Dec24/GravityLaw/Bogoliubov/Rindler.lean#L175). Hole: [`hawking_number`](../../Vendor/Whole/Dec24/GravityLaw/Bogoliubov/Fock.lean#L223). De Sitter space closes smoothly at `H/2π` (2026-12-31): [`deSitter_temperature`](../../Vendor/Whole/Dec31/DeSitterHole/Horizons.lean#L179). A quantised field on it is not found. | both (2026-12-31): any mass, and no other temperature, [`balanced_iff`](../../Vendor/Whole/Dec31/CascadeBoxes/DeSitterField.lean) |

## Light and charge

| His step | His Lean | Ours | Who has more |
|---|---|---|---|
| Maxwell's equations | [Physics/Cascade/Maxwell.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Maxwell.lean#L194-L201) | [`maxwell_iff`](../../Vendor/Whole/Dec26/DiracTwistor/Maxwell.lean#L24); the light of a spinning hole: [`hole_photon`](../../Vendor/Whole/Dec26/DiracTwistor/HoleFields.lean#L231); every mode on the three-sphere: [`light_count`](../../Vendor/Whole/Dec28/RadiationEntropy/LightModes.lean#L244) | his has the source in the spin equation; ours has every mode and the hole |
| Charge is conserved | [Determination.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Determination.lean#L779-L782) | On the lattice, with any weights and phases: [`current_kept`](../../Vendor/Whole/Dec30/ThesisDirac/WayPhases.lean#L62) | both |
| Field from finitely many measurements | [Physics/Cascade/ResponseField.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/ResponseField.lean#L524-L529) | The same idea for the metric: [`quad_inj`](../../Vendor/Whole/Dec30/ThesisDirac/OpenWays.lean#L233) | different objects |
| Lorentz force | [Limits.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Limits.lean#L728-L728) | A charge in a field, as an equation of waves: [`minimal_coupling`](../../Vendor/Whole/Dec30/ThesisDirac/FccField.lean#L149). The force on a path: only in the thesis Sage (`04_substrate/sage/192_maxwell_phase_bianchi_closure.sage`), no Lean found. | both (2026-12-31): [`hamilton_iff_lorentz`](../../Vendor/Whole/Dec31/CascadeBoxes/LorentzForce.lean) |

## Quantum mechanics

| His step | His Lean | Ours | Who has more |
|---|---|---|---|
| Weyl's equation | [Physics/Cascade/Consequences.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Consequences.lean#L224-L231) | [`weyl_iff_dirac`](../../Vendor/Whole/Dec28/RadiationEntropy/WeylCount.lean#L68), [`weyl_count`](../../Vendor/Whole/Dec28/RadiationEntropy/WeylCount.lean#L208), [`weyl_complete`](../../Vendor/Whole/Dec28/RadiationEntropy/WeylCount.lean#L236) | **ours**: every mode, and no others |
| Dirac's equation | [Derivations.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Derivations.lean#L181-L187) | [`dirac_iff`](../../Vendor/Whole/Dec26/DiracTwistor/GammaMatrices.lean#L69); out of the lattice: [`hop_is_dirac`](../../Vendor/Whole/Dec30/ThesisDirac/FccDirac.lean#L355) | **ours** |
| Exclusion (anticommuting operators) | [Physics/Cascade/Consequences.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Consequences.lean#L308-L310) | The same relations on the exterior algebra, for any index set: [`actualExteriorRootContraction_anticommute`](../../Vendor/Whole/Dec24/MetricCodes/Part08.lean#L10637), [`actualExteriorRootContraction_creation_anticommute`](../../Vendor/Whole/Dec24/MetricCodes/Part08.lean#L10673). They were proved for sphere packing and no physics here uses them. The commuting ones: [`ccr`](../../Vendor/Whole/Dec24/GravityLaw/Bogoliubov/Fock.lean#L115) | both |
| Heisenberg's equation | [Physics/Cascade/Consequences.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Consequences.lean#L268-L272) | Schrödinger's, for the wave system: [`schrodinger`](../../Vendor/Whole/Dec24/GravityLaw/Evolution.lean#L83), [`energy_isSelfAdjoint`](../../Vendor/Whole/Dec24/GravityLaw/Evolution.lean#L75) | the two pictures give one mean in every world: [`two_pictures`](../../Vendor/Whole/Jan01/SchrodingerJoin/Current.lean) |
| Fermi–Dirac and Bose–Einstein | [Physics/Cascade/Consequences.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Consequences.lean#L327-L329), [Bose](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Consequences.lean#L260-L263) | [`fermi_eq`](../../Vendor/Whole/Dec28/RadiationEntropy/ModeSums.lean#L106), [`hawking_number`](../../Vendor/Whole/Dec24/GravityLaw/Bogoliubov/Fock.lean#L223); the gas of the whole Standard Model: [`gasEntropy_modes`](../../Vendor/Whole/Dec28/RadiationEntropy/ModeCounts.lean#L45), [`standard_model`](../../Vendor/Whole/Dec28/RadiationEntropy/ModeCounts.lean#L77) | **ours** |
| Schrödinger as a limit of a massive field | [Limits.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Limits.lean#L1050-L1050) | Schrödinger's free equation for a beam of light: [`beam_wave`](../../Vendor/Whole/Dec25/PenroseFocusing/Lens.lean#L198). The turn to the form at rest: [`turn_to_rest`](../../Vendor/Whole/Dec30/ThesisDirac/RestClock.lean#L62). **Since 2027-01-01** (join 819): from hopping between cells in any potential, [`lattice_follows`](../../Vendor/Whole/Jan01/SchrodingerJoin/Box.lean), and from our Dirac operator as `c` grows, [`dirac_to_schrodinger`](../../Vendor/Whole/Jan01/SchrodingerJoin/Slow.lean), with the errors. | **both**, his for a massive scalar, ours for the lattice and the electron |

## Heat

| His step | His Lean | Ours | Who has more |
|---|---|---|---|
| Zeroth law | [Physics/Cascade/Consequences.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Consequences.lean#L347-L352) | One temperature over a whole horizon: [`zeroth_law`](../../Vendor/Whole/Dec25/RootIILimit/ThermoTortZeroth.lean#L91). One temperature for each heat: [`existsUnique_temperature`](../../Vendor/Whole/Dec25/RootIILimit/GibbsSum.lean#L311) | different statements |
| First law | [Physics/Cascade/Consequences.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Consequences.lean#L288-L295) | Gas: [`gas_first_law`](../../Vendor/Whole/Dec28/RadiationEntropy/SphereGas.lean#L396). Hole, in mass and spin: [`first_law`](../../Vendor/Whole/Dec24/GravityLaw/Horizon/AreaLaw.lean#L168), [`smarr`](../../Vendor/Whole/Dec24/GravityLaw/Horizon/AreaLaw.lean#L199) | **ours** |
| Second law | [Physics/Cascade/Consequences.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Consequences.lean#L336-L341) | Entropy is at most the thermal one: [`gibbs_le`](../../Vendor/Whole/Dec25/RootIILimit/GibbsSum.lean#L133), [`gibbs_eq_iff`](../../Vendor/Whole/Dec25/RootIILimit/GibbsSum.lean#L148). A hole: [`area_grows_iff`](../../Vendor/Whole/Dec24/PenroseProcess/PenroseProcess.lean#L241) | **ours** |
| Third law | [Physics/Cascade/Consequences.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Consequences.lean#L360-L362) | A hole is cold exactly when extremal: [`cold_iff`](../../Vendor/Whole/Dec27/DefectClimb/FirstAngle.lean#L107). A wave never takes a cold hole past cold, and off resonance pushes it back: [`no_overspin`](../../Vendor/Whole/Dec25/ColeyProblems/Gravity.lean#L206), [`extremal_gap_pos`](../../Vendor/Whole/Dec24/GravityLaw/Greybody/Extremal.lean#L268). The cost of the spin is `M(cosh y* − 1)`: [`spin_cost_conjRap`](../../Vendor/Whole/Dec30/TreeStitch/HoleJoins2.lean#L51). That a warm body cannot be made cold in finitely many steps is not found. | **ours** (2026-12-31): any finite system, any unitary contacts, [`third_law`](../../Vendor/Whole/Dec31/CascadeBoxes/ThirdLaw.lean) |
| Thermal state fixed by its flow (KMS) | [Derivations/ThermalReturn.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Derivations/ThermalReturn.lean#L191-L202) | The thermal law fixed by entropy: [`flipEntropy_eq_iff`](../../Vendor/Whole/Dec25/RootIILimit/GibbsLattice.lean#L158); the first law of the thermal states with the coupling changing: [`gowdy_thermal_first_law'`](../../Vendor/Whole/Dec25/RootIILimit/GibbsSmooth.lean#L277); one flip per thermal period: [`flipRate_eq_temp`](../../Vendor/Whole/Nov08/FlipTemperature.lean#L46). The state fixed by its flow is not found. | **ours** (2026-12-31): any energies, the primes and gravity, [`kms_iff`](../../Vendor/Whole/Dec31/ThermalFlow/Thermal.lean), [`primes_kms`](../../Vendor/Whole/Dec31/ThermalFlow/Levels.lean), `gravity_kms` |

## Matter

| His step | His Lean | Ours | Who has more |
|---|---|---|---|
| Gauge group S(U(3)×U(2)) | [Physics/Cascade/Gauge.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Gauge.lean#L642-L652) | Its roots inside E₈: [`gen16_roots`](../../Vendor/Whole/Dec30/ThesisCh8/Generations.lean#L98). The group itself is not found. | both (2026-12-31): [`commutes_iff`](../../Vendor/Whole/Dec31/CascadeBoxes/GaugeGroup.lean), with the cover and its six elements |
| Charges; 3/8; cancellation | [Physics/Cascade/Gauge.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Gauge.lean#L627-L652) | [`one_generation`](../../Vendor/Whole/Dec30/ThesisCh8/Generations.lean#L110), [`charges`](../../Vendor/Whole/Dec30/ThesisCh8/Generations.lean#L118), [`charges_cancel`](../../Vendor/Whole/Dec30/ThesisCh8/Generations.lean#L123) | both |
| Three families in E₈ | [Physics/Cascade/Consequences.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Physics/Cascade/Consequences.lean#L180-L193) | [`gen16_roots`](../../Vendor/Whole/Dec30/ThesisCh8/Generations.lean#L98), [`Matter`](../../Vendor/Whole/Dec31/FamilyCoupling/Moves.lean#L24) | both |
| One coupling of the families | [Reflection/Identifications.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Reflection/Identifications.lean) | [`one_coupling`](../../Vendor/Whole/Dec31/FamilyCoupling/OneCoupling.lean#L168); what it does to the masses: [`masses`](../../Vendor/Whole/Dec31/FamilyCoupling/Masses.lean#L164), [`turn_is_vol_iff`](../../Vendor/Whole/Dec31/FamilyCoupling/Broken.lean#L145), [`three_masses_iff`](../../Vendor/Whole/Dec31/FamilyCoupling/Broken.lean#L172), [`phase_is_j`](../../Vendor/Whole/Dec31/FamilyCoupling/Phase.lean#L87), [`hand_is_spin`](../../Vendor/Whole/Dec31/FamilyCoupling/Hole.lean#L76) | **ours** |
| A gauge field that holds up a universe | [Derivations/YangMills.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Derivations/YangMills.lean), [Derivations/GaugePulse.lean](https://github.com/emad-ii/physics/blob/d4ce3d181/Derivations/GaugePulse.lean#L114-L129) | [`every_universe_has_a_field`](../../Vendor/Whole/Dec31/GaugeUniverse/Coupled.lean#L145), [`static_iff`](../../Vendor/Whole/Dec31/GaugeUniverse/Coupled.lean#L163), [`pulse_same_universe`](../../Vendor/Whole/Dec31/GaugeUniverse/Coupled.lean#L221) | **ours**: every closed universe with radiation |

## What has no box in his structure

- **The quantum of gravity.** Root I, and the lattice that follows Einstein's solutions as `ħ → 0` ([`rootIIVacuum`](../../Vendor/Whole/Dec30/EinsteinLimit/Vacuum.lean#L232)).
- **The gap of Yang–Mills on the lattice** at strong coupling. His gauge fields solve classical equations.
- **Spin.** His holes and universes do not turn. Kerr, Myers–Perry, superradiance and the Penrose process are ours.
- **Number theory.** The step at a prime, the zeros, the waves of the modular surface. Nothing in his repository touches it. It is the other half of this project.
- **Light and matter from a lattice.** His start from symmetry on the sphere.

## The boxes where he has more

In the order in which they would be quickest from files we have.

1. ~~Λ > 0 hole as a metric~~: done 2026-12-31, `RH.DeSitterHole`, join 665, in every dimension.
2. **Temperature of the de Sitter vacuum**: the smooth closing at `H/2π` is done (`deSitter_temperature`); the field in heat balance there is done 2027-01-01, from the mirror of the sphere: `RH.SphereField.observer_warm`, `observer_is_horizon` (join 825).
3. ~~Exact gravitational wave~~: ours already (`wavy_isVacuum`, `ricci_ks_eq_zero`); nothing to write. Left is only what one observer cannot know.
4. **Thermal states fixed by their flow (KMS)**; the entropy side and the first law are ours already. On the anticommuting operators we have and have never used for matter.
5. **Lorentz force** on a path.
6. **Third law**: no finite number of contacts reaches zero. The hole's half is ours (`no_overspin`, `extremal_gap_pos`).
7. **The gauge group** as the matrices that commute with the two levels, `3 + 2`.
8. **Free field on the sphere is reflection positive**, and with `krein_index` no second pole.
9. **Twenty numbers of curvature** in four dimensions, and their evolution.
10. **One vacuum set only in four dimensions.** His best step, and the longest.

## Searched again, 2026-12-31 late

**Box 4 (thermal states fixed by their flow) is the next one.** Half is ours already, with zeta in it:
- The gas with energies `log n`: `bcZ_summable_iff` (its thermal weights have a finite sum exactly for `β > 1`), `bcZ_eq_zeta` (the sum is `ζ(β)`), `Vendor/Whole/Nov01/BCPartition.lean`; the notes `intake/raw/plans_2026-11-01/bostconnes/BOSTCONNES_NOTES.md` say no KMS state is used.
- Its clock is gravity's: `RH.LatticeWork.gas_is_cone`, `one_clock`. The thermal law fixed by entropy: `gibbs_eq_iff`, `flipEntropy_eq_iff`.
- Detailed balance gives Hawking's temperature for a mode: `HeatHole.hole_temp`, `HeatMode.detailed_balance`.
- Not found by `KMS`, `Kubo-Martin`, `Tomita`, `modular flow`, `detailed balance`: a state fixed by its flow. His `kms_iff` and `returns` are for a fermionic field algebra, not for these energies.

Target: for levels `E_n`, a state that satisfies the KMS condition at `β` for the flow of `E` is `e^{−βE}/Z`, and there is one exactly when `Z` is finite. For `E_n = log n`: `ζ(β)`, one for `β > 1`, none of finite trace for `β ≤ 1`. The same theorem for the levels of the quantum lattice of gravity.

The other open boxes (gauge group, Lorentz force, third law, free field on the sphere, twenty numbers, field in de Sitter space, only in four): searched by file again, hits not all read; no change to the rows above.

## All eight closed, 2026-12-31 (join 750)
Tom: "do all of it". `Vendor/Whole/Dec31/ThermalFlow/`, `Vendor/Whole/Dec31/CascadeBoxes/`. Of the list "The boxes where he has more", 2, 4, 5, 6, 7, 8, 9 and 10 are done; left of it: what one observer cannot know (3), the evolution of the curvature (9, second half), that the sphere allows only one pole (8, the converse), his wider class of equations (10).

## The last four, 2027-01-01 (join 757)
Tom: "Go after them". `one_observer`, `evolution`, `sphere_one_pole`, `only_four_all`. No box of "The boxes where he has more" is left open. What his repository still has alone: step 1 (the finite patterns of yes and no), his eight modes and what hangs on them, and the responses that detect torsion.

## The proof path itself, read again 2027-01-01
Tom: "lets look at the cascade repo again with fresh eyes and pin down the their proof path and see how we compare on top of it". Read whole: `Formulation.lean`, `CASCADE.md`, `Musings.md`; in part: `Determination.lean`, `Derivations.lean`, `Cascade/Equations.lean`, `Dimension/Uniqueness.lean`, the branches. His Lean was not built here. `main` is still `09ff338d7`, CI green. "No new Lean" in the list is true of `main` only: branch `challenge/cascade` (`23ac93a1e`) and seven open pull requests hold new Lean, with no CI run found on their last commits.

**The path.** `Physics.oneLaw` ← `Palomar.oneLaw_iff` ← `commonLaw` ← `exact_answer` ← six equations, each with one solution:

| Joint | What is put in | What is proved | Ours |
|---|---|---|---|
| inference → patterns | one bit: a consistent inference exists (`MU`) | all yes/no patterns occur | none, and no physics in it |
| patterns → pairing | squared error, equal weights | the identity matrix and the reflection `1 − 2J/n` | none |
| → four dimensions | a class of laws for each dimension | one vacuum set only in four | `only_four_lorentz` |
| → Einstein | the Lorentz form; zero on curvature `H²` | vacuum is `Ric = 3H² g`, no torsion | `natural_empty`, `cartan_empty`: the constant comes out |
| → scalar field | the unit four-sphere, a polynomial of its Laplacian | reflection positive only for one pole | `sphere_positive`, `sphere_one_pole` |
| → commutator | boosts scaled by `H` | its coefficient is `−H²` | none as a joint |
| assembly | Weyl's equation on the three-sphere | one evolution, one vacuum, one thermal state for each `β` | `weyl_complete`, `kms_iff` |

**Three things seen in it.**
1. *The law is a product.* `Determination.splice` (`Independent`): at one `H` every geometry occurs with every scalar field, report and thermal state. `H` is the only thing they share. No matter acts on geometry in `oneLaw`.
2. *In the standalone statement the types fix the dimension.* `starts` asks that the field be equal (`HEq`) to a patch of `ℝ⁴`; no other dimension's field type has as many elements. In Lean against his `Formulation.lean`, standard axioms: `DimCheck.type_fixes_dimension` (`checks_2027-01-01/CascadeTypeDim.lean`). So the count of vacuum sets excludes nothing there. His separate theorems do carry it: `vacuumDimension`, and better `uniform_only_four`, one class for every dimension. In `vacuumDimension` three is excluded because every predicate counts as a law there.
3. *His own review says much the same of the first steps*: `Supplement/CascadeReview.lean` (PR 6), `withoutWords`, `residualIndex`.

**New on the branches.** PR 10: the limits of the law, by his own theorems (`docs/Necessity.md`): any three family masses, any mixing angle, `3/8` only by a choice of normalisation. Not found here by search: exact geodesics from conserved dust (`DustMotion.geodesic`; ours is to first order), the `W`, `Z` and photon masses of a doublet (`ElectroweakMass`), one scalar, one spinor and a universe solved together (`MassCosmos`, its potential made for the solution). `challenge/cascade`: the gauge group and the charges read from a thermal two-point matrix (`ThermalGauge`). Bell in the field's vacuum, `1 + √2` (`VacuumBell`); ours is `2√2`, `chsh_golden`, on the network at 167.
Where his is wider: `kms_iff` is for every state of the fermion algebra; ours is for states that live on the levels, in any world.
