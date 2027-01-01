# One free constant, and the open questions of `Musings.md`, 2027-01-01

Leads 33 and 34 of `dag/plans/2026-12-31_emad_physics_list.md`. The outside text is `Musings.md` and `Derivations/{FixedLambda, Backreaction}.lean` of github.com/emad-ii/physics.

## Lead 33: what was here

| statement | before | now |
|---|---|---|
| no matter: the number is constant | `schur`, every dimension from 3 | |
| a constant number gives kept matter | `source_conserved`, every dimension | |
| kept matter gives a constant number | `ways_give_einstein`, `einstein_from_light`, in four dimensions | `constant_iff`, both ways, every dimension |
| what the matter gains is the slope of the number | inside `number_moves`, with the matter already kept | `exchange` |
| the freedom is exactly one constant | not here | `one_constant` |
| matter without a trace fixes it | the case `Λ = 0` for two streams: `einstein_iff_ricci` (`RipplesLight`) | `number_read`, `traceless_unique`, `light_reads` |
| which metrics have such matter at all | not here, and not in the outside repository | `traceless_iff`: those with one scalar curvature |
| the closed universes | Friedmann's equations with `Λ` put in | `universe_curvature`, `filled_iff`, `radiation_read`, `gauge_curvature`, `field_iff`: `Λ = R/4`, and the amount of light, from the shape |

## Lead 34: the questions

| question | verdict | our answer | Lean |
|---|---|---|---|
| What is a quantum state of geometry? | **answered, for two symmetric classes** | At one point of space: a wave on the modular billiard table, square-integrable, moving by a unitary evolution. On a circle: a unit vector of the lattice of such tables; as `ħ → 0` states of bounded energy follow every Gowdy vacuum metric in the table, and only those. Not for a general space, and not at a fixed `ħ` with infinitely many points | `RH.GravityLaw.Root.RootI`; `rootIIJoint`, `rootIIVacuum`, `rootIIVacuumUnfolded` |
| What can an observer recover from a hole? | **partly** | From the last light outside: its mass and spin, all of an unchanging Kerr hole. Not what has yet to arrive: two vacuum spaces agree on an observer's whole past. New: with the universe's horizon counted, the sum of the two entropies rises as the hole loses mass at a fixed `H`, up to that of empty space. No theorem here follows a hole as it evaporates, or finds what fell in | `RH.LateHorizon.seen`, `hole_from_light`; `RH.CascadeBoxes.one_observer`; `two_entropies`, `hole_costs` |
| Which entropy changes with which energy in the vacuum at `H/2π`? | **answered by the first law; no count of states** | A quarter of the area of the universe's horizon, `π/H²`, with what is lost from inside: `T dS = −dM − V dρ`. Empty space: `T dS = −V dρ = d(1/H)`, twice the change of `ρV`. The law forces the entropy up to one number | `UniverseHorizon.lean`: `first_law`, `edge_temperature`, `entropy_forced`, `deSitter_law`, `deSitter_forced` |
| Does the sign of the Weyl operator fix the time direction and the hand of the frame? | **answered: no, only their product** | Turning both is new letters for the same equation, turning one is not. If `i` and `−i` may be exchanged, the product is free too. The list of frequencies cannot tell either: as many particles as antiparticles | `TwoSigns.lean`: `linear_iff`, `anti_iff`; `RH.RadiationEntropy.weyl_count` |
| What relates a field's frequency to the mass `M` of the body? | **partly** | For a hole: the energy that falls in changes the mass, area and spin by the first law, and light leaving it is stretched by its surface gravity. For a closed universe: the energy of the field, so its amplitude and rate, is its radiation. A weak wave weighs as its strength squared times `k k`. No theorem here builds a body of mass `M` out of a field with a frequency `ω` | `first_law` (Kerr), `RH.LateHorizon.last_light`; `RH.GaugeUniverse.universe_of_gauge`; `RH.WaysJoins.wave_weighs` |
| How does one outcome become a record? | **partly** | A record is a second body whose states for the outcomes do not overlap. Then the system alone is exactly read out; many weak records do it in the limit; record and system always agree. Why one outcome is seen is not answered | `Record.lean`: `record_iff`, `record_is_readout`, `many_copies`, `agree`; `RH.Snap.snap_idem_iff`, `RH.MeasurementFrobenius.readout_eq_self_iff` |
| How does the energy of a quantum state contribute to curvature? | **partly** | On the quantum circle the energy of the states above the lowest is, in the limit, that of the metric's waves. That the lowest energy itself bends space is not in it | `rootIIVacuum`, `rootII_light` |
| What does constant `Λ` mean in a universe with matter? | **answered** | It is constant exactly if the matter is kept; with light alone it is `R/4` | `constant_iff`, `universe_curvature` |
| Why are matter and dark energy comparable today? | not | | |
| Which fields carry the six neutral singlets; where did the imbalance of matter come from? | not | | |
| Why do two routes give four? | another agent | | |

## Built

`Split.lean`, `Universes.lean`, `UniverseHorizon.lean`, `TwoSigns.lean`, `Record.lean`. `#print axioms` at the end of each.

**What it teaches.** Light has no trace, so a space filled with light hides nothing: its `Λ` and its light are both in its curvature. And empty space is the space with the most entropy at its rate of expansion: every hole in it costs `π r₁ r₂`.

## Left

1. The Kerr hole in an expanding universe: the two entropies and the law with spin. The metric is not here.
2. A count of states for `π/H²`.
3. `traceless_iff` asks for `C³`; the universes have `C²` by their own equations.
4. `TwoSigns` is at one point of a curved space. The bundle of frames, where the two signs are a choice over the whole space, is not here.

## Searches

`scripts/search_tree.sh` and `rg -i` over `Vendor/Whole`, `Ports`, `intake`, `docs`, `dag/plans`:
covDiv, conserved source, `schur`, traceless, no trace, trace-free, unimodular, constant scalar curvature, Yamabe, `R = 4Λ`, integration constant; de Sitter, Gibbons–Hawking, `H/2π`, `π/H²`, first law, universe's / cosmological / apparent horizon, Misner, thermodynamic volume, sum of entropies, two horizons, `entropy_of_action`;
evaporation, Page curve, hair, last light; decoherence, environment, pointer, record, partial trace, reduced state, which-way, readout, snap; handedness, time orientation, time reversal, parity, CPT, antilinear, Pauli product, tetrad, `weyl_count`, two hands; quasinormal, ring-down, trapped light, frequency and mass, stress of a wave.
"Not here" is the result of these searches, not a proof of absence.
