# The leads on the mining list, sorted, 2027-01-01

Lists read: `dag/plans/2026-12-31_emad_physics_list.md` (27 items), `2026-12-31_emad_structure_map.md`, `2026-12-31_cascade_eight_boxes_lean_todo.md`.
(a) in the tree already. (b) no content for us. (c) a join or theorem for our objects that was missing.

"Not found" is the result of the searches at the end, not a proof of absence.

| item | verdict | where, or why |
|---|---|---|
| 1 gauge field holds up a universe | (a) | `Dec31/GaugeUniverse`: `every_universe_has_a_field` |
| 2 charges cancel | (a) | `RH.ThesisCh8.charges_cancel` |
| 3 no second pole | (a) | closed 01-01: `RH.CascadeBoxes.sphere_one_pole`; for any sum of two decays `second_pole_breaks`; lattice side `connSliceCorr_logConvex`, `krein_index` |
| 4 exact wave | (a) | `wavy_isVacuum`, `ricci_ks_eq_zero`, `RH.CascadeBoxes.wave_vacuum` |
| 5 what one observer cannot know | (a) | `RH.CascadeBoxes.one_observer` |
| 6 trace-free half | (a) | `einstein_from_light`, `ways_give_einstein` |
| 7 only in four | (a) | `RH.CascadeBoxes.only_four`, `only_four_all` |
| 8 constant in time is not thermal | **(c), built** | `Counts.lean`, `Twins.lean` |
| 9 one- and two-mode fluctuations fix the thermal state | (b) | `kms_iff` fixes it by the flow with no fluctuations; with no two equal levels the counts of single levels are enough (`steady_known`); his step uses his eight levels |
| 10 the hole with Λ > 0 | (a) | `RH.DeSitterHole.isEinstein_hole`, `two_horizons` |
| 11 duality form of Einstein's equation | **(c), built** | `Across.lean` |
| 12 constant Λ | (a) | `RH.GravityLaw.Identities.schur` |
| 13 modes of the three-sphere | (a) | `modes_count`, `modes_frequency`, `light_count`, `weyl_count` |
| 14 finitely many directions | (a) | `RH.ThesisDirac.quad_inj` |
| 15 first law, gases | (a) | `gas_first_law`, `gasEntropy_boltzmann` |
| 16 two polarisations | (a) | `spin_two` |
| 17 three families | (a) | `RH.ThesisCh8.gen16_roots` |
| 18 thermal vacuum, de Sitter form | (a) | `unruh`; `RH.CascadeBoxes.balanced_iff`, `temperature` |
| 19 `P/Q² = A/4` | (b) | an identity of units |
| 20 fourteen events, nine coordinates, the pulse | (b) | about his eight modes |
| 21 entailment, 128 entries | (b) | packaging |
| 22 one coupling of the families | (a) | `RH.FamilyCoupling.one_coupling`, `masses` |
| 23 work identity | (a) | `RH.LatticeWork.gowdy_work_identity`. The converse (for every final spectrum only if the columns sum to one) is (b): put one energy to infinity and read off a column |
| 24 what collisions keep | **(c), built** | `Collisions.lean` |
| 25 free field on the sphere | (a) | `RH.CascadeBoxes.sphere_positive` |
| 26 Newton, Smarr, first law | (a), its last piece **(c), built** | `first_law`, `smarr`, `newton_of_isGeodesic`; that the first law forces the entropy was missing: `Entropy.lean`. Error bounds for the slow limit: (b) |
| 27 `c → ∞`, two-speed gas, width 8 | (b) | `turn_to_rest`, `beam_wave` are the forms we use; nothing here takes the limit |

From the map, rows that were left:

| row | verdict | why |
|---|---|---|
| step 1, patterns of yes and no | (b) | no physics in it |
| responses that detect torsion | (b) | our connections have none |
| the two pictures of quantum mechanics | (a) | observables moving: `RH.ThermalFlow.flow`, entry by entry `RH.LeadJoins.entry_flow`; states moving: `schrodinger` |
| the hole with Λ and a charge | **(c), not built** | see below |
| boosted observers of curvature | (b) | `tides` is the statement at one observer; the rest is a count of his measurements |

## Built

- **`Counts.lean`.** `counts_iff`: a state constant in time with the thermal counts is always the thermal state iff no two levels have one energy. `primes_counted`: so it is for the primes.
- **`Twins.lean`.** `twins_infinite`: the quantum lattice of gravity on three or more points has infinitely many levels that share their energy, at every coupling. `gravity_not_counted`: so at every temperature it has a state that
  is constant in time, has the thermal counts and is not warm. `ham_sym`: every permutation that keeps the coupling is a symmetry, the mirror included (`ham_perm` covered those that commute with the rotation).
- **`Collisions.lean`.** `primes_settled`: where meetings keep `mn = kl`, the settled gas has a temperature of its own for each prime. `primes_one_temperature`: one temperature iff the activity never grows with the energy.
  `primes_partition`: its partition function is the Euler product. `sums_settled`: where meetings keep `m + n`, one temperature.
- **`Entropy.lean`.** `entropy_forced`: the first law of the spinning hole holds for `S` iff `S = A/4 + C`. `entropy_quarter`: with the scaling of an area, `C = 0`.
- **`Across.lean`.** `across_iff`: at a point, Ricci's tensor is a number times the metric iff taking a plane to the plane across from it before the curvature is the same as after. `planes_across`: then each plane bends as much as the
  plane across. Any signs of the metric. That the number is one constant over space is `schur`.

**What it teaches.** The primes and gravity differ twice in the same way. No two states of the primon gas cost the same, so its counts say everything; gravity's lattice has left and right, so its counts do not. And the primes never
exchange heat with each other, while light in a closed universe ends at one temperature.

## Left

1. **Item 11 on a metric field.** `Across.lean` is at a point, in a frame where the metric is the signs. Left: read it on `riemann g` (the frame at a point, and `riemann_antisymm`, `riemann_bianchi_first` for `Curv`), and then as the
   statement that the two hands of `Dec26/DiracTwistor/TwoHands.lean` (`hands_curvature`) do not mix exactly when the space is Einstein's.
2. **The hole with Λ and a charge.** `RH.DeSitterHole.isEinstein_hole` with `q²/r²` added to the lapse in four dimensions and the stress of its electric field on the right. There is no stress of a Maxwell field on a curved metric by name here;
   `GaugeUniverse` has the one of its own field.
3. Which levels are twins: by the momentum round the circle, `p` and `−p`. On one and two points nothing is claimed.

## Searches

`rg -i` over `Vendor/Whole`, `Ports`, `intake`, `docs`, `dag/plans`, and `scripts/search_tree.sh`, `find`:
completely additive / multiplicative; generalised Gibbs, own temperature, temperature for each prime; collision, kinetic, Boltzmann equation, H-theorem, log odds, detailed balance; `f (m * n) = f m + f n`; `factorization.prod`;
chemical potential; conserved quantity; stationary state, coherence, off-diagonal, thermalise; degenerate level, simple spectrum, multiplicity; left- and right-moving, standing wave, Bloch, momentum round the circle; `RN`, `RU`, `ham_perm`,
`ham_translation`, `Fin.rev`, mirror; one-mode, two-mode, three gaps; Hodge star, left / right dual, self-dual, trace-free, Petrov, Weyl tensor, curvature operator, sectional curvature, complementary plane; Reissner–Nordström, Kerr–Newman, charged
hole, Einstein–Maxwell; non-relativistic, `c → ∞`, rest energy; Smarr, `A/4`, entropy up to a constant; Jarzynski, doubly stochastic.
