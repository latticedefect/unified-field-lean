# GaussErgodic: the classical billiard is ergodic

Lean: `Vendor/Whole/Dec24/GravityLaw/GaussErgodic.lean` (summary theorem `billiard_ergodic`) and, under `GaussErgodic/`:
`Transfer`, `Mixing`, `Birkhoff`, `Levy`, `Eras`, `PairMeasure`, `NatExt`, `BklTwo`, `Billiard`, `Coords`, `Fold`,
`Liouville`, `FlowErgodic`, `Return`. Namespace `RH.GravityLaw.GaussErgodic`. No theorem takes a named open `Prop`.

## Searched and reused

Searches over the whole tree (`rg --no-ignore --hidden`), the Lean for: birkhoff (ergodic / average), ergodic, maximal
ergodic, gauss map, gaussMeasure, PreErgodic, Knopp, mixing, geodesic flow, unit tangent, specular, Liouville measure,
cutting sequence; the `.md`, `.sage`, `.py`, `.tex` for: gauss map, Gauss-Kuzmin, geodesic flow, Levy's constant, Artin
billiard, Series coding. The match lists were read through a cap (80, 40, 40 and 60 file names), and of the note matches only
`quantum_gravity_needs/NEEDS.md` and the lines of `READ_BILLIARD.md` on the table were opened. Within Mathlib the Birkhoff
files hold the definitions of the sums and the mean ergodic theorem; no pointwise theorem was found there, so it is proved here.

Reused by import: `RH.BilliardBound.{gaussMap, gaussMeasure, gaussMap_measurePreserving, mayer, levy_mean, bkl, bkl_era,
gaussMap_inv_add}` (`Vendor/Whole/Dec22/HartnollAdelic/{GaussMeasure, LevyDilation, CMEpochs}.lean`),
`RH.BilliardBound.table` (`Dec21/BilliardBound/Table.lean`), `RH.GravityLaw.{IsGeodesic, quad}` (`Defs.lean`),
`TwoDim.{halfPlane, isGeodesic_halfPlane_iff, quad_halfPlane, lintegral_table_density}` (`GravityLaw/TwoDim/`, another
module of this folder), and Mathlib's `ModularGroup.exists_smul_mem_fd`, `eq_one_or_neg_one_of_mem_fdo_mem_fdo`,
`SL2Z_generators`, `IsFundamentalDomain.measure_set_eq`, `GenContFract.of`.

## Targets

1. **Ergodicity of the Gauss map: proved.** `gauss_ergodic : Ergodic gaussMap gaussMeasure`. The probability measure is the
   tree's `gaussMeasure_univ` (its density already carries `1/log 2`). Route: not Knopp's lemma but the transfer operator
   `gaussP`, which is `mayer 1` conjugated by the Gauss density (`gaussP_eq_mayer`) and multiplies Lipschitz constants on
   `[0, 1]` by at most `5/6` (`gaussP_lip`).
2. **Mixing with a rate: proved.** `gauss_mixing` for all real `f, g ∈ L²`; `gauss_decay`: the error is at most
   `(5/6)ⁿ L ∫|g|` for `f` `L`-Lipschitz on `[0, 1]` and `g` integrable. For general `L²` functions no rate is stated. The
   number `5/6` is a bound, not the spectral gap. Also `gauss_kuzmin`: Kuzmin's theorem for Lebesgue measure with error
   `(5/6)ⁿ log 2`, uniformly over measurable sets.
3. **Lévy along orbits: proved.** `birkhoff_ae` (Birkhoff's pointwise theorem for an ergodic map of a probability space and a
   measurable integrable real function), `levy_orbit` (`π²/(6 log 2)`), `levy_denominators` (`π²/(12 log 2)`, `q_n` the
   denominators of Mathlib's `GenContFract.of x`), through `dens_identity`.
4. **Gauss–Kuzmin for the eras: proved.** `epochs u` is defined from `bkl` (up to and including the first epoch below `2`)
   and `epochs_eq` derives `⌊u⌋`. `era_frequency`: for almost every `u > 1` and all `k ≥ 1` the frequency tends to
   `log₂(1 + 1/(k(k + 2)))`. `era_law_rate`: the law of the single era `n + 1`, with error `(5/6)ⁿ log 2`.
5. **The billiard flow: corrected in one place and proved.**
   - The law: `IsBilliardPath` (at every instant free motion inside the table or a specular bounce at one wall); free motion
     solves `IsGeodesic` for the half-plane metric (`geo_isGeodesic`) at unit speed (`quad_vel`).
   - `billiardFlow_law`, `billiardFlow_unique`: for almost every state the flow is the one path with that law.
   - `returnMap_conjugate`: the return map to the wall is conjugate, by the bijection `secC`, to `bklTwo`; `bklTwo_snd`: its
     second coordinate moves by `bkl`; `bklTwo_past`: the first is determined by the backward itinerary; `bklTwo_mp`,
     `bklTwo_ergodic`: it preserves `da db/(b − a)²` on `a < 0`, `b > 1` and is ergodic there.
   - `billiardFlow_ergodic`: the flow preserves Liouville measure, and a measurable set invariant under every `φ t` is null
     or conull. `liouville_univ`: the total mass is `π²/3`.

   **What was changed.** The target says "the wall section" of the three walls. The section used is the wall `x = 0`, `y > 1`.
   The epoch map belongs to the ideal triangle with vertices `0, 1, ∞`; the table is one of its six copies, `x = 0` is the
   ideal triangle's wall, and `x = ½`, `|z| = 1` are its inner mirrors. A path can bounce at these two between two epochs, so
   one step of `bkl` is one return to `x = 0`, not one bounce at any wall. (That the return map to all three walls is not
   conjugate to `bkl` is not stated in Lean.)

## Conventions and what the statements leave out

- A state is `((x, y), p)`, `p` the stereographic coordinate of the direction, the velocity being
  `y (2p, p² − 1)/(1 + p²)`. The direction straight up has no `p`. `angle_measure` proves that `2 dp/(1 + p²)` is the angle on
  `(−π, π)`, in which that direction is the omitted endpoint.
- Paths that meet a corner of the table, or have a rational endpoint, are outside `GState`; they are a null set (`ae_good`).
  On them `billiardFlow` is the identity and the law is not claimed. The return map is stated on `goodSec`, the generic
  states of the wall, whose coordinates are almost all pairs `a < 0`, `b > 1` (`ae_goodEp`).
- Ergodicity of the flow is for sets invariant under all times. Ergodicity of one time-`t` map and mixing of the flow are not
  stated.
- `compute/sage/gravity_law/GaussErgodic/mirror.sage` (output `mirror.out`) gives the two coefficients used in `refl_vel`.

## Next step

Mixing of the flow, or decay of its correlations, from `gauss_decay` and the return time `crossTime`. On the quantum side,
the statement to put next to `billiardFlow_ergodic` is that the mass of the table's waves tends to `liouville`.

## Axioms

`sh scripts/lean_queue.sh Vendor/Whole/Dec24/GravityLaw/Axioms/GaussErgodic.lean`:

```
'RH.GravityLaw.GaussErgodic.gaussP_lip' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.gaussP_eq_mayer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.gauss_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.gauss_mixing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.gauss_ergodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.gauss_kuzmin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.birkhoff_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.levy_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.levy_denominators' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.epochs_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.gaussMeasure_digit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.era_frequency' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.era_law_rate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.eraTwo_ergodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.bklTwo_mp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.bklTwo_ergodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.bklTwo_past' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.geo_isGeodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.quad_vel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.billiard_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.fold_isBilliardPath' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.angle_measure' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.toB_mp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.billiardFlow_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.billiardFlow_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.billiardFlow_mp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.billiardFlow_ergodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.returnMap_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.returnMap_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.liouville_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.GaussErgodic.billiard_ergodic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Build of the module, last line as printed:

```
Build completed successfully (10943 jobs).
```
