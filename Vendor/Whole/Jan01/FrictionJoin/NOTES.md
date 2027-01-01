# Friction from exchange, 2027-01-01

Lead 32 of `dag/plans/2026-12-31_emad_physics_list.md`.

## Found

| what | where | what it lacked |
|---|---|---|
| a reversible walk, its loss, its entropy `R`, `R_step_le`, `dissipation_ge` | `Vendor/Nov17/WalkEntropy.lean`, `LatticeClasses.lean` | nothing runs: a walk on rooms, with no line to spread along, so no diffusion constant |
| Ramanujan's gap `1 − r = (√q − 1)²/(q + 1)` of a family | `HalfStepFamily.one_sub_r`; `ThesisCh14.gap_ge` | read as a rate of settling, not as a friction |
| Ramanujan's bound at every prime level | `RH.FltInputs.ramanujan_every_level`, `RH.ThesisCh14.graph_rh_every_level` | |
| the number of points is `q + 1 − a` and the mass the state lacks | `RH.OneFrobenius.count_eq_mass_deficit`, `RH.CurveZeta.trace` | |
| heat as the Hecke step, `cos (wickAngle q) = 2√q/(q + 1)` | `Dec25/RootIILimit/HeatHecke.lean` | a squeeze of a mode, no viscosity |
| viscosity | `Dec31/FluidBreakdown`, `Dec30/FiveProved/Fluid.lean`, `Dec25/VortexJoins` | a free number in Navier–Stokes; nowhere derived from hops |
| what collisions keep | `Jan01/LeadJoins/Collisions.lean`, `primes_settled` | no equation of motion |
| entropy of the driven lattice | `RH.LatticeWork.gowdy_entropy_rises` | from a thermal start, by reading the energies; it says itself that no direction of time is picked |
| return and settling in a world with a clock | `Jan01/CascadeScout/Returns.lean` (another agent, the same day): `mean_returns`, `settles_iff`, `never_warms` | mean values, one at a time; no entropy, no fold |
| what a fold keeps and loses | `Jan01/CompressionJoin/Fold.lean`: `kept`, `lost`; OpenAI's `info_map_le` | no time |

## Verdict

**Question 1: real.** Quanta that run with a speed `v_i` in the room `i` and hop by the network's walk have one slow mode, and its viscosity is `(c²/r)⟨v, (1 − P)⁻¹v⟩`. For an eigenfunction that is `(c²/r)⟨v²⟩(q + 1)/(q + 1 − λ)`, and
`q + 1 − λ` is a number of points when `λ` is the trace of a curve. So Ramanujan's bound bounds a viscosity, from both sides. The network gives the hops; the lines, the speed and the rate are put in.

**Question 2: real, and with a correction.** "Only what is left after forgetting can settle" is false if the forgetting is done once, when one looks: the entropy of what a fold keeps comes back too (`fold_no_arrow`, `gravity_no_arrow`). It has to
be done at every hop (`hops_settle`). The part on mean values was being written by the scout in `Jan01/CascadeScout/Returns.lean` and is used from there, not repeated.

**Not taken.** Taylor–Green and the moving vortex: exact solutions in which the viscosity is a free number; nothing of ours fixes it. The blocking of Yang–Mills (`no_net_flux`): no stream velocity there.

## Built

- `Streams.lean`: `exists_echo`, `viscosity_bounds`, `viscosity_eigen`, `viscosity_least`, `kinetic_limit`, `shear_flow`.
- `Networks.lean`: `family_bounds`, `family_eigen`, `family_points`, `family_large`, `viscosity_every_level`, `level11`, `two_streams`.
- `Arrow.lean`: `state_returns`, `reading_one_way`, `reading_still`, `fold_no_arrow`, `gravity_no_arrow`, `hops_settle`.

## Left

1. **[done at 11, 17, 19: `Jan01/CurveFluid/`, `curve_fluid`, `fluid_eleven`, join 821; open from 37 on] The prime levels with a curve.** `family_points` takes the eigenvalue as the trace of the curve. That a curve of conductor `p` gives one speed with this at every prime at once needs modularity joined to the supersingular Hecke matrix
   (`Dec30/BrandtCommute/EigenformEveryLevel.lean` has one eigenvector for all primes). Then the product of the viscosities over the primes is a product of `(ℓ + 1)/#E(𝔽_ℓ)`, the product of Birch and Swinnerton-Dyer's first form.
2. **Quanta that meet.** The gas is linear. A pressure and the nonlinear term need collisions between quanta, and then `settled_iff` is the local balance.
3. **A changing coupling.** `gravity_no_arrow` is at a fixed coupling. For the expanding lattice (`IsLatticeFlow`) return is open either way.
4. The limit is proved for the start `cos ky`, the same in every room, and for the solution made here. Uniqueness of the solution of `Gas` is not shown, so it is not said that every solution with this start has the limit.

## Searches

`scripts/search_tree.sh` and `find`: viscosity, damping, diffusion, random walk, recurrence, relaxation, nonbacktracking, telegraph, arrow of time, unitary lattice, hecke wave, brandt, ramanujan, point count, evolution, schrodinger, expander, walk,
heat. `rg -i` over `Vendor`, `Ports`, `intake`, `docs`, `dag/plans`, `Solutions`, `Theorems`, `Definitions`: the same, and two-speed gas, slow mode, mixing, Taylor–Green, almost periodic, Poincaré recurrence, quasi-periodic, ergodic, dephasing,
time average, quantum walk, Green–Kubo, hydrodynamic, Hilbert expansion, Chapman, master equation, Cheeger, effective resistance, spectral gap, `q + 1 −`, `HasRatio`, `step^[`, `traceOfFrobenius`.
Not found is the result of these searches, not a proof of absence.
