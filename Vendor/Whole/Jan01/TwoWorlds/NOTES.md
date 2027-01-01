# Worlds side by side (item 38 of `dag/plans/2026-12-31_emad_physics_list.md`), 2027-01-01

## Found table (before any Lean)

| idea | what ours has | what is missing |
|---|---|---|
| Systems side by side: the space and its basis | `HN N`, `prodVec`, `inner_prodVec`, `slot`, `slot_induction`, `prodBasis`, `prodBasis_apply` (`Dec24/GravityLaw/ManyPoints/Product.lean`) | nothing. Used by name; no second product is built |
| Each system with its own clock is a joint clock | `tensorU`, `tensorU_prodVec`, `tensorU_unique`, `manyFlow`, `manyFlow_waveBasis`, `manyFlow_generator` (`ManyPoints/Product.lean`, `FreeEvolution.lean`) | `RH.FrontPage.World` is not joined to it. `tensorU` is for unitaries; an observable of one table read in the whole is not there |
| The sum `Z` multiplies | `hasSum_evN`, `circleZ_zero` (`Dec25/CircleBox/CircleTrace.lean`): the uncoupled circle is `z(t)^N`; `hasSum_tuples` (`ManyPoints/FreeSpeed.lean`); `hasSum_prod_pi` (`Dec25/AbcStacking/ColourHole.lean`); `thermZ_free` (`Dec25/RootIILimit/ThermalCollapse.lean`) | nothing for equal tables; for unequal lists only the one line from `hasSum_prod_pi` |
| At zero coupling the lowest state is a product | `ground_zero` (`ManyPoints/GroundOne.lean`), `ham_zero_waveBasis`, `lamN_decoupling` (`Coupled.lean`), `field_decouples` (`RootIILimit/Decouple.lean`) | the warm state; and whether it is ever a product when the coupling is on |
| The warm state, and that the clock fixes it | `therm`, `kms_iff` (`Dec31/ThermalFlow`), `World`, `Same`, `every_world` (`Jan01/FrontPage`), `known_of_off`, `steady_known` (`LeadJoins/Counts.lean`) | the other way: whether the warm state fixes the clock |
| A compact symmetric operator has a basis of eigenvectors | `exists_eigenbasis` (`ManyPoints/Eigenvalues.lean`) | nothing |
| The gas of primes, one species for each prime | `bcZ_eq_zeta`, `bc_local_factor`, `bcEuler`, `primes_gas_summable_iff` (`Nov01/BCPartition.lean`), `boson_gas`, `fermion_gas` (`Dec31/PrimonGas/Gas.lean`), `primes`, `primes_warm` (`FrontPage/Two.lean`), `primes_settled` (`LeadJoins/Collisions.lean`) | the world of occupation numbers, and unique factorisation as a `Same` between it and `primes`; that divisibility by coprime numbers is independent in the warm state |
| Gibbs's inequality, entropy, free energy | `gibbs_le`, `gibbs_eq_iff` (`Dec25/RootIILimit/GibbsSum.lean`) | nothing |
| Work (Jarzynski) | `work_identity`, `gowdy_work_identity` (`Dec31/LatticeWork/Work.lean`) | his converse for every final spectrum (finite tables) |
| Bose law of one mode | `geo`, `hasSum_geo` (`RootIILimit/HeatMode.lean`), `bc_local_factor` | nothing |
| Canonical commutation relations | `ccr` (`Bogoliubov/Fock.lean`), the free field `freeK_axioms` (`FreeModel.lean`) | nothing |

## What is proved here

All with no hypothesis left open, standard axioms (`Axioms.lean`), no `sorry`, no `native_decide`.

| file | theorems |
|---|---|
| `Clocks.lean` | `heat_turns`, **`heat_fixes_clock`** (the warm state at one temperature fixes the clock up to the zero of energy), `therm_other`, `therm_faithful`, `turn_of_eigen`, `clock_deriv`, `therm_shift` |
| `Each.lean` | `each`, `onT` (observables of each table read in `HN N`), **`beside`**, **`tables`** (the products of `Product.lean` and `manyFlow` as a `World`), `part_each`, **`therm_each`**, **`therm_onT`** |
| `Diagonal.lean` | **`exists_diagonal`** (a normal state is a list of weights on some basis) |
| `Apart.lean` | `see_state`, `sees_of_clock`, **`apart_iff`** (the warm state of `N` tables with any law is a product iff the clock is a clock for each table) |
| `FourPoints.lean` | **`four_points`**, `reads_coupling` |
| `Gravity.lean` | `flat`, `ham_speed`, `free_clock`, **`gravity_apart_iff`** (at least two tables, `ε ≥ 0`, every `β > 0`: independent iff `ε = 0`), **`gravity_sees`** |
| `Quanta.lean` | `sameOf`, `gas`, **`gas_bounded`**, **`gas_part`**, **`primes_are_a_gas`**, `primes_one_quantum` |
| `Divide.lean` | **`mean_divides`**, **`divides_apart_iff`** |

**How the iff goes.** Independent in the warmth makes the density operator a product. Each factor is compact and has a basis (`exists_eigenbasis`), the products are a basis on which the whole is a list of weights, and the clock is read off the weights (`heat_turns`).
For gravity: a clock for each table has no entry between products that are perpendicular on two tables (`flat`). The free part has none either, so the coupling `∑ d(zᵢ, zᵢ₊₁)²` would have none. Looking near four configurations, two neighbours each at `P` or `Q`, gives
`d(P,P)² − d(P,Q)² − d(Q,P)² + d(Q,Q)² = 0`, and it is `−2d(P,Q)²`.

**Triviality.** `part_each`, `therm_each`, `sameOf` are short. `primes_are_a_gas` is Mathlib's `PNat.factorMultisetEquiv`. `exists_diagonal` is the spectral theorem. `gas_part` for the primes is the Euler product, which the tree has. `divides_apart_iff` is arithmetic. What has content: `heat_fixes_clock`, `apart_iff`, `gravity_apart_iff`.

**Left.** A size for how much neighbours know of each other at given `ε` and `β`; the same for the lowest state (is it a product for some `ε > 0`?); infinitely many tables. The gas is not written as one-prime worlds multiplied in `HN N`, because `HN` is a product of copies of the billiard table and not of any space.

## Ledger: his files, read whole (github.com/emad-ii/physics, data only)

| file | what it proves | verdict |
|---|---|---|
| `Thermal/Statistics.lean` | joint events of finitely many fermion modes are projections, and their law in the warm state is the product of the single ones (`factor`, `table_eq`); uniqueness at every temperature, infinite one included (`all_odds`, `schedule`); mixing lowers KL (`contraction`); two energy lists give one Gibbs table iff they differ by a constant (`energy_fibre`), a pair interaction is seen (`pair_exact`); Bayes as least loss; `crooks`, `jarzynski_iff` | independence and "the table knows the energies": for lists of numbers there, for states and observables here (`apart_iff`, `heat_fixes_clock`). Work: have (`work_identity`); the converse is his only. KL and Bayes: leave |
| `Thermal/Equilibrium.lean` | the infinite temperature state is the trace, the cold limit is the vacuum; additive surprise is a logarithm (`log_iff`); `product_law` for finite tables; the summary theorem; first law, heat capacity as a variance, static response | `product_law` is `therm_each` for finite lists. First law, Gibbs: have (`gas_first_law`, `gibbs_eq_iff`). The rest: leave |
| `Thermal/Boundary.lean` | a decreasing multiplicative ratio is `e^{−bν}` (`ratio_iff`); the KMS condition has one state for his field (`kms_iff`) | have (`RH.ThermalFlow.kms_iff`) |
| `Thermal/Response.lean` | Heisenberg's equation on finitely many modes; linear response as an integral of a commutator (`response`) | true; the formula of Kubo is not in ours as a theorem about a `World`; no use seen |
| `Thermal/Spectrum.lean` | Gibbs's inequality with KL; the channels that never raise the free energy are those that fix the Gibbs table (`dissipates`); the warm states of the field are built mode by mode and by compactness | Gibbs: have. `dissipates`: leave |
| `Quantum/Bosons.lean` | creation and annihilation from a positive form, commutation relations on a dense domain, the Bose law of one ladder (`planck`) | have (`ccr`, `freeK_axioms`, `geo`, `bc_local_factor`) |
| `Quantum/Field.lean` | the fermion field on his space and its evolution, one vacuum | his own object; leave |
| `Quantum/Occupation.lean` | fermion modes as matrices and on `ℓ²` of finite sets; the vacuum is fixed by the occupations | have in kind; leave |
| `Inference/Context.lean`, `Inference/Scores.lean` | his comparison holds as soon as one consistent inference exists | about how his six equations are packaged; nothing for us |
