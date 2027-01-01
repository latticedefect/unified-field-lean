# SphereField: from the mirror of the sphere to one observer's warmth (2027-01-01)

Item 40 of `dag/plans/2026-12-31_emad_physics_list.md`.

## Found before any Lean

| idea | what ours has | missing |
|---|---|---|
| the de Sitter vacuum is warm at `H/2π`, and at no other temperature | `RH.CascadeBoxes.balanced_iff`, `temperature`, `cosh_mem`, `vacuum_balanced`, `conformal` (`Dec31/CascadeBoxes/DeSitterField.lean`): for any function `F` of `cosh H(s − t)` that is analytic off the slit | that the free field of the sphere has such a correlation: "what is used of the vacuum" is put in there |
| reflection positivity of the free field on the sphere, every mass and dimension | `mirror_positive`, `sphere_mirror`, `round_positive`, `sphere_positive`; one pole only: `sphere_one_pole`, `ghost`; the correlation is a form: `cov_add`, `cov_smul`, `cov_comm`, `cov_pot` | the Hilbert space, and the turn acting on it |
| the turn of the sphere | `rot`, `rot_deriv`, `sph_iso` (`OnePole.lean`), `turn`, `rate` | that it keeps the energy and the correlation |
| reflection positivity of the lattice | `@lattice`: `Dec23/TransferOperator`, `Dec24/OSFields`, `.lake/ym_gap` | not touched: it is a slab in flat time, with no circle |
| heat balance with a clock | `RH.ThermalFlow.Kms`, `zero_of_edge`, `kms_iff`; worlds: `RH.FrontPage.World`, `every_world` | a statement for the correlation of a field, whose energies need not be a list |
| the horizon's temperature | `RH.DeSitterHole.deSitter_temperature`; `RH.OneConstant.edge_temperature`, `empty_is_inside` | the join by name |
| the accelerated observer, the hole, with particles counted | `RH.GravityLaw.Bogoliubov.unruh`, `hawking_number`; `Dec30/HalfBoost` and `RestClock` are about the Kerr boost share and the electron's proper time | nothing needed here |
| the waves of the closed universe | `RH.RadiationEntropy.modes_count`, `modes_frequency`, `wave_solves_iff`; the gas: `gasLogZ`, `gas_trace` | the world with this list |
| oscillators as a list of numbers of quanta | `Dec30/ShannonGravity/StateCount.lean` (`ℕ →₀ ℕ`, `Zt_eng`), `ManyPoints/FreeModel.lean` | for the three-sphere's list |
| the measure behind an exponentially convex function (Widder; Klein and Landau; Fröhlich) | not found, in the tree or in Mathlib; Mathlib has Prokhorov's theorem and `complexMGF` | proved here, `Circle.lean` |

## What is proved

| file | theorem |
|---|---|
| `Circle.lean` | `atoms`, **`energies`**: products that depend on the sum of the places only are the moments of one positive measure on the energies |
| `Heat.lean` | `kms_iff_edge`: `Kms` is `Edge` for each pair of observables; `Heat`; **`one_temperature`**; `wave_heat`, `wave_balanced`, `wave_heat_iff` |
| `Turn.lean` | `sum_rate`, `move`, `cov_move`: every turn keeps the energy and the correlation; `cov_continuous` |
| `Meridian.lean` | `mer`, **`mer_zero`**: a test at one moment, bounded by the energy; `now`, `now_flip`, `now_moves` |
| `Half.lean` | **`Hilbert`**, `vec_inner`, `vec_dense`, for any space with a mirror; `hilbert_nontrivial`; **`clock_symm`**; `moments_inner`; `seen_falls` |
| `Observer.lean` | `circle_heat`; **`observer_sees`**, **`observer_warm`**, **`observer_is_horizon`**, `observer_is_vacuum`; **`not_a_world`** |
| `ClosedWorld.lean` | `quanta_sum'`; the worlds `quantum R` and `field R`; `quantum_sum`, **`field_sum`** (`= exp gasLogZ`), **`closed_universe`** |

No theorem has a hypothesis left open. `Axioms.lean` prints the axioms.

## The argument

1. The mirror gives the product on half the sphere (`mirror_positive`), and its completion.
2. A test at one moment: `∫ (u + θ ∂u) = 2π u(π)` round the circle, so the mean over a meridian is bounded by the energy though a meridian has no area. Inside the half circle it does not see the images of the waves above.
3. The mirror reverses the turns, so `⟪at s, at t⟫` is a function of `s + t`. On a grid the step is a symmetric matrix with eigenvalues `≥ 0`; the grids have a limit by Prokhorov's theorem. So the correlation in imaginary time is `∫ cosh((a − α)x) dμ(x)`, `a = π/H`.
4. `α ↦ −it` gives the real times, and `cosh` is even: heat balance at `2a = 2π/H`.
5. At a second temperature the correlation would be largest inside the strip, so constant; but half a turn away it is smaller (`now_moves`).

## Small, or classical

- The temperature was in the tree; what is new here is that the field of `sphere_positive` satisfies what `balanced_iff` asks of a vacuum function. All of it is known in physics: Gibbons and Hawking 1977, Bunch and Davies 1978, Osterwalder and Schrader 1973, Klein and Landau 1981; step 3 is Widder 1934.
- `observer_is_horizon` and `observer_is_vacuum` put side by side conditions that each say `T = H/2π`. They do not explain why horizon and field agree, beyond the circle closing in both.
- `not_a_world` is `every_world.returns` and a limit. `closed_universe` is `every_world` and a sum.
- `clock_symm` is for tests that stay in the half after the turn.

## Left

1. That the energies of the observer have no gaps between them for `d ≥ 2` at every mass. `not_a_world` covers the conformal field. In dimension one the sphere is a circle and the field there is one oscillator; not written here.
2. The unitary clock on `Hilbert` itself: `energies` gives the list of one test. All tests at once need the self-adjoint generator of a local symmetric semigroup.
3. The algebra of the observer: `Kms` for a state on all bounded functions of the field. Here it is one correlation, the one-particle part.
4. That the correlation of `seen` is an integral over the half-planes of a vacuum function of `cosh H(s − t)`: the Green function of the sphere.
5. The energy of the vacuum of the closed universe, `1/240R`, is not in `field R`.

## Ledger of his files

Read statements and proofs, in the files as they are, except short passages in the middle of `HeatFlow`, `Spectrum`, `Rotations` and `Action` that the reader cut off; nothing was built there.

| file | what it proves | verdict |
|---|---|---|
| `Scalar/Gaussian` | positive kernels, their Hilbert space and its uniqueness; the reflected form on the northern half | the abstract step is in `Half.lean` for any mirror, by our `cov` |
| `Scalar/Casimir` | folding a polynomial in the mirror costs no energy | ours: `cut_small`, `sphere_mirror` |
| `Scalar/Collar` | the sign of the reflected form of `1/P` on the half sphere, by the degree of `P` | ours: `tilt`, `sphere_one_pole` |
| `Scalar/Rotations` | rotation fields, eigenvalues `n(n + d − 2)` | ours: `modes_frequency`, `spectral` |
| `Scalar/Spectrum` | basis of eigenfunctions, resolvent, reflection positivity | ours: `sphere_positive` |
| `Scalar/Smooth` | the same for smooth functions; among polynomials in the Laplacian only degree one is positive | ours: `sphere_one_pole` |
| `Scalar/Orthogonal` | the resolvent commutes with every isometry | `cov_move`, a shorter way |
| `Scalar/Action` | the generators act on the half; those that cross the mirror change sign: the de Sitter algebra | used as the hint for `clock_symm`; the algebra itself not ported |
| `Scalar/Selection` | the positive inverses are the massive ones | ours: `sphere_one_pole` for two poles |
| `Scalar/Fock` | the exponential Hilbert space is the sum of the powers | not needed: `quanta_sum'` counts levels |
| `Scalar/HeatFlow` | the heat flow of the sphere, its uniqueness | nothing for this item |
| `Spinor/Weyl` | the Weyl operator on the three-sphere, no zero modes, a basis | ours: `weyl_count`, `dirac_pos` |
| `Spinor/Boost`, `Slice` | the boosts fix the time generator, at each conformal time | no counterpart looked for; a possible item of its own |
| `Spinor/Evolution` | one evolution and one state with given readings | packaging |
| `Analysis/Polynomials`, `Symmetry` | density of polynomials, the round measure and its flows | ours: `sph_iso`, `integral_rate` |

His files have no observer, no temperature and no continuation in time in these three folders.
