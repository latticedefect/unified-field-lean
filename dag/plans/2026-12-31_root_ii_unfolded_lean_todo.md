# Root II on the lattice whose points are relabelled together: the work list

Tom, 2026-12-31: "Go after it". Why: `RH.LatticeWork.axes_fixed` (join 686): gravity has one set of labels for all of space, and that is the lattice of `UnfoldedLattice.lean`. `everySolution_rate` is on the lattice of tables and asks that the points stay in one copy of the table (`InTable`).

## The statement (first half: every solution is followed)
For every `L > 0`, every family of evolutions `V ħ n` of the unfolded lattices (`IsUnfoldedFlow L (gRen 1 ħ) (cCl ħ) n`), with `⌈ħ^(−1/49)⌉ + 1` points (`ptsN`): every periodic Gowdy metric that solves Einstein's vacuum equations after `T0` is followed on `[τ₀, τ₁]`, `T0 < τ₀`, by unit states of `HU`,
in every smeared field at every time, **provided no relabelling `g ≠ 1` fixes all its shapes at one time**: `∀ t ∈ [τ₀, τ₁], ∀ g ≠ 1, ∃ θ, g • w(t, θ) ≠ w(t, θ)`. The points may cross any walls.
Left out by the proviso: metrics that at some time lie wholly on one wall, such as the polarised ones (`Q = 0` for all `θ`). A state of the lattice has the sign `−1` under the reflection in that wall, so the packet cancels itself there.

## Where the table enters in `Dec30/EinsteinLimit`, and what replaces it
| step | file | table used for | replacement |
|---|---|---|---|
| norm of the packet, size of the error | `Measure`, `GaussForm`, `Relative` (`packet_ge`, `err_rel`) | the measure `muN`; heights at least `1/2` | the measure `volN` of all configurations; heights at least `h₀ > 0` (the ratio of the area weights does not see the scale) |
| the packet is a state of the core | `Packet` (`core_pkF`, `ham_pkS`) | support in the open table | `glue K U` (`isCoreU_glue`), `K` a ball that no `g ≠ 1` carries to meet itself |
| norm of the glued packet | | | `unfold_integral` |
| it moves with the derivative | `hasDerivAt_pkS` | finite measure | fixed larger ball near one time; `glue` is linear there |
| Hamiltonian on it | `ham_pkS` | `ham_core` | `hamU_core`, `glue_near`, `lapH_smul`, `coupling_smul` |
| comparison with the evolution | `track_rel` | nothing | the same theorem |
| classical lattice near the wave, width | `Classical*`, `Riccati*`, `Phase` | nothing | the same |
| no return of the ball | | | compactness, from the proviso |
| fields | `Diagonal` (`expect_near`) | `indV` on `HN` | observables do not change under `W`; the same estimate on `HU` |

## Files, in order (`Vendor/Whole/Dec31/UnfoldedLimit/`)
1. `Vol.lean`: `packet_ge`, `err_rel` with `volN` and heights `≥ h₀`.
2. `Glue.lean`: the glued packet as a state of `HU`; its norm; its derivative; the Hamiltonian on it.
3. `Track.lean`: one step, and the packet followed along a `RayPath`.
4. `NoReturn.lean`: from the proviso to a ball that does not return, uniform in the time and in the number of points.
5. `Limit.lean`: one solution at every accuracy, then every solution on `ptsN ħ` points.

## Not in this list
The energy bound of the states (`EnergyLe`), and the second half, that what is followed solves the equations (`OnlySolutions`): its proof splits the fast part with the eigenvectors of the table (`OnlySlow.lean`), and the unfolded lattice has none (`no_ground_state`).

## Done, 2026-12-31 (join 693)
All five files, built, standard axioms; `Track.lean` is called `Follow.lean`. Sixth file `Examples.lean`: the case of one copy of the table is contained (`moves_of_inTable`), and a vacuum metric that lies across a wall is followed (`wavy_followed`).

## Left
1. Done: the energy bound of the states, and the second half (`Vendor/Whole/Dec31/UnfoldedOnly/`, `rootIIUnfolded`, join 736).
2. Metrics that lie wholly on one wall at some time.
