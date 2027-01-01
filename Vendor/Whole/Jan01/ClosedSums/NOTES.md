# ClosedSums: what a closed universe cannot hold, and where the mass sits (2027-01-01)

Two leads from Emad Mostaque's `physics` (items 29 and 30 of `dag/plans/2026-12-31_emad_physics_list.md`).

## Searches

By `rg` over `Vendor Ports intake docs dag/plans paper Theorems Definitions` and `scripts/search_tree.sh` (which takes each argument as one exact name, so a phrase of several words finds nothing).

- Lead 1: sums to zero, total charge, net flux, neutral, solvable, closes up, coboundary, divergence, telescoping, Laplacian kernel or range, potential up to a constant, lattice closed on itself, one quark, N-ality, closed universe; `total_flux_zero`, `vacuumPair_of_flux`, `no_net_flux`, `current_kept`, `spread`, `matter_field_exists`.
- Lead 2: Ψ₂, Newman–Penrose, Weyl scalar, complex mass, self-dual part, Petrov, sectional curvature, `r − i a cos θ`, `hand_values`, `kerr_kretschmann_weyl`.

"Not found" below is the result of these searches.

## Lead 1

| what | before | now |
|---|---|---|
| a source on a finite closed space has a current / a field iff it sums to zero on each piece | not found in degree zero; the next degree (faces and links) is `RH.CubeGlue.faceCode_eq` | `current_iff` (charges in any abelian group), `field_iff`, `field_unique`, `no_lone_source` |
| momentum of a Gowdy universe | `total_flux_zero`, `vacuumPair_of_flux`, `vacuumPair_iff`: complete | the same condition as the closing of one circle: `momentum_closes`, `circle_closes`, `ring_closes`; new: `lambda_unique` |
| Hecke networks | kernel of `3 − B₂` is the photon (`H167_ker_eq_span_photon`), `d*d = 3 − B₂` (`brandt_dstar_mul_incid`) | the range: `family_source`, `source_167`, `prime_level_source` |
| matter on the 24 ways | `matter_field_exists` on the open lattice | on the lattice closed on itself: `ways_source`, `no_matter_alone`, `no_electron_alone` |
| singlets on a slice | `transfer_gaugeAverage`: what is no singlet does not propagate | with quarks: `colour_charge`, `su_colour`, `lone_quark` |

**Verdict: real.** One theorem, `current_iff`, with two groups of charges (ℝ and ℤ/N), is behind the field equation and the colours; on the ring it is the momentum constraint's own equation in steps.
The continuous circle is not derived from the lattice: `circle_closes` is the same statement proved by calculus.

**Not cases of it.** `no_net_flux` is a mean over one link, held against the rest: an identity of the Wilson law at a place, not a sum over a closed space. `current_kept` is the law at one site, the left side of the theorem and not its sum.
`light_count` counts waves with no source. `GaugeUniverse`'s field has no source either: it is its own.

## Lead 2

**Most was here**: `RH.HoleComplexTime.weyl` (`Ψ₂ = −M/(r − i a cos θ)³`), its square from the metric (`kerr_kretschmann_weyl`), both hands in imaginary time (`hands_curvature`, `hand_values`).

Missing and now here, on the real hole `kerrCos M a`: `reads_weyl` (`Ψ₂` itself from two components of the Riemann tensor), `same_hole`, `same_hole_curvature`, `hidden_twin`, `read_all`, `mass_then_spin`; `sphere_reads_mass`, his formula `M = r³(K − H²)/2`, on `kerrAnsatz`.

**Verdict: yes, and not as `M + iJ`.** The mass is the strength and the spin the place. Given `r`, one point off the equator outside the hole fixes `M` and `a`. On the equator it does not fix `a`; inside, not even `M`.

## Left

- The sphere `S³`, or any closed curved space, with a source: his setting; here only lattices and the circle.
- Root II's lattice: its total momentum is a quantum average (`totM`), and the constraint there is asked of the states; not rewritten as a closing.
- The whole curvature of the real hole in its own frame (that only two of the ten numbers are not zero there); in imaginary time it is `hands_curvature`.
- `sphere_reads_mass` is for the chart `kerrAnsatz 0 h`, `h = 2Mr + H²r⁴`. That this metric is Einstein's is `RH.DeSitterHole.isEinstein_four` in another chart; the two are not joined.
