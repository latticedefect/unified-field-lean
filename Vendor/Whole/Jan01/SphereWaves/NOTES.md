# SphereWaves: four findings of the cascade scout, on our own objects (2027-01-01)

Source: rows 3, 4, 5 and 7 of `Vendor/Whole/Jan01/CascadeScout/NOTES.md`. All four hold and are proved, with no hypothesis left open; what is not proved is under "left" in each part. `Axioms.lean` prints the three standard axioms for every theorem named here.

## Searches

`scripts/search_tree.sh` and `rg` over `Vendor`, `Ports`, `intake`, `docs`, `dag/plans` (some over `Vendor` only) for: Berry connection, projector, instanton, meron, pure gauge, flat connection, Maurer–Cartan, spherical design, tight frame, 24-cell, Poisson kernel, Chebyshev,
character of SU(2), Clebsch–Gordan, graviton, trace-free, helicity, massless field of spin, symmetric power, Kelvin, field of a charge, harmonic function, zonal, antipode, light cone, conformal time, closed universe; and the names `quad_inj`, `modes_count`, `weyl_count`,
`light_count`, `pole_line`.

| subject | what the tree had | missing |
|---|---|---|
| 1 gauge field | `RH.GaugeUniverse` (`breathing`, `strength_breathing`, `yangMills_iff`, `curv_toMatrix`), `RH.RadiationEntropy.weylPos`, `weylNeg`, `dirac_pos`, `dirac_neg`; `RH.BerryPhase.berryConn`, for one state on a cone | a connection of a plane of waves |
| 2 fourteen | `RH.ThesisDirac.ways`, `quad_inj`, `quad_norm`, `RH.DimensionVelocity.Round4.sum_quad_sq` | which ways, and how few |
| 3 counts | `modes_count`, `weyl_count`, `light_count_hand`; `RH.DiracTwistor.every_spin` (twistor functions solve the chain for every spin); `RH.GravityLaw.Linearised.finrank_graviton` (two polarisations of a plane wave) | one count for all spins; the graviton on the sphere |
| 4 Euler factor | `RH.ChemicalPotential.pole_line`, `RH.DensityFabric.tempered_factor_eq_zero_iff`, `RH.PrimePlaquette.hasSum_return`, `RH.TrappedLight.frequency_is_light` | the field of a charge, the inversion, the arrival time |

## 1. `GaugeWaves.lean`

**Which waves.** The lowest level of the Dirac operator of the three-sphere: the two constant spinors, frequency `3/2`, and the two antiparticles `∑ q_μ* x_μ χ`, frequency `−3/2`. They are all of `weylPos 0` and `weylNeg 0` (`low_pos`, `low_neg`, `low_freq`).
**Which connection.** `E` is the `2 × 4` matrix of their values at a point, with the amplitudes `u`, `v`; `conn E = E dE†`, what a spinor needs to stay in the plane (`transport`).
**Result.** `waves_make_field`: `conn E = breathing (2v² − 1)`, for shares that change with the time as well. `field_is_waves`: every field between the vacua, at a moment strictly between them. `share_static`: no curvature exactly at the shares 0 and 1; Yang–Mills with a constant share exactly at
0, ½, 1. `field_is_product`: the magnetic field is `−4 · share · (1 − share)`. `waves_beyond`: for `|φ| ≥ 1`, where the pulse goes, one pair has to be counted with a negative square.
**Orientation.** The point of the sphere over `p` is `((2 − w)/w, −p/w)`. With `+p` the same waves give the other invariant frame of the group, not the tree's.
**Left.** The law of motion of the share is that of Yang–Mills, put in by `yangMills_iff`; the waves do not give it. Higher levels are not computed.

## 2. `Fourteen.lean`

`sees_iff`: the 24 ways are three frames of four axes. A set of ways that holds one whole frame fixes every polynomial of degree at most 2 on the sphere exactly when it misses at most one axis of each other frame: `8 + 3 + 3`. `thirteen_never` holds for any 13 points of space. `least_fourteen`.
**Left.** Sets that hold no whole frame. Python (exact arithmetic mod a prime, 60,000 random sets of 14 ways, not Lean): 22,693 see everything, 737 sets hold a whole frame, 78 of these see, and the rule never failed. So most sets that see hold no whole frame.

## 3. `SpinCount.lean`, `LightGraviton.lean`

`spin_count`: the homogeneous solutions of degree `l` of the massless equation of spin `n/2` have dimension `(l + 1)(l + n + 1) = ν² − s²`, `ν = l + 1 + s` (`spin_count_freq`). The proof is the isomorphism `tayE` with the tables of `l + n + 1` by `l + 1` numbers.
Cases: `spin_zero`; `spin_half`, the same space as `weylPos l`; `light_onto`, every wave of spin one is the field of exactly one pair of right-handed modes of light; `graviton_mem`, `ripple_graviton`, `graviton_count` `= ν² − 4`; `four_spins`.
**Left.** (a) That SU(2) × SU(2) acts on the table as the product of its spins `(l + n)/2` and `l/2`: only the size and the weights are here. (b) That every wave of spin two is the curvature of some change of the metric: that it holds for some at every frequency is
`ripple_graviton`. (c) The transverse trace-free tensors on the sphere are not written as such; the count is that of their curvature. (d) `ν` is the frequency of the curvature with its weight (`spin_scaling`), not of the change of the metric in a given universe.

## 4. `EulerLight.lean`

Row 4 was ranked low, as algebra. One thing is more: `euler_charge` with `charge_harmonic`. At real `s` the Euler factor is `1/|r x − 1|²`, the field in four dimensions of a charge at the point 1, felt at the point of Frobenius moved by `r = q^{½ − s}`; the critical line is the sphere, and `s ↦ 1 − s`
is the inversion in it (`kelvin`, `critical_sphere`). `pole_is_arrival`: a pole at `½ + it` is light from the point 1 at the class of Frobenius after the time `t log q`. That part is the algebra, and it says nothing new on the zeros of an `L`-function.
**Left.** The product over the primes. Each prime has its own clock `log q`, and nothing is proved on them together.

## From outside

https://github.com/emad-ii/physics: equal shares give the static field (`PlaneConnection`), the number fourteen (`FourteenEvents`), the light cone on the sphere (`EightGeometry`), the hint of one formula (`Vacuum`). The statements and proofs here are on our objects.
