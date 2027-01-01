# The eight boxes of CASCADE where he has more: the Lean to do

Tom, 2026-12-31: "can we get back to mining cascase", then "do all of it". Map: `2026-12-31_emad_structure_map.md`. His statements are read for the structure; ours are stated for our objects, as wide as the proof allows. Before each box: search by object, names and formula, and read the hits.

| # | Box | His Lean | What we have | Target here | Status |
|---|---|---|---|---|---|
| 1 | Thermal state fixed by its flow | `Derivations/ThermalReturn.lean`, `Physics/Thermal/Boundary.lean` (`kms_iff`) | `bcZ_summable_iff`, `bcZ_eq_zeta`, `gibbs_eq_iff`, `one_clock`; no KMS state | any levels `E` on any Hilbert basis: a normal state is KMS at `β` iff it is `e^{−βE}/Z`, and one exists iff `Z < ∞`. Then `E = log n` (`ζ(β)`, only for `β > 1`) and the levels of the lattice of gravity | **done**, join 750 |
| 2 | Third law | `Consequences.finiteWarm` | `cold_iff`, `no_overspin` | no finite number of contacts with warm bodies reaches zero; for any levels | **done**, join 750 |
| 3 | Lorentz force on a path | `Limits.trajectory_iff` | `minimal_coupling`; the thesis Sage 192 | Hamilton's equations of a charge in a field are the Lorentz force; the speed is kept by a magnetic field | **done**, join 750 |
| 4 | Gauge group as matrices | `Cascade/Gauge.lean` (`Facts.split`) | `gen16`, `charges_cancel`, `hyp` | the matrices of SU(5) that commute with hypercharge are `S(U(3) × U(2))` | **done**, join 750 |
| 5 | Twenty numbers of curvature | `Derivations/TidalObservers.lean` | `riemann_antisymm`, `riemann_bianchi_first`, `riemann_three_determined` | the space of curvatures at a point has dimension `n²(n²−1)/12`: 20 in four, 10 of them Ricci | **done**, join 750 |
| 6 | Free field on the sphere is reflection positive | `Scalar/Selection.lean` | `krein_index`, `born_negative`, `two_pole`; `gegenbauer` | reflection positivity of the free field; a second pole breaks it | **done**, join 750 |
| 7 | A field in heat balance in de Sitter space | `Determination.freeFall` | `deSitter_temperature`, `unruh`, `hawking_number` | the vacuum kernel of a free fall is in heat balance at `H/2π` and at no other temperature | **done**, join 750 |
| 8 | Only in four dimensions one vacuum | `Derivations/FourDimensions.lean` (`uniform_only_four`) | `dimension_pull`, `schur`, `flat_of_isVacuum_three` | from five on a curvature equation with a quadratic term has a second constant-curvature vacuum; in four the quadratic term is zero on vacua | **done**, join 750 |

## Four more, 2027-01-01, done (join 757)
What one observer cannot know (`OneObserver.lean`), the evolution of curvature (`CurvatureEvolution.lean`), one pole on the sphere (`OnePole.lean`), only four for every form (`OnlyFourAll.lean`).
