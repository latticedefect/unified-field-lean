import Vendor.Whole.Nov16.HawkingPage

/-!
# The fold rungs as the phases of a gauge theory on `S³`, and the lattices `D₄`, `E₈`

The single-letter partition function `z` of `N = 4` Yang–Mills theory on `S³` (hexagon:2611.00175v1), read on the fold rungs
`RH.FoldOrbits.rungM D` through the rung's Boltzmann variable `yRung D`.

Doors (each with the open input of the door it stands on):
* `rh_iff_confined_rungs`, `rh_iff_strictly_confined_rungs`, `riemannHypothesis_of_confined_rungs`, on
  `RH.KerrComplexTime.rh_iff_corner`: `RungDefinite D` for `2 < D < 4`, named as the rungs with `z (yRung D) < 1`.
* `rh_iff_flips_le_oneLoopFloor`, `rh_iff_primeTrace_le_oneLoop`, on `RH.Counting.B.rh_iff_floor_ge_flips`: the floor as
  the pairing with `oneLoop`, the flips as the pairing with `primeTrace`.
* `rh_iff_pullback_and_exceptional`, on the same corner equivalence, through `dualRung`.

The other statements are what these use or what places the rungs: the Hagedorn point at rung 4, the count
`(D − 2)/4 = Σ k y^k`, the twist `D ↦ D/(D − 1)`, the lattice letters of `ℤ⁴` and `E₈` with `rungM 4`, `rungM 8` as their
spectral zetas, and `E₈` as two copies of `D₄` with three glue classes (`e8_glue_three`, `triality`).
-/

-- Every declaration of this module is in `Vendor.Whole.Nov16.HawkingPage` (the same file, its import lines mapped to the
-- tree's modules).
