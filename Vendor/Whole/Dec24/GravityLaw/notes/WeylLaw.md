# WeylLaw: the number of Hecke waves on the table

`N(T) = waveCount s T` is the number of indices `j` with `|Im s_j| ≤ T`, for a Hilbert basis `b` of `H = L²(tile)` whose
vectors are the classes of Hecke waves `ψ j` of parameter `s j`. The statements take `b`, `hw : ∀ i, HeckeWave (ψ i) (s i) (lam i)`
and `hb : ∀ i, b i =ᵐ[volume.restrict tile] ψ i`, with any index set.

## Targets

| Target | Lean | Status |
|---|---|---|
| 1. `N(T)` finite for every `T` | `finite_waves` | proved, no hypothesis beyond the basis |
| 2. area of the tile is `π/6` | `area_tile`, `area_tile_real`; `area_eq_lim_triArea` (limit of `LadderGap.triArea θ`, `θ → 0`) | proved |
| 2. `N(T)/T² → 1/24` | `weyl_law`; `weyl_law_area` (limit is `volume.real tile/(4π)`) | proved |
| 3. explicit two-sided bounds | `weyl_bounds`: `T²/48 ≤ N(T) ≤ T²/16` for `T ≥ 1104³` | proved |
| more than asked: a remainder | `weyl_remainder`: `\|N(T) − T²/24\| ≤ 23 T^(5/3)` for `T ≥ 1` | proved |
| more than asked: with the basis supplied | `table_weyl_law`, `weyl_of_waveBasis` (`WeylLaw/OnTable.lean`, imports module `WaveBasis`) | proved |

Nothing was corrected, refuted or left under a named Prop. `T₀ = 1104³ = 1,345,572,864` is what the constant 23 gives; it was not optimised.

## Route: comparison with a grid of squares (Dirichlet–Neumann bracketing)

The strip `0 ≤ x < ½` is cut into squares of side `1/(2M)`; `Λ` bounds the eigenvalue `ev s = ¼ + (Im s)²`.

* `WeylLaw/Parseval.lean`: Parseval for the cosines and the sines of an interval (from Mathlib's Parseval on the circle), and
  integration by parts against a sine for a function with a derivative off a countable set.
* `WeylLaw/Box.lean`: `neumann_box`, on a square a function without cosine modes `m² + n² < ρ` has `ρ(π/h)²∫|u|² ≤ ∫|∇u|²`.
* `WeylLaw/Waves.lean`: `hypA` (`dx dy/y²` on the table), `table_orth`, `mass_comb`, `energy_comb` (from the tree's `green`).
* `WeylLaw/BoxIneq.lean`: `box_ineq` (the square laid over the round wall, the function put to 0 inside the unit circle) and
  `cusp_ineq` (`4π²∫|f|² ≤ ∫|f_x|²` above any height, from the tree's `slice_table`), so the cusp carries no mode.
* `WeylLaw/Upper.lean`: `card_le_upper`, waves below `Λ` ≤ `upCount M J Λ`, when `M²Λ ≤ π²J²`.
* `WeylLaw/Area.lean`: the area.
* `WeylLaw/Modes.lean`, `WeylLaw/Lower.lean`: `lower_le_card`, waves below `Λ` ≥ `loCount M J Λ` (walled modes of the squares
  inside the table; Bessel in the energy form, Parseval in `L²(tile)`).
* `WeylLaw/Count.lean`: `upCount_le`, `le_loCount`: both counts are `Λ/(4π)·(π/6 + O(1/M))` up to an explicit error.
* `WeylLaw.lean`: `M = ⌈T^(1/3)⌉` gives the remainder; then the bounds and the limit.

## Searched, found, reused

* `rg --no-ignore --hidden` over all `*.lean` for `weyl law | heat kernel | tauberian | karamata | HeckeWave | counting function`,
  `dirichlet.neumann | bracketing | min-max | glazman | courant.fischer | lattice points in a disc | gauss circle`,
  `neumann | cosine series | fourierCoeffOn`; over `*.md *.sage *.py *.tex` for `weyl law | dirichlet.neumann`.
* No Weyl law for this table came back. The matches for heat kernels are in `.lake/ym_gap/YMGap` (`HeatFamily`, `HeatMeasure`, …)
  and for Tauberian theorems in `PrimeNumberTheoremAnd/Wiener.lean` and `YM/TraceExtension`; a Courant–Fischer identification for
  finite-dimensional spaces is in `intake/raw/thesis_rh/*/RiemannHypothesis/SpectralBridge.lean`. These were read only as search
  lines, not opened: the comparison with squares uses none of them.
* Reused by import: `RH.BilliardBound` (`table`, `slice_table`, `lintegral_table`, `green`, `lintegral_tile`, `inner_eq`, `HeckeWave`),
  `LadderGap.gaussBonnet_triangle`, `RH.GravityLaw.WaveBasis.exists_waveBasis`.

## Build

`scripts/lean_queue.sh` on the modules: `Build completed successfully (10956 jobs)` for `…WeylLaw` and `…WeylLaw.OnTable`.

Axioms (`Axioms/WeylLaw.lean`, as printed):

```
'RH.GravityLaw.WeylLaw.area_tile' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WeylLaw.area_eq_lim_triArea' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WeylLaw.card_le_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WeylLaw.lower_le_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WeylLaw.upCount_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WeylLaw.le_loCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WeylLaw.finite_waves' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WeylLaw.weyl_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WeylLaw.weyl_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WeylLaw.weyl_law' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WeylLaw.weyl_law_area' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WeylLaw.weyl_of_waveBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.WeylLaw.table_weyl_law' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Next step

The modules are not in `Vendor.lean` (not this module's file): `Vendor.Whole.Dec24.GravityLaw.WeylLaw.OnTable` pulls in all of
them. The second term of the law (the walls and the cusp) was not attempted; the remainder proved here is of order `T^(5/3)`.
