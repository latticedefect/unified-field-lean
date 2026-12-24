# MyersPerryVacuum: the rotating holes solve Einstein's vacuum equations, for every number of spins

Lean: `MyersPerryVacuum.lean` (the dimensions of the record, the whole statement) and `MyersPerryVacuum/`:
`KerrSchild`, `Algebra`, `Core`, `Frame`, `Metric`, `ToCartesian`, `Vacuum`, `Charts`, `HorizonFunction`.
Namespace `RH.GravityLaw.MyersPerryVacuum`. Axioms: `Axioms/MyersPerryVacuum.lean`, output below.

## Searched and found

`rg --no-ignore --hidden -i` over `*.lean`, then `*.md *.sage *.py *.tex`: `myers.?perry|kerr.?schild|sherman.?morrison|ricci.?flat|IsVacuum`;
`kerr.?schild|spheroidal|null.?congruence|oblate`; `kerr.?schild|null.?congruence|flat.?ellipsoidal`; `mpEven`. The file lists were cut at
100 and 60 names. 147 files (Lean, Sage, Python) match Myers–Perry outside this folder and the scratch rescue; most were not opened.

Reused (imported):
- `Dec23/QueensKerr/MyersPerry.lean` (`myersPerry`), `ErgoMetric.lean` (`kerr`), `StaticLimit.lean` (`mpMass`, `mpMass_mul`),
  `MyersPerryErgo.lean` (`cell_mass`); `Nov07/KerrComplexTime.lean` (`rp`, `rm`, `delta_eq`).
- This folder: `Calculus` (partials, `ricci_of_isOpen`), `Covariance` (`isVacuum_pullback_iff`, `isLorentzianAt_pullback_iff`,
  `quad_pullback`), `Horizon/Basic.lean` (`kerrBL`, `eq_kerrBL_of_quad`, `isKilling_const`).

Restated: `MyersPerryHecke.mpEven` (`.lake/ym_gap/YMGap/MyersPerryHecke.lean:64`), not a module of the build.

Read, not used: `scratch/mp8_vacuum.py` (the numerical check), `Framework/Substrate/KerrSchildProfile.lean` (the scalar profile
`2r/(r² + cos²θ)` as a rational function; no metric), the header of `thesis_rh/sage/57_myers_perry_oblate_prolate_wick.sage`.

## Coordinates and domain

`(t, r, y₁…y_n, φ₁…φ_n)` on `ℝ^{2+(n+n)}`. The constraint `∑ m_i² + α² = 1` is resolved by a `SphereChart`: any `C³` map
`y ↦ (m, α)` from an open set to the sphere with injective derivative. The theorems hold for every such chart. Given explicitly:
`thetaChart` (`n = 1`, `m = sin θ`, `α = cos θ`, all `θ`), `hemi σ` (coordinates `m_i`), `sideChart j σ` (one `m_j` solved for).
`exists_chart`: these reach every point of the sphere.

`mpDomain μ a c`: `y` in the chart, `r ≠ 0`, `Π(r) ≠ μ r`, every `m_i ≠ 0`. Both signs of `r`, inside and outside the horizon. Not
covered: `r = 0`, the horizon itself, and the axes `m_i = 0`, where these coordinates are singular.
`exterior_nonempty`: for `n ≥ 1` and all `μ`, `a` it has points beyond every radius with `Π > μ r`.

## Targets

No named Prop is left as a hypothesis.

| Target | Lean | Status |
|---|---|---|
| 1 metric field with quadratic form `myersPerry` | `mpMetric`, `quad_mpMetric` (every point), `chart_tangent` | proved |
| 2 vacuum, `n = 1` is Kerr | `myersPerry_one_eq_kerr`, `mpMetric_eq_kerrBL`, `kerrBL_isVacuum` | proved, sign stated below |
| 2 `n = 2` | `mpMetric_six_isVacuum` | proved |
| 2 `n = 3`, equal spins, then any spins | `mpMetric_eight_equal_isVacuum`, `mpMetric_eight_isVacuum`; the cell `cell_isVacuum` | proved |
| 2 every `n` | `mpMetric_isVacuum`; `mpMetric_isMetricOn`, `mpMetric_isLorentzianAt` | proved |
| 3 horizon function | `quad_generator`, `generator_null_iff`, `horizon_iff_exists_null`, `omega_unique`, `orbit_degenerate_iff`, `isKilling_orbit`, `mpEven_eq_zero_iff` | proved |

- **Sign in `n = 1`.** With the conventions of `myersPerry` and `kerr`, the two agree with `μ = 2M` and the spin reversed: `myersPerry 1
  (2M) (−a) = kerr M a`. (The tree's `mpSlice_kerr` reverses `dφ` instead.) The two metric fields are the same matrix at every point.
- **"The Killing generator" in 3.** At radius `r` it is `ξ = ∂_t − ∑ a_i/(r² + a_i²) ∂_{φ_i}`, whose coefficients depend on `r`;
  `g(ξ, ξ) = −F (Π − μ r)/Π`. For a fixed radius the coefficients are constants and the field is Killing. `horizon_iff_exists_null`
  says it without naming the `Ω_i`, and `omega_unique` derives them. The metric field has a zero denominator in `dr²` at the
  horizon; these statements use only vectors with `dr = 0`. That the horizon is a smooth null hypersurface is not stated here.

## Method

1. `ricci_ks_eq_zero`: for `g = η + H k⊗k`, `k` null and geodesic, the Ricci tensor vanishes where `h = H k⊗k` solves the linear
   equations of flat space. Any dimension.
2. In Cartesian coordinates the hole is `x = (r − J) K`, `|K| = 1`, `J` the constant antisymmetric matrix of the spins, `k = dt + K`,
   `H = μ ψ(r) x·∂r`, `ψ = 1/Π`. With `P = (r − J)⁻¹`, `2r P Pᵀ = P + Pᵀ` gives every equation (`Algebra.lean`); `H` is harmonic because
   `ψ(r) ∂r` is curl-free and divergence-free. `RotData.isVacuum` is in any dimension, for any `J` that meets its hypotheses.
3. `mpMap` takes the hole's coordinates to these, with primitives of `μ r/(Π − μ r)` and `−a_j Π/((r² + a_j²)(Π − μ r))` on an interval of `r`;
   its inverse comes from the inverse function theorem, and `Covariance` carries the equations back.

Quick test before the Lean: `compute/sage/gravity_law/MyersPerryVacuum/ks_check.py`, output `ks_check.out`: the four flat-space identities at one
random point each for `n = 1, 2, 3, 4`, 60 digits, finite differences; largest residual 3.7e-27.

## Next step

- Odd dimensions: `RotData.isVacuum` applies once a `RotData` without the axis is written (`mpOdd` of `MyersPerryHecke.lean`).
- Kerr–Schild coordinates are regular on the horizon and the axes: state the vacuum theorem there, across `Π = μ r`.
- `KerrVacuum.lean` proves Kerr vacuum by another route; the two were not compared in Lean.

## Build, as printed

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum`: `Build completed successfully (10840 jobs).`

## Axioms, as printed

```
'RH.GravityLaw.MyersPerryVacuum.ricci_ks_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.RotData.isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.quad_mpMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.chart_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.mpMetric_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.mpMetric_isMetricOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.mpMetric_isLorentzianAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.mpMetric_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.myersPerry_one_eq_kerr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.mpMetric_eq_kerrBL' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.kerrBL_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.mpMetric_six_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.mpMetric_eight_equal_isVacuum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.mpMetric_eight_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.cell_isVacuum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.equal_spin_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.exists_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.exterior_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.isKilling_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.quad_generator' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.generator_null_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.generator_timelike_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.horizon_iff_exists_null' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.omega_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.orbit_degenerate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.mpEven_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.horizonFn_mpMass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.horizonFn_kerr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.MyersPerryVacuum.myersPerry_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```
