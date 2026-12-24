# Linearised

Lean: `Linearised.lean` (imports the eight files below) and `Linearised/{Variation, Gauge, PlaneWave, Frame, Polarisation,
Helicity, Spin, Newton}.lean`. Namespace `RH.GravityLaw.Linearised`. No scratch computation was kept: the signs and factors
were worked by hand and are checked by the kernel.

## Searched and reused

`rg --no-ignore --hidden -i` over the Lean of the whole tree (Mathlib excluded) for `linearised/linearized` near `ricci,
gravit, einstein, curvature`, `gravitational wave`, `graviton`, `plane wave`, `polarisation/polarization`, `helicity`,
`minkowski`, `newtonian`, `poisson equation`, `gauge invariance`, `spin 2`, `maxwell`, `double copy`; and over the md, sage, py
and tex for the gravitational ones. The combined pattern matches 1,624 Lean files, nearly all of them `YM/**` files that name
the namespace `Maxwell` or a `spin_free`; these were not opened one by one. Opened:

- `Vendor/Whole/Dec24/GravityLaw/Defs.lean`, `Calculus/*` (partial derivatives, `ricci_of_eventuallyEq`, `minkowski`),
  `Covariance/Calculus.lean` (`dM`, `SmoothM.inv`, `dM_mul`), `Covariance/Fields.lean` (`geodesicResidual`). Imported.
- `Vendor/Whole/Dec14/DoubleCopy/DoubleCopy.lean`, `Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean`. Imported.
- `Definitions/Def_U63_ConnesQuadHelicity.lean`: `helicity ρ = (Re ρ − ½) Im ρ`, a function of a zeta zero, not of a field.
- `intake/raw/thesis_other/11_qm_brandt_arithmetic/sage/40, 43, 11`: walk counts and a coupling called the graviton; 43 lists
  "momenta, polarizations" as open. The polarisations are what this module supplies.
- `.lake/ym_gap/YM/Maxwell/*.lean` (declaration list, head of `PotentialKernel.lean` and matches in `Curls.lean`): the
  Euclidean free Maxwell kernel `1/(4π²|x|²)` and its curls, not a module of the build here; it has no plane waves or
  polarisation vectors under those names. Not used.
- `quantum_gravity_needs/NEEDS.md` row C4, `READ_THESIS.md` rows on gravitons and the double copy.

## Targets

All proved with no hypothesis left as a named Prop.

1. First-order Ricci tensor. `first_order_ricci` (on `ℝ⁴`, `C³`), `hasDerivAt_ricci_minkowski` (any dimension, `C²` at the
   point), `hasDerivAt_ricci` (any constant symmetric invertible background). Also `hasDerivAt_christoffel`,
   `hasDerivAt_scalarCurvature`, `hasDerivAt_einsteinTensor`. `C²` at the point is enough; the target asked for `C³`.
2. Gauge invariance. `linRicci_symGrad`, `hasDerivAt_ricci_symGrad`; `hasDerivAt_ricci_lieMetric` for the Lie derivative
   `lieMetric (minkowski n) ξ` of `Defs.lean`; `linRicci_add_symGrad`. `C³` is enough; the target asked for `C⁴`.
3. Plane waves. `planeWave_null_or_gauge`: if the Ricci tensor of `η + ε Re(A e^{ik·x})` vanishes to first order everywhere,
   `k` is null or the wave is `∂ξ + (∂ξ)ᵀ` for a `C⁴` field `ξ`. `finrank_graviton : finrank ℂ (Graviton (toC k)) = 2` for
   every real null `k ≠ 0`. `Graviton k = polarisations k ⧸ gauge`; numerator and denominator are defined by linear
   algebra and proved to be the solutions of the law (`mem_polarisations_iff_ricci`) and the coordinate changes
   (`mem_gaugeTensors_iff`, any `C⁴` generator, not only plane waves).
   Precision added: `A` is symmetric, and `k ≠ 0` in the count (for `k = 0` the gauge amplitudes `k ⊗ ξ + ξ ⊗ k` are all zero).
4. Helicity. `graviton_eigenvalues`, `spin_two`: the eigenvalues of the rotation by `α` about the direction of propagation
   `n = −(k_1, k_2, k_3)/k_0` are exactly `e^{2iα}`, `e^{−2iα}`; `exists_helicity_basis` gives one basis of eigenvectors for all
   `α`. The rotation is Rodrigues' formula (`rotation`, `rotation_axis`), it is an isometry (`pullback_minkowski`), and its
   action on amplitudes is the `pullback` of the field (`pullback_planeWave`).
5. Newtonian limit. `hasDerivAt_ricci_tt`: `R_tt = ΔU` to first order. `hasDerivAt_einstein_newton`: `G_tt = 2 ΔU`, the other
   components 0. `einstein_dust_iff_poisson`, `poisson`: all components of `G = κ T` for dust at rest hold to first order iff
   `ΔU = (κ/2) ρ`, which is `4πG ρ` at `κ = 8πG`. `newton_acceleration`, `newton_of_isGeodesic`: acceleration over `ε` tends to
   `−grad U`. `inverse_square_law`, `laplacian_pointMass` for `U = −M/r`.
   Convention: the amplitude is `ε` in `g = η − 2 ε U (dt² + dx² + dy² + dz²)`, `U` a function on `ℝ³`. "Slow" means that the
   velocity tends to `(1, 0, 0, 0)` as `ε → 0`; the derivative is in the curve parameter, not in coordinate time.
   `exists_newton_family` shows that the hypotheses of `newton_acceleration` can be met at every point: its curves satisfy the
   geodesic equation at the one parameter value where the acceleration is taken. Existence of a family of curves that
   are geodesics at every parameter value, the hypothesis of `newton_of_isGeodesic`, is not proved here.
6. Double copy. `graviton_eq_photon_squared`: the classes of helicity `2s`, `s = ±1`, are exactly the classes of `a ⊗ a` for `a`
   a photon amplitude of helicity `s` with the same `k`; the photon is defined by Maxwell's equations
   (`mem_photonPolarisations_iff`, `finrank_photon`, `photon_eigenvalues`); squaring respects gauge (`square_gauge`).
   Join with `RH.DoubleCopy`: `gravity_eq_trace`, `gravity q (√q tr_photon(θ)) = q tr_graviton(θ)`;
   `gravity_vacuum_eq_trace`, the same at the imaginary angle `i · rapidity q`, where `√q tr_photon = q + 1`;
   `doubled_rapidity_eq_trace`, the identity `(2 cosh η)² − 2 = 2 cosh 2η` as the two traces at `iη`.
   What this says: the kernel `λ² − 2q` is the trace of the rotation on helicity ±2 written in the trace on helicity ±1. It
   does not say that a Hecke eigenvalue is a photon, and it is about polarisations, not scattering amplitudes.

`isNull_example`: `(−1, 0, 0, 1)` is null and nonzero, so the families are not empty.

## Next step

Existence of geodesics of `newtonMetric U ε` near a point from Mathlib's Picard–Lindelöf theorem, which would supply the family
in `newton_of_isGeodesic` locally; the quantised field on `Graviton k` (row C4 of `NEEDS.md` asks for it after the classical one).

## Build

`scripts/lean_queue.sh Vendor.Whole.Dec24.GravityLaw.Linearised`: `Build completed successfully (2929 jobs).`

`Axioms/Linearised.lean`:

```
'RH.GravityLaw.Linearised.hasDerivAt_ricci' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.first_order_ricci' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.hasDerivAt_christoffel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.hasDerivAt_einsteinTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.linRicci_symGrad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.hasDerivAt_ricci_symGrad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.hasDerivAt_ricci_lieMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.planeWave_vacuum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.planeWave_gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.planeWave_null_or_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.mem_polarisations_iff_ricci' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.mem_gaugeTensors_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.mem_photonPolarisations_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.finrank_graviton' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.finrank_photon' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.exists_helicity_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.graviton_eigenvalues' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.photon_eigenvalues' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.spin_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.rotation_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.pullback_minkowski' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.pullback_planeWave' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.graviton_eq_photon_squared' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.square_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.trace_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.gravity_eq_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.gravity_vacuum_eq_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.doubled_rapidity_eq_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.isNull_example' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.linRicci_newton' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.hasDerivAt_ricci_tt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.hasDerivAt_einstein_newton' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.newtonMetric_isLorentzianAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.restCovector_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.einstein_dust_iff_poisson' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.poisson' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.geodesic_first_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.newton_acceleration' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.newton_of_isGeodesic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.exists_newton_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.laplacian_pointMass' depends on axioms: [propext, Classical.choice, Quot.sound]
'RH.GravityLaw.Linearised.inverse_square_law' depends on axioms: [propext, Classical.choice, Quot.sound]
```
