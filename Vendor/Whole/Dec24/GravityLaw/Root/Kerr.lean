import Vendor.Whole.Dec24.GravityLaw.KerrVacuum
import Vendor.Whole.Dec24.GravityLaw.Horizon
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic
import Vendor.Whole.Dec24.GravityLaw.KerrWave
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov

/-!
# The path of the black hole: from Einstein's equations to Hawking's temperature

`horizon_radius` derives the position of the horizons from the metric: in ingoing coordinates the surface `r = const` is null, that is
`g^{rr} = 0`, exactly at the tree's `rp` and `rm`. `KerrPath` states the path as one conjunction on the one metric field
`RH.GravityLaw.Horizon.kerrBL` and its ingoing form `kerrIn`.

On the proof path: the horizon, surface gravity, area, angular velocity, photon orbits, near-region temperatures and Hawking's
temperature of the record's hole, each as listed in `KerrPath`, are consequences of the metric, and the metric of Einstein's equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open RH.GravityLaw RH.KerrComplexTime

/-- **The horizons are where the surfaces `r = const` are null**, at every point off the ring and off the axis. -/
theorem horizon_radius {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) {p : Coord 4} (hS : Horizon.Sig a (p 1) (p 2) ≠ 0)
    (hs : Real.sin (p 2) ≠ 0) : inverseMetric (Horizon.kerrIn M a) p 1 1 = 0 ↔ p 1 = rp M a ∨ p 1 = rm M a := by
  have e : inverseMetric (Horizon.kerrIn M a) p 1 1 = Horizon.Del M a (p 1) / Horizon.Sig a (p 1) (p 2) := by
    rw [Horizon.inverseMetric_kerrIn hS hs]
    rfl
  rw [e, div_eq_zero_iff, or_iff_left hS, show Horizon.Del M a (p 1) = p 1 ^ 2 - 2 * M * p 1 + a ^ 2 from rfl, delta_eq h ha,
    mul_eq_zero, sub_eq_zero, sub_eq_zero, or_comm]

/-- **The path of the black hole.** In order:

* the vacuum equations on the rotating ansatz select `h = C r`; the Kerr metric is a vacuum solution on its whole Boyer–Lindquist domain,
  Lorentzian outside; its form in ingoing coordinates is smooth through the horizon and is the same metric outside;
* the surfaces `r = const` are null exactly at the tree's `rp`, `rm`; `∂_t + Ω₊∂_φ` is a Killing field, null at `rp`; the surface gravity is
  the tree's `kp`, as the limit of the metric's expression and from the gradient at the horizon; the numbers `Ω`, `κ` read off the
  metric are the tree's `omp`, `kp`; the integral of the induced area element is the tree's `area`; the first law and
  Smarr's formula hold for these numbers, which exist for every sub-extremal hole;
* the principal null rays are geodesics; the circular null geodesics of the equator are the tree's photon orbits, in both coordinates and
  in the tree's parameters; energy, angular momentum, mass and Carter's constant are conserved; the last stable circular orbit of
  Schwarzschild is at `6M`;
* the wave operator separates; it is the Casimir of `sl(2, ℝ)` plus the Laplacian of the sphere and a term in `∂_t²`; the near-region
  operator determines the squares of the tree's temperatures `tR`, `tL` within the family of triples; `tR = κ₊/(2πΩ₊)` and
  `tL (A₊ − A₋) = tR (A₊ + A₋)`; and the eigenvalue of the Casimir is `−s(1 − s)`;
* the wave operator of `kerrBL` on a separated mode is the radial operator, and on the outgoing profile `e^{iq r*}`, `q = ω − mΩ₊`, that
  operator tends to `0` at the horizon; the outgoing mode is a power of the Kruskal coordinate `U`; for wave packets `φ(δu) e^{−iqu}` of
  that mode in the retarded time `u` (functions of one variable, not shown here to solve the wave equation of `kerrBL`) the mean number of
  particles with respect to `U` tends, as `δ → 0`, to `1/(e^{q/T} − 1)` with `T = κ₊/2π`, for the `Ω`, `κ` read off the metric, and at
  the rung `D` with the tree's temperature `hawkT D`.

Each conjunct is the statement of the theorem of the same name. -/
theorem KerrPath :
    type_of% (@KerrVacuum.kerrAnsatz_isVacuum_iff) ∧ type_of% (@KerrVacuum.kerrBL_isVacuum) ∧
    type_of% (@KerrVacuum.kerrBL_exterior) ∧ type_of% (@Horizon.contDiffAt_kerrIn) ∧
    type_of% (@Horizon.pullback_kerrIn_exterior) ∧
    type_of% (@horizon_radius) ∧ type_of% (@Horizon.isKilling_kerrBL) ∧ type_of% (@Horizon.quad_chi_horizon) ∧
    type_of% (@Horizon.omega_unique) ∧ type_of% (@Horizon.tendsto_surfaceGravity) ∧ type_of% (@Horizon.horizon_gradient) ∧
    type_of% (@Horizon.horizon_data_iff) ∧ type_of% (@Horizon.metricArea_eq) ∧ type_of% (@Horizon.first_law_of_metric) ∧
    type_of% (@Horizon.smarr_of_metric) ∧ type_of% (@Horizon.exists_horizon_data) ∧
    type_of% (@KerrGeodesic.principalRay_isGeodesicOn) ∧ type_of% (@KerrGeodesic.photonOrbit_iff_BL) ∧
    type_of% (@KerrGeodesic.photonOrbit_iff_In) ∧ type_of% (@KerrGeodesic.geodesic_of_param) ∧
    type_of% (@KerrGeodesic.conserved) ∧ type_of% (@KerrGeodesic.isco) ∧
    type_of% (@KerrWave.separation) ∧ type_of% (@KerrWave.sig_mul_waveOpC_eq_casimir) ∧
    type_of% (@KerrWave.cms_brackets) ∧ type_of% (@KerrWave.temperature_right) ∧ type_of% (@KerrWave.temperature_left) ∧
    type_of% (@Horizon.tR_eq) ∧ type_of% (@Horizon.tL_mul_area) ∧ type_of% (@KerrWave.kerr_wave_casimir) ∧
    type_of% (@Bogoliubov.kerr_mode) ∧ type_of% (@Bogoliubov.hawking_radiation) ∧ type_of% (@Bogoliubov.hawking_metric) ∧
    type_of% (@Bogoliubov.hawking_rung) ∧ type_of% (Bogoliubov.hypotheses_nonempty) :=
  ⟨@KerrVacuum.kerrAnsatz_isVacuum_iff, @KerrVacuum.kerrBL_isVacuum, @KerrVacuum.kerrBL_exterior, @Horizon.contDiffAt_kerrIn,
    @Horizon.pullback_kerrIn_exterior, @horizon_radius, @Horizon.isKilling_kerrBL, @Horizon.quad_chi_horizon,
    @Horizon.omega_unique, @Horizon.tendsto_surfaceGravity, @Horizon.horizon_gradient, @Horizon.horizon_data_iff,
    @Horizon.metricArea_eq, @Horizon.first_law_of_metric, @Horizon.smarr_of_metric, @Horizon.exists_horizon_data,
    @KerrGeodesic.principalRay_isGeodesicOn, @KerrGeodesic.photonOrbit_iff_BL, @KerrGeodesic.photonOrbit_iff_In,
    @KerrGeodesic.geodesic_of_param, @KerrGeodesic.conserved, @KerrGeodesic.isco, @KerrWave.separation,
    @KerrWave.sig_mul_waveOpC_eq_casimir, @KerrWave.cms_brackets, @KerrWave.temperature_right, @KerrWave.temperature_left,
    @Horizon.tR_eq, @Horizon.tL_mul_area, @KerrWave.kerr_wave_casimir, @Bogoliubov.kerr_mode, @Bogoliubov.hawking_radiation,
    @Bogoliubov.hawking_metric, @Bogoliubov.hawking_rung, Bogoliubov.hypotheses_nonempty⟩

end RH.GravityLaw.Root
