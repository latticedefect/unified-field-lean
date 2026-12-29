import Vendor.Whole.Dec28.DensityFabric.DensityFabric

/-!
# The minimum principle for the densities at an imaginary potential

Tom, 2026-12-28: "prove the minimum principle for the densities at imaginary potential".

At a real potential the minimum principle is Mermin's over the charge (`mermin`, `mermin_fabric`): the grand functional
`free(Q) − μQ`. At an imaginary potential it cannot be: the charge law `r^{|Q|} e^{−iQθ_p}` is complex (`density_charge`), and there
is no Legendre transform. Its Fourier transform, the density on the circle, is positive, and the principle lives there, on the angle.

**The functional.** For a trial density `q` on the circle (continuous, `q ≥ 0`, `∫₀^{2π} q = 2π`) and the prime's angle `a`,
`grandFunctional r a q = ∫₀^{2π} q (log q + v_a)`:
* the entropy `∫ q log q`, the same for every wave (Mermin's universal functional for an ideal gas on the circle);
* the external potential `v_a(θ) = log(1 − 2r cos(θ − a) + r²)`, which is minus the logarithm of the charged pair's partition
  function at the imaginary potential `i(θ − a)` (**`extPot_eq_pairZ`**, from `pairZ_imag`). It depends on the wave only through
  its Satake angle.

**The principle.**
* `mul_log_sub_mul_log_ge`, `mul_log_sub_mul_log_eq_iff`: `x log x − x log y ≥ x − y` for `x ≥ 0 < y`, with equality only at `x = y`.
* `log_poissonK_shift`: `log P_r(θ − a) = log(1 − r²) − v_a(θ)`: the density is the Gibbs state of the potential `v_a`.
* **`grandFunctional_poisson`**: at the density the functional is `2π log(1 − r²)`.
* **`grandFunctional_ge`**: every trial density gives at least `2π log(1 − r²)`.
* **`grandFunctional_eq_iff`**: equality holds exactly when the trial density is the density on `[0, 2π]`.
* **`density_minimizes`**: for the prime `p` at `σ > 0` the density `ρ_p` is the unique minimiser, with minimum
  `2π log(1 − p^{−2σ})`, minus the logarithm of the gas's neutral sector, whose weight is `1/(1 − r²)` (charge `0` in
  `RH.ChemicalPotential.sector_hasSum`).

**Over all the primes.**
* **`density_zero_split`**: at the angle `0`, `ρ_p(0) = e^{min_p/2π} · (1 − 2r cos θ_p + r²)⁻¹`: the Gibbs minimum times the Euler
  factor.
* **`minima_hasProd`**: for `σ > ½` the exponentiated minima multiply to `1/ζ(2σ)`.

**What it teaches.** The density functional of the Hohenberg–Kohn page has a minimum principle at an imaginary potential after
all, on the circle: the entropy is universal, the wave enters only through its Satake angle as the external potential
`−log Z(i(θ − θ_p))`, and the density of each prime is the unique minimiser. The minimum is minus the logarithm of the neutral sector of the prime's gas, and
over all the primes the minima multiply to `1/ζ(2σ)`. That is the factor that gives the `+1` of `curve_density_product`: since
`ρ_p(0)` is the minimum times the Euler factor, `∏_p ρ_p(0) = L/ζ(2σ)`, and `1/ζ(2σ)` vanishes to first order at the centre. The
squares of the primes, which add one to the rank there, are the minima of the density functional.

**Triviality check.** The principle is Gibbs's variational principle (relative entropy `≥ 0`), proved here on the circle from
`log t ≤ t − 1`; any positive density is the Gibbs state of its own `−log`. It is the continuum form of the tree's finite
`RH.ChemicalPotential.boltz_unique_min`. What is particular here is the potential, `−log` of the gas's partition function at the
imaginary potential (`extPot_eq_pairZ`), the minimum, minus the log of the neutral sector, and the product over the primes, `1/ζ(2σ)`.
Trial densities are continuous; the interacting (Kohn–Sham) form is `KohnSham.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real Set MeasureTheory
open RH.Hammer.WeilCohnElkies (poissonK)
open RH.DensityFunctional (density angle)

/-! ## 1. The external potential and the functional -/

/-- **The external potential of the angle `a`**: `v_a(θ) = log(1 − 2r cos(θ − a) + r²)`. -/
def extPot (r a θ : ℝ) : ℝ := Real.log (1 - 2 * r * Real.cos (θ - a) + r ^ 2)

/-- **The grand functional of a trial density** `q` on the circle: `∫₀^{2π} q (log q + v_a)`. -/
def grandFunctional (r a : ℝ) (q : ℝ → ℝ) : ℝ := ∫ θ in (0 : ℝ)..2 * π, (q θ * Real.log (q θ) + q θ * extPot r a θ)

/-- **The external potential is minus the logarithm of the gas at the imaginary potential**: `pairZ r (i(θ − a)) = e^{−v_a(θ)}`. -/
theorem extPot_eq_pairZ {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a θ : ℝ) :
    pairZ r (((θ - a : ℝ) : ℂ) * Complex.I) = ((Real.exp (-extPot r a θ) : ℝ) : ℂ) := by
  have hd := RH.PrimeLayer.denom_pos h0 h1 (θ - a)
  rw [pairZ_imag, extPot, Real.exp_neg, Real.exp_log hd, one_div]

theorem continuous_extPot {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a : ℝ) : Continuous (extPot r a) :=
  Continuous.log (by fun_prop) fun θ => (RH.PrimeLayer.denom_pos h0 h1 (θ - a)).ne'

/-- **The density is the Gibbs state of the external potential**: `log P_r(θ − a) = log(1 − r²) − v_a(θ)`. -/
theorem log_poissonK_shift {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a θ : ℝ) :
    Real.log (poissonK r (θ - a)) = Real.log (1 - r ^ 2) - extPot r a θ := by
  have hd := RH.PrimeLayer.denom_pos h0 h1 (θ - a)
  have hn : 0 < 1 - r ^ 2 := by nlinarith
  unfold poissonK extPot
  exact Real.log_div hn.ne' hd.ne'

/-! ## 2. Relative entropy on the circle -/

/-- `x log x − x log y ≥ x − y` for `x ≥ 0`, `y > 0`. -/
theorem mul_log_sub_mul_log_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ x * Real.log x - x * Real.log y := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp only [zero_mul, sub_zero, zero_sub]
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hx')
    rw [Real.log_div hy.ne' hx'.ne'] at h
    have h2 : x * (Real.log y - Real.log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h hx'.le
    have e : x * (y / x - 1) = y - x := by field_simp
    rw [e, mul_sub] at h2
    linarith

/-- Equality holds only at `x = y`. -/
theorem mul_log_sub_mul_log_eq_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log x - x * Real.log y = x - y ↔ x = y := by
  constructor
  · intro h
    rcases hx.eq_or_lt with rfl | hx'
    · simp only [zero_mul, sub_zero, zero_sub] at h
      linarith
    · by_contra hne
      have h1 : y / x ≠ 1 := fun h' => hne ((div_eq_one_iff_eq hx'.ne').1 h').symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hy hx') h1
      rw [Real.log_div hy.ne' hx'.ne'] at hlt
      have h2 : x * (Real.log y - Real.log x) < x * (y / x - 1) := mul_lt_mul_of_pos_left hlt hx'
      have e : x * (y / x - 1) = y - x := by field_simp
      rw [e, mul_sub] at h2
      linarith
  · rintro rfl
    ring

/-! ## 3. The principle -/

/-- **At the density the functional is `2π log(1 − r²)`.** -/
theorem grandFunctional_poisson {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a : ℝ) :
    grandFunctional r a (fun θ => poissonK r (θ - a)) = 2 * π * Real.log (1 - r ^ 2) := by
  have e : grandFunctional r a (fun θ => poissonK r (θ - a)) =
      ∫ θ in (0 : ℝ)..2 * π, Real.log (1 - r ^ 2) * poissonK r (θ - a) := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    show poissonK r (θ - a) * Real.log (poissonK r (θ - a)) + poissonK r (θ - a) * extPot r a θ = _
    rw [log_poissonK_shift h0 h1]
    ring
  rw [e, intervalIntegral.integral_const_mul, RH.DensityFunctional.integral_poissonK_shift h0 h1]
  ring

/-- The pointwise form: `q log q + q v_a − (q − P + q log(1 − r²)) ≥ 0`, zero exactly where `q = P`. -/
theorem gibbs_pointwise {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a θ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (x * Real.log x + x * extPot r a θ) - (x - poissonK r (θ - a) + x * Real.log (1 - r ^ 2)) ∧
      ((x * Real.log x + x * extPot r a θ) - (x - poissonK r (θ - a) + x * Real.log (1 - r ^ 2)) = 0 ↔
        x = poissonK r (θ - a)) := by
  have hP := RH.DensityFunctional.poissonK_pos h0 h1 (θ - a)
  have e : (x * Real.log x + x * extPot r a θ) - (x - poissonK r (θ - a) + x * Real.log (1 - r ^ 2)) =
      (x * Real.log x - x * Real.log (poissonK r (θ - a))) - (x - poissonK r (θ - a)) := by
    rw [log_poissonK_shift h0 h1]
    ring
  rw [e]
  refine ⟨sub_nonneg.2 (mul_log_sub_mul_log_ge hx hP), ?_⟩
  rw [sub_eq_zero]
  exact mul_log_sub_mul_log_eq_iff hx hP

theorem integral_lower {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a : ℝ) {q : ℝ → ℝ} (hq : Continuous q)
    (hmass : ∫ θ in (0 : ℝ)..2 * π, q θ = 2 * π) :
    ∫ θ in (0 : ℝ)..2 * π, (q θ - poissonK r (θ - a) + q θ * Real.log (1 - r ^ 2)) = 2 * π * Real.log (1 - r ^ 2) := by
  have hP : Continuous fun θ => poissonK r (θ - a) :=
    (RH.PrimeLayer.continuous_poissonK h0 h1).comp (continuous_id.sub continuous_const)
  have i1 : IntervalIntegrable (fun θ => q θ - poissonK r (θ - a)) volume 0 (2 * π) := (hq.sub hP).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => q θ * Real.log (1 - r ^ 2)) volume 0 (2 * π) :=
    (hq.mul continuous_const).intervalIntegrable _ _
  have i3 : IntervalIntegrable q volume 0 (2 * π) := hq.intervalIntegrable _ _
  have i4 : IntervalIntegrable (fun θ => poissonK r (θ - a)) volume 0 (2 * π) := hP.intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_sub i3 i4, intervalIntegral.integral_mul_const, hmass,
    RH.DensityFunctional.integral_poissonK_shift h0 h1]
  ring

theorem continuous_integrand {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a : ℝ) {q : ℝ → ℝ} (hq : Continuous q) :
    Continuous fun θ => q θ * Real.log (q θ) + q θ * extPot r a θ :=
  (Real.continuous_mul_log.comp hq).add (hq.mul (continuous_extPot h0 h1 a))

/-- **Every trial density gives at least `2π log(1 − r²)`.** -/
theorem grandFunctional_ge {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a : ℝ) {q : ℝ → ℝ} (hq : Continuous q)
    (hq0 : ∀ θ, 0 ≤ q θ) (hmass : ∫ θ in (0 : ℝ)..2 * π, q θ = 2 * π) :
    2 * π * Real.log (1 - r ^ 2) ≤ grandFunctional r a q := by
  have hP : Continuous fun θ => poissonK r (θ - a) :=
    (RH.PrimeLayer.continuous_poissonK h0 h1).comp (continuous_id.sub continuous_const)
  rw [← integral_lower h0 h1 a hq hmass]
  refine intervalIntegral.integral_mono_on (by positivity)
    (((hq.sub hP).add (hq.mul continuous_const)).intervalIntegrable _ _)
    ((continuous_integrand h0 h1 a hq).intervalIntegrable _ _) fun θ _ => ?_
  have := (gibbs_pointwise h0 h1 a θ (hq0 θ)).1
  linarith

/-- **The minimiser is the density, and only it**: a trial density reaches `2π log(1 − r²)` exactly when it is `P_r(· − a)` on
`[0, 2π]`. -/
theorem grandFunctional_eq_iff {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a : ℝ) {q : ℝ → ℝ} (hq : Continuous q)
    (hq0 : ∀ θ, 0 ≤ q θ) (hmass : ∫ θ in (0 : ℝ)..2 * π, q θ = 2 * π) :
    grandFunctional r a q = 2 * π * Real.log (1 - r ^ 2) ↔ EqOn q (fun θ => poissonK r (θ - a)) (Icc 0 (2 * π)) := by
  have hπ := Real.pi_pos
  have hP : Continuous fun θ => poissonK r (θ - a) :=
    (RH.PrimeLayer.continuous_poissonK h0 h1).comp (continuous_id.sub continuous_const)
  constructor
  · intro h
    set g : ℝ → ℝ := fun θ => (q θ * Real.log (q θ) + q θ * extPot r a θ) - (q θ - poissonK r (θ - a) + q θ * Real.log (1 - r ^ 2))
      with hgdef
    have hgc : Continuous g := (continuous_integrand h0 h1 a hq).sub ((hq.sub hP).add (hq.mul continuous_const))
    have hg0 : ∀ θ, 0 ≤ g θ := fun θ => (gibbs_pointwise h0 h1 a θ (hq0 θ)).1
    have i1 : IntervalIntegrable (fun θ => q θ * Real.log (q θ) + q θ * extPot r a θ) volume 0 (2 * π) :=
      (continuous_integrand h0 h1 a hq).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ => q θ - poissonK r (θ - a) + q θ * Real.log (1 - r ^ 2)) volume 0 (2 * π) :=
      ((hq.sub hP).add (hq.mul continuous_const)).intervalIntegrable _ _
    have hint : ∫ θ in (0 : ℝ)..2 * π, g θ = 0 := by
      show ∫ θ in (0 : ℝ)..2 * π, ((q θ * Real.log (q θ) + q θ * extPot r a θ) -
        (q θ - poissonK r (θ - a) + q θ * Real.log (1 - r ^ 2))) = 0
      rw [intervalIntegral.integral_sub i1 i2, integral_lower h0 h1 a hq hmass]
      unfold grandFunctional at h
      rw [h, sub_self]
    have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by positivity)
      (Filter.Eventually.of_forall hg0) (hgc.intervalIntegrable _ _)).1 hint
    have hae' : g =ᵐ[volume.restrict (Ioo 0 (2 * π))] 0 := ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hae
    have hzero : EqOn g 0 (Ioo 0 (2 * π)) :=
      Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo hgc.continuousOn continuousOn_const
    have hIoo : EqOn q (fun θ => poissonK r (θ - a)) (Ioo 0 (2 * π)) := fun θ hθ =>
      ((gibbs_pointwise h0 h1 a θ (hq0 θ)).2).1 (hzero hθ)
    refine hIoo.of_subset_closure hq.continuousOn hP.continuousOn Ioo_subset_Icc_self ?_
    rw [closure_Ioo (by positivity)]
  · intro h
    have e : grandFunctional r a q = grandFunctional r a (fun θ => poissonK r (θ - a)) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [uIcc_of_le (by positivity)] at hθ
      show q θ * Real.log (q θ) + q θ * extPot r a θ =
        poissonK r (θ - a) * Real.log (poissonK r (θ - a)) + poissonK r (θ - a) * extPot r a θ
      rw [h hθ]
    rw [e, grandFunctional_poisson h0 h1]

/-! ## 4. The density of a prime, and all the primes -/

/-- **The density of a prime is the unique minimiser of the grand functional at its imaginary potential**: for `σ > 0`, with
`r = p^{−σ}` and `a = θ_p`, the density gives `2π log(1 − p^{−2σ})`, every trial density gives at least that, and only the density
gives it. -/
theorem density_minimizes (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    grandFunctional ((p : ℝ) ^ (-σ)) (angle lam p) (density lam σ p) = 2 * π * Real.log (1 - ((p : ℝ) ^ (-σ)) ^ 2) ∧
      ∀ q : ℝ → ℝ, Continuous q → (∀ θ, 0 ≤ q θ) → ∫ θ in (0 : ℝ)..2 * π, q θ = 2 * π →
        2 * π * Real.log (1 - ((p : ℝ) ^ (-σ)) ^ 2) ≤ grandFunctional ((p : ℝ) ^ (-σ)) (angle lam p) q ∧
        (grandFunctional ((p : ℝ) ^ (-σ)) (angle lam p) q = 2 * π * Real.log (1 - ((p : ℝ) ^ (-σ)) ^ 2) ↔
          EqOn q (density lam σ p) (Icc 0 (2 * π))) := by
  obtain ⟨r0, r1⟩ := RH.DensityFunctional.radius_mem hp hσ
  refine ⟨grandFunctional_poisson r0.le r1 _, fun q hq hq0 hmass =>
    ⟨grandFunctional_ge r0.le r1 _ hq hq0 hmass, grandFunctional_eq_iff r0.le r1 _ hq hq0 hmass⟩⟩

/-- **At the photon's angle the density is the Gibbs minimum times the Euler factor**:
`ρ_p(0) = e^{min_p/2π} · (1 − 2r cos θ_p + r²)⁻¹`. -/
theorem density_zero_split (lam : ℕ → ℂ) {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 0 < σ) :
    density lam σ p 0 = Real.exp (grandFunctional ((p : ℝ) ^ (-σ)) (angle lam p) (density lam σ p) / (2 * π)) *
      (1 - 2 * (p : ℝ) ^ (-σ) * Real.cos (angle lam p) + ((p : ℝ) ^ (-σ)) ^ 2)⁻¹ := by
  obtain ⟨r0, r1⟩ := RH.DensityFunctional.radius_mem hp hσ
  have hn : 0 < 1 - ((p : ℝ) ^ (-σ)) ^ 2 := by nlinarith
  rw [(density_minimizes lam hp hσ).1, mul_div_cancel_left₀ _ (by positivity : (2 * π : ℝ) ≠ 0), Real.exp_log hn]
  show poissonK ((p : ℝ) ^ (-σ)) (0 - angle lam p) = _
  unfold poissonK
  rw [zero_sub, Real.cos_neg, div_eq_mul_inv]

/-- **Over all the primes the minima multiply to `1/ζ(2σ)`**, for `σ > ½`. -/
theorem minima_hasProd (lam : ℕ → ℂ) {σ : ℝ} (hσ : 1 / 2 < σ) :
    HasProd (fun p : Nat.Primes =>
        ((Real.exp (grandFunctional (((p : ℕ) : ℝ) ^ (-σ)) (angle lam (p : ℕ)) (density lam σ (p : ℕ)) / (2 * π)) : ℝ) : ℂ))
      (riemannZeta (2 * σ))⁻¹ := by
  have h2σ : 1 < ((2 * σ : ℝ) : ℂ).re := by simp; linarith
  have hz := riemannZeta_eulerProduct_hasProd h2σ
  have hz0 : riemannZeta ((2 * σ : ℝ) : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h2σ.le
  rw [show (2 : ℂ) * (σ : ℂ) = ((2 * σ : ℝ) : ℂ) by push_cast; ring]
  refine (hz.inv₀ hz0).congr_fun fun p => ?_
  obtain ⟨r0, r1⟩ := RH.DensityFunctional.radius_mem p.2 (by linarith : 0 < σ)
  set x : ℝ := ((p : ℕ) : ℝ) ^ (-σ) with hxdef
  have hn : 0 < 1 - x ^ 2 := by nlinarith
  have hx2 : ((p : ℕ) : ℂ) ^ (-(((2 * σ : ℝ)) : ℂ)) = ((x ^ 2 : ℝ) : ℂ) := by
    rw [hxdef, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast; ring_nf
  rw [(density_minimizes lam p.2 (by linarith : 0 < σ)).1, mul_div_cancel_left₀ _ (by positivity : (2 * π : ℝ) ≠ 0),
    Real.exp_log hn, inv_inv, hx2]
  push_cast
  ring

end RH.DensityFabric
