import Vendor.Whole.Dec24.GravityLaw.CoverGowdy
import Vendor.Whole.Dec24.GravityLaw.KerrChiral
import Vendor.Whole.Dec24.InversionPath.HoleJoin
import Vendor.Whole.Dec24.InversionPath.TwistJoin
import Vendor.Whole.Nov21.KerrDoubling.KerrDoubling
import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Dec13.PhaseIndependence.PrimeTouch

/-!
# The clock of the covers: closed orbits, the weight as area time, and the boost between the horizons

Tom, 2026-12-24: "lets push it to be more speculative we are close and have a lot of this pinned". Three readings of what is
pinned, each made a theorem here.

**1. The scaled torus is a closed orbit.** `degP_scaled`, `degQ_scaled`, `scaled_shape`: the cover `(g, 0, g)` of a Gowdy pair
(the torus scaled by `g`, of degree `g²`) is the same pair read `2 log g` later in area time: same fields, same shape. In shape
and time the scalings are closed orbits, of period `2 log p` for a prime.

**2. The weight of a cover is its area time.** `coverWeight_eq_exp`: `n^(−u)/√n = e^(−(u + ½) log n)`, and every cover of
degree `n` lives `log n` later (`deg_isGowdySolution`). `wave_laplace`: so the sum of `wave_cover_sum` is
`Σ_n (Σ covers of degree n) e^(−(u + ½) τ_n) = ψ · L(u)` with `τ_n = log n`: the `L`-function is the transform in area time of the
wave summed over the covers, and `u + ½` is the frequency conjugate to area time.

**3. The functional equation, time reversal, and the boost between the horizons.**
* `local_functional_equation`: `1 − λ/(p x) + p/(p x)² = (1 − λ x + p x²)/(p x²)`; `inversion_is_reflection`:
  `x = p^(−s) ↦ 1/(p x)` is `s ↦ 1 − s`; `inversion_radius`: on `x = 1/(2r)` with `a² = p/4` it is `r ↦ a²/r`, the inversion that
  exchanges the horizons (`RH.InversionPath.kerr_inversion`).
* `critical_radius`: its fixed radius `r = a` has `1/(2a) = p^(−½)` and lies strictly between the horizons of the rung of `p`: the
  critical line is the sphere `r = a` inside the hole.
* `horizonBoost M a r = a²/(2M − r)`: time reversal `r ↦ 2M − r` (`u ↦ π − u` of `KerrWhole.lean`) followed by the inversion.
  `horizonBoost_fixed`: its fixed points are the two horizons. **`horizonBoost_multiplier`**: in the coordinate
  `(r − r₁)/(r − r₂)` it is multiplication by `r₁/r₂`. `rung_boost`: for the rung of `p` that factor is `p`, and
  `log p = 2 · touch(p + 1)` is the step of the cover of degree `p` in area time (`touch_time`).

**4. Light is boosted, mass is rotated** (Tom: "yes light just goes, but mass its roateded"). `RH.BoostRotation` (2026-12-13)
has the vacuum as a boost at the rapidity `η = ½ log q` and matter as a rotation by `θ`, `λ = 2√q cos θ`. Here both are the one
map `horizonBoost` of the radius.
* `rung_boost_rapidity`: for the rung of `p` its factor is `e^(2η)`, `η = RH.BoostRotation.rapidity p`.
* `boost_multiplier_field`: the same identity in any field, for the two roots of `r² − (r₁ + r₂) r + r₁ r₂`.
* **`matter_rotation`**: for `λ = 2√q cos θ` the two horizons are the complex numbers `(√q/2) e^(±iθ)`, and the map
  `r ↦ a²/(2M − r)` multiplies `(r − r₁)/(r − r₂)` by `e^(2iθ)`: a rotation by twice the angle.

**5. The codes are matter** (Tom: "I think you should looka t the codes"). `RH.InversionPath.golay_twist_hasse`: the code
transform of the Golay twist, inversion in `𝔽₈`, obeys Hasse's bound.
* **`golay_twist_matter`**: so the hole of each of its values `λ = walshZ inv8 u v − 1` at `q = 8` has no wedge of bulk time,
  and `λ = 2√8 cos θ` for an angle `θ`: its boost is a rotation.

**6. The periods of the closed orbits** (Tom: "points toward time like th etime crystal"). `closed_orbit_periods_independent`:
the periods `2 log p` of the closed orbits of the primes are linearly independent over `ℚ`
(`RH.PhaseIndependence.log_primes_linearIndependent`); `scaled_period_add`: the period of the scaling by `g g'` is the sum of the
two periods.

What is not here: a trace formula over these closed orbits, the zeros of `L` as the frequencies at which the covers cancel, and
a state of the quantum theory that has these periods and not every time translation.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.CoverClock

open Finset RH.GravityLaw RH.GravityLaw.Gowdy RH.GravityLaw.Root RH.BilliardBound RH.GravityLaw.HoleLattice RH.HeckeHoles
  UpperHalfPlane

/-! ## 1. The scaled torus is the same space-time, later -/

/-- **The `P` of the torus scaled by `g` is `P` read `2 log g` later.** -/
theorem degP_scaled (P : Coord 2 → ℝ) {g : ℕ} (hg : 0 < g) : degP P g g = fun r => P (zoom (2 * Real.log g) r) := by
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg
  funext r
  show P (zoom (Real.log ((g : ℝ) * g)) r) - Real.log ((g : ℝ) / g) = _
  rw [div_self hgr.ne', Real.log_one, sub_zero, Real.log_mul hgr.ne' hgr.ne', ← two_mul]

/-- **The `Q` of the torus scaled by `g` is `Q` read `2 log g` later.** -/
theorem degQ_scaled (Q : Coord 2 → ℝ) {g : ℕ} (hg : 0 < g) : degQ Q g g 0 = fun r => Q (zoom (2 * Real.log g) r) := by
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg
  funext r
  show Real.exp (Real.log ((g : ℝ) / g)) * Q (zoom (Real.log ((g : ℝ) * g)) r) + 0 / (g : ℝ) = _
  rw [div_self hgr.ne', Real.log_one, Real.exp_zero, one_mul, zero_div, add_zero, Real.log_mul hgr.ne' hgr.ne',
    ← two_mul]

/-- **A closed orbit**: the torus scaled by `g` has the shape of the space-time `2 log g` later. -/
theorem scaled_shape (P Q : Coord 2 → ℝ) {g : ℕ} (hg : 0 < g) (r : Coord 2) :
    gowdyPt (degP P g g) (degQ Q g g 0) r = gowdyPt P Q (zoom (2 * Real.log g) r) := by
  rw [degP_scaled P hg, degQ_scaled Q hg]
  rfl

/-! ## 2. The weight of a cover is its area time -/

/-- **`n^(−u)/√n = e^(−(u + ½) log n)`.** -/
theorem coverWeight_eq_exp (u : ℂ) {n : ℕ} (hn : 0 < n) :
    coverWeight u n = Complex.exp (-(u + 1 / 2) * ((Real.log n : ℝ) : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := Complex.natCast_log.symm
  have hsqrt : ((√(n : ℝ) : ℝ) : ℂ) = Complex.exp (((Real.log n / 2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_exp, Real.exp_half, Real.exp_log hnr]
  unfold coverWeight
  rw [Complex.cpow_def_of_ne_zero hn0, hlog, hsqrt, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **The `L`-function is the transform in area time of the wave summed over the covers.** With the `b` of `wave_cover_sum`,
for `Re u > 1`: `Σ_n (Σ over the covers of degree n of ψ) e^(−(u + ½) log n) = ψ z · Σ b(n) n^(−u)`; a cover of degree `n` lives
`log n` later in area time. -/
theorem wave_laplace (h : HeckeWave ψ s lam) :
    ∃ b : ℕ → ℂ, HeckeRec b ∧
      ∀ u : ℂ, 1 < u.re → ∀ z : ℂ, 0 < z.im →
        HasSum (fun n : ℕ => coverAll n ψ z * Complex.exp (-(u + 1 / 2) * ((Real.log n : ℝ) : ℂ)))
          (ψ z * ∑' n : ℕ, b n * (n : ℂ) ^ (-u)) := by
  obtain ⟨b, hHR, -, -, -, -, hsum⟩ := wave_cover_sum h
  refine ⟨b, hHR, fun u hu z hz => ?_⟩
  have h1 := hsum u hu z hz
  convert h1 using 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coverAll]
  · rw [coverWeight_eq_exp u hn]

/-! ## 3. The functional equation, time reversal and the boost between the horizons -/

/-- **The local functional equation**: the Euler factor's denominator at `1/(p x)`. -/
theorem local_functional_equation {p x : ℂ} (hp : p ≠ 0) (hx : x ≠ 0) (lam : ℂ) :
    1 - lam * (1 / (p * x)) + p * (1 / (p * x)) ^ 2 = (1 - lam * x + p * x ^ 2) / (p * x ^ 2) := by
  field_simp
  ring

/-- **`x ↦ 1/(p x)` is `s ↦ 1 − s`** on `x = p^(−s)`. -/
theorem inversion_is_reflection {p : ℕ} (hp : 0 < p) (s : ℂ) :
    1 / ((p : ℂ) * (p : ℂ) ^ (-s)) = (p : ℂ) ^ (-(1 - s)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [show -(1 - s) = -1 + s by ring, Complex.cpow_add _ _ hp0, Complex.cpow_neg_one, Complex.cpow_neg]
  field_simp

/-- **On the radius `r = 1/(2x)` the inversion is `r ↦ a²/r`**, with `a² = p/4`. -/
theorem inversion_radius {p r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0) : 1 / (2 * (1 / (p * (1 / (2 * r))))) = p / 4 / r := by
  field_simp
  ring

/-- **The critical line is the sphere `r = a` inside the hole**: for the rung of `p > 1`, `a = √p/2` has `1/(2a) = (√p)⁻¹`,
`a² = r₊ r₋`, and `r₋ < a < r₊`. -/
theorem critical_radius {p : ℝ} (hp : 1 < p) :
    1 / (2 * (√p / 2)) = (√p)⁻¹ ∧
      (√p / 2) ^ 2 = RH.KerrComplexTime.rp ((p + 1) / 4) (√p / 2) * RH.KerrComplexTime.rm ((p + 1) / 4) (√p / 2) ∧
      RH.KerrComplexTime.rm ((p + 1) / 4) (√p / 2) < √p / 2 ∧ √p / 2 < RH.KerrComplexTime.rp ((p + 1) / 4) (√p / 2) := by
  obtain ⟨hrp, hrm⟩ := RH.Bootstrap.Kerr.rung_horizons hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hs : 0 < √p := Real.sqrt_pos.2 hp0
  have hss : √p ^ 2 = p := Real.sq_sqrt hp0.le
  have h1 : 1 < √p := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hp
  have h2 : √p < p := by nlinarith
  rw [hrp, hrm]
  refine ⟨by field_simp, by rw [div_pow, hss]; ring, by linarith, by linarith⟩

/-- Time reversal `r ↦ 2M − r` followed by the inversion `r ↦ a²/r`. -/
def horizonBoost (M a r : ℝ) : ℝ := a ^ 2 / (2 * M - r)

theorem horizonBoost_eq (M a r : ℝ) : horizonBoost M a r = (fun ρ : ℝ => a ^ 2 / ρ) ((fun ρ : ℝ => 2 * M - ρ) r) := rfl

/-- **The fixed points of the boost are the horizons.** -/
theorem horizonBoost_fixed {M a r : ℝ} (hr : 2 * M - r ≠ 0) : horizonBoost M a r = r ↔ kerrDelta M a r = 0 := by
  unfold horizonBoost kerrDelta
  rw [div_eq_iff hr]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- **The boost multiplies the coordinate `(r − r₁)/(r − r₂)` by `r₁/r₂`**, for the two horizons `r₁ ≠ r₂` of a hole. -/
theorem horizonBoost_multiplier {M a r₁ r₂ r : ℝ} (h1 : kerrDelta M a r₁ = 0) (h2 : kerrDelta M a r₂ = 0) (hne : r₁ ≠ r₂)
    (hr : 2 * M - r ≠ 0) :
    horizonBoost M a r - r₁ = r₁ * (r - r₁) / (2 * M - r) ∧ horizonBoost M a r - r₂ = r₂ * (r - r₂) / (2 * M - r) ∧
      (horizonBoost M a r - r₁) * (r₂ * (r - r₂)) = r₁ * (r - r₁) * (horizonBoost M a r - r₂) := by
  unfold kerrDelta at h1 h2
  have hs : (r₁ - r₂) * (r₁ + r₂ - 2 * M) = 0 := by linear_combination h1 - h2
  have hsum : r₁ + r₂ = 2 * M := by
    have := (mul_eq_zero.1 hs).resolve_left (sub_ne_zero.2 hne)
    linarith
  have hprod : r₁ * r₂ = a ^ 2 := by
    have hM : M = (r₁ + r₂) / 2 := by linarith
    rw [hM] at h1
    linear_combination -h1
  have e1 : horizonBoost M a r - r₁ = r₁ * (r - r₁) / (2 * M - r) := by
    unfold horizonBoost
    rw [← hprod, eq_div_iff hr, sub_mul, div_mul_cancel₀ _ hr, ← hsum]
    ring
  have e2 : horizonBoost M a r - r₂ = r₂ * (r - r₂) / (2 * M - r) := by
    unfold horizonBoost
    rw [← hprod, eq_div_iff hr, sub_mul, div_mul_cancel₀ _ hr, ← hsum]
    ring
  refine ⟨e1, e2, ?_⟩
  rw [e1, e2]
  field_simp

/-- **For the rung of `p` the boost multiplies by `p`**, and `log p = 2 touch(p + 1)` is the step of the cover of degree `p` in
area time. -/
theorem rung_boost {p : ℝ} (hp : 1 < p) :
    RH.KerrComplexTime.rp ((p + 1) / 4) (√p / 2) / RH.KerrComplexTime.rm ((p + 1) / 4) (√p / 2) = p ∧
      Real.log p = 2 * RH.TouchStep.touch (p + 1) :=
  ⟨RH.KerrDoubling.rung_horizon_ratio hp, (touch_time hp).symm⟩

/-! ## 4. Light is boosted, mass is rotated -/

/-- For the rung of `p` the factor of the boost is `e^(2η)`, `η` the rapidity of `RH.BoostRotation`. -/
theorem rung_boost_rapidity {p : ℝ} (hp : 1 < p) :
    RH.KerrComplexTime.rp ((p + 1) / 4) (√p / 2) / RH.KerrComplexTime.rm ((p + 1) / 4) (√p / 2) =
      Real.exp (2 * RH.BoostRotation.rapidity p) := by
  rw [(rung_boost hp).1]
  unfold RH.BoostRotation.rapidity
  rw [show 2 * (Real.log p / 2) = Real.log p by ring, Real.exp_log (by linarith)]

/-- The boost in any field: for `f r = r₁ r₂/(r₁ + r₂ − r)`, `(f r − r₁)(r₂ (r − r₂)) = r₁ (r − r₁)(f r − r₂)`. -/
theorem boost_multiplier_field {K : Type*} [Field K] (r₁ r₂ r : K) (hr : r₁ + r₂ - r ≠ 0) :
    (r₁ * r₂ / (r₁ + r₂ - r) - r₁) * (r₂ * (r - r₂)) = r₁ * (r - r₁) * (r₁ * r₂ / (r₁ + r₂ - r) - r₂) := by
  field_simp
  ring

/-- **Mass is rotated.** For `λ = 2√q cos θ`, the hole `M = λ/4`, `a = √q/2` has the complex horizons `(√q/2) e^(±iθ)`: their sum
is `2M`, their product `a²`, the first is `e^(2iθ)` times the second, and `r ↦ a²/(2M − r)` multiplies `(r − r₁)/(r − r₂)` by
their ratio. -/
theorem matter_rotation (q θ : ℝ) (r : ℂ) :
    let r₁ : ℂ := (√q / 2 : ℝ) * Complex.exp (θ * Complex.I)
    let r₂ : ℂ := (√q / 2 : ℝ) * Complex.exp (-(θ * Complex.I))
    r₁ + r₂ = ((2 * (2 * √q * Real.cos θ / 4) : ℝ) : ℂ) ∧ r₁ * r₂ = (((√q / 2) ^ 2 : ℝ) : ℂ) ∧
      r₁ = Complex.exp (2 * (θ * Complex.I)) * r₂ ∧
      (r₁ + r₂ - r ≠ 0 →
        (r₁ * r₂ / (r₁ + r₂ - r) - r₁) * (r₂ * (r - r₂)) = r₁ * (r - r₁) * (r₁ * r₂ / (r₁ + r₂ - r) - r₂)) := by
  intro r₁ r₂
  have hE : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hC : Complex.exp (θ * Complex.I) + Complex.exp (-(θ * Complex.I)) = 2 * Complex.cos θ := by
    rw [Complex.cos, neg_mul]
    ring
  refine ⟨?_, ?_, ?_, fun hr => boost_multiplier_field r₁ r₂ r hr⟩
  · show ((√q / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) + ((√q / 2 : ℝ) : ℂ) * Complex.exp (-(θ * Complex.I)) = _
    rw [← mul_add, hC]
    push_cast
    ring
  · show ((√q / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) * (((√q / 2 : ℝ) : ℂ) * Complex.exp (-(θ * Complex.I))) = _
    rw [mul_mul_mul_comm, hE]
    push_cast
    ring
  · show ((√q / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I) =
      Complex.exp (2 * (θ * Complex.I)) * (((√q / 2 : ℝ) : ℂ) * Complex.exp (-(θ * Complex.I)))
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring

/-! ## 5. The codes are matter -/

open RH.InversionPath RH.Turyn in
/-- **The Golay twist is matter.** For `u ≠ 0` the value `λ = walshZ inv8 u v − 1` of its code transform has `λ² ≤ 4 · 8`: the
hole `M = λ/4`, `a = √8/2` has no wedge of bulk time, and `λ = 2√8 cos θ` for an angle `θ`. -/
theorem golay_twist_matter (u v : Fin 8) (hu : u ≠ 0) :
    RH.GravityLaw.KerrInterior.wedge
        (RH.KerrComplexTime.D (((walshZ inv8 u v - 1 : ℤ) : ℝ) / 4) (√(8 : ℝ) / 2)) = ∅ ∧
      ∃ θ : ℝ, ((walshZ inv8 u v - 1 : ℤ) : ℝ) = 2 * √(8 : ℝ) * Real.cos θ := by
  have hH := golay_twist_hasse u v hu
  have hR : (((walshZ inv8 u v - 1 : ℤ) : ℝ)) ^ 2 ≤ 4 * 8 := by
    have h2 : (((walshZ inv8 u v - 1) ^ 2 : ℤ) : ℝ) ≤ ((4 * 2 ^ 3 : ℤ) : ℝ) := by exact_mod_cast hH
    have h3 : (((walshZ inv8 u v - 1) ^ 2 : ℤ) : ℝ) = (((walshZ inv8 u v - 1 : ℤ) : ℝ)) ^ 2 := by push_cast; ring
    rw [h3] at h2
    norm_num at h2 ⊢
    exact h2
  have h8 : (0 : ℝ) < 8 := by norm_num
  constructor
  · rw [← Set.not_nonempty_iff_eq_empty, RH.GravityLaw.KerrChiral.bulk_time_iff h8]
    exact not_lt.2 hR
  · refine RH.BoostRotation.angle_of_ramanujan h8 ?_
    have hs : (2 * √(8 : ℝ)) ^ 2 = 4 * 8 := by rw [mul_pow, Real.sq_sqrt h8.le]; ring
    have hpos : 0 ≤ 2 * √(8 : ℝ) := by positivity
    have hsq : (((walshZ inv8 u v - 1 : ℤ) : ℝ)) ^ 2 ≤ (2 * √(8 : ℝ)) ^ 2 := by
      rw [hs]
      exact hR
    exact abs_le.2 (abs_le_of_sq_le_sq' hsq hpos)

/-! ## 6. The periods of the closed orbits -/

/-- The period of the scaling by `g g'` is the sum of the periods of the scalings by `g` and by `g'`. -/
theorem scaled_period_add {g g' : ℕ} (hg : 0 < g) (hg' : 0 < g') :
    2 * Real.log ((g * g' : ℕ) : ℝ) = 2 * Real.log g + 2 * Real.log g' := by
  have h1 : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have h2 : (0 : ℝ) < g' := Nat.cast_pos.2 hg'
  rw [Nat.cast_mul, Real.log_mul h1.ne' h2.ne']
  ring

/-- **The periods `2 log p` of the closed orbits of the primes are linearly independent over `ℚ`.** -/
theorem closed_orbit_periods_independent :
    LinearIndependent ℚ (fun p : Nat.Primes => (2 : ℚ) • Real.log (p.val : ℝ)) :=
  RH.PhaseIndependence.log_primes_linearIndependent.units_smul (fun _ => Units.mk0 (2 : ℚ) (by norm_num))

end RH.GravityLaw.CoverClock
