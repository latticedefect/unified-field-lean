import Vendor.Whole.Dec25.RootIILimit.ThermoField

/-!
# What the Gowdy metric of the rotating hole reaches at a horizon: surface gravity, energy, area, spin and mass

**Used by name.** `HoleEnd`, `lam_tau_closed`, `spin_potential`, `mass_potential` (`ThermoField.lean`); the chart in the
coordinates `(e^(−2τ), Z)`: `sq`, `xS`, `yS`, `cos_uK_eq`, `cK_eq`, `xS_zero`, `yS_zero`, `contDiffAt_xS`, `contDiffAt_yS`
(`Vendor/Whole/Dec24/GravityLaw/KerrVelocity.lean`); `quad_gowdy` (`Gowdy/Metric.lean`); `lambda_wave` (`Gowdy/Ricci.lean`).

**New here.**
* `gowdyKappa P λ = e^((λ + τ − 2P)/4)`, a function of the fields of any Gowdy metric. `sqrt_area_element`: `1/gowdyKappa` is the area
  element `√(g_ZZ g_σσ)`. **`kappa_flux`**: by the flux equation `∂_Z log gowdyKappa = ((P_τ − 1) P_Z + e^(2P) Q_Z Q_τ)/2`, so where the velocity
  is `1` it does not depend on `Z`: the zeroth law. **`HoleEnd.kappa_tendsto`**: for the hole it tends to `k/((m + k)² + a²)`, the surface gravity
  of the horizon, at every latitude.
* `IsHorizonCharge k f c`: the integral of `f` over `|Z| < k`, taken at the horizon `τ → ∞`, is `c` (first `τ → ∞` on `|Z| ≤ z`, then `z → k`);
  `IsHorizonCharge.unique`: `c` is determined by `f`.
* **`HoleEnd.energy_charge`**: the energy `∫ λ_τ dZ` at the horizon is `2k`. **`HoleEnd.area_charge`**: `∫ √(g_ZZ g_σσ) dZ = 2((m + k)² + a²)`.
  **`HoleEnd.spin_charge`**: `∫ e^(2P) Q_τ dZ = 8 m a`. **`HoleEnd.mass_charge`**: `∫ (1 + P_τ − e^(2P) Q Q_τ) dZ = 4m`.
* `HoleEnd.energy_equator`: on the equator `λ_τ − 1 = 4 m e^(−2τ)/(r (r − m)²)`: the mass is in the energy that is still to go out.
* **`HoleEnd.energy_balance`**: `λ_ττ = ∂_Z(e^(−2τ) λ_Z) − 2 (coupling part)`, the hole's instance of `lambda_wave`.

**Triviality check.** The energy at the horizon is the length `2k` of the `Z`-interval because the density tends to `1` there, as it does for
every solution of velocity `1`; what belongs to the hole is the length. The spin and mass charges use the hole's potentials.
`IsHorizonCharge` takes `τ → ∞` first, away from the edge of the wedge; the density is not bounded on the wedge (`energy_unbounded` in
`ThermoFirstLaw.lean`), so no statement is made here on the integral over the whole slice at a finite `τ`.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Real Filter Set MeasureTheory RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior
open RH.GravityLaw.KerrVelocity (sq xS yS cos_uK_eq cK_eq xS_zero yS_zero contDiffAt_xS contDiffAt_yS)
open scoped Topology

variable {m a k Z₀ : ℝ} {q : Coord 2}

/-! ## 1. The surface gravity of a Gowdy metric -/

/-- `e^((λ + τ − 2P)/4)`. -/
def gowdyKappa (P lam : Coord 2 → ℝ) (q : Coord 2) : ℝ := exp ((lam q + q 0 - 2 * P q) / 4)

theorem gowdyKappa_pos (P lam : Coord 2 → ℝ) (q : Coord 2) : 0 < gowdyKappa P lam q := exp_pos _

/-- **The area element** of the surface `τ = const`, `δ = const` in the metric is `1/gowdyKappa`, for every Gowdy metric. -/
theorem sqrt_area_element (P Q lam : Coord 2 → ℝ) (p : Coord 4) :
    √(quad (gowdy P Q lam) p ![0, 1, 0, 0] * quad (gowdy P Q lam) p ![0, 0, 1, 0]) = 1 / gowdyKappa P lam (base p) := by
  have h0 : base p 0 = p 0 := rfl
  rw [quad_gowdy, quad_gowdy]
  have e : exp ((p 0 - lam (base p)) / 2) * (-exp (-2 * p 0) * (![0, 1, 0, 0] : Coord 4) 0 ^ 2 + (![0, 1, 0, 0] : Coord 4) 1 ^ 2) +
        exp (-p 0) * (exp (P (base p)) * ((![0, 1, 0, 0] : Coord 4) 2 + Q (base p) * (![0, 1, 0, 0] : Coord 4) 3) ^ 2 +
          exp (-P (base p)) * (![0, 1, 0, 0] : Coord 4) 3 ^ 2) = exp ((p 0 - lam (base p)) / 2) := by simp
  have e' : exp ((p 0 - lam (base p)) / 2) * (-exp (-2 * p 0) * (![0, 0, 1, 0] : Coord 4) 0 ^ 2 + (![0, 0, 1, 0] : Coord 4) 1 ^ 2) +
        exp (-p 0) * (exp (P (base p)) * ((![0, 0, 1, 0] : Coord 4) 2 + Q (base p) * (![0, 0, 1, 0] : Coord 4) 3) ^ 2 +
          exp (-P (base p)) * (![0, 0, 1, 0] : Coord 4) 3 ^ 2) = exp (-p 0) * exp (P (base p)) := by simp
  rw [e, e', gowdyKappa, one_div, ← exp_neg, ← exp_add, ← exp_add, h0,
    show (p 0 - lam (base p)) / 2 + (-p 0 + P (base p)) =
      -((lam (base p) + p 0 - 2 * P (base p)) / 4) + -((lam (base p) + p 0 - 2 * P (base p)) / 4) by ring, exp_add]
  exact Real.sqrt_mul_self (exp_pos _).le

/-- **The zeroth law is the flux equation**: on any solution of the equations for `λ`,
`∂_Z log gowdyKappa = ((P_τ − 1) P_Z + e^(2P) Q_Z Q_τ)/2`. Both terms go out where the velocity is `1`. -/
theorem kappa_flux {P Q lam : Coord 2 → ℝ} {V : Set (Coord 2)} (hL : LambdaEquations P Q lam V) (hq : q ∈ V)
    (hP : DifferentiableAt ℝ P q) (hl : DifferentiableAt ℝ lam q) :
    coordPartial 1 (fun p => log (gowdyKappa P lam p)) q =
      ((coordPartial 0 P q - 1) * coordPartial 1 P q + exp (2 * P q) * (coordPartial 1 Q q * coordPartial 0 Q q)) / 2 := by
  have h0 : DifferentiableAt ℝ (fun p : Coord 2 => p 0) q := (contDiffAt_c0 q (m := 1)).differentiableAt one_ne_zero
  have e : (fun p => log (gowdyKappa P lam p)) = fun p => (lam p + p 0 - 2 * P p) / 4 := by
    funext p; unfold gowdyKappa; rw [log_exp]
  rw [e, coordPartial_div_const, coordPartial_sub (hl.fun_add h0) (hP.const_mul 2), coordPartial_add hl h0,
    coordPartial_const_mul, coordPartial_coord, (hL q hq).2, flux]
  simp
  ring

/-! ## 2. Limits at the horizon -/

/-- The point `(τ, Z)` as `τ → ∞`, `Z → Z₀`. -/
theorem end_lim (hk : 0 < k) (hZ : |Z₀| < k) :
    (∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓝 Z₀, pt p.1 p.2 ∈ wedge k) ∧
      Tendsto (fun p : ℝ × ℝ => xK k (pt p.1 p.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 1) ∧
      Tendsto (fun p : ℝ × ℝ => cK k (pt p.1 p.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 (Z₀ / k)) := by
  have hR : Tendsto (fun p : ℝ × ℝ => exp (-p.1)) (atTop ×ˢ 𝓝 Z₀) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_fst
  have hz : Tendsto (fun p : ℝ × ℝ => p.2) (atTop ×ˢ 𝓝 Z₀) (𝓝 Z₀) := tendsto_snd
  have hw : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓝 Z₀, pt p.1 p.2 ∈ wedge k := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hZ
    have m1 := hz.sub hR
    have p1 := hz.add hR
    rw [sub_zero] at m1
    rw [add_zero] at p1
    exact (m1.eventually (lt_mem_nhds h1)).and (p1.eventually (gt_mem_nhds h2))
  have hs : Tendsto (fun p : ℝ × ℝ => sq (pt p.1 p.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 (pt 0 Z₀)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · have h := hR.pow 2
      rw [zero_pow two_ne_zero] at h
      exact h.congr fun p => (Gowdy.exp_neg_two _).symm
    · exact hz
  refine ⟨hw, ?_, ?_⟩
  · have h := (contDiffAt_xS hk hZ (m := 0)).continuousAt.tendsto.comp hs
    rw [xS_zero hk hZ] at h
    exact h.congr' (hw.mono fun p hp => (cos_uK_eq hk hp).symm)
  · have h := (contDiffAt_yS hk hZ (m := 0)).continuousAt.tendsto.comp hs
    rw [yS_zero hk hZ] at h
    exact h.congr' (hw.mono fun p hp => (cK_eq hk hp).symm)

theorem end_lim_r (m : ℝ) (hk : 0 < k) (hZ : |Z₀| < k) :
    Tendsto (fun p : ℝ × ℝ => rK m k (pt p.1 p.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 (m + k)) := by
  have h := ((end_lim hk hZ).2.1.const_mul k).const_add m
  rwa [mul_one] at h

theorem end_c_lt (hk : 0 < k) (hZ : |Z₀| < k) : 0 < 1 - (Z₀ / k) ^ 2 := RH.GravityLaw.KerrVelocity.ratio_lt hk hZ

theorem HoleEnd.end_sig (h : HoleEnd m a k) (c : ℝ) : 0 < (m + k) ^ 2 + a ^ 2 * c ^ 2 := by
  have := h.hr; positivity

/-- **The energy density tends to `1`** at the horizon, jointly in `τ → ∞`, `Z → Z₀`. -/
theorem HoleEnd.density_tendsto (h : HoleEnd m a k) (hZ : |Z₀| < k) :
    Tendsto (fun p : ℝ × ℝ => coordPartial 0 (kerrLam m a k) (pt p.1 p.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 1) := by
  obtain ⟨hw, hx, hc⟩ := end_lim h.hk hZ
  have hr := end_lim_r m h.hk hZ
  have hy := (end_c_lt h.hk hZ).ne'
  have hS := (h.end_sig (Z₀ / k)).ne'
  have t1 := ((((hx.pow 2).const_sub 1).mul ((hc.pow 2).const_sub 1)).div ((hx.pow 2).sub (hc.pow 2))
    (by rw [one_pow]; exact hy)).const_mul 4
  have t2 := (((hx.pow 2).add (hc.pow 2)).div ((hx.pow 2).sub (hc.pow 2)) (by rw [one_pow]; exact hy)).sub
    (((hr.mul (hr.sub_const m)).sub ((hc.pow 2).const_mul (a ^ 2))).div ((hr.pow 2).add ((hc.pow 2).const_mul (a ^ 2))) hS)
  have t := (t1.mul t2).const_add 1
  simp only [one_pow, sub_self, zero_mul, zero_div, mul_zero, add_zero] at t
  exact t.congr' (hw.mono fun p hp => ((h.lam_tau_closed hp).2).symm)

/-- `gowdyKappa` of the hole: `κ² = k² (x² − c²)/((1 − c²) B)`. -/
theorem HoleEnd.kappa_sq (h : HoleEnd m a k) (hq : q ∈ wedge k) :
    gowdyKappa (kerrP m a k) (kerrLam m a k) q ^ 2 =
      k ^ 2 * (xK k q ^ 2 - cK k q ^ 2) / ((1 - cK k q ^ 2) * bigB m a (rK m k q) (cK k q)) := by
  obtain ⟨-, -, hc, hD, -⟩ := chart_range h.hk hq
  obtain ⟨hS, hB, -⟩ := h.pt_facts hq
  have hk := h.hk
  have hW : 0 < kerrW m a k q := by rw [kerrW_eq]; positivity
  have e : gowdyKappa (kerrP m a k) (kerrLam m a k) q ^ 2 =
      (kerrW m a k q * KerrInterior.gff m a (rK m k q) (cK k q))⁻¹ := by
    rw [← exp_log (mul_pos hW (h.gff q hq)), ← exp_neg, gowdyKappa, ← exp_nat_mul, log_mul hW.ne' (h.gff q hq).ne']
    congr 1
    unfold kerrLam kerrP
    push_cast
    ring
  rw [e, kerrW_eq, gff_bigB m a hS.ne']
  have hS0 := hS.ne'
  have hB0 := hB.ne'
  have hc0 := hc.ne'
  have hD0 := hD.ne'
  field_simp

/-- The surface gravity of the end: `k/((m + k)² + a²)`. -/
def endKappa (m a k : ℝ) : ℝ := k / ((m + k) ^ 2 + a ^ 2)

theorem HoleEnd.endKappa_pos (h : HoleEnd m a k) : 0 < endKappa m a k := by
  have := h.hk; have := h.hr; unfold endKappa; positivity

/-- At the horizon `B = ((m + k)² + a²)²`. -/
theorem HoleEnd.bigB_end (h : HoleEnd m a k) (c : ℝ) : bigB m a (m + k) c = ((m + k) ^ 2 + a ^ 2) ^ 2 := by
  unfold bigB; linear_combination (-(a ^ 2 * (1 - c ^ 2))) * h.hkm

/-- **The surface gravity from the fields**: `e^((λ + τ − 2P)/4) → k/((m + k)² + a²)`, the same at every latitude. -/
theorem HoleEnd.kappa_tendsto (h : HoleEnd m a k) (hZ : |Z₀| < k) :
    Tendsto (fun p : ℝ × ℝ => gowdyKappa (kerrP m a k) (kerrLam m a k) (pt p.1 p.2)) (atTop ×ˢ 𝓝 Z₀)
      (𝓝 (endKappa m a k)) := by
  obtain ⟨hw, hx, hc⟩ := end_lim h.hk hZ
  have hr := end_lim_r m h.hk hZ
  have hy := end_c_lt h.hk hZ
  have hR : 0 < (m + k) ^ 2 + a ^ 2 := by have := h.hr; positivity
  have hB : Tendsto (fun p : ℝ × ℝ => bigB m a (rK m k (pt p.1 p.2)) (cK k (pt p.1 p.2))) (atTop ×ˢ 𝓝 Z₀)
      (𝓝 (bigB m a (m + k) (Z₀ / k))) := by
    unfold bigB
    exact (((hr.pow 2).add_const (a ^ 2)).mul ((hr.pow 2).add ((hc.pow 2).const_mul (a ^ 2)))).add
      ((hr.const_mul (2 * m * a ^ 2)).mul ((hc.pow 2).const_sub 1))
  rw [h.bigB_end] at hB
  have t := ((((hx.pow 2).sub (hc.pow 2)).const_mul (k ^ 2)).div (((hc.pow 2).const_sub 1).mul hB)
    (mul_pos hy (pow_pos hR 2)).ne').sqrt
  have e : √(k ^ 2 * (1 ^ 2 - (Z₀ / k) ^ 2) / ((1 - (Z₀ / k) ^ 2) * ((m + k) ^ 2 + a ^ 2) ^ 2)) = endKappa m a k := by
    rw [one_pow, show k ^ 2 * (1 - (Z₀ / k) ^ 2) / ((1 - (Z₀ / k) ^ 2) * ((m + k) ^ 2 + a ^ 2) ^ 2) = endKappa m a k ^ 2 by
      unfold endKappa
      rw [mul_comm (k ^ 2), mul_div_mul_left _ _ hy.ne', div_pow]]
    exact Real.sqrt_sq h.endKappa_pos.le
  rw [e] at t
  refine t.congr' (hw.mono fun p hp => ?_)
  show √(k ^ 2 * (xK k (pt p.1 p.2) ^ 2 - cK k (pt p.1 p.2) ^ 2) /
    ((1 - cK k (pt p.1 p.2) ^ 2) * bigB m a (rK m k (pt p.1 p.2)) (cK k (pt p.1 p.2)))) = _
  rw [← h.kappa_sq hp]
  exact Real.sqrt_sq (gowdyKappa_pos _ _ _).le

/-! ## 3. Smoothness -/

theorem HoleEnd.contDiffAt_P (h : HoleEnd m a k) (hq : q ∈ wedge k) {n : WithTop ℕ∞} : ContDiffAt ℝ n (kerrP m a k) q := by
  have hr : ContDiffAt ℝ n (rK m k) q := contDiffAt_rK m h.hk hq
  have hc : ContDiffAt ℝ n (cK k) q := contDiffAt_cK h.hk hq
  have hS : ContDiffAt ℝ n (fun x : Coord 2 => rK m k x ^ 2 + a ^ 2 * cK k x ^ 2) q :=
    (hr.pow 2).add (contDiffAt_const.mul (hc.pow 2))
  have hv : ContDiffAt ℝ n (fun x : Coord 2 => 1 - cK k x ^ 2) q := contDiffAt_const.sub (hc.pow 2)
  have hg : ContDiffAt ℝ n (fun x : Coord 2 => KerrInterior.gff m a (rK m k x) (cK k x)) q :=
    hv.mul (((hr.pow 2).add contDiffAt_const).add
      (((contDiffAt_const.mul (contDiffAt_const.mul hr)).mul hv).div hS (h.sig q hq).ne'))
  exact (hg.log (h.gff q hq).ne').add (contDiffAt_c0 q)

theorem HoleEnd.contDiffAt_Q (h : HoleEnd m a k) (hq : q ∈ wedge k) {n : WithTop ℕ∞} : ContDiffAt ℝ n (kerrQ m a k) q := by
  have hr : ContDiffAt ℝ n (rK m k) q := contDiffAt_rK m h.hk hq
  have hc : ContDiffAt ℝ n (cK k) q := contDiffAt_cK h.hk hq
  have hS : ContDiffAt ℝ n (fun x : Coord 2 => rK m k x ^ 2 + a ^ 2 * cK k x ^ 2) q :=
    (hr.pow 2).add (contDiffAt_const.mul (hc.pow 2))
  have hv : ContDiffAt ℝ n (fun x : Coord 2 => 1 - cK k x ^ 2) q := contDiffAt_const.sub (hc.pow 2)
  have hg : ContDiffAt ℝ n (fun x : Coord 2 => KerrInterior.gff m a (rK m k x) (cK k x)) q :=
    hv.mul (((hr.pow 2).add contDiffAt_const).add
      (((contDiffAt_const.mul (contDiffAt_const.mul hr)).mul hv).div hS (h.sig q hq).ne'))
  exact ((((contDiffAt_const.mul (contDiffAt_const.mul hr)).mul hv).neg).div hS (h.sig q hq).ne').div hg (h.gff q hq).ne'

theorem HoleEnd.contDiffAt_lam (h : HoleEnd m a k) (hq : q ∈ wedge k) {n : WithTop ℕ∞} : ContDiffAt ℝ n (kerrLam m a k) q := by
  obtain ⟨hsa, hsb, -, -, -, -, -⟩ := trig h.hk hq
  have hk := h.hk
  exact (contDiffAt_c0 q).sub (contDiffAt_const.mul ((contDiffAt_kerrW m a h.hk hq).log
    (div_pos (h.sig q hq) (mul_pos (mul_pos (pow_pos hk 2) hsa) hsb)).ne'))

theorem continuousAt_partial {F : Coord 2 → ℝ} (hF : ContDiffAt ℝ 2 F q) (i : Fin 2) : ContinuousAt (coordPartial i F) q :=
  (differentiableAt_coordPartial hF i).continuousAt

/-- **The balance of the energy density**: `λ_ττ = ∂_Z(e^(−2τ) λ_Z) − 2 e^(−2τ)(P_Z² + e^(2P) Q_Z²)`, for the hole. -/
theorem HoleEnd.energy_balance (h : HoleEnd m a k) (hq : q ∈ wedge k) :
    coordPartial 0 (coordPartial 0 (kerrLam m a k)) q =
      exp (-2 * q 0) * coordPartial 1 (coordPartial 1 (kerrLam m a k)) q -
        2 * Gowdy.gradient (kerrP m a k) (kerrQ m a k) q := by
  have := lambda_wave (isOpen_wedge k) hq (h.contDiffAt_P hq) (h.contDiffAt_Q hq) (h.field q hq) h.lam
  unfold Gowdy.gradient
  linear_combination this

/-- **On the equator the energy above the horizon's value is the mass**: at `c = 0`, `λ_τ − 1 = 4 m e^(−2τ)/(r (r − m)²)`. -/
theorem HoleEnd.energy_equator (h : HoleEnd m a k) (hq : q ∈ wedge k) (hc : cK k q = 0) :
    coordPartial 0 (kerrLam m a k) q - 1 = 4 * m * exp (-2 * q 0) / (rK m k q * (rK m k q - m) ^ 2) := by
  obtain ⟨hx, -, -, -, hR⟩ := chart_range h.hk hq
  have hS := h.sig q hq
  rw [(h.lam_tau_closed hq).2, Gowdy.exp_neg_two, hR, hc]
  rw [hc] at hS
  have hr : rK m k q ≠ 0 := by rintro h0; rw [h0] at hS; norm_num at hS
  have e : rK m k q - m = k * xK k q := by rw [rK_xK]; ring
  have e2 : m = rK m k q - k * xK k q := by rw [rK_xK]; ring
  have hk0 := h.hk.ne'
  have hx0 := hx.ne'
  rw [e]
  generalize rK m k q = r at *
  rw [e2]
  field_simp
  ring

/-! ## 4. Integrals at the horizon -/

theorem continuous_pt_right (t : ℝ) : Continuous fun z : ℝ => pt t z :=
  continuous_pi fun i => by
    fin_cases i
    · exact continuous_const
    · exact continuous_id

/-- If `f(τ, Z) → L(Z₀)` jointly as `τ → ∞`, `Z → Z₀`, at every `Z₀` of an interval, the integrals converge. -/
theorem tendsto_integral_end {f : Coord 2 → ℝ} {L : ℝ → ℝ} {z₁ z₂ : ℝ} (h12 : z₁ ≤ z₂)
    (hc : ∀ᶠ t in atTop, ContinuousOn (fun z => f (pt t z)) (Icc z₁ z₂)) (hLc : ContinuousOn L (Icc z₁ z₂))
    (hL : ∀ Z ∈ Icc z₁ z₂, Tendsto (fun p : ℝ × ℝ => f (pt p.1 p.2)) (atTop ×ˢ 𝓝 Z) (𝓝 (L Z))) :
    Tendsto (fun t => ∫ z in z₁..z₂, f (pt t z)) atTop (𝓝 (∫ z in z₁..z₂, L z)) := by
  have hu : TendstoUniformlyOn (fun t z => f (pt t z)) L atTop (Icc z₁ z₂) := by
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
      tendstoLocallyUniformlyOn_iff_filter]
    intro Z hZ
    rw [Metric.tendstoUniformlyOnFilter_iff]
    intro ε hε
    have h1 : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓝[Icc z₁ z₂] Z, dist (f (pt p.1 p.2)) (L Z) < ε / 2 :=
      ((Metric.tendsto_nhds.1 (hL Z hZ)) _ (half_pos hε)).filter_mono (prod_mono le_rfl nhdsWithin_le_nhds)
    have h2 : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ 𝓝[Icc z₁ z₂] Z, dist (L p.2) (L Z) < ε / 2 :=
      tendsto_snd.eventually ((Metric.tendsto_nhds.1 (hLc Z hZ)) _ (half_pos hε))
    filter_upwards [h1, h2] with p h3 h4
    calc dist (L p.2) (f (pt p.1 p.2)) ≤ dist (L p.2) (L Z) + dist (f (pt p.1 p.2)) (L Z) := dist_triangle_right _ _ _
      _ < ε := by linarith
  have hsub : Set.uIoc z₁ z₂ ⊆ Icc z₁ z₂ := by rw [uIoc_of_le h12]; exact Ioc_subset_Icc_self
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun z => ‖L z‖ + 1) ?_ ?_ ?_ ?_
  · filter_upwards [hc] with t ht
    exact (ht.mono hsub).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hu) 1 one_pos] with t ht
    refine Eventually.of_forall fun z hz => ?_
    have h1 := ht z (hsub hz)
    rw [dist_comm, dist_eq_norm] at h1
    have h2 := norm_le_norm_add_norm_sub' (f (pt t z)) (L z)
    linarith
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h12]
    exact hLc.norm.add continuousOn_const
  · exact Eventually.of_forall fun z hz => hu.tendsto_at (hsub hz)

/-- **The integral of `f` over the horizon is `c`**: on `|Z| ≤ z` let `τ → ∞`, then let `z → k`. -/
def IsHorizonCharge (k : ℝ) (f : Coord 2 → ℝ) (c : ℝ) : Prop :=
  ∃ L : ℝ → ℝ, (∀ z, 0 < z → z < k → Tendsto (fun τ => ∫ s in (-z)..z, f (pt τ s)) atTop (𝓝 (L z))) ∧
    Tendsto L (𝓝[<] k) (𝓝 c)

/-- The value is determined by `f`. -/
theorem IsHorizonCharge.unique {f : Coord 2 → ℝ} {c c' : ℝ} (hk : 0 < k) (h : IsHorizonCharge k f c)
    (h' : IsHorizonCharge k f c') : c = c' := by
  obtain ⟨L, h1, h2⟩ := h
  obtain ⟨L', h1', h2'⟩ := h'
  refine tendsto_nhds_unique h2 (h2'.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hk] with z hz
  exact tendsto_nhds_unique (h1' z hz.1 hz.2) (h1 z hz.1 hz.2)

theorem eventually_segment {z : ℝ} (hzk : z < k) : ∀ᶠ t in atTop, ∀ s ∈ Icc (-z) z, pt t s ∈ wedge k := by
  filter_upwards [(tendsto_order.1 Real.tendsto_exp_neg_atTop_nhds_zero).2 (k - z) (by linarith)] with t ht s hs
  constructor
  · show -k < s - exp (-t)
    linarith [hs.1]
  · show s + exp (-t) < k
    linarith [hs.2]

theorem abs_lt_of_mem {z Z : ℝ} (hzk : z < k) (hZ : Z ∈ Icc (-z) z) : |Z| < k :=
  abs_lt.2 ⟨by linarith [hZ.1], by linarith [hZ.2]⟩

/-- A density with a constant value `v` at the horizon has the charge `2 k v`. -/
theorem charge_of_const {f : Coord 2 → ℝ} {v : ℝ} (hc : ∀ q ∈ wedge k, ContinuousAt f q)
    (hf : ∀ Z, |Z| < k → Tendsto (fun p : ℝ × ℝ => f (pt p.1 p.2)) (atTop ×ˢ 𝓝 Z) (𝓝 v)) :
    IsHorizonCharge k f (2 * k * v) := by
  refine ⟨fun z => ∫ _ in (-z)..z, v, fun z h0 hzk => ?_, ?_⟩
  · refine tendsto_integral_end (L := fun _ => v) (by linarith) ?_ continuousOn_const fun Z hZ => hf Z (abs_lt_of_mem hzk hZ)
    filter_upwards [eventually_segment hzk] with t ht s hs
    exact ((hc _ (ht s hs)).comp (f := fun z : ℝ => pt t z) (continuous_pt_right t).continuousAt).continuousWithinAt
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    have : Continuous fun z : ℝ => (z - -z) * v := by fun_prop
    have h := (this.tendsto k).mono_left (nhdsWithin_le_nhds (s := Iio k))
    rwa [show (k - -k) * v = 2 * k * v by ring] at h

/-- **The energy of the hole's Gowdy metric at the horizon is `2k`.** -/
theorem HoleEnd.energy_charge (h : HoleEnd m a k) :
    IsHorizonCharge k (coordPartial 0 (kerrLam m a k)) (2 * k) := by
  have := charge_of_const (f := coordPartial 0 (kerrLam m a k)) (v := 1)
    (fun q hq => continuousAt_partial (h.contDiffAt_lam hq) 0) fun Z hZ => h.density_tendsto hZ
  rwa [mul_one] at this

/-- **The area**: the integral of the area element `1/gowdyKappa` over the horizon is `2k/κ`. -/
theorem HoleEnd.area_charge (h : HoleEnd m a k) :
    IsHorizonCharge k (fun q => 1 / gowdyKappa (kerrP m a k) (kerrLam m a k) q) (2 * k * (1 / endKappa m a k)) := by
  refine charge_of_const (fun q hq => ?_) fun Z hZ => tendsto_const_nhds.div (h.kappa_tendsto hZ) h.endKappa_pos.ne'
  refine ContinuousAt.div continuousAt_const ?_ (gowdyKappa_pos _ _ _).ne'
  have h1 := (h.contDiffAt_P hq (n := 1)).continuousAt
  have h2 := (h.contDiffAt_lam hq (n := 1)).continuousAt
  have h3 : ContinuousAt (fun p : Coord 2 => p 0) q := (continuous_apply (0 : Fin 2)).continuousAt
  exact Real.continuous_exp.continuousAt.comp (((h2.add h3).sub (h1.const_mul 2)).div_const 4)

/-- A density with a potential in `(r, c)` has the charge `Φ(m + k, 1) − Φ(m + k, −1)`. -/
theorem charge_of_potential (hk : 0 < k) {f : Coord 2 → ℝ} {Φ : ℝ → ℝ → ℝ} (hf : ∀ q ∈ wedge k, ContinuousAt f q)
    (hΦ : ∀ q ∈ wedge k, DifferentiableAt ℝ (fun p => Φ (rK m k p) (cK k p)) q ∧
      coordPartial 1 (fun p => Φ (rK m k p) (cK k p)) q = f q)
    (hc : ∀ c : ℝ, ContinuousAt (fun p : ℝ × ℝ => Φ p.1 p.2) (m + k, c)) :
    (∀ t z, 0 ≤ z → (∀ s ∈ Icc (-z) z, pt t s ∈ wedge k) → ∫ s in (-z)..z, f (pt t s) =
      Φ (rK m k (pt t z)) (cK k (pt t z)) - Φ (rK m k (pt t (-z))) (cK k (pt t (-z)))) ∧
    IsHorizonCharge k f (Φ (m + k) 1 - Φ (m + k) (-1)) := by
  have key : ∀ t z, 0 ≤ z → (∀ s ∈ Icc (-z) z, pt t s ∈ wedge k) → ∫ s in (-z)..z, f (pt t s) =
      Φ (rK m k (pt t z)) (cK k (pt t z)) - Φ (rK m k (pt t (-z))) (cK k (pt t (-z))) := by
    intro t z hz hs
    have hu : uIcc (-z) z = Icc (-z) z := uIcc_of_le (by linarith)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Φ (rK m k (pt t s)) (cK k (pt t s)))
      (fun s h1 => ?_) (ContinuousOn.intervalIntegrable fun s h1 => ?_)
    · rw [hu] at h1
      obtain ⟨d, e⟩ := hΦ _ (hs s h1)
      rw [← e]
      exact hasDerivAt_theta d
    · rw [hu] at h1
      exact ((hf _ (hs s h1)).comp (f := fun z : ℝ => pt t z) (continuous_pt_right t).continuousAt).continuousWithinAt
  refine ⟨key, fun z => Φ (m + k) (z / k) - Φ (m + k) (-z / k), fun z h0 hzk => ?_, ?_⟩
  · have lim : ∀ Z, |Z| < k → Tendsto (fun t => Φ (rK m k (pt t Z)) (cK k (pt t Z))) atTop (𝓝 (Φ (m + k) (Z / k))) := by
      intro Z hZ
      have c : Tendsto (fun t : ℝ => (t, Z)) atTop (atTop ×ˢ 𝓝 Z) := tendsto_id.prodMk tendsto_const_nhds
      exact (hc (Z / k)).tendsto.comp
        (((end_lim_r m hk hZ).comp c).prodMk_nhds ((end_lim hk hZ).2.2.comp c))
    have h1 := (lim z (abs_lt.2 ⟨by linarith, hzk⟩)).sub (lim (-z) (abs_lt.2 ⟨by linarith, by linarith⟩))
    refine h1.congr' ?_
    filter_upwards [eventually_segment hzk] with t ht using (key t z h0.le ht).symm
  · have h1 : Tendsto (fun z : ℝ => ((m + k, z / k) : ℝ × ℝ)) (𝓝 k) (𝓝 (m + k, 1)) := by
      have : Continuous fun z : ℝ => ((m + k, z / k) : ℝ × ℝ) := by fun_prop
      have := this.tendsto k
      rwa [div_self hk.ne'] at this
    have h2 : Tendsto (fun z : ℝ => ((m + k, -z / k) : ℝ × ℝ)) (𝓝 k) (𝓝 (m + k, -1)) := by
      have : Continuous fun z : ℝ => ((m + k, -z / k) : ℝ × ℝ) := by fun_prop
      have := this.tendsto k
      rwa [neg_div, div_self hk.ne'] at this
    exact (((hc 1).tendsto.comp h1).sub ((hc (-1)).tendsto.comp h2)).mono_left nhdsWithin_le_nhds

theorem HoleEnd.end_sig_cont (h : HoleEnd m a k) (c : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => (p.1 ^ 2 + a ^ 2 * p.2 ^ 2)⁻¹) (m + k, c) :=
  ContinuousAt.inv₀ (by fun_prop) (h.end_sig c).ne'

/-- **The spin charge**: at every time, between two latitudes, `∫ e^(2P) Q_τ dZ` is the difference of `T`; over the horizon it is
`8 m a`, eight times the angular momentum. -/
theorem HoleEnd.spin_charge (h : HoleEnd m a k) :
    (∀ t z, 0 ≤ z → (∀ s ∈ Icc (-z) z, pt t s ∈ wedge k) →
      ∫ s in (-z)..z, spinDensity (kerrP m a k) (kerrQ m a k) (pt t s) =
        spinPot m a (rK m k (pt t z)) (cK k (pt t z)) - spinPot m a (rK m k (pt t (-z))) (cK k (pt t (-z)))) ∧
    IsHorizonCharge k (spinDensity (kerrP m a k) (kerrQ m a k)) (8 * (m * a)) := by
  have key := charge_of_potential (m := m) (f := spinDensity (kerrP m a k) (kerrQ m a k)) (Φ := spinPot m a) h.hk
    (fun q hq => ?_) (fun q hq => h.spin_potential hq) fun c => ?_
  · refine ⟨key.1, ?_⟩
    have e : spinPot m a (m + k) 1 - spinPot m a (m + k) (-1) = 8 * (m * a) := by unfold spinPot; norm_num; ring
    rw [← e]
    exact key.2
  · have h1 := (h.contDiffAt_P hq (n := 1)).continuousAt
    exact (Real.continuous_exp.continuousAt.comp (h1.const_mul 2)).mul (continuousAt_partial (h.contDiffAt_Q hq) 0)
  · have i := h.end_sig_cont c
    unfold spinPot
    simp only [div_eq_mul_inv]
    fun_prop

/-- **The mass charge**: `∫ (1 + P_τ − e^(2P) Q Q_τ) dZ` between two latitudes is the difference of `X`; over the horizon it is `4 m`,
four times the mass. -/
theorem HoleEnd.mass_charge (h : HoleEnd m a k) :
    (∀ t z, 0 ≤ z → (∀ s ∈ Icc (-z) z, pt t s ∈ wedge k) →
      ∫ s in (-z)..z, massDensity (kerrP m a k) (kerrQ m a k) (pt t s) =
        massPot m a (rK m k (pt t z)) (cK k (pt t z)) - massPot m a (rK m k (pt t (-z))) (cK k (pt t (-z)))) ∧
    IsHorizonCharge k (massDensity (kerrP m a k) (kerrQ m a k)) (4 * m) := by
  have key := charge_of_potential (m := m) (f := massDensity (kerrP m a k) (kerrQ m a k)) (Φ := massPot m a) h.hk
    (fun q hq => ?_) (fun q hq => h.mass_potential hq) fun c => ?_
  · refine ⟨key.1, ?_⟩
    have hR : (m + k) ^ 2 + a ^ 2 ≠ 0 := by have := h.hr; positivity
    have e : massPot m a (m + k) 1 - massPot m a (m + k) (-1) = 4 * m := by
      unfold massPot; norm_num; field_simp; ring
    rw [← e]
    exact key.2
  · have h1 := (h.contDiffAt_P hq (n := 1)).continuousAt
    have h2 := (h.contDiffAt_Q hq (n := 1)).continuousAt
    exact (continuousAt_const.add (continuousAt_partial (h.contDiffAt_P hq) 0)).sub
      (((Real.continuous_exp.continuousAt.comp (h1.const_mul 2)).mul h2).mul (continuousAt_partial (h.contDiffAt_Q hq) 0))
  · have i := h.end_sig_cont c
    unfold massPot
    simp only [div_eq_mul_inv]
    fun_prop

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.sqrt_area_element
#print axioms RH.GravityLaw.RootIILimit.kappa_flux
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.kappa_tendsto
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.energy_balance
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.energy_equator
#print axioms RH.GravityLaw.RootIILimit.IsHorizonCharge.unique
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.energy_charge
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.area_charge
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.spin_charge
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.mass_charge
