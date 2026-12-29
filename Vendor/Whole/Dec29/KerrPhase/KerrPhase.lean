import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Whole.Nov16.HawkingPage
import Vendor.Whole.Nov17.YmGapNewer.ErgoHecke
import Vendor.Whole.Dec23.QueensKerr.RungDimension

/-!
# KerrPhase: boost and twist as one phase, the flip along its ray, and touch and temperature exchanged

Tom 2026-12-29: "isn't the light cone twist needed and the inovlaution", then "Prove it in Lean".

At a horizon of a Kerr hole the surface gravity `κ` is the boost of the light-cone coordinates (`RH.KerrComplexTime.boost_mul`)
and `Ω` is the turning, the twist. `RH.KerrComplexTime.complex_surface_gravity` makes them one number of modulus one,
`(κ + iΩ)·2r = (√(M² − a²) + ia)/M`, at both horizons. Here that number is read in the rapidity `y = ½ log(r₊/r₋)`, the angle
at which the ergosurfaces touch (`RH.KerrComplexTime.ergo_touch`: `a cosh y = M`):

1. **The hole** (every `0 < a < M`). `spin_div_mass`: `a/M = sech y`; `gap_div_mass`: `√(M² − a²)/M = tanh y`;
   **`complex_surface_gravity_rap`**: `(κ± + iΩ±)·2r± = tanh y + i sech y` at both horizons. **`flip_dilation`**: the flip
   `r ↦ 2M − r` is a dilation along the ray, `κ₊ + iΩ₊ = e^{−2y}(κ₋ + iΩ₋)`: the angle stays, the scale passes from one horizon to
   the other.
2. **The rung** `D > 2` (`M = D/4`, `a = √(D − 1)/2`, `r₋ = ½`, `y = ½ log(D − 1)`). **`foldKerr_kappa_tanh`**: `κ₋ = tanh y`;
   **`foldKerr_omega_sech`**: `Ω₋ = sech y`. `foldKerr_eq_ergoHecke`: the rung's hole is `ErgoHecke`'s hole of the step at
   `q = D − 1`, so `κ₋ = cos θ_D`, `Ω₋ = sin θ_D` with `θ_D = ErgoHecke.innerPhase (D − 1) = π/2 − gd y` (`foldKerr_inner_phase`).
3. **The involution.** `conjRap x = −log tanh(x/2)`. For `x > 0`: `sinh x* = 1/sinh x`, `cosh x* = coth x`, so `tanh x* = sech x`
   and `sech x* = tanh x` (`tanh_conjRap`, `sech_conjRap`); it is an involution (`conjRap_conjRap`) and `gd x* = π/2 − gd x`
   (`gd_conjRap`). **`betaRung_half_eq_conjRap`**: half the rung's inverse temperature (`RH.HawkingPage.betaRung`) is the
   conjugate of its touching rapidity. So the touch and the temperature are exchanged by the involution, and with them `tanh` and
   `sech`, the boost and the twist: `κ₋ = tanh y = sech(β/2)` and `Ω₋ = sech y = tanh(β/2)` (the second pair is
   `RH.HawkingPage.sech_betaRung`, `tanh_betaRung`). **`innerPhase_eq_gd_beta`**: `θ_D = gd(β_D/2)`, the identity
   `ErgoHecke`'s docstring cites to `hawking_page/NOTES.md` §2, now proved.
4. **The partner.** **`partner_phase`**: the partner of rung `D = 2k + 2` (`RH.QueensKerr.partner_omega`, `partner_cold`) has
   `κ = 0` and `Ω = sech y`, while the rung's inner horizon has `κ₋ = tanh y`: up two dimensions the boost goes and the twist
   stays. `rung_boost_share`: `κ₋ = k/(k + 1)` (exact algebra; no physical reading is claimed).
-/

set_option autoImplicit false

namespace RH.KerrPhase

open Real RH.KerrComplexTime

/-! ## 1. The hole in its rapidity -/

/-- The rapidity `y = ½ log(r₊/r₋)`: the angle at which the two ergosurfaces touch (`ergo_touch`). -/
noncomputable def rap (M a : ℝ) : ℝ := Real.log (rp M a / rm M a) / 2

variable {M a : ℝ}

theorem rap_pos (h : a < M) (ha : 0 < a) : 0 < rap M a := by
  have hrm := rm_pos h ha
  have hgt := rp_gt_rm h ha
  have h1 : 1 < rp M a / rm M a := (one_lt_div hrm).mpr hgt
  have h2 := Real.log_pos h1
  unfold rap
  linarith

/-- **The spin over the mass is the secant of the rapidity**: `a/M = sech y`, from `a cosh y = M` (`ergo_touch`). -/
theorem spin_div_mass (h : a < M) (ha : 0 < a) : a / M = (Real.cosh (rap M a))⁻¹ := by
  have key : a * Real.cosh (rap M a) = M := (ergo_touch h ha).1
  have hc : Real.cosh (rap M a) ≠ 0 := (Real.cosh_pos _).ne'
  calc a / M = a / (a * Real.cosh (rap M a)) := by rw [key]
    _ = (Real.cosh (rap M a))⁻¹ := by field_simp [ha.ne']

/-- **The gap over the mass is the hyperbolic tangent of the rapidity**: `√(M² − a²)/M = tanh y`. -/
theorem gap_div_mass (h : a < M) (ha : 0 < a) : RH.KerrComplexTime.D M a / M = Real.tanh (rap M a) := by
  have key : a * Real.cosh (rap M a) = M := (ergo_touch h ha).1
  have hs : 0 < Real.sinh (rap M a) := Real.sinh_pos_iff.mpr (rap_pos h ha)
  have hD : RH.KerrComplexTime.D M a = a * Real.sinh (rap M a) := by
    have h1 := D_sq h.le ha.le
    have h2 := D_pos h ha.le
    have hcs : Real.cosh (rap M a) ^ 2 - Real.sinh (rap M a) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
    have h3 : (a * Real.sinh (rap M a)) ^ 2 = M ^ 2 - a ^ 2 := by
      calc (a * Real.sinh (rap M a)) ^ 2
          = (a * Real.cosh (rap M a)) ^ 2 - a ^ 2 * (Real.cosh (rap M a) ^ 2 - Real.sinh (rap M a) ^ 2) := by ring
        _ = M ^ 2 - a ^ 2 := by rw [key, hcs]; ring
    exact (pow_left_inj₀ h2.le (mul_pos ha hs).le two_ne_zero).mp (h1.trans h3.symm)
  rw [hD, Real.tanh_eq_sinh_div_cosh]
  calc a * Real.sinh (rap M a) / M = a * Real.sinh (rap M a) / (a * Real.cosh (rap M a)) := by rw [key]
    _ = Real.sinh (rap M a) / Real.cosh (rap M a) := mul_div_mul_left _ _ ha.ne'

/-- **The complex surface gravity in the rapidity**: at both horizons `(κ + iΩ)·2r = tanh y + i sech y`. The real part is the
boost, the imaginary part the twist, and their squares add to one. -/
theorem complex_surface_gravity_rap (h : a < M) (ha : 0 < a) :
    ((kp M a : ℂ) + Complex.I * omp M a) * (2 * rp M a) =
        (Real.tanh (rap M a) : ℂ) + Complex.I * ((Real.cosh (rap M a))⁻¹ : ℝ) ∧
      ((km M a : ℂ) + Complex.I * omm M a) * (2 * rm M a) =
        (Real.tanh (rap M a) : ℂ) + Complex.I * ((Real.cosh (rap M a))⁻¹ : ℝ) := by
  obtain ⟨h1, h2, -⟩ := complex_surface_gravity h ha
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast (lt_trans ha h).ne'
  have e : ((RH.KerrComplexTime.D M a : ℂ) + Complex.I * a) / M =
      (Real.tanh (rap M a) : ℂ) + Complex.I * ((Real.cosh (rap M a))⁻¹ : ℝ) := by
    rw [← gap_div_mass h ha, ← spin_div_mass h ha]
    push_cast
    field_simp
  exact ⟨h1.trans e, h2.trans e⟩

/-- **The flip is a dilation along the ray**: `κ₊ + iΩ₊ = e^{−2y}(κ₋ + iΩ₋)`. The flip `r ↦ 2M − r` reverses the boost
(`YangMills.SurfaceGravity.boost_flip`); on `κ + iΩ` it keeps the angle and moves the scale `1/(2r)` by `r₋/r₊ = e^{−2y}`. -/
theorem flip_dilation (h : a < M) (ha : 0 < a) :
    (kp M a : ℂ) + Complex.I * omp M a = (Real.exp (-2 * rap M a) : ℂ) * ((km M a : ℂ) + Complex.I * omm M a) := by
  obtain ⟨h1, h2, -⟩ := complex_surface_gravity h ha
  have hrm := rm_pos h ha
  have hrp : 0 < rp M a := lt_trans hrm (rp_gt_rm h ha)
  have hE : Real.exp (-2 * rap M a) = rm M a / rp M a := by
    unfold rap
    rw [show -2 * (Real.log (rp M a / rm M a) / 2) = Real.log (rm M a / rp M a) by
      rw [Real.log_div hrm.ne' hrp.ne', Real.log_div hrp.ne' hrm.ne']; ring, Real.exp_log (div_pos hrm hrp)]
  have hrpc : (rp M a : ℂ) ≠ 0 := by exact_mod_cast hrp.ne'
  have h3 : ((kp M a : ℂ) + Complex.I * omp M a) * (2 * rp M a) =
      ((km M a : ℂ) + Complex.I * omm M a) * (2 * rm M a) := h1.trans h2.symm
  rw [hE]
  push_cast
  field_simp
  linear_combination h3 / 2

/-! ## 2. The rung -/

lemma foldKerr_spin {D : ℝ} (hD : 2 < D) : Real.sqrt (D - 1) / 2 < D / 4 ∧ 0 < Real.sqrt (D - 1) / 2 := by
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have ha : 0 < Real.sqrt (D - 1) / 2 := by
    have := Real.sqrt_pos.mpr (show (0 : ℝ) < D - 1 by linarith); linarith
  refine ⟨?_, ha⟩
  nlinarith [sq_nonneg (Real.sqrt (D - 1) - 2), Real.sqrt_nonneg (D - 1)]

/-- The rung's rapidity is its touching angle `½ log(D − 1)` (`foldKerr_touch`). -/
theorem foldKerr_rap {D : ℝ} (hD : 2 < D) : rap (D / 4) (Real.sqrt (D - 1) / 2) = Real.log (D - 1) / 2 :=
  foldKerr_touch hD

lemma foldKerr_phase_rap {D : ℝ} (hD : 2 < D) :
    (km (D / 4) (Real.sqrt (D - 1) / 2) : ℂ) + Complex.I * omm (D / 4) (Real.sqrt (D - 1) / 2) =
      (Real.tanh (Real.log (D - 1) / 2) : ℂ) + Complex.I * ((Real.cosh (Real.log (D - 1) / 2))⁻¹ : ℝ) := by
  obtain ⟨hlt, ha⟩ := foldKerr_spin hD
  have h2 := (complex_surface_gravity_rap hlt ha).2
  rw [(foldKerr_horizons hD).2, foldKerr_rap hD] at h2
  rw [← h2]
  push_cast
  ring

/-- **The rung's inner boost is the hyperbolic tangent of its rapidity**: `κ₋ = tanh(½ log(D − 1)) = (D − 2)/D`. -/
theorem foldKerr_kappa_tanh {D : ℝ} (hD : 2 < D) :
    km (D / 4) (Real.sqrt (D - 1) / 2) = Real.tanh (Real.log (D - 1) / 2) := by
  have h := congrArg Complex.re (foldKerr_phase_rap hD)
  simpa only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero] using h

/-- **The rung's inner twist is the secant of its rapidity**: `Ω₋ = sech(½ log(D − 1)) = 2√(D − 1)/D`. -/
theorem foldKerr_omega_sech {D : ℝ} (hD : 2 < D) :
    omm (D / 4) (Real.sqrt (D - 1) / 2) = (Real.cosh (Real.log (D - 1) / 2))⁻¹ := by
  have h := congrArg Complex.im (foldKerr_phase_rap hD)
  simpa only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, mul_zero, zero_add, add_zero] using h

/-- **The rung's hole is `ErgoHecke`'s hole of the step at `q = D − 1`**: the same inner surface gravity and angular velocity,
defined apart in `KerrComplexTime` (by `M`, `a`) and in `ErgoHecke` (by `q`). -/
theorem foldKerr_eq_ergoHecke {D : ℝ} (hD : 2 < D) :
    km (D / 4) (Real.sqrt (D - 1) / 2) = ErgoHecke.kappa (D - 1) ErgoHecke.rMinus ∧
      omm (D / 4) (Real.sqrt (D - 1) / 2) = ErgoHecke.omega (D - 1) ErgoHecke.rMinus := by
  obtain ⟨h1, h2⟩ := foldKerr_horizons hD
  unfold km omm ErgoHecke.kappa ErgoHecke.omega ErgoHecke.rPlus ErgoHecke.rMinus ErgoHecke.spin
  rw [h1, h2]
  unfold RH.FoldOrbits.spinAxis
  exact ⟨rfl, rfl⟩

/-- **The rung's phase angle**: `κ₋ = cos θ_D`, `Ω₋ = sin θ_D`, `θ_D = ErgoHecke.innerPhase (D − 1) = π/2 − gd(½ log(D − 1))`. -/
theorem foldKerr_inner_phase {D : ℝ} (hD : 2 < D) :
    km (D / 4) (Real.sqrt (D - 1) / 2) = Real.cos (ErgoHecke.innerPhase (D - 1)) ∧
      omm (D / 4) (Real.sqrt (D - 1) / 2) = Real.sin (ErgoHecke.innerPhase (D - 1)) := by
  obtain ⟨e1, e2⟩ := foldKerr_eq_ergoHecke hD
  obtain ⟨p1, p2⟩ := ErgoHecke.inner_phase (q := D - 1) (by linarith)
  exact ⟨e1.trans p1, e2.trans p2⟩

/-! ## 3. The involution that exchanges the touch and the temperature -/

/-- The conjugate rapidity `x* = −log tanh(x/2)`. -/
noncomputable def conjRap (x : ℝ) : ℝ := -Real.log (Real.tanh (x / 2))

lemma tanh_half_eq (x : ℝ) : Real.tanh (x / 2) = (Real.exp x - 1) / (Real.exp x + 1) := by
  have hv : 0 < Real.exp (x / 2) := Real.exp_pos _
  have hx : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hx]
  have h1 : Real.exp (x / 2) ^ 2 + 1 ≠ 0 := by positivity
  field_simp

lemma tanh_half_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh (x / 2) := by
  rw [tanh_half_eq]
  have : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  exact div_pos (by linarith) (by linarith)

theorem exp_conjRap {x : ℝ} (hx : 0 < x) : Real.exp (conjRap x) = (Real.tanh (x / 2))⁻¹ := by
  unfold conjRap
  rw [Real.exp_neg, Real.exp_log (tanh_half_pos hx)]

/-- `sinh x* = 1/sinh x`. -/
theorem sinh_conjRap {x : ℝ} (hx : 0 < x) : Real.sinh (conjRap x) = (Real.sinh x)⁻¹ := by
  have hu : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  rw [Real.sinh_eq, Real.exp_neg, exp_conjRap hx, inv_inv, tanh_half_eq, Real.sinh_eq, Real.exp_neg]
  have h0 : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h1 : Real.exp x - 1 ≠ 0 := by linarith
  have h2 : Real.exp x + 1 ≠ 0 := by linarith
  have h3 : Real.exp x ^ 2 - 1 ≠ 0 := by nlinarith
  have h4 : Real.exp x * Real.exp x - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- `cosh x* = coth x`. -/
theorem cosh_conjRap {x : ℝ} (hx : 0 < x) : Real.cosh (conjRap x) = Real.cosh x / Real.sinh x := by
  have hu : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  rw [Real.cosh_eq, Real.exp_neg, exp_conjRap hx, inv_inv, tanh_half_eq, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  have h0 : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have h1 : Real.exp x - 1 ≠ 0 := by linarith
  have h2 : Real.exp x + 1 ≠ 0 := by linarith
  have h3 : Real.exp x ^ 2 - 1 ≠ 0 := by nlinarith
  have h4 : Real.exp x * Real.exp x - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- **The involution swaps the tangent and the secant**: `tanh x* = sech x`. -/
theorem tanh_conjRap {x : ℝ} (hx : 0 < x) : Real.tanh (conjRap x) = (Real.cosh x)⁻¹ := by
  have hs : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh, sinh_conjRap hx, cosh_conjRap hx]
  field_simp

/-- **and the secant and the tangent**: `sech x* = tanh x`. -/
theorem sech_conjRap {x : ℝ} (hx : 0 < x) : (Real.cosh (conjRap x))⁻¹ = Real.tanh x := by
  rw [cosh_conjRap hx, inv_div, Real.tanh_eq_sinh_div_cosh]

theorem conjRap_pos {x : ℝ} (hx : 0 < x) : 0 < conjRap x := by
  have hs : 0 < Real.sinh (conjRap x) := by rw [sinh_conjRap hx]; exact inv_pos.mpr (Real.sinh_pos_iff.mpr hx)
  exact Real.sinh_pos_iff.mp hs

/-- **It is an involution**: `x** = x`. -/
theorem conjRap_conjRap {x : ℝ} (hx : 0 < x) : conjRap (conjRap x) = x := by
  have hu : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have e : Real.tanh (conjRap x / 2) = Real.exp (-x) := by
    rw [tanh_half_eq, exp_conjRap hx, tanh_half_eq, Real.exp_neg]
    have h0 : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    have h1 : Real.exp x - 1 ≠ 0 := by linarith
    have h2 : Real.exp x + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hc : conjRap (conjRap x) = -Real.log (Real.tanh (conjRap x / 2)) := rfl
  rw [hc, e, Real.log_exp, neg_neg]

/-- **On the angle it is the reflection `θ ↦ π/2 − θ`**: `gd x* = π/2 − gd x`. -/
theorem gd_conjRap {x : ℝ} (hx : 0 < x) : WickAngle.gd (conjRap x) = π / 2 - WickAngle.gd x := by
  unfold WickAngle.gd
  rw [sinh_conjRap hx, Real.arctan_inv_of_pos (Real.sinh_pos_iff.mpr hx)]

/-- **Half the rung's inverse temperature is the conjugate of its touching rapidity**: `β_D/2 = (½ log(D − 1))*`
(`RH.HawkingPage.betaRung`, `yRung_eq_tanh_touch`). -/
theorem betaRung_half_eq_conjRap {D : ℝ} (hD : 2 < D) :
    RH.HawkingPage.betaRung D / 2 = conjRap (Real.log (D - 1) / 2) := by
  unfold RH.HawkingPage.betaRung conjRap
  rw [RH.HawkingPage.yRung_eq_tanh_touch hD, foldKerr_touch hD]
  ring

/-- **and the touching rapidity is the conjugate of half the inverse temperature**. -/
theorem touch_eq_conjRap_beta {D : ℝ} (hD : 2 < D) :
    Real.log (D - 1) / 2 = conjRap (RH.HawkingPage.betaRung D / 2) := by
  have hy : 0 < Real.log (D - 1) / 2 := by have := Real.log_pos (show (1 : ℝ) < D - 1 by linarith); linarith
  rw [betaRung_half_eq_conjRap hD, conjRap_conjRap hy]

/-- **The touch and the temperature exchange the boost and the twist**: `κ₋ = tanh y = sech(β/2)` and `Ω₋ = sech y = tanh(β/2)`,
with `y = ½ log(D − 1)` and `β/2 = y*`. The second equalities are `RH.HawkingPage.sech_betaRung` and `tanh_betaRung`. -/
theorem foldKerr_touch_temperature {D : ℝ} (hD : 2 < D) :
    km (D / 4) (Real.sqrt (D - 1) / 2) = Real.tanh (Real.log (D - 1) / 2) ∧
      km (D / 4) (Real.sqrt (D - 1) / 2) = (Real.cosh (RH.HawkingPage.betaRung D / 2))⁻¹ ∧
      omm (D / 4) (Real.sqrt (D - 1) / 2) = (Real.cosh (Real.log (D - 1) / 2))⁻¹ ∧
      omm (D / 4) (Real.sqrt (D - 1) / 2) = Real.tanh (RH.HawkingPage.betaRung D / 2) :=
  ⟨foldKerr_kappa_tanh hD, (RH.HawkingPage.sech_betaRung hD).symm, foldKerr_omega_sech hD,
    (RH.HawkingPage.tanh_betaRung hD).symm⟩

/-- **`θ_D = gd(β_D/2)`**: the rung's inner phase angle is the Gudermannian of half its inverse temperature, the identity of
`hawking_page/NOTES.md` §2 that `ErgoHecke` cites. -/
theorem innerPhase_eq_gd_beta {D : ℝ} (hD : 2 < D) :
    ErgoHecke.innerPhase (D - 1) = WickAngle.gd (RH.HawkingPage.betaRung D / 2) := by
  have hy : 0 < Real.log (D - 1) / 2 := by have := Real.log_pos (show (1 : ℝ) < D - 1 by linarith); linarith
  rw [betaRung_half_eq_conjRap hD, gd_conjRap hy]
  rfl

/-! ## 4. The partner keeps the twist -/

/-- **Up two dimensions the boost goes and the twist stays**: the partner of rung `D = 2k + 2`, `k ≥ 1`, has `κ = 0` and
`Ω = sech(½ log(D − 1))`, while the rung's inner horizon has `κ₋ = tanh(½ log(D − 1))`. -/
theorem partner_phase (k : ℕ) (hk : 0 < k) :
    RH.QueensKerr.mpKappa k (1 / 2) (RH.QueensKerr.spinOf k) = 0 ∧
      RH.QueensKerr.mpOmega (1 / 2) (RH.QueensKerr.spinOf k) =
        (Real.cosh (Real.log (RH.QueensKerr.rungOf k - 1) / 2))⁻¹ ∧
      km (RH.QueensKerr.rungOf k / 4) (RH.QueensKerr.spinOf k) =
        Real.tanh (Real.log (RH.QueensKerr.rungOf k - 1) / 2) := by
  have hD : 2 < RH.QueensKerr.rungOf k := by
    unfold RH.QueensKerr.rungOf
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hs : RH.QueensKerr.spinOf k = Real.sqrt (RH.QueensKerr.rungOf k - 1) / 2 := rfl
  refine ⟨(RH.QueensKerr.partner_cold k).1, ?_, ?_⟩
  · rw [RH.QueensKerr.partner_omega, hs, foldKerr_omega_sech hD]
  · rw [hs, foldKerr_kappa_tanh hD]

/-- **The rung's inner boost is `k/(k + 1)`** for `D = 2k + 2`: exact algebra from `partner_cold`; no reading is claimed. -/
theorem rung_boost_share (k : ℕ) :
    km (RH.QueensKerr.rungOf k / 4) (RH.QueensKerr.spinOf k) = k / (k + 1) := by
  rw [(RH.QueensKerr.partner_cold k).2]
  unfold RH.QueensKerr.rungOf
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  field_simp
  ring

end RH.KerrPhase
