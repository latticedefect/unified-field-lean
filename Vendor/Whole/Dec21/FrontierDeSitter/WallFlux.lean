import Vendor.Whole.Dec14.HeckeGauge.HeckeGauge
import Vendor.Whole.Dec14.E8Anisotropy.E8Anisotropy

/-!
# The fractional flux of the E8 wall is the A2 part of an E8 root

In De Luca–Silverstein–Torroba (arXiv:2612.30255, §2.4) a flat `E6` connection on a boundary three-torus of an M-theory
compactification fixes the fractional part of a bulk four-form flux. Its face identifications are the `3 × 3` clock and
shift matrices, and its transport along the third circle is `U = e^{2πiσ/3}(1 − Π + e^{−2πiσ}Π)`, with `Π(u, v)` the
projector onto a line that turns from `e₀` to `e₁`.

* The clock and shift commute up to the centre `ζ = e^{2πi/3}` of `SU(3)` (`clock_shift`), so a diagonal Wilson line
  `diag(e^{2πia/3}, e^{2πia/3}, e^{−4πia/3})` that commutes with the shift has `a` an integer (`wilson_commute_iff`).
* The logarithmic derivatives `U⁻¹∂U` (`hasDerivAt_transport_sigma`, `_u`, `_v`) give the Chern–Simons integral
  `−(1/8π²)∫ Tr(L_σ[L_u, L_v]) = −1/3` (`wall_period`), for every `C¹` profile of the turning line.
* **The fraction is E8's glue.** On the record's `E8` (`RH.GluedGenus.InE8Dbl`), split off the `A2` in the first three
  coordinates. The `A2` parts of two lattice vectors pair to `−t t′/3` modulo 1, with `t` the sum of the first three
  doubled coordinates (`a2_pairing`), and the complementary parts pair to `+t t′/3` (`complement_pairing`): the fractions
  cancel because `E8` is integral. The `A2` part of the half-integral root `½(1, 1, −1, 1, 1, 1, 1, −1)` is
  `⅓(1, 1, −2)` (`a2Part_glueRoot`), the matrix the paper calls `Q` and `V_m`; its norm is `2/3`, and the period of the
  wall is that norm modulo 1 (`wall_period_eq_glue`).
* The two cycles of the wall allow exactly `p = 20/3 + 8m` (`flux_iff`; `small_cycle` gives the second period), and the
  residual flux that enters the volume potential is then `2/3 − 4m` (`residual_flux`), smallest at `m = 0`, where it is
  the norm of the same root (`residual_flux_min`).

Why it is here: the half-integral vectors that glue `E8` in the record are what fixes the quantised flux of the
compactification, whose volume potential is on the Hecke quadratic in `RH.DeSitterWell`.
-/

set_option autoImplicit false

namespace RH.WallFlux

open Real Matrix RH.HeckeGauge RH.GluedGenus

/-! ## 1. Clock, shift and the Wilson line -/

theorem centre_pow_three : centreSU3 ^ 3 = 1 := (centreSU3_pow_eq_one_iff 3).2 dvd_rfl

/-- The clock matrix `diag(1, ζ, ζ²)`. -/
noncomputable def clock : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, centreSU3, 0; 0, 0, centreSU3 ^ 2]

/-- The shift matrix, `e₀ ↦ e₁ ↦ e₂ ↦ e₀`. -/
def shift : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- **The clock and the shift commute up to the centre of `SU(3)`**: `DS = ζ SD`. -/
theorem clock_shift : clock * shift = centreSU3 • (shift * clock) := by
  have h := centre_pow_three
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clock, shift, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [← h]; ring
  · ring

/-- The diagonal Wilson line `diag(e^{2πia/3}, e^{2πia/3}, e^{−4πia/3})`. -/
noncomputable def wilson (a : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![Complex.exp (2 * π * Complex.I * a / 3), 0, 0; 0, Complex.exp (2 * π * Complex.I * a / 3), 0;
    0, 0, Complex.exp (-(4 * π * Complex.I * a / 3))]

/-- **Flatness makes the Wilson line discrete**: it commutes with the shift exactly when `a` is an integer. -/
theorem wilson_commute_iff (a : ℝ) : shift * wilson a = wilson a * shift ↔ ∃ m : ℤ, a = m := by
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have key : Complex.exp (2 * π * Complex.I * a / 3) = Complex.exp (-(4 * π * Complex.I * a / 3)) ↔
      ∃ m : ℤ, a = m := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine exists_congr fun m => ?_
    constructor
    · intro h
      have h1 : (2 * π * Complex.I) * (a : ℂ) = (2 * π * Complex.I) * (m : ℂ) := by linear_combination h
      exact_mod_cast mul_left_cancel₀ hpi h1
    · intro h
      rw [h]
      push_cast
      ring
  rw [← key]
  constructor
  · intro h
    have := congrFun (congrFun h 2) 1
    simpa [shift, wilson, Matrix.mul_apply, Fin.sum_univ_three] using this
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shift, wilson, Matrix.mul_apply, Fin.sum_univ_three, h]

/-! ## 2. The transport and its Chern–Simons integral -/

/-- The phase `e^{2πiu/3}` that the clock gives the second amplitude. -/
noncomputable def phase (u : ℝ) : ℂ := Complex.exp (2 * π * Complex.I / 3 * u)

/-- The inverse phase `e^{−2πiu/3}`. -/
noncomputable def phaseInv (u : ℝ) : ℂ := Complex.exp (-(2 * π * Complex.I / 3) * u)

theorem phase_mul (u : ℝ) : phase u * phaseInv u = 1 := by
  rw [phase, phaseInv, ← Complex.exp_add]
  simp

/-- The projector onto the line of `(cos φ, e^{2πiu/3} sin φ, 0)`. -/
noncomputable def proj (φ u : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(cos φ : ℂ) ^ 2, cos φ * sin φ * phaseInv u, 0; cos φ * sin φ * phase u, (sin φ : ℂ) ^ 2, 0; 0, 0, 0]

/-- The derivative of the projector along `u`. -/
noncomputable def projU (φ u : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -(2 * π * Complex.I / 3) * (cos φ * sin φ * phaseInv u), 0;
    2 * π * Complex.I / 3 * (cos φ * sin φ * phase u), 0, 0; 0, 0, 0]

/-- The derivative of the projector along `φ`. -/
noncomputable def projV (φ u : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![-(2 * (cos φ * sin φ : ℂ)), ((cos φ : ℂ) ^ 2 - (sin φ : ℂ) ^ 2) * phaseInv u, 0;
    ((cos φ : ℂ) ^ 2 - (sin φ : ℂ) ^ 2) * phase u, 2 * (cos φ * sin φ : ℂ), 0; 0, 0, 0]

theorem cs_sq (φ : ℝ) : Complex.cos φ ^ 2 + Complex.sin φ ^ 2 = 1 := by
  rw [add_comm]
  exact Complex.sin_sq_add_cos_sq _

/-- The `u` faces are glued by the clock. -/
theorem proj_glue_u (φ u : ℝ) : clock * proj φ u = proj φ (u + 1) * clock := by
  have h1 : phase (u + 1) = centreSU3 * phase u := by
    rw [phase, phase, centreSU3, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : phaseInv (u + 1) * centreSU3 = phaseInv u := by
    rw [phaseInv, phaseInv, centreSU3, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [clock, proj, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [← h2]; ring
  · rw [h1]; ring
  · ring

/-- The `v` faces are glued by the shift: it carries the line of `e₀` to the line of `e₁`. -/
theorem proj_glue_v (u : ℝ) : shift * proj 0 u = proj (π / 2) u * shift := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shift, proj, Matrix.mul_apply, Fin.sum_univ_three]

theorem proj_mul_self (φ u : ℝ) : proj φ u * proj φ u = proj φ u := by
  have h1 := cs_sq φ
  have h2 := phase_mul u
  ext i j
  fin_cases i <;> fin_cases j <;> simp [proj, Matrix.mul_apply, Fin.sum_univ_three] <;> grind

theorem projU_split (φ u : ℝ) : proj φ u * projU φ u + projU φ u * proj φ u = projU φ u := by
  have h1 := cs_sq φ
  have h2 := phase_mul u
  ext i j
  fin_cases i <;> fin_cases j <;> simp [proj, projU] <;> grind

theorem projV_split (φ u : ℝ) : proj φ u * projV φ u + projV φ u * proj φ u = projV φ u := by
  have h1 := cs_sq φ
  have h2 := phase_mul u
  ext i j
  fin_cases i <;> fin_cases j <;> simp [proj, projV] <;> grind

/-- A first-order change `X` of a projector `P` has no block on the line itself: `PXP = 0`. -/
theorem sandwich_zero {P X : Matrix (Fin 3) (Fin 3) ℂ} (hP : P * P = P) (hX : P * X + X * P = X) : P * X * P = 0 := by
  have h1 : P * (P * X + X * P) * P = P * X * P := by rw [hX]
  have h2 : P * (P * X + X * P) * P = P * X * P + P * X * P := by
    calc P * (P * X + X * P) * P = (P * P) * X * P + P * X * (P * P) := by noncomm_ring
      _ = P * X * P + P * X * P := by rw [hP]
  rw [h2] at h1
  exact add_eq_left.1 h1

/-- `(1 − P + w′P) X (1 − P + w′P) = w′X` for a first-order change `X` of a projector `P`. -/
theorem sandwich {P X : Matrix (Fin 3) (Fin 3) ℂ} (hP : P * P = P) (hX : P * X + X * P = X) (w' : ℂ) :
    (1 - P + w' • P) * X * (1 - P + w' • P) = w' • X := by
  have h0 := sandwich_zero hP hX
  have e : (1 - P + w' • P) * X * (1 - P + w' • P) =
      (X - (P * X + X * P) + P * X * P) + w' • ((P * X + X * P) - (P * X * P + P * X * P)) +
        (w' * w') • (P * X * P) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [e, hX, h0]
  module

/-- The phase `e^{−2πiσ}` on the line. -/
noncomputable def turn (σ : ℝ) : ℂ := Complex.exp (-(2 * π * Complex.I) * σ)

/-- The phase `e^{2πiσ}`. -/
noncomputable def turnInv (σ : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * σ)

theorem turn_mul (σ : ℝ) : turn σ * turnInv σ = 1 := by
  rw [turn, turnInv, ← Complex.exp_add]
  simp

/-- `(w − 1)² w⁻¹ = −4 sin²(πσ)` for `w = e^{−2πiσ}`. -/
theorem turn_sin (σ : ℝ) : (turn σ - 1) ^ 2 * turnInv σ = ((-4 * sin (π * σ) ^ 2 : ℝ) : ℂ) := by
  have h1 : (turn σ - 1) ^ 2 * turnInv σ = turn σ + turnInv σ - 2 := by
    linear_combination (turn σ - 2) * turn_mul σ
  have h2 : turn σ + turnInv σ = 2 * Complex.cos (2 * π * σ) := by
    rw [turn, turnInv, Complex.cos]
    ring_nf
  have h3 : -4 * sin (π * σ) ^ 2 = 2 * cos (2 * π * σ) - 2 := by
    rw [show 2 * π * σ = 2 * (π * σ) by ring, cos_two_mul, cos_sq']
    ring
  rw [h1, h2, h3]
  push_cast
  ring

/-- The transport `U = e^{2πiσ/3}(1 − Π + e^{−2πiσ}Π)` (the paper's eq. 2.34), for a profile `f` of the turning line. -/
noncomputable def transport (f : ℝ → ℝ) (u v σ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  phase σ • (1 - proj (f v) u + turn σ • proj (f v) u)

/-- `L_σ = U⁻¹∂_σU = 2πi(⅓ − Π)`. -/
noncomputable def logSigma (f : ℝ → ℝ) (u v : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (2 * π * Complex.I) • ((1 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - proj (f v) u)

/-- `L_u = U⁻¹∂_uU`. -/
noncomputable def logU (f : ℝ → ℝ) (u v σ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (turn σ - 1) • ((1 - proj (f v) u + turnInv σ • proj (f v) u) * projU (f v) u)

/-- `L_v = U⁻¹∂_vU`, with `d` the derivative of the profile at `v`. -/
noncomputable def logV (f : ℝ → ℝ) (d u v σ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (turn σ - 1) • ((1 - proj (f v) u + turnInv σ • proj (f v) u) * ((d : ℂ) • projV (f v) u))

/-- `(1 − P + wP)(1 − P + w′P) = 1` when `ww′ = 1`. -/
theorem line_mul {P : Matrix (Fin 3) (Fin 3) ℂ} (hP : P * P = P) {w w' : ℂ} (h : w * w' = 1) :
    (1 - P + w • P) * (1 - P + w' • P) = 1 := by
  have e : (1 - P + w • P) * (1 - P + w' • P) =
      1 - P - P + P * P + (w + w') • P - (w + w') • (P * P) + (w * w') • (P * P) := by
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [e, hP, h]
  module

/-- The transport is invertible, with inverse `e^{−2πiσ/3}(1 − Π + e^{2πiσ}Π)`. -/
theorem transport_inv (f : ℝ → ℝ) (u v σ : ℝ) :
    transport f u v σ * (phaseInv σ • (1 - proj (f v) u + turnInv σ • proj (f v) u)) = 1 := by
  rw [transport, smul_mul_smul_comm, line_mul (proj_mul_self _ _) (turn_mul σ), phase_mul, one_smul]

/-- After a full turn along `σ` the transport is multiplied by the centre `ζ`: the Wilson line `ζ·1`. -/
theorem transport_turn (f : ℝ → ℝ) (u v σ : ℝ) : transport f u v (σ + 1) = centreSU3 • transport f u v σ := by
  have h1 : phase (σ + 1) = centreSU3 * phase σ := by
    rw [phase, phase, centreSU3, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : turn (σ + 1) = turn σ := by
    rw [turn, turn, show (-(2 * π * Complex.I) * ((σ + 1 : ℝ) : ℂ)) = -(2 * π * Complex.I) * σ - 2 * π * Complex.I by
      push_cast; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rw [transport, transport, h1, h2, smul_smul]

/-- A derivative carried to an equal function and an equal value. -/
theorem deriv_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {d d' : E} {x : ℝ}
    (h : HasDerivAt g d x) (hf : ∀ t, f t = g t) (hd : d = d') : HasDerivAt f d' x := by
  rw [← hd, show f = g from funext hf]
  exact h

theorem hasDerivAt_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (c * t)) (c * Complex.exp (c * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) (c * 1) t := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  have h2 := h1.cexp
  rwa [mul_one, mul_comm] at h2

/-- `∂_σU = U L_σ`, entry by entry. -/
theorem hasDerivAt_transport_sigma (f : ℝ → ℝ) (u v σ : ℝ) (i j : Fin 3) :
    HasDerivAt (fun t => transport f u v t i j) ((transport f u v σ * logSigma f u v) i j) σ := by
  have hp := proj_mul_self (f v) u
  set P := proj (f v) u with hPdef
  have h1 : HasDerivAt phase (2 * π * Complex.I / 3 * phase σ) σ := hasDerivAt_cexp_mul _ σ
  have h2 : HasDerivAt turn (-(2 * π * Complex.I) * turn σ) σ := hasDerivAt_cexp_mul _ σ
  have h3 := h1.mul ((h2.mul_const (P i j)).const_add ((1 - P) i j))
  have e : transport f u v σ * logSigma f u v =
      (2 * π * Complex.I / 3 * phase σ) • (1 - P + turn σ • P) + (phase σ * (-(2 * π * Complex.I) * turn σ)) • P := by
    rw [transport, logSigma, ← hPdef]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, sub_mul, one_mul, mul_one, hp]
    module
  rw [e]
  refine deriv_of h3 (fun t => ?_) ?_
  · rw [transport, ← hPdef]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.mul_apply]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

theorem transport_step {P X : Matrix (Fin 3) (Fin 3) ℂ} (hP : P * P = P) {w w' : ℂ} (h : w * w' = 1) (a : ℂ) :
    (a • (1 - P + w • P)) * ((w - 1) • ((1 - P + w' • P) * X)) = (a * (w - 1)) • X := by
  rw [smul_mul_smul_comm, ← mul_assoc, line_mul hP h, one_mul]

/-- `∂_uU = U L_u`, entry by entry. -/
theorem hasDerivAt_transport_u (f : ℝ → ℝ) (u v σ : ℝ) (i j : Fin 3) :
    HasDerivAt (fun t => transport f t v σ i j) ((transport f u v σ * logU f u v σ) i j) u := by
  have h1 : HasDerivAt phase (2 * π * Complex.I / 3 * phase u) u := hasDerivAt_cexp_mul _ u
  have h2 : HasDerivAt phaseInv (-(2 * π * Complex.I / 3) * phaseInv u) u := hasDerivAt_cexp_mul _ u
  have hp : HasDerivAt (fun t => proj (f v) t i j) (projU (f v) u i j) u := by
    fin_cases i <;> fin_cases j
    · exact deriv_of (hasDerivAt_const u ((cos (f v) : ℂ) ^ 2)) (fun t => by simp [proj]) (by simp [projU])
    · exact deriv_of (h2.const_mul ((cos (f v) : ℂ) * sin (f v))) (fun t => by simp [proj]) (by simp [projU]; ring)
    · exact deriv_of (hasDerivAt_const u (0 : ℂ)) (fun t => by simp [proj]) (by simp [projU])
    · exact deriv_of (h1.const_mul ((cos (f v) : ℂ) * sin (f v))) (fun t => by simp [proj]) (by simp [projU]; ring)
    · exact deriv_of (hasDerivAt_const u ((sin (f v) : ℂ) ^ 2)) (fun t => by simp [proj]) (by simp [projU])
    · exact deriv_of (hasDerivAt_const u (0 : ℂ)) (fun t => by simp [proj]) (by simp [projU])
    · exact deriv_of (hasDerivAt_const u (0 : ℂ)) (fun t => by simp [proj]) (by simp [projU])
    · exact deriv_of (hasDerivAt_const u (0 : ℂ)) (fun t => by simp [proj]) (by simp [projU])
    · exact deriv_of (hasDerivAt_const u (0 : ℂ)) (fun t => by simp [proj]) (by simp [projU])
  rw [transport, logU, transport_step (proj_mul_self _ _) (turn_mul σ)]
  have h3 := (((hasDerivAt_const u ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)).sub hp).add
    (hp.const_mul (turn σ))).const_mul (phase σ)
  refine deriv_of h3 (fun t => ?_) ?_
  · simp only [transport, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
  · simp only [Matrix.smul_apply, smul_eq_mul]
    ring

/-- `∂_vU = U L_v`, entry by entry, at a point where the profile has derivative `d`. -/
theorem hasDerivAt_transport_v {f : ℝ → ℝ} {d v : ℝ} (hf : HasDerivAt f d v) (u σ : ℝ) (i j : Fin 3) :
    HasDerivAt (fun t => transport f u t σ i j) ((transport f u v σ * logV f d u v σ) i j) v := by
  have hc : HasDerivAt (fun t => (cos (f t) : ℂ)) ((-sin (f v) * d : ℝ) : ℂ) v := hf.cos.ofReal_comp
  have hs : HasDerivAt (fun t => (sin (f t) : ℂ)) ((cos (f v) * d : ℝ) : ℂ) v := hf.sin.ofReal_comp
  have hp : HasDerivAt (fun t => proj (f t) u i j) (((d : ℂ) • projV (f v) u) i j) v := by
    fin_cases i <;> fin_cases j
    · exact deriv_of (hc.pow 2) (fun t => by simp [proj]) (by simp [projV]; ring)
    · exact deriv_of ((hc.mul hs).mul_const (phaseInv u)) (fun t => by simp [proj]) (by simp [projV]; ring)
    · exact deriv_of (hasDerivAt_const v (0 : ℂ)) (fun t => by simp [proj]) (by simp [projV])
    · exact deriv_of ((hc.mul hs).mul_const (phase u)) (fun t => by simp [proj]) (by simp [projV]; ring)
    · exact deriv_of (hs.pow 2) (fun t => by simp [proj]) (by simp [projV]; ring)
    · exact deriv_of (hasDerivAt_const v (0 : ℂ)) (fun t => by simp [proj]) (by simp [projV])
    · exact deriv_of (hasDerivAt_const v (0 : ℂ)) (fun t => by simp [proj]) (by simp [projV])
    · exact deriv_of (hasDerivAt_const v (0 : ℂ)) (fun t => by simp [proj]) (by simp [projV])
    · exact deriv_of (hasDerivAt_const v (0 : ℂ)) (fun t => by simp [proj]) (by simp [projV])
  rw [transport, logV, transport_step (proj_mul_self _ _) (turn_mul σ)]
  have h3 := (((hasDerivAt_const v ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)).sub hp).add
    (hp.const_mul (turn σ))).const_mul (phase σ)
  refine deriv_of h3 (fun t => ?_) ?_
  · simp only [transport, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]
  · simp only [Matrix.smul_apply, smul_eq_mul]
    ring

/-- `Tr(Π[∂_uΠ, ∂_φΠ]) = −(4πi/3) cos φ sin φ` (the paper's eq. A.24). -/
theorem trace_proj (φ u : ℝ) :
    Matrix.trace (proj φ u * (projU φ u * projV φ u - projV φ u * projU φ u)) =
      -(4 * π * Complex.I / 3) * (cos φ * sin φ) := by
  have h1 := cs_sq φ
  have h2 := phase_mul u
  simp [Matrix.trace_fin_three, proj, projU, projV]
  grind

/-- **The Chern–Simons density** (the paper's eq. 2.37): `Tr(L_σ[L_u, L_v]) = (32π²/3) sin²(πσ) cos f sin f · f′`. -/
theorem trace_density (f : ℝ → ℝ) (d u v σ : ℝ) :
    Matrix.trace (logSigma f u v * (logU f u v σ * logV f d u v σ - logV f d u v σ * logU f u v σ)) =
      ((32 * π ^ 2 / 3 * sin (π * σ) ^ 2 * (cos (f v) * sin (f v) * d) : ℝ) : ℂ) := by
  have hP := proj_mul_self (f v) u
  have hX := projU_split (f v) u
  have hY := projV_split (f v) u
  have ht := trace_proj (f v) u
  have hw := turn_sin σ
  set P := proj (f v) u with hPd
  set X := projU (f v) u with hXd
  set Y := projV (f v) u with hYd
  have s1 := sandwich hP hX (turnInv σ)
  have s2 := sandwich hP hY (turnInv σ)
  have e1 : logU f u v σ * logV f d u v σ = ((turn σ - 1) ^ 2 * turnInv σ * d) • (X * Y) := by
    have : (1 - P + turnInv σ • P) * X * ((1 - P + turnInv σ • P) * ((d : ℂ) • Y)) =
        (turnInv σ * d) • (X * Y) := by
      rw [← mul_assoc, s1, smul_mul_smul_comm]
    rw [logU, logV, ← hPd, ← hXd, ← hYd, smul_mul_smul_comm, this, smul_smul]
    congr 1
    ring
  have e2 : logV f d u v σ * logU f u v σ = ((turn σ - 1) ^ 2 * turnInv σ * d) • (Y * X) := by
    have : (1 - P + turnInv σ • P) * ((d : ℂ) • Y) * ((1 - P + turnInv σ • P) * X) =
        (turnInv σ * d) • (Y * X) := by
      rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, s2, smul_mul_assoc, smul_smul, mul_comm (d : ℂ)]
    rw [logU, logV, ← hPd, ← hXd, ← hYd, smul_mul_smul_comm, this, smul_smul]
    congr 1
    ring
  have h0 : Matrix.trace (X * Y - Y * X) = 0 := by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  rw [e1, e2, ← smul_sub, logSigma, ← hPd, smul_mul_smul_comm, sub_mul, smul_mul_assoc, one_mul, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_smul, h0, ht, hw]
  simp only [smul_eq_mul]
  push_cast
  have hI := Complex.I_sq
  linear_combination (-(32 * (π : ℂ) ^ 2 / 3) * (Complex.sin (π * σ)) ^ 2 * (Complex.cos (f v) * Complex.sin (f v) * d)) * hI

theorem integral_sin_sq_pi : ∫ σ in (0 : ℝ)..1, sin (π * σ) ^ 2 = 1 / 2 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun σ => σ / 2 - sin (2 * π * σ) / (4 * π)) (sin (π * x) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun σ : ℝ => 2 * π * σ) (2 * π) x := by simpa using (hasDerivAt_id x).const_mul (2 * π)
    refine deriv_of (((hasDerivAt_id x).div_const 2).sub (h1.sin.div_const (4 * π))) (fun t => rfl) ?_
    rw [show 2 * π * x = 2 * (π * x) by ring, cos_two_mul, cos_sq']
    field_simp [pi_ne_zero]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

/-- **The period of the wall is `−1/3`** (the paper's eqs. 2.36, 2.38): for every `C¹` profile `f` that turns the line from
`e₀` at `v = 0` to `e₁` at `v = 1`, `−(1/8π²) ∫∫∫ Tr(L_σ[L_u, L_v]) = −1/3`. -/
theorem wall_period {f f' : ℝ → ℝ} (hf : ∀ v, HasDerivAt f (f' v) v) (hf' : Continuous f') (h0 : f 0 = 0)
    (h1 : f 1 = π / 2) :
    -(1 / (8 * (π : ℂ) ^ 2)) * ∫ σ in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
        Matrix.trace (logSigma f u v *
          (logU f u v σ * logV f (f' v) u v σ - logV f (f' v) u v σ * logU f u v σ)) = -1 / 3 := by
  have hcf : Continuous f := continuous_iff_continuousAt.2 fun v => (hf v).continuousAt
  have hv : ∫ v in (0 : ℝ)..1, cos (f v) * sin (f v) * f' v = 1 / 2 := by
    have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun v => sin (f v) ^ 2 / 2) (cos (f x) * sin (f x) * f' x) x := by
      intro x _
      refine deriv_of (((hf x).sin.pow 2).div_const 2) (fun t => rfl) ?_
      simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
      (Continuous.intervalIntegrable (by fun_prop) _ _), h0, h1]
    simp
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  simp only [trace_density, intervalIntegral.integral_const, sub_zero, one_smul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hv, integral_sin_sq_pi]
  push_cast
  field_simp
  norm_num

/-! ## 3. The fraction is the glue of E8 -/

/-- The sum of the first three doubled coordinates: its class modulo 3 is the class of the `A2` part. -/
def triple (y : Fin 8 → ℤ) : ℤ := y 0 + y 1 + y 2

/-- The `A2` part of a vector given in doubled coordinates: its first three coordinates minus their mean. -/
def a2Part (y : Fin 8 → ℤ) : Fin 3 → ℚ := ![(y 0 : ℚ) / 2 - triple y / 6, (y 1 : ℚ) / 2 - triple y / 6,
  (y 2 : ℚ) / 2 - triple y / 6]

/-- The inner product of two `E8` vectors given in doubled coordinates. -/
def e8Dot (x y : Fin 8 → ℤ) : ℚ := (∑ i, (x i : ℚ) * y i) / 4

theorem a2Part_dot (x y : Fin 8 → ℤ) :
    a2Part x ⬝ᵥ a2Part y = ((x 0 * y 0 + x 1 * y 1 + x 2 * y 2 : ℤ) : ℚ) / 4 - triple x * triple y / 12 := by
  simp only [a2Part, triple, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

theorem exists_half {x : Fin 8 → ℤ} (h : InE8Dbl x) (i : Fin 8) : ∃ a : ℤ, x i = x 0 + 2 * a :=
  ⟨(x i - x 0) / 2, by have := h.1 i; omega⟩

/-- **The `A2` parts of two `E8` vectors pair to `−t t′/3` modulo 1.** -/
theorem a2_pairing {x y : Fin 8 → ℤ} (hx : InE8Dbl x) (hy : InE8Dbl y) :
    ∃ k : ℤ, a2Part x ⬝ᵥ a2Part y = -(triple x * triple y : ℚ) / 3 + k := by
  obtain ⟨a, ha⟩ := exists_half hx 1
  obtain ⟨b, hb⟩ := exists_half hx 2
  obtain ⟨c, hc⟩ := exists_half hy 1
  obtain ⟨d, hd⟩ := exists_half hy 2
  refine ⟨3 * x 0 * y 0 + 2 * x 0 * (c + d) + 2 * y 0 * (a + b) + a * c + b * d + (a + b) * (c + d), ?_⟩
  rw [a2Part_dot, triple, triple, ha, hb, hc, hd]
  push_cast
  ring

/-- Two `E8` vectors have an integral inner product. -/
theorem e8Dot_int {x y : Fin 8 → ℤ} (hx : InE8Dbl x) (hy : InE8Dbl y) : ∃ k : ℤ, e8Dot x y = k := by
  choose a ha using exists_half hx
  choose b hb using exists_half hy
  have h1 := hx.2
  have h2 := hy.2
  simp only [Fin.sum_univ_eight] at h1 h2
  have e1 : ∃ m, a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 = 2 * m :=
    ⟨(a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7) / 2, by
      have := ha 0; have := ha 1; have := ha 2; have := ha 3; have := ha 4; have := ha 5; have := ha 6; have := ha 7
      omega⟩
  have e2 : ∃ m, b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 = 2 * m :=
    ⟨(b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7) / 2, by
      have := hb 0; have := hb 1; have := hb 2; have := hb 3; have := hb 4; have := hb 5; have := hb 6; have := hb 7
      omega⟩
  obtain ⟨m, hm⟩ := e1
  obtain ⟨l, hl⟩ := e2
  have hm' : ((a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 : ℤ) : ℚ) = 2 * m := by exact_mod_cast hm
  have hl' : ((b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6 + b 7 : ℤ) : ℚ) = 2 * l := by exact_mod_cast hl
  refine ⟨2 * x 0 * y 0 + x 0 * l + y 0 * m + (∑ i, a i * b i), ?_⟩
  have e : ∀ i, (x i : ℚ) * y i = (x 0 + 2 * a i) * (y 0 + 2 * b i) := by
    intro i
    rw [ha i, hb i]
    push_cast
    ring
  unfold e8Dot
  simp only [e, Fin.sum_univ_eight]
  push_cast at hm' hl' ⊢
  linear_combination ((y 0 : ℚ) / 2) * hm' + ((x 0 : ℚ) / 2) * hl'

/-- **The complementary parts pair to `+t t′/3` modulo 1**: the two fractions cancel, because `E8` is integral. -/
theorem complement_pairing {x y : Fin 8 → ℤ} (hx : InE8Dbl x) (hy : InE8Dbl y) :
    ∃ k : ℤ, e8Dot x y - a2Part x ⬝ᵥ a2Part y = (triple x * triple y : ℚ) / 3 + k := by
  obtain ⟨k, hk⟩ := a2_pairing hx hy
  obtain ⟨l, hl⟩ := e8Dot_int hx hy
  refine ⟨l - k, ?_⟩
  rw [hk, hl]
  push_cast
  ring

/-- The half-integral root `½(1, 1, −1, 1, 1, 1, 1, −1)`, in doubled coordinates. -/
def glueRoot : Fin 8 → ℤ := ![1, 1, -1, 1, 1, 1, 1, -1]

theorem glueRoot_mem : glueRoot ∈ e8RootsDbl := by
  unfold e8RootsDbl
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
  exact Or.inr ⟨by decide, by decide, by decide⟩

/-- **The `A2` part of the glue root is the paper's `Q = V_m = ⅓(1, 1, −2)`**, of norm `2/3`. -/
theorem a2Part_glueRoot : a2Part glueRoot = ![1 / 3, 1 / 3, -2 / 3] ∧ a2Part glueRoot ⬝ᵥ a2Part glueRoot = 2 / 3 := by
  have h : a2Part glueRoot = ![1 / 3, 1 / 3, -2 / 3] := by
    ext i
    fin_cases i <;> simp [a2Part, glueRoot, triple] <;> norm_num
  refine ⟨h, ?_⟩
  rw [h]
  simp [dotProduct, Fin.sum_univ_three]
  norm_num

/-- **The period of the wall is the norm of the `A2` part of an `E8` root, modulo 1**: `−1/3 = 2/3 − 1`. -/
theorem wall_period_eq_glue {f f' : ℝ → ℝ} (hf : ∀ v, HasDerivAt f (f' v) v) (hf' : Continuous f') (h0 : f 0 = 0)
    (h1 : f 1 = π / 2) :
    -(1 / (8 * (π : ℂ) ^ 2)) * ∫ σ in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
        Matrix.trace (logSigma f u v *
          (logU f u v σ * logV f (f' v) u v σ - logV f (f' v) u v σ * logU f u v σ)) =
      ((a2Part glueRoot ⬝ᵥ a2Part glueRoot : ℚ) : ℂ) - 1 := by
  rw [wall_period hf hf' h0 h1, a2Part_glueRoot.2]
  norm_num

/-! ## 4. The quantised flux -/

/-- The period `h` of the half cycle: `2h ≡ −1/3` and `3h ≡ 1/2` modulo 1 give `h ≡ −1/6`. -/
theorem small_cycle {h : ℝ} (h2 : ∃ m : ℤ, 2 * h = -1 / 3 + m) (h3 : ∃ m : ℤ, 3 * h = 1 / 2 + m) :
    ∃ m : ℤ, h = -1 / 6 + m := by
  obtain ⟨m, hm⟩ := h2
  obtain ⟨l, hl⟩ := h3
  refine ⟨l - m + 1, ?_⟩
  push_cast
  linarith

/-- **The allowed fluxes** (the paper's eqs. 2.39, 2.40): `(p − 8)/4 ≡ −1/3` and `(p − 8)/8 ≡ −1/6` modulo 1 exactly when
`p = 20/3 + 8m`. -/
theorem flux_iff (p : ℝ) :
    ((∃ m : ℤ, (-8 + p) / 4 = -1 / 3 + m) ∧ ∃ m : ℤ, (-8 + p) / 8 = -1 / 6 + m) ↔ ∃ m : ℤ, p = 20 / 3 + 8 * m := by
  constructor
  · rintro ⟨-, m, hm⟩
    exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩
    refine ⟨⟨2 * m, ?_⟩, m, ?_⟩
    · push_cast
      linarith
    · linarith

/-- The flux combination `p₁ − p₁′p₃′/c₀` that enters the volume potential (the paper's eq. 4.9). -/
def residual (p p' p₃ c₀ : ℚ) : ℚ := p - p' * p₃ / c₀

/-- At the paper's integers `p = 4`, `p′ = −4`, `c₀ = −8` the residual flux of `p₃′ = 20/3 + 8m` is `2/3 − 4m`. -/
theorem residual_flux (m : ℤ) : residual 4 (-4) (20 / 3 + 8 * m) (-8) = 2 / 3 - 4 * m := by
  unfold residual
  ring

/-- **The residual flux is smallest at `m = 0`, where it is the norm of the glue root's `A2` part.** -/
theorem residual_flux_min (m : ℤ) :
    a2Part glueRoot ⬝ᵥ a2Part glueRoot ≤ |residual 4 (-4) (20 / 3 + 8 * m) (-8)| ∧
      (|residual 4 (-4) (20 / 3 + 8 * m) (-8)| = a2Part glueRoot ⬝ᵥ a2Part glueRoot ↔ m = 0) := by
  rw [a2Part_glueRoot.2, residual_flux]
  rcases lt_trichotomy m 0 with h | rfl | h
  · have h1 : (m : ℚ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    rw [abs_of_pos (by linarith)]
    exact ⟨by linarith, ⟨fun e => by linarith, fun e => absurd e h.ne⟩⟩
  · norm_num [abs_of_pos]
  · have h1 : (1 : ℚ) ≤ m := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]
    exact ⟨by linarith, ⟨fun e => by linarith, fun e => absurd e h.ne'⟩⟩

end RH.WallFlux
