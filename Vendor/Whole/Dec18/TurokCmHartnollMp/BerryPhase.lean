import Vendor.Whole.Dec18.TurokCmHartnollMp.RungSeries

/-!
# The Berry phase: the Satake parameter is a spin-½ Berry holonomy

**The model.** A spin-½ state aligned with a field whose direction runs once around a cone of polar angle `β` is
`ψ₊(φ) = (cos(β/2), e^{iφ} sin(β/2))`; the anti-aligned state is `ψ₋(φ) = (sin(β/2), −e^{iφ} cos(β/2))`. The Berry
connection `A = i⟨ψ, ∂_φ ψ⟩` is constant along the loop (`berryConn_plus`, `berryConn_minus`):
* the aligned state has `A₊ = −sin²(β/2)`;
* the anti-aligned state has `A₋ = −cos²(β/2)`.

So the Berry phases over one turn are `γ₊ = −2π sin²(β/2) = −Ω/2` and `γ₋ = −2π cos²(β/2)`, with `Ω = 2π(1 − cos β)` the
solid angle (`berry_plus`, `berry_minus`). They are opposite up to a full turn: `e^{iγ₋} = e^{−iγ₊}` (`berry_opposite`).
The half spin aligned with the field or against it takes the phase `∓Ω/2`: the half is the spin, and the sign is the
alignment.

**The Satake parameter is the holonomy** (`satake_is_berry`). For every `θ ∈ (0, π)` there is a cone with
`π(1 − cos β) = θ`. Its spin-½ holonomy `diag(e^{−iθ}, e^{iθ})` has trace `2cos θ`, so a tempered Hecke eigenvalue
`a = 2√q cos θ` is `√q` times the trace of a Berry holonomy. The local factor is its characteristic polynomial,
`(1 − √q e^{iθ}X)(1 − √q e^{−iθ}X)` (`RH.Glue.split_cos`).

**The Hecke tower is the spin tower** (`heckeTower`, `heckeTower_sin`). The Hecke recursion at `p`,
`c_{n+2} = 2cos θ·c_{n+1} − c_n` from `c₁ = 2cos θ` (Hartnoll–Yang eq. 11–12), gives `cₙ = sin((n + 1)θ)/sin θ` (their
eq. 13). By Weyl's character formula this is the spin-`n/2` trace of the holonomy, the Wilson loop in spin `n/2`.
-/

set_option autoImplicit false

namespace RH.BerryPhase

open Complex Real

/-! ## 1. Spin ½ around a cone -/

/-- The aligned spin-½ state at azimuth `φ` on the cone of polar angle `β`. -/
noncomputable def psiPlus (β φ : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos (β / 2) : ℂ), exp (φ * I) * (Real.sin (β / 2) : ℂ)]

/-- The anti-aligned state. -/
noncomputable def psiMinus (β φ : ℝ) : Fin 2 → ℂ :=
  ![(Real.sin (β / 2) : ℂ), -(exp (φ * I) * (Real.cos (β / 2) : ℂ))]

/-- `∂_φ` of a state, componentwise. -/
noncomputable def dPhi (ψ : ℝ → Fin 2 → ℂ) (φ : ℝ) : Fin 2 → ℂ := fun i => deriv (fun t => ψ t i) φ

/-- The Berry connection `i⟨ψ, ∂_φ ψ⟩` (inner product conjugate-linear in the first slot). -/
noncomputable def berryConn (ψ : ℝ → Fin 2 → ℂ) (φ : ℝ) : ℂ :=
  I * ∑ i, (starRingEnd ℂ) (ψ φ i) * dPhi ψ φ i

theorem hasDerivAt_exp_mul_I (φ : ℝ) : HasDerivAt (fun t : ℝ => exp (t * I)) (I * exp (φ * I)) φ := by
  have h := ((hasDerivAt_id (φ : ℂ)).mul_const I).cexp
  have h2 := h.comp_ofReal
  simpa [mul_comm] using h2

theorem norm_exp_mul_I_sq (φ : ℝ) : (starRingEnd ℂ) (exp (φ * I)) * exp (φ * I) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  ring_nf
  exact Complex.exp_zero

/-- **The aligned state's connection is `−sin²(β/2)`.** -/
theorem berryConn_plus (β φ : ℝ) : berryConn (psiPlus β) φ = -((Real.sin (β / 2) : ℂ) ^ 2) := by
  have d0 : dPhi (psiPlus β) φ 0 = 0 := by
    simp [dPhi, psiPlus]
  have d1 : dPhi (psiPlus β) φ 1 = I * exp (φ * I) * (Real.sin (β / 2) : ℂ) := by
    simp only [dPhi, psiPlus, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((hasDerivAt_exp_mul_I φ).mul_const _).deriv
  simp only [berryConn, Fin.sum_univ_two, d0, d1, mul_zero, zero_add]
  simp only [psiPlus, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, Complex.conj_ofReal]
  have h := norm_exp_mul_I_sq φ
  linear_combination (I * I * (Real.sin (β / 2) : ℂ) ^ 2) * h + (Real.sin (β / 2) : ℂ) ^ 2 * Complex.I_sq

/-- **The anti-aligned state's connection is `−cos²(β/2)`.** -/
theorem berryConn_minus (β φ : ℝ) : berryConn (psiMinus β) φ = -((Real.cos (β / 2) : ℂ) ^ 2) := by
  have d0 : dPhi (psiMinus β) φ 0 = 0 := by
    simp [dPhi, psiMinus]
  have d1 : dPhi (psiMinus β) φ 1 = -(I * exp (φ * I) * (Real.cos (β / 2) : ℂ)) := by
    simp only [dPhi, psiMinus, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((hasDerivAt_exp_mul_I φ).mul_const _).neg.deriv
  simp only [berryConn, Fin.sum_univ_two, d0, d1, mul_zero, zero_add]
  simp only [psiMinus, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_neg, Complex.conj_ofReal]
  have h := norm_exp_mul_I_sq φ
  linear_combination (I * I * (Real.cos (β / 2) : ℂ) ^ 2) * h + (Real.cos (β / 2) : ℂ) ^ 2 * Complex.I_sq

/-- **The aligned Berry phase over one turn is minus half the solid angle**: `∫₀^{2π} A₊ = −π(1 − cos β)`. -/
theorem berry_plus (β : ℝ) :
    ∫ φ in (0 : ℝ)..2 * π, berryConn (psiPlus β) φ = -((π * (1 - Real.cos β) : ℝ) : ℂ) := by
  have h : Real.sin (β / 2) ^ 2 = (1 - Real.cos β) / 2 := by
    have h1 := Real.cos_sq (β / 2)
    have h2 := Real.sin_sq_add_cos_sq (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h1
    linarith
  simp only [berryConn_plus, intervalIntegral.integral_const, sub_zero]
  rw [← Complex.ofReal_pow, h, Complex.real_smul]
  push_cast
  ring

/-- **The anti-aligned Berry phase over one turn**: `∫₀^{2π} A₋ = −π(1 + cos β)`. -/
theorem berry_minus (β : ℝ) :
    ∫ φ in (0 : ℝ)..2 * π, berryConn (psiMinus β) φ = -((π * (1 + Real.cos β) : ℝ) : ℂ) := by
  have h : Real.cos (β / 2) ^ 2 = (1 + Real.cos β) / 2 := by
    have h1 := Real.cos_sq (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h1
    linarith
  simp only [berryConn_minus, intervalIntegral.integral_const, sub_zero]
  rw [← Complex.ofReal_pow, h, Complex.real_smul]
  push_cast
  ring

/-- **Aligned and anti-aligned take opposite phases**: `γ₊ + γ₋ = −2π`, so `e^{iγ₋} = e^{−iγ₊}`. -/
theorem berry_opposite (β : ℝ) :
    exp (I * ∫ φ in (0 : ℝ)..2 * π, berryConn (psiMinus β) φ) =
      exp (-(I * ∫ φ in (0 : ℝ)..2 * π, berryConn (psiPlus β) φ)) := by
  rw [berry_plus, berry_minus]
  have h : I * -(((π * (1 + Real.cos β)) : ℝ) : ℂ) = -(I * -(((π * (1 - Real.cos β)) : ℝ) : ℂ)) + ((-2 * π : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, Complex.exp_add]
  have h2 : exp (((-2 * π : ℝ) : ℂ) * I) = 1 := by
    rw [show ((-2 * π : ℝ) : ℂ) * I = ((-1 : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-1)
  rw [h2, mul_one]

/-! ## 2. The Satake parameter is the Berry holonomy -/

/-- **Every Satake angle is a Berry phase**: for `θ ∈ (0, π)` there is a cone with `π(1 − cos β) = θ`; its aligned
holonomy is `e^{−iθ}`, its anti-aligned holonomy `e^{iθ}`, and their sum is `2cos θ`. -/
theorem satake_is_berry {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    ∃ β : ℝ, π * (1 - Real.cos β) = θ ∧
      exp (I * ∫ φ in (0 : ℝ)..2 * π, berryConn (psiPlus β) φ) = exp (-(θ * I)) ∧
      exp (I * ∫ φ in (0 : ℝ)..2 * π, berryConn (psiMinus β) φ) = exp (θ * I) ∧
      exp (-(θ * I)) + exp (θ * I) = ((2 * Real.cos θ : ℝ) : ℂ) := by
  have hc : -1 ≤ 1 - θ / π ∧ 1 - θ / π ≤ 1 := by
    have hp := Real.pi_pos
    constructor
    · have : θ / π < 1 := (div_lt_one hp).2 hπ
      linarith
    · have : 0 < θ / π := div_pos h0 hp
      linarith
  refine ⟨Real.arccos (1 - θ / π), ?_, ?_, ?_, ?_⟩
  · rw [Real.cos_arccos hc.1 hc.2]
    field_simp
    ring
  · rw [berry_plus, Real.cos_arccos hc.1 hc.2]
    congr 1
    push_cast
    field_simp
    ring
  · rw [berry_opposite, berry_plus, Real.cos_arccos hc.1 hc.2]
    congr 1
    push_cast
    field_simp
    ring
  · rw [show -((θ : ℂ) * I) = (-(θ : ℂ)) * I by ring, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    push_cast
    ring

/-! ## 3. The Hecke tower is the spin tower -/

/-- **The normalised Hecke tower at `p`** (Hartnoll–Yang eq. 11–12): `c₀ = 1`, `c₁ = 2cos θ`,
`c_{n+2} = 2cos θ·c_{n+1} − c_n`. By Weyl's character formula it is the spin-`n/2` trace of the holonomy
`diag(e^{iθ}, e^{−iθ})`. -/
noncomputable def heckeTower (θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * Real.cos θ
  | (n + 2) => 2 * Real.cos θ * heckeTower θ (n + 1) - heckeTower θ n

/-- **The tower is `sin((n + 1)θ)/sin θ`** (Hartnoll–Yang eq. 13): `cₙ·sin θ = sin((n + 1)θ)`. -/
theorem heckeTower_sin (θ : ℝ) : ∀ n : ℕ, heckeTower θ n * Real.sin θ = Real.sin ((n + 1) * θ)
  | 0 => by simp [heckeTower]
  | 1 => by
    simp only [heckeTower, Nat.cast_one]
    rw [show ((1 : ℝ) + 1) * θ = 2 * θ by ring, Real.sin_two_mul]
    ring
  | (n + 2) => by
    have h1 := heckeTower_sin θ (n + 1)
    have h0 := heckeTower_sin θ n
    rw [heckeTower, sub_mul, mul_assoc, h1, h0]
    have ha := Real.sin_add (((n : ℝ) + 2) * θ) θ
    have hb := Real.sin_sub (((n : ℝ) + 2) * θ) θ
    rw [show ((n : ℝ) + 2) * θ - θ = ((n : ℝ) + 1) * θ by ring] at hb
    rw [show ((n : ℝ) + 2) * θ + θ = (((n + 2 : ℕ) : ℝ) + 1) * θ by push_cast; ring] at ha
    rw [show (((n + 1 : ℕ) : ℝ) + 1) * θ = ((n : ℝ) + 2) * θ by push_cast; ring]
    push_cast at ha ⊢
    linarith

/-! ## 4. The seam -/

/-- **The Berry phase.**
- Spin ½ around a cone: the aligned phase is `−π(1 − cos β) = −Ω/2`, the anti-aligned `−π(1 + cos β)`, opposite holonomies.
- Every Satake angle `θ ∈ (0, π)` is such a phase, and `2cos θ` is the holonomy's trace.
- The Hecke tower is `sin((n + 1)θ)/sin θ`, the spin-`n/2` trace. -/
theorem berry_phase :
    (∀ β : ℝ, ∫ φ in (0 : ℝ)..2 * π, berryConn (psiPlus β) φ = -((π * (1 - Real.cos β) : ℝ) : ℂ)) ∧
      (∀ β : ℝ, exp (I * ∫ φ in (0 : ℝ)..2 * π, berryConn (psiMinus β) φ) =
        exp (-(I * ∫ φ in (0 : ℝ)..2 * π, berryConn (psiPlus β) φ))) ∧
      (∀ {θ : ℝ}, 0 < θ → θ < π → ∃ β : ℝ, π * (1 - Real.cos β) = θ ∧
        exp (I * ∫ φ in (0 : ℝ)..2 * π, berryConn (psiPlus β) φ) = exp (-(θ * I)) ∧
        exp (I * ∫ φ in (0 : ℝ)..2 * π, berryConn (psiMinus β) φ) = exp (θ * I) ∧
        exp (-(θ * I)) + exp (θ * I) = ((2 * Real.cos θ : ℝ) : ℂ)) ∧
      (∀ (θ : ℝ) (n : ℕ), heckeTower θ n * Real.sin θ = Real.sin ((n + 1) * θ)) :=
  ⟨berry_plus, berry_opposite, fun h0 hπ => satake_is_berry h0 hπ, heckeTower_sin⟩

end RH.BerryPhase
