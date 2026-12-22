import Mathlib

/-!
# The reference potential of De Luca–Silverstein–Torroba

The potential of arXiv:2612.30255 for the eleven stabilised mean fields, eqs. 4.6, 4.7, 4.15, 4.16 with the winding vectors
of eq. 2.43, at the paper's twist and fluxes, in units `ℓ₁₁ = 1`. The fields are `p : Fin 11 → ℝ`, in the order
`X, Y, U, V, F, W, Z, d_x, d_y, d_w, b`. The Casimir term is the full sum over the half-integral lattice `(ℤ + ½)⁵`.

* `potential` is `V_ref/M₄⁴ = κ² 𝓔_ref/Vol₇`; the reference volume of the paper cancels.
* `casimir_const`: the paper's constant `256κ²Γ(11/2)/(2π^{11/2})` is `60480 q`, with `q = (2π)³` the unit of flux.
* `casimir_zeta`: with lengths over `2π` the constant is `945/π⁶ = 1/ζ(6)`.
* `potential_eq`: with lengths over `2π` the potential is `4/π` times a bracket whose only irrational constant is `945/π⁶`,
  over the product of the lengths.

Why it is here: it is the function whose positive minimum `RH.ReferenceWell.exists_deSitter_minimum` certifies; its radial
dependence is on the Hecke quadratic of `RH.DeSitterWell`.
-/

set_option autoImplicit false

namespace RH.ReferenceWell

open Real

/-- One unit of five-brane flux, `q = (2π)³`. -/
noncomputable def fluxUnit : ℝ := (2 * π) ^ 3

/-- The gravitational coupling, `κ² = (2π)⁸/2`. -/
noncomputable def kappaSq : ℝ := (2 * π) ^ 8 / 2

/-- The squared length of the winding `j ∈ (ℤ + ½)⁵`, in the order `u, v, t, s, z` (eq. 2.43). -/
noncomputable def windSq (U V F W Z d : ℝ) (j : ℤ × ℤ × ℤ × ℤ × ℤ) : ℝ :=
  (U * (j.1 + 1 / 2)) ^ 2 + (V * (j.2.1 + 1 / 2)) ^ 2 +
    (F * ((j.2.2.1 + 1 / 2) - 5 / 6 * (j.2.2.2.1 + 1 / 2)) + d * W * (j.2.2.2.1 + 1 / 2)) ^ 2 +
    (W * (j.2.2.2.1 + 1 / 2)) ^ 2 + (Z * (j.2.2.2.2 + 1 / 2)) ^ 2

/-- The winding sum `∑ |b_j|⁻¹¹`. -/
noncomputable def windSum (U V F W Z d : ℝ) : ℝ := ∑' j, ((√(windSq U V F W Z d j)) ^ 11)⁻¹

/-- The Casimir energy density `D` (eq. 4.16). -/
noncomputable def casimirD (U V F W Z d : ℝ) : ℝ :=
  256 * kappaSq * Gamma (11 / 2) / (2 * π ^ (11 / 2 : ℝ)) * windSum U V F W Z d

/-- The reference energy (eq. 4.15), with `n₁ = n₂ = 2/3` and `g_eff = 79966`. -/
noncomputable def refEnergy (p : Fin 11 → ℝ) : ℝ :=
  let a := 4 * p 4 / (p 0 * p 1)
  let l := 8 * fluxUnit / (p 2 * p 3 * p 4 * p 6)
  1 / 4 * (a - l) ^ 2 + 1 / 4 * l ^ 2 * (p 7 ^ 2 + p 8 ^ 2 + p 9 ^ 2)
    + 1 / 4 * (fluxUnit * (2 / 3) / (p 0 * p 3 * p 5 * p 6) - l * p 9 * p 7) ^ 2
    + 1 / 4 * (fluxUnit * (2 / 3) / (p 1 * p 2 * p 5 * p 6) + l * p 9 * p 8) ^ 2
    + 1 / 4 * (fluxUnit * (79966 + 16 * p 10 ^ 2) / (p 0 * p 1 * p 4 * p 6) - l * p 7 * p 8) ^ 2
    + 2 * fluxUnit / p 6 * (1 / (3 * (p 0 * p 2) ^ 2) + 16 * p 10 ^ 2 / (p 0 * p 1) ^ 2)
    - casimirD (p 2) (p 3) (p 4) (p 5) (p 6) (p 9)

/-- The volume of the internal space (eq. 2.22). -/
noncomputable def volume7 (p : Fin 11 → ℝ) : ℝ := p 0 * p 1 * p 2 * p 3 * p 4 * p 5 * p 6 / 16

/-- The reference potential in Planck units, `V_ref/M₄⁴` (eqs. 4.6, 4.7). -/
noncomputable def potential (p : Fin 11 → ℝ) : ℝ := kappaSq * refEnergy p / volume7 p

/-! ## The constant -/

theorem gamma_eleven_half : Gamma (11 / 2) = 945 / 32 * √π := by
  have h := Real.Gamma_nat_add_half 5
  rw [show ((5 : ℕ) : ℝ) + 1 / 2 = 11 / 2 by norm_num] at h
  have h9 : ((2 * 5 - 1 : ℕ).doubleFactorial : ℝ) = 945 := by
    have : (2 * 5 - 1 : ℕ).doubleFactorial = 945 := by decide
    exact_mod_cast this
  rw [h, h9]
  ring

theorem pi_rpow_eleven_half : π ^ (11 / 2 : ℝ) = π ^ 5 * √π := by
  rw [show (11 / 2 : ℝ) = (5 : ℕ) + 1 / 2 by norm_num, rpow_add pi_pos, rpow_natCast, sqrt_eq_rpow]

/-- **The paper's Casimir constant is `60480` units of flux.** -/
theorem casimir_const : 256 * kappaSq * Gamma (11 / 2) / (2 * π ^ (11 / 2 : ℝ)) = 60480 * fluxUnit := by
  have hs : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  rw [gamma_eleven_half, pi_rpow_eleven_half, kappaSq, fluxUnit]
  field_simp
  ring

theorem zeta_six : riemannZeta 6 = π ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have hb : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]
    have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
    have c2 : Nat.choose 6 2 = 15 := by decide
    have c4 : Nat.choose 6 4 = 15 := by decide
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, h5, c2, c4]
  rw [show (2 * ((3 : ℕ) : ℂ)) = 6 by norm_num] at h
  rw [h]
  norm_num [hb, Nat.factorial]
  ring

/-- **`60480/(2π)⁶ = 1/ζ(6)`**: the Casimir constant of `potential_eq`, where lengths are divided by `2π`. -/
theorem casimir_zeta : ((60480 / (2 * π) ^ 6 : ℝ) : ℂ) = (riemannZeta 6)⁻¹ := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [zeta_six]
  push_cast
  field_simp
  norm_num

/-! ## Lengths over `2π` -/

theorem windSq_scale (c U V F W Z d : ℝ) (j : ℤ × ℤ × ℤ × ℤ × ℤ) :
    windSq (c * U) (c * V) (c * F) (c * W) (c * Z) d j = c ^ 2 * windSq U V F W Z d j := by
  unfold windSq
  ring

theorem windSum_scale {c : ℝ} (hc : 0 < c) (U V F W Z d : ℝ) :
    windSum (c * U) (c * V) (c * F) (c * W) (c * Z) d = (c ^ 11)⁻¹ * windSum U V F W Z d := by
  unfold windSum
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [windSq_scale, sqrt_mul (by positivity), sqrt_sq hc.le, mul_pow, mul_inv]

/-- The bracket of the potential in units where lengths are divided by `2π`. -/
noncomputable def bracket (x y u v f w z dx dy dw b : ℝ) : ℝ :=
  1 / 4 * (4 * f / (x * y) - 8 / (u * v * f * z)) ^ 2
    + 1 / 4 * (8 / (u * v * f * z)) ^ 2 * (dx ^ 2 + dy ^ 2 + dw ^ 2)
    + 1 / 4 * (2 / 3 / (x * v * w * z) - 8 / (u * v * f * z) * dw * dx) ^ 2
    + 1 / 4 * (2 / 3 / (y * u * w * z) + 8 / (u * v * f * z) * dw * dy) ^ 2
    + 1 / 4 * ((79966 + 16 * b ^ 2) / (x * y * f * z) - 8 / (u * v * f * z) * dx * dy) ^ 2
    + 2 / z * (1 / (3 * (x * u) ^ 2) + 16 * b ^ 2 / (x * y) ^ 2)
    - 945 / π ^ 6 * windSum u v f w z dw

/-- **The potential with lengths over `2π`.** -/
theorem potential_eq {x y u v f w z : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v) (hf : 0 < f) (hw : 0 < w)
    (hz : 0 < z) (dx dy dw b : ℝ) :
    potential ![2 * π * x, 2 * π * y, 2 * π * u, 2 * π * v, 2 * π * f, 2 * π * w, 2 * π * z, dx, dy, dw, b] =
      4 / π * (bracket x y u v f w z dx dy dw b / (x * y * u * v * f * w * z)) := by
  have hp := pi_pos
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have hE : refEnergy ![2 * π * x, 2 * π * y, 2 * π * u, 2 * π * v, 2 * π * f, 2 * π * w, 2 * π * z, dx, dy, dw, b] =
      ((2 * π) ^ 2)⁻¹ * bracket x y u v f w z dx dy dw b := by
    simp only [refEnergy, casimirD, casimir_const]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [windSum_scale h2]
    unfold bracket fluxUnit
    generalize windSum u v f w z dw = S
    field_simp
    ring
  rw [potential, hE, volume7, kappaSq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

end RH.ReferenceWell
