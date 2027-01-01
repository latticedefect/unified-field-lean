import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 7 §7.3.1c: the calculus of the lepton potential

Thesis chapter 7 (September text); work list `dag/plans/2026-12-31_thesis_ch7_lean_todo.md`, items 124, 137, 138, 150.

**Speculative** as physics (the lepton masses); the calculus is exact, for any finite real spectrum `λ₁ … λ_H`, any
`b, δ, c` and any rung base `L = log φ` (here any real `L`).

The chapter's objects: `x(n) = e^{nL}` (`= φⁿ` at `L = log φ`), the resolvent `R(n) = Σ_a λ_a/(x − λ_a)`, the map
`F(n) = b + δ + c R(n)`, the potential `V(n) = ½(n − b − δ)² − (c/L) Σ_a log(1 − e^{−nL} λ_a)`.

## Why things are

* **`V′ = n − F`** (item 124, `potential_deriv`): `d/dn log(1 − e^{−nL}λ) = Lλ/(x − λ)`, so the log-determinant term
  differentiates to `−cR`. The iteration `n ↦ F(n)` is the unit gradient step `n ↦ n − V′(n)`.
* **`F_n = −cL x Σ λ/(x − λ)²`** (item 124, `F_deriv`), hence `V″ = 1 − F_n`.
* **The phase susceptibility** (item 137, `phase_deriv`): with `λ = 2√2 cos θ`, `∂_θ[λ/(x − λ)] = −2√2 x sin θ/(x − λ)²`,
  and the implicit-function step (`implicit_step`): from `n′ = F_n n′ + F_ρ` and `F_n ≠ 1`, `n′ = F_ρ/(1 − F_n)`.
* **The Ward tangent keeps the photon** (item 138, `ward_tangent_rows`): `Ṫ_ij = B_ij(Σ_k P_ik κ_ik − κ_ij)` with
  `P = B/(q + 1)` and row sums `q + 1` has zero row sums, for every curvature `κ`.
* **`ds/dn`** (item 150, `s_deriv`): with `2^s = (x + √(x² − 8))/2`, `ds/dn = (L/log 2)(1 − 8/x²)^{−1/2}` for `x² > 8`.
-/

namespace RH.ThesisCh7.Potential

open Real Finset

variable {H : ℕ} (lam : Fin H → ℝ) (b δ c L : ℝ)

/-- The rung `x(n) = e^{nL}`. -/
noncomputable def x (L n : ℝ) : ℝ := Real.exp (n * L)

/-- The resolvent `Σ λ/(x − λ)`. -/
noncomputable def R (n : ℝ) : ℝ := ∑ a, lam a / (x L n - lam a)

/-- The lepton map `F(n) = b + δ + c R(n)`. -/
noncomputable def F (n : ℝ) : ℝ := b + δ + c * R lam L n

/-- The potential `V(n) = ½(n − b − δ)² − (c/L) Σ log(1 − e^{−nL} λ)`. -/
noncomputable def V (n : ℝ) : ℝ :=
  (n - b - δ) ^ 2 / 2 - c / L * ∑ a, Real.log (1 - Real.exp (-(n * L)) * lam a)

theorem x_pos (n : ℝ) : 0 < x L n := Real.exp_pos _

/-- `d/dn log(1 − e^{−nL}λ) = Lλ/(x − λ)` where `1 − e^{−nL}λ > 0`. -/
theorem log_term_deriv (l n : ℝ) (h : 0 < 1 - Real.exp (-(n * L)) * l) :
    HasDerivAt (fun n => Real.log (1 - Real.exp (-(n * L)) * l)) (L * (l / (x L n - l))) n := by
  have he : HasDerivAt (fun n => Real.exp (-(n * L))) (Real.exp (-(n * L)) * (-L)) n := by
    have := ((hasDerivAt_id n).mul_const L).neg.exp
    simpa using this
  have hin : HasDerivAt (fun n => 1 - Real.exp (-(n * L)) * l) (-(Real.exp (-(n * L)) * (-L) * l)) n :=
    (he.mul_const l).const_sub 1
  have := hin.log h.ne'
  refine this.congr_deriv ?_
  have hx : x L n - l ≠ 0 := by
    have h2 : x L n - l = x L n * (1 - Real.exp (-(n * L)) * l) := by
      unfold x; rw [Real.exp_neg]; field_simp
    rw [h2]; exact (mul_pos (x_pos L n) h).ne'
  have hxe : Real.exp (-(n * L)) = 1 / x L n := by unfold x; rw [Real.exp_neg, one_div]
  rw [hxe]
  have hx0 : x L n ≠ 0 := (x_pos L n).ne'
  field_simp

/-- **`V′(n) = n − F(n)`** (item 124), on the domain where every `1 − e^{−nL}λ_a > 0` and `L ≠ 0`. -/
theorem potential_deriv (n : ℝ) (hL : L ≠ 0) (h : ∀ a, 0 < 1 - Real.exp (-(n * L)) * lam a) :
    HasDerivAt (V lam b δ c L) (n - F lam b δ c L n) n := by
  have hs : HasDerivAt (fun n => ∑ a, Real.log (1 - Real.exp (-(n * L)) * lam a))
      (∑ a, L * (lam a / (x L n - lam a))) n :=
    HasDerivAt.fun_sum fun a _ => log_term_deriv L (lam a) n (h a)
  have hq : HasDerivAt (fun n => (n - b - δ) ^ 2 / 2) (n - b - δ) n := by
    have := ((((hasDerivAt_id n).sub_const b).sub_const δ).pow 2).div_const 2
    exact this.congr_deriv (by simp only [id, Nat.cast_ofNat, mul_one]; ring)
  have := hq.sub (hs.const_mul (c / L))
  refine this.congr_deriv ?_
  unfold F R
  rw [← Finset.mul_sum]
  field_simp
  ring

/-- `d/dn [λ/(x − λ)] = −L x λ/(x − λ)²`. -/
theorem mode_deriv (l n : ℝ) (h : x L n - l ≠ 0) :
    HasDerivAt (fun n => l / (x L n - l)) (-(L * x L n) * l / (x L n - l) ^ 2) n := by
  have hx : HasDerivAt (fun n => x L n) (L * x L n) n := by
    have := ((hasDerivAt_id n).mul_const L).exp
    exact this.congr_deriv (by simp only [id, one_mul, x]; ring)
  have := (hasDerivAt_const n l).div (hx.sub_const l) h
  exact this.congr_deriv (by ring)

/-- **`F_n = −cL x Σ λ/(x − λ)²`** (item 124), so `V″ = 1 − F_n`. -/
theorem F_deriv (n : ℝ) (h : ∀ a, x L n - lam a ≠ 0) :
    HasDerivAt (F lam b δ c L) (-(c * L * x L n) * ∑ a, lam a / (x L n - lam a) ^ 2) n := by
  have hs : HasDerivAt (R lam L) (∑ a, -(L * x L n) * lam a / (x L n - lam a) ^ 2) n :=
    HasDerivAt.fun_sum fun a _ => mode_deriv L (lam a) n (h a)
  have := (hs.const_mul c).const_add (b + δ)
  refine this.congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- **The phase susceptibility of one mode** (item 137): `∂_θ [λ(θ)/(x − λ(θ))]` with `λ = 2√2 cos θ` is
`−2√2 x sin θ/(x − λ)²`. -/
theorem phase_deriv (xv θ : ℝ) (h : xv - 2 * √2 * Real.cos θ ≠ 0) :
    HasDerivAt (fun θ => 2 * √2 * Real.cos θ / (xv - 2 * √2 * Real.cos θ))
      (-(2 * √2 * xv * Real.sin θ) / (xv - 2 * √2 * Real.cos θ) ^ 2) θ := by
  have hc : HasDerivAt (fun θ => 2 * √2 * Real.cos θ) (2 * √2 * -Real.sin θ) θ :=
    (Real.hasDerivAt_cos θ).const_mul _
  have := hc.div (hc.const_sub xv) h
  exact this.congr_deriv (by ring)

/-- **The implicit-function step** (item 137): a differentiable root `n(ρ) = F(n(ρ), ρ)` has `n′ = F_n n′ + F_ρ`, hence
`n′ = F_ρ/(1 − F_n)` when `F_n ≠ 1`. -/
theorem implicit_step (n' Fn Fρ : ℝ) (h : n' = Fn * n' + Fρ) (h1 : Fn ≠ 1) : n' = Fρ / (1 - Fn) := by
  have : (1 - Fn) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  field_simp; linarith

/-- **The Ward-normalised tangent has zero row sums** (item 138): for `B` with row sums `q + 1 ≠ 0`, `P = B/(q + 1)`, and any
`κ`, `Σ_j B_ij(Σ_k P_ik κ_ik − κ_ij) = 0`; so the constant mode at `q + 1` is kept. -/
theorem ward_tangent_rows {n : ℕ} (B κ : Fin n → Fin n → ℝ) (q : ℝ) (hq : q + 1 ≠ 0)
    (hrow : ∀ i, ∑ j, B i j = q + 1) (i : Fin n) :
    ∑ j, B i j * (∑ k, B i k / (q + 1) * κ i k - κ i j) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow i]
  rw [Finset.mul_sum]
  have : ∀ k, (q + 1) * (B i k / (q + 1) * κ i k) = B i k * κ i k := fun k => by field_simp
  simp only [this, sub_self]

/-- **`ds/dn`** (item 150): with `s(n) = log₂((x + √(x² − 8))/2)`, `x = e^{nL}`, and `x² > 8`,
`ds/dn = (L/log 2)·x/√(x² − 8) = (L/log 2)(1 − 8/x²)^{−1/2}`. -/
theorem s_deriv (n : ℝ) (h : 8 < x L n ^ 2) :
    HasDerivAt (fun n => Real.logb 2 ((x L n + √(x L n ^ 2 - 8)) / 2))
      (L / Real.log 2 * (x L n / √(x L n ^ 2 - 8))) n := by
  have hx : HasDerivAt (fun n => x L n) (L * x L n) n := by
    have := ((hasDerivAt_id n).mul_const L).exp
    exact this.congr_deriv (by simp only [id, one_mul, x]; ring)
  have hpos : 0 < x L n ^ 2 - 8 := by linarith
  have hr : HasDerivAt (fun n => √(x L n ^ 2 - 8)) ((2 * x L n * (L * x L n)) / (2 * √(x L n ^ 2 - 8))) n := by
    have := ((hx.pow 2).sub_const 8).sqrt hpos.ne'
    exact this.congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)
  have hsq : 0 < √(x L n ^ 2 - 8) := Real.sqrt_pos.2 hpos
  have hin : 0 < (x L n + √(x L n ^ 2 - 8)) / 2 := by have := x_pos L n; positivity
  have := (((hx.add hr).div_const 2).log hin.ne').div_const (Real.log 2)
  refine this.congr_deriv ?_
  have hx0 : 0 < x L n := x_pos L n
  have hl : Real.log 2 ≠ 0 := by positivity
  simp only [Pi.add_apply]
  have hne : x L n + √(x L n ^ 2 - 8) ≠ 0 := by positivity
  field_simp
  ring

/-- The two forms agree: `x/√(x² − 8) = (1 − 8/x²)^{−1/2}` for `x > 0`, `x² > 8`. -/
theorem s_deriv_form (xv : ℝ) (hx : 0 < xv) (h : 8 < xv ^ 2) : xv / √(xv ^ 2 - 8) = (√(1 - 8 / xv ^ 2))⁻¹ := by
  have h1 : 1 - 8 / xv ^ 2 = (xv ^ 2 - 8) / xv ^ 2 := by field_simp
  rw [h1, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hx.le, inv_div]

end RH.ThesisCh7.Potential
