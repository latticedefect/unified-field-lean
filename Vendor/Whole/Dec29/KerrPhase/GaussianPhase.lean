import Vendor.Whole.Dec29.KerrPhase.KerrPhase
import Vendor.Whole.Dec29.JacobiThroat.ThroatN

/-!
# GaussianPhase: the rung's twist is the Gaussian throat at its touching rapidity, and its boost is the weight that left

Tom 2026-12-29: "you could prove those two joins it will work". The first join: the horizon's unit number `κ₋ + iΩ₋ = tanh y + i sech y`
(`RH.KerrPhase.foldKerr_kappa_tanh`, `foldKerr_omega_sech`, `y = ½ log(D − 1)`) and the rank-2 throat tower of the Gaussian integers
(`RH.JacobiThroat.throat_gaussian`, `b_m = m`, limit `sech u`) are read at the same rapidity.

* **`omega_gaussian_throat`**: run the rank-2 tower for the time `y`; what stays on the bottom level converges to `Ω₋`.
* `cR_two`: at rank 2 every coefficient of the coherent state is `1`; `norm_FR_two`: `|F_m(u)| = |tanh u|^m sech u`.
* `hasSum_FR_two`: the weights `|F_m(u)|²` sum to one; `hasSum_FR_two_succ`: the weight off the bottom level is `tanh² u`.
* **`rung_phase_gaussian_state`**: at the rung's touching rapidity the coherent state keeps amplitude `Ω₋` on the bottom level and has moved
  weight `κ₋²` off it. In units of the horizon, the twist is the amplitude that stayed and the boost squared is the weight that left.

**Triviality.** Both sides are `sech` and `tanh` of the same number; the content is that the horizon's phase and the tower's state are
these functions, each by its own theorem (`complex_surface_gravity` through `foldKerr_omega_sech`; `jacobi_throatR` through
`throat_gaussian`, and the coherent state `FR`). Why the hole's rapidity should be the tower's boost time is not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.KerrPhase

open scoped InnerProductSpace
open Filter Topology RH.JacobiThroat RH.KerrComplexTime

/-- **The rung's inner twist is the Gaussian throat at the touching rapidity**: the rank-2 tower run for `y = ½ log(D − 1)` keeps,
on the bottom level, a limit equal to `Ω₋`. -/
theorem omega_gaussian_throat {D : ℝ} (hD : 2 < D) :
    Tendsto (fun N => ⟪e 0, ((towerR 2).evolution N (Real.log (D - 1) / 2) : E →L[ℂ] E) (e 0)⟫_ℂ) atTop
      (𝓝 ((omm (D / 4) (Real.sqrt (D - 1) / 2) : ℝ) : ℂ)) := by
  rw [foldKerr_omega_sech hD]
  exact (throat_gaussian _).2

/-- At rank 2 the coherent state's coefficients are all `1`. -/
theorem cR_two (m : ℕ) : cR 2 m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cR, ih, bR_two, one_mul]
    push_cast
    exact div_self (by positivity)

/-- `|F_m(u)| = |tanh u|^m sech u` at rank 2. -/
theorem norm_FR_two (m : ℕ) (u : ℝ) : ‖FR 2 m u‖ = |Real.tanh u| ^ m * (Real.cosh u)⁻¹ := by
  have hc := Real.cosh_pos u
  unfold FR gR
  rw [cR_two, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_one, one_mul]
  rw [abs_mul, abs_pow, inv_pow, Real.sq_sqrt hc.le, abs_inv, abs_of_pos hc]

theorem tanh_sq_lt_one (u : ℝ) : Real.tanh u ^ 2 < 1 := by
  have h1 := Real.tanh_lt_one u
  have h2 := Real.neg_one_lt_tanh u
  nlinarith

theorem one_sub_tanh_sq (u : ℝ) : 1 - Real.tanh u ^ 2 = (Real.cosh u)⁻¹ ^ 2 := by
  have hc := (Real.cosh_pos u).ne'
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith

/-- The weights `|F_m(u)|²` sum to one. -/
theorem hasSum_FR_two (u : ℝ) : HasSum (fun m => ‖FR 2 m u‖ ^ 2) 1 := by
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg (Real.tanh u)) (tanh_sq_lt_one u)).mul_left ((Real.cosh u)⁻¹ ^ 2)
  have e : (Real.cosh u)⁻¹ ^ 2 * (1 - Real.tanh u ^ 2)⁻¹ = 1 := by
    rw [one_sub_tanh_sq]; exact mul_inv_cancel₀ (by have := Real.cosh_pos u; positivity)
  rw [e] at hg
  refine hg.congr_fun fun m => ?_
  rw [norm_FR_two, mul_pow, ← pow_mul, mul_comm m 2, pow_mul, sq_abs, mul_comm]

/-- **The weight off the bottom level is `tanh² u`.** -/
theorem hasSum_FR_two_succ (u : ℝ) : HasSum (fun m => ‖FR 2 (m + 1) u‖ ^ 2) (Real.tanh u ^ 2) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_FR_two u)
  have h0 : ‖FR 2 0 u‖ ^ 2 = 1 - Real.tanh u ^ 2 := by rw [norm_FR_two, pow_zero, one_mul, one_sub_tanh_sq]
  simp only [Finset.range_one, Finset.sum_singleton, h0, sub_sub_cancel] at h
  exact h

/-- **At the rung's touching rapidity the Gaussian coherent state carries the horizon's phase**: amplitude `Ω₋` stays on the bottom
level, and weight `κ₋²` has left it. -/
theorem rung_phase_gaussian_state {D : ℝ} (hD : 2 < D) :
    ‖FR 2 0 (Real.log (D - 1) / 2)‖ = omm (D / 4) (Real.sqrt (D - 1) / 2) ∧
      HasSum (fun m => ‖FR 2 (m + 1) (Real.log (D - 1) / 2)‖ ^ 2) (km (D / 4) (Real.sqrt (D - 1) / 2) ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [norm_FR_two, pow_zero, one_mul, foldKerr_omega_sech hD]
  · rw [foldKerr_kappa_tanh hD]
    exact hasSum_FR_two_succ _

end RH.KerrPhase
