import Vendor.Whole.Dec25.HalphenFlow.ModularUniverse
import Vendor.Whole.Dec14.FreyStitch.FreyStitch

/-!
# Every closed universe is a Frey curve

Tom, 2026-12-25: "push it and keep chasing this".

The faces `p, q, r` of a closed universe differ by `A = q − r`, `B = p − q`, `A + B = p − r`: a triple of the form `A + B = C`. The tree attaches to
such a triple the Frey curve `y² = x(x − A)(x + B)` (`RH.FreyStitch.freyAB`).

* **`e4_eq_frey`**, `e6_eq_frey`, **`delta_eq_frey`**: the three quantities that Ramanujan's identities move along the Ricci flow are `4c₄`, `8c₆`
  and `64Δ` of that curve. So the unevenness of the universe is the `c₄` of its curve, and the universe has three different sides exactly when
  its curve is not singular (`frey_ne_zero_iff`).
* `legs_flow`: along the flow the triple keeps its form, `A' = −4p A`, `B' = −4r B`, `C' = −4q C`: the rate of each difference is the third face.
* **`theta_invariants`**: for the universe of the theta functions at the height `y`, `e₂ = E₂(iy)`, `e₄ = E₄(iy)`, and the triple is
  `H₄ + H₂ = H₃`, Jacobi's identity. **`theta_delta`**: `δ = Δ(iy)`, the modular discriminant, whose coefficients are Ramanujan's `τ(n)`.

**Triviality check.** The first three are identities of polynomials: the same expressions in `p, q, r` written twice, once from the flow and once
from the curve. What is not by construction is that the quantities of the flow, found in `Halphen.lean` from Ramanujan's identities, are the
invariants of a curve the tree had for another reason. `theta_delta` rests on the tree's `SPPort.Delta_eq_H₂_H₃_H₄`.

What is not here: a universe with rational faces moves off the rational numbers at once, so nothing here bears on `abc` or on Fermat; the curve
over `ℝ` is used only through its invariants.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalphenFlow

open SPPort RH.FreyStitch
open scoped Real

/-- **The unevenness is `4c₄` of the Frey curve of the faces.** -/
theorem e4_eq_frey (p q r : ℝ) : e4 p q r = 4 * (freyAB (q - r) (p - q)).c₄ := by
  simp only [e4, freyAB, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem e6_eq_frey (p q r : ℝ) : e6 p q r = 8 * (freyAB (q - r) (p - q)).c₆ := by
  simp only [e6, freyAB, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

/-- **`δ` is `64Δ` of the Frey curve of the faces.** -/
theorem delta_eq_frey (p q r : ℝ) : delta p q r = 64 * (freyAB (q - r) (p - q)).Δ := by
  rw [freyAB_Δ, delta]
  ring

/-- **Three different sides, a curve without a singular point.** -/
theorem frey_ne_zero_iff (p q r : ℝ) : (freyAB (q - r) (p - q)).Δ ≠ 0 ↔ p ≠ q ∧ q ≠ r ∧ r ≠ p := by
  have h := delta_eq_zero_iff p q r
  rw [delta_eq_frey, mul_eq_zero, or_iff_right (by norm_num : (64 : ℝ) ≠ 0)] at h
  rw [Ne, h]
  push Not
  rfl

/-- **The triple along the flow**: `A = q − r`, `B = p − q`, `C = p − r` move at the rates `−4p`, `−4r`, `−4q`. -/
theorem legs_flow {p q r : ℝ → ℝ} {t : ℝ} (h : Halphen p q r t) :
    HasDerivAt (fun s => q s - r s) (-4 * p t * (q t - r t)) t ∧ HasDerivAt (fun s => p s - q s) (-4 * r t * (p t - q t)) t ∧
      HasDerivAt (fun s => p s - r s) (-4 * q t * (p t - r t)) t := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨(h2.fun_sub h3).congr_deriv (by ring), (h1.fun_sub h2).congr_deriv (by ring), (h1.fun_sub h3).congr_deriv (by ring)⟩

/-- **The universe of the theta functions carries `E₂` and `E₄` themselves**, and its triple is Jacobi's identity `H₄ + H₂ = H₃`. -/
theorem theta_invariants {u : ℝ} (hu : u < 0) :
    e2 (th0 u) (th1 u) (th2 u) = ax E₂ (-u / (2 * π)) ∧ e4 (th0 u) (th1 u) (th2 u) = ax E₄.toFun (-u / (2 * π)) ∧
      th1 u - th2 u = ax H₄ (-u / (2 * π)) / 8 ∧ th0 u - th1 u = ax H₂ (-u / (2 * π)) / 8 ∧
        th0 u - th2 u = ax H₃ (-u / (2 * π)) / 8 := by
  have hy : 0 < -u / (2 * π) := div_pos (neg_pos.2 hu) (by have := Real.pi_pos; positivity)
  have rh2 := real_eq H₂_imag_axis_real hy
  have rh4 := real_eq H₄_imag_axis_real hy
  have hE : ax E₄.toFun (-u / (2 * π)) = ax H₂ (-u / (2 * π)) ^ 2 + ax H₂ (-u / (2 * π)) * ax H₄ (-u / (2 * π)) +
      ax H₄ (-u / (2 * π)) ^ 2 := by
    have h4 := congrFun SPPort.SpherePacking.ModularForms.E₄_eq_thetaE4 (iy _ hy)
    simp only [SPPort.SpherePacking.ModularForms.thetaE4, Pi.mul_apply, Pi.add_apply, Pi.pow_apply] at h4
    rw [rh2, rh4] at h4
    rw [ax_eq E₄.toFun hy]
    have h5 : E₄.toFun (iy _ hy) = ((ax H₂ (-u / (2 * π)) ^ 2 + ax H₂ (-u / (2 * π)) * ax H₄ (-u / (2 * π)) +
      ax H₄ (-u / (2 * π)) ^ 2 : ℝ) : ℂ) := by push_cast; exact h4
    rw [h5, Complex.ofReal_re]
  have hJ : ax H₃ (-u / (2 * π)) = ax H₂ (-u / (2 * π)) + ax H₄ (-u / (2 * π)) := by
    rw [ax_eq _ hy, ax_eq _ hy, ax_eq _ hy, ← Complex.add_re]
    exact congrArg Complex.re (congrFun jacobi_identity (iy _ hy)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold e2 th0 th1 th2; ring
  · rw [hE]; unfold e4 th0 th1 th2; ring
  · unfold th1 th2; ring
  · unfold th0 th1; ring
  · rw [hJ]; unfold th0 th2; ring

/-- **`δ` of the universe of the theta functions is Ramanujan's `Δ`**, the modular discriminant at `iy`. -/
theorem theta_delta {u : ℝ} (hu : u < 0) : delta (th0 u) (th1 u) (th2 u) = ax Delta (-u / (2 * π)) := by
  have hy : 0 < -u / (2 * π) := div_pos (neg_pos.2 hu) (by have := Real.pi_pos; positivity)
  obtain ⟨-, -, h1, h2, h3⟩ := theta_invariants hu
  have h3' : th2 u - th0 u = -(ax H₃ (-u / (2 * π)) / 8) := by linarith
  have rh2 := real_eq H₂_imag_axis_real hy
  have rh4 := real_eq H₄_imag_axis_real hy
  have rh3 : H₃ (iy _ hy) = (ax H₃ (-u / (2 * π)) : ℂ) := by
    have e : H₃ (iy _ hy) = ((ax H₂ (-u / (2 * π)) + ax H₄ (-u / (2 * π)) : ℝ) : ℂ) := by
      rw [← congrFun jacobi_identity (iy _ hy), Pi.add_apply, rh2, rh4]
      push_cast
      rfl
    rw [ax_eq H₃ hy, e, Complex.ofReal_re]
  have hD : Delta (iy _ hy) = (((ax H₂ (-u / (2 * π)) * ax H₃ (-u / (2 * π)) * ax H₄ (-u / (2 * π))) ^ 2 / 256 : ℝ) : ℂ) := by
    rw [Delta_eq_H₂_H₃_H₄, rh2, rh3, rh4]
    push_cast
    ring
  rw [ax_eq _ hy, hD, Complex.ofReal_re]
  unfold delta
  rw [h2, h1, h3']
  ring

end RH.HalphenFlow

#print axioms RH.HalphenFlow.e4_eq_frey
#print axioms RH.HalphenFlow.e6_eq_frey
#print axioms RH.HalphenFlow.delta_eq_frey
#print axioms RH.HalphenFlow.frey_ne_zero_iff
#print axioms RH.HalphenFlow.legs_flow
#print axioms RH.HalphenFlow.theta_invariants
#print axioms RH.HalphenFlow.theta_delta
