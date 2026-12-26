import Vendor.Whole.Dec25.HalphenFlow.Halphen
import Vendor.Whole.Dec25.HalphenFlow.ClosedUniverse
import Vendor.Whole.Dec14.LeechLattice.SP.ModularForms.ThetaDerivIdentities

/-!
# A closed universe made of modular forms

Tom, 2026-12-25: "and then chase this there is a lot here".

`Halphen.lean` turns the Ricci flow of the closed universe into Halphen's system. The tree proves the derivatives of the theta functions
`H₂ = θ₂⁴`, `H₃ = θ₃⁴`, `H₄ = θ₄⁴` (`SPPort.serre_D_two_H₂`, `serre_D_two_H₄`) and Ramanujan's identity for `E₂` (`SPPort.ramanujan_E₂`), in the
proof that the Leech lattice is the densest packing. Together:

* **`theta_halphen`**: on the imaginary axis `τ = iy`, in the time `u = −2πy`, the three functions
  `−(E₂ − 2H₂ − H₄)/24`, `−(E₂ + H₂ − H₄)/24`, `−(E₂ + H₂ + 2H₄)/24` solve Halphen's system.
* `uni`: the same solution moved by the Möbius map `T ↦ u₀ − m/T` of the time, for `u₀ < 0`, `m > 0`.
* **`modular_universe`**: for all large `T` its three functions are positive, so they are the faces of a closed universe, and the tree's metric
  of that universe solves the Ricci flow `∂_T g = −2v Ric(g)` at the speed `v = e^{2Σb}`, the square of its volume.
* `uni_uneven`: its three sides are never equal in pairs. **`uni_shape`**: its shape `(p − q)/(p − r)` is `H₂/H₃` at the point
  `i(m/T − u₀)/2π`: the modular function `λ`, the parameter of the curve `y² = x(x − 1)(x − λ)`.

As `T → ∞` the point `τ` tends to `−iu₀/2π`, a point inside the half-plane, while the universe shrinks to nothing: the end of the universe is
an ordinary point of the modular table.

**Triviality check.** That theta functions solve Halphen's system is classical (Halphen 1881). The content used is in the tree's theta
derivatives. The positivity is of the added round universe `1/(2T)`, which wins for large `T`.

What is not here: that every uneven universe is one of these up to the time and the order of the sides (true, by the uniqueness of the flow;
not proved); the flow in its own time, `∂_s g = −2 Ric`, for this family, which needs the inverse of `s(T) = ∫ v dT`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalphenFlow

open SPPort Filter Topology
open scoped Real

local notation "MDiff" => MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)

/-! ## 1. The derivatives on the imaginary axis -/

theorem D_H₂ (z : UpperHalfPlane) : D H₂ z = E₂ z * H₂ z / 6 + H₂ z * (H₂ z + 2 * H₄ z) / 6 := by
  have h := congrFun serre_D_two_H₂ z
  simp only [serre_D, Pi.smul_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul] at h
  linear_combination h

theorem D_H₄ (z : UpperHalfPlane) : D H₄ z = E₂ z * H₄ z / 6 - H₄ z * (2 * H₂ z + H₄ z) / 6 := by
  have h := congrFun serre_D_two_H₄ z
  simp only [serre_D, Pi.smul_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul] at h
  linear_combination h

theorem D_E₂ (z : UpperHalfPlane) : D E₂ z = (E₂ z ^ 2 - (H₂ z ^ 2 + H₂ z * H₄ z + H₄ z ^ 2)) / 12 := by
  have h := congrFun ramanujan_E₂ z
  have h4 := congrFun SPPort.SpherePacking.ModularForms.E₄_eq_thetaE4 z
  simp only [SPPort.SpherePacking.ModularForms.thetaE4, Pi.mul_apply, Pi.add_apply, Pi.pow_apply] at h4
  have h4' : E₄.toFun z = H₂ z ^ 2 + H₂ z * H₄ z + H₄ z ^ 2 := h4
  have h' : D E₂ z = (12 : ℂ)⁻¹ * (E₂ z * E₂ z - E₄.toFun z) := h
  rw [h', h4']
  ring

/-- The value on the axis at the height `y`. -/
def ax (F : UpperHalfPlane → ℂ) (y : ℝ) : ℝ := (F.resToImagAxis y).re

/-- The point `iy`. -/
def iy (y : ℝ) (hy : 0 < y) : UpperHalfPlane := ⟨Complex.I * y, by simp [hy]⟩

theorem ax_eq (F : UpperHalfPlane → ℂ) {y : ℝ} (hy : 0 < y) : ax F y = (F (iy y hy)).re := by
  simp [ax, ResToImagAxis, hy, iy]

theorem real_eq {F : UpperHalfPlane → ℂ} (hF : ResToImagAxis.Real F) {y : ℝ} (hy : 0 < y) : F (iy y hy) = (ax F y : ℂ) := by
  have h := hF y hy
  simp only [Function.resToImagAxis_eq_resToImagAxis, ResToImagAxis, hy, dif_pos] at h
  exact Complex.ext (by rw [ax_eq F hy]; rfl) (by simpa [iy] using h)

theorem ax_hasDerivAt {F : UpperHalfPlane → ℂ} (hF : MDiff F) {y d : ℝ} (hy : 0 < y) (hd : D F (iy y hy) = (d : ℂ)) :
    HasDerivAt (ax F) (-2 * π * d) y := by
  have h := hasDerivAt_re_resToImagAxis F hF y hy
  have e : (ResToImagAxis (D F) y).re = d := by
    have := ax_eq (D F) hy
    rw [hd, Complex.ofReal_re] at this
    exact this
  rw [e] at h
  exact h

/-! ## 2. The solution -/

def th0 (u : ℝ) : ℝ := -(ax E₂ (-u / (2 * π)) - 2 * ax H₂ (-u / (2 * π)) - ax H₄ (-u / (2 * π))) / 24
def th1 (u : ℝ) : ℝ := -(ax E₂ (-u / (2 * π)) + ax H₂ (-u / (2 * π)) - ax H₄ (-u / (2 * π))) / 24
def th2 (u : ℝ) : ℝ := -(ax E₂ (-u / (2 * π)) + ax H₂ (-u / (2 * π)) + 2 * ax H₄ (-u / (2 * π))) / 24

/-- **The theta functions solve Halphen's system.** -/
theorem theta_halphen {u : ℝ} (hu : u < 0) : Halphen th0 th1 th2 u := by
  have hpi := Real.pi_pos
  have hy : 0 < -u / (2 * π) := div_pos (neg_pos.2 hu) (by positivity)
  have hc : HasDerivAt (fun u : ℝ => -u / (2 * π)) (-1 / (2 * π)) u := (hasDerivAt_id' u).fun_neg.div_const _
  have r2 := real_eq E₂_imag_axis_real hy
  have rh2 := real_eq H₂_imag_axis_real hy
  have rh4 := real_eq H₄_imag_axis_real hy
  have dE : HasDerivAt (fun u => ax E₂ (-u / (2 * π))) ((ax E₂ (-u / (2 * π)) ^ 2 - (ax H₂ (-u / (2 * π)) ^ 2 +
      ax H₂ (-u / (2 * π)) * ax H₄ (-u / (2 * π)) + ax H₄ (-u / (2 * π)) ^ 2)) / 12) u := by
    refine ((ax_hasDerivAt (d := (ax E₂ (-u / (2 * π)) ^ 2 - (ax H₂ (-u / (2 * π)) ^ 2 + ax H₂ (-u / (2 * π)) * ax H₄ (-u / (2 * π)) + ax H₄ (-u / (2 * π)) ^ 2)) / 12) E₂_holo' hy
      (by rw [D_E₂, r2, rh2, rh4]; push_cast; rfl)).comp u hc).congr_deriv ?_
    field_simp
  have d2 : HasDerivAt (fun u => ax H₂ (-u / (2 * π))) (ax E₂ (-u / (2 * π)) * ax H₂ (-u / (2 * π)) / 6 +
      ax H₂ (-u / (2 * π)) * (ax H₂ (-u / (2 * π)) + 2 * ax H₄ (-u / (2 * π))) / 6) u := by
    refine ((ax_hasDerivAt (d := ax E₂ (-u / (2 * π)) * ax H₂ (-u / (2 * π)) / 6 + ax H₂ (-u / (2 * π)) * (ax H₂ (-u / (2 * π)) + 2 * ax H₄ (-u / (2 * π))) / 6) mdifferentiable_H₂ hy
      (by rw [D_H₂, r2, rh2, rh4]; push_cast; rfl)).comp u hc).congr_deriv ?_
    field_simp
  have d4 : HasDerivAt (fun u => ax H₄ (-u / (2 * π))) (ax E₂ (-u / (2 * π)) * ax H₄ (-u / (2 * π)) / 6 -
      ax H₄ (-u / (2 * π)) * (2 * ax H₂ (-u / (2 * π)) + ax H₄ (-u / (2 * π))) / 6) u := by
    refine ((ax_hasDerivAt (d := ax E₂ (-u / (2 * π)) * ax H₄ (-u / (2 * π)) / 6 - ax H₄ (-u / (2 * π)) * (2 * ax H₂ (-u / (2 * π)) + ax H₄ (-u / (2 * π))) / 6) mdifferentiable_H₄ hy
      (by rw [D_H₄, r2, rh2, rh4]; push_cast; rfl)).comp u hc).congr_deriv ?_
    field_simp
  refine ⟨(((dE.fun_sub (d2.const_mul 2)).fun_sub d4).fun_neg.div_const 24).congr_deriv ?_,
    (((dE.fun_add d2).fun_sub d4).fun_neg.div_const 24).congr_deriv ?_,
    (((dE.fun_add d2).fun_add (d4.const_mul 2)).fun_neg.div_const 24).congr_deriv ?_⟩ <;>
  · simp only [th0, th1, th2]
    ring

/-! ## 3. The universe -/

/-- One face: the theta solution at the time `u₀ − m/T`, and the round universe `1/(2T)`. -/
def uniFace (f : ℝ → ℝ) (u₀ m T : ℝ) : ℝ := m / T ^ 2 * f ((u₀ * T - m) / T) + 1 / (2 * T)

/-- The sides `b₀, b₁, b₂` of the universe at the time `T`. -/
def uni (u₀ m T : ℝ) : Fin 3 → ℝ := ofFaces (uniFace th0 u₀ m T) (uniFace th1 u₀ m T) (uniFace th2 u₀ m T)

theorem time_neg {u₀ m T : ℝ} (hu : u₀ < 0) (hm : 0 < m) (hT : 0 < T) : (u₀ * T - m) / T < 0 :=
  div_neg_of_neg_of_pos (by nlinarith) hT

theorem uni_halphen {u₀ m T : ℝ} (hu : u₀ < 0) (hm : 0 < m) (hT : 0 < T) :
    Halphen (uniFace th0 u₀ m) (uniFace th1 u₀ m) (uniFace th2 u₀ m) T := by
  have e : ∀ s : ℝ, (u₀ * s + -m) / (1 * s + 0) = (u₀ * s - m) / s := fun s => by rw [one_mul, add_zero, sub_eq_add_neg]
  have h := mobius_halphen (p := th0) (q := th1) (r := th2) (a := u₀) (b := -m) (c := 1) (d := 0) (t := T) (by simpa using hT.ne')
    (by rw [e]; exact theta_halphen (time_neg hu hm hT))
  have k : ∀ f : ℝ → ℝ, (fun s => (u₀ * 0 - -m * 1) / (1 * s + 0) ^ 2 * f ((u₀ * s + -m) / (1 * s + 0)) + 1 / (2 * (1 * s + 0))) =
      uniFace f u₀ m := fun f => by
    funext s
    rw [e, uniFace]
    simp
  rw [k, k, k] at h
  exact h

/-- A face is positive for all large times. -/
theorem uniFace_pos {f : ℝ → ℝ} {u₀ m : ℝ} (hf : ContinuousAt f u₀) : ∀ᶠ T in atTop, 0 < uniFace f u₀ m T := by
  have h1 : Tendsto (fun T : ℝ => (u₀ * T - m) / T) atTop (𝓝 u₀) := by
    have h2 : Tendsto (fun T : ℝ => u₀ - m / T) atTop (𝓝 (u₀ - 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    field_simp
  have h3 : Tendsto (fun T : ℝ => m / T * f ((u₀ * T - m) / T) + 1 / 2) atTop (𝓝 (0 * f u₀ + 1 / 2)) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).mul (hf.tendsto.comp h1)).add_const _
  filter_upwards [h3.eventually_const_lt (u := 0) (by norm_num), eventually_gt_atTop 0] with T h4 hT
  have e : uniFace f u₀ m T = (m / T * f ((u₀ * T - m) / T) + 1 / 2) / T := by
    unfold uniFace
    field_simp
  rw [e]
  exact div_pos h4 hT

/-- **A closed universe made of modular forms, under the Ricci flow.** For `u₀ < 0`, `m > 0` and all large times `T` the three faces are
positive, and the tree's metric of the universe with those faces satisfies `∂_T g = −2 v Ric(g)` with the speed `v = e^{2Σb}`. -/
theorem modular_universe {u₀ m : ℝ} (hu : u₀ < 0) (hm : 0 < m) : ∀ᶠ T in atTop,
    (0 < uniFace th0 u₀ m T ∧ 0 < uniFace th1 u₀ m T ∧ 0 < uniFace th2 u₀ m T) ∧
      ∀ x : RH.GravityLaw.Coord 4, Real.sin (x 1) ≠ 0 → ∀ k j, HasDerivAt (fun T => still (uni u₀ m T) x k j)
        (-2 * (Real.exp (2 * ∑ i, uni u₀ m T i) * RH.GravityLaw.ricci (still (uni u₀ m T)) k j x)) T := by
  obtain ⟨c0, c1, c2⟩ := theta_halphen hu
  filter_upwards [uniFace_pos (m := m) c0.continuousAt, uniFace_pos (m := m) c1.continuousAt, uniFace_pos (m := m) c2.continuousAt,
    eventually_gt_atTop 0] with T h0 h1 h2 hT
  exact ⟨⟨h0, h1, h2⟩, (still_gauge_iff (c := uni u₀ m)).2 (force_of_halphen h0 h1 h2 (uni_halphen hu hm hT))⟩

/-- The height on the imaginary axis at the time `T`. -/
def height (u₀ m T : ℝ) : ℝ := -((u₀ * T - m) / T) / (2 * π)

/-- **Its faces are never equal in pairs**: they differ by `m H₂/8T²` and `m H₄/8T²`, and both theta functions are positive. -/
theorem uni_uneven {u₀ m T : ℝ} (hu : u₀ < 0) (hm : 0 < m) (hT : 0 < T) :
    uniFace th0 u₀ m T - uniFace th1 u₀ m T = m / T ^ 2 * (ax H₂ (height u₀ m T) / 8) ∧
      uniFace th1 u₀ m T - uniFace th2 u₀ m T = m / T ^ 2 * (ax H₄ (height u₀ m T) / 8) ∧
        uniFace th2 u₀ m T < uniFace th1 u₀ m T ∧ uniFace th1 u₀ m T < uniFace th0 u₀ m T := by
  have hy : 0 < height u₀ m T := div_pos (neg_pos.2 (time_neg hu hm hT)) (by positivity)
  have p2 : 0 < ax H₂ (height u₀ m T) := H₂_imag_axis_pos.2 _ hy
  have p4 : 0 < ax H₄ (height u₀ m T) := H₄_imag_axis_pos.2 _ hy
  have e1 : uniFace th0 u₀ m T - uniFace th1 u₀ m T = m / T ^ 2 * (ax H₂ (height u₀ m T) / 8) := by
    unfold uniFace th0 th1 height; ring
  have e2 : uniFace th1 u₀ m T - uniFace th2 u₀ m T = m / T ^ 2 * (ax H₄ (height u₀ m T) / 8) := by
    unfold uniFace th1 th2 height; ring
  refine ⟨e1, e2, sub_pos.1 ?_, sub_pos.1 ?_⟩
  · rw [e2]; positivity
  · rw [e1]; positivity

/-- **Its shape is the modular function `λ = H₂/H₃`.** -/
theorem uni_shape {u₀ m T : ℝ} (hu : u₀ < 0) (hm : 0 < m) (hT : 0 < T) :
    (uniFace th0 u₀ m T - uniFace th1 u₀ m T) / (uniFace th0 u₀ m T - uniFace th2 u₀ m T) =
      ax H₂ (height u₀ m T) / ax H₃ (height u₀ m T) := by
  have hy : 0 < height u₀ m T := div_pos (neg_pos.2 (time_neg hu hm hT)) (by positivity)
  obtain ⟨e1, e2, -, -⟩ := uni_uneven hu hm hT
  have p2 : 0 < ax H₂ (height u₀ m T) := H₂_imag_axis_pos.2 _ hy
  have p4 : 0 < ax H₄ (height u₀ m T) := H₄_imag_axis_pos.2 _ hy
  have hJ : ax H₃ (height u₀ m T) = ax H₂ (height u₀ m T) + ax H₄ (height u₀ m T) := by
    rw [ax_eq _ hy, ax_eq _ hy, ax_eq _ hy, ← Complex.add_re]
    exact congrArg Complex.re (congrFun jacobi_identity (iy _ hy)).symm
  have e3 : uniFace th0 u₀ m T - uniFace th2 u₀ m T = m / T ^ 2 * ((ax H₂ (height u₀ m T) + ax H₄ (height u₀ m T)) / 8) := by
    linear_combination e1 + e2
  rw [e1, e3, hJ]
  have hc : m / T ^ 2 ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hc]
  field_simp

end RH.HalphenFlow

#print axioms RH.HalphenFlow.theta_halphen
#print axioms RH.HalphenFlow.uni_halphen
#print axioms RH.HalphenFlow.modular_universe
#print axioms RH.HalphenFlow.uni_uneven
#print axioms RH.HalphenFlow.uni_shape
