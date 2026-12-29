import Vendor.Whole.Dec29.TwistedTorus.Field
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# First derivatives at the flat twisted field, and the Hodge identity

* `nrm x = x/|x|` has at `1` the derivative `h ↦ Im h` (`strict_nrm`); `|x|` has `h ↦ Re h` (`strict_norm`).
* `strict_opn`: what a face opens by has the derivative `∇_μ a_ν − ∇_ν a_μ`, `a = Im h`, `∇_μ = T_μ − 1`.
* `gf`: the gauge function `∑_μ ∇_μ* Im w_μ`, linear in the field. `strict_gauge`: along the gauge orbit its derivative is `− ∑_μ ∇_μ* ∇_μ Im ξ`.
* **`hodge`**: `∑_{μ<ν} |∇_μ a_ν − ∇_ν a_μ|² + |∑_μ ∇_μ* a_μ|² = ∑_{μ,ν} |∇_μ a_ν|²`, for commuting isometries.

Why it is here: the action plus the gauge function is then one Laplacian for each direction of the links, so the box at weak coupling is a power of one determinant.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3
open scoped Quaternion

/-! ## The Hodge identity -/

section hodge

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (T T' : Fin 4 → V →ₗ[ℝ] V)

/-- `⟨T_μ x − x, T_ν y − y⟩ = ⟨T_ν⁻¹ x − x, T_μ⁻¹ y − y⟩` for commuting isometries. -/
theorem hodge_swap (hQ : ∀ μ x y, Q (T μ x) (T μ y) = Q x y) (h1 : ∀ μ x, T μ (T' μ x) = x) (hc : ∀ μ ν x, T μ (T ν x) = T ν (T μ x)) (μ ν : Fin 4) (x y : V) :
    Q (T μ x - x) (T ν y - y) = Q (T' ν x - x) (T' μ y - y) := by
  have adj : ∀ μ x y, Q (T' μ x) y = Q x (T μ y) := fun μ x y => by rw [← hQ μ, h1]
  have adj' : ∀ μ x y, Q x (T' μ y) = Q (T μ x) y := fun μ x y => by rw [← hQ μ, h1]
  have e : Q (T' ν x) (T' μ y) = Q (T μ x) (T ν y) := by
    rw [adj, ← hQ μ, hc μ ν (T' μ y), h1]
  simp only [map_sub, LinearMap.sub_apply]
  rw [e, adj ν x y, adj' μ x y]
  ring

/-- **The Hodge identity** for four commuting isometries. -/
theorem hodge (hs : ∀ x y, Q x y = Q y x) (hQ : ∀ μ x y, Q (T μ x) (T μ y) = Q x y) (h1 : ∀ μ x, T μ (T' μ x) = x) (hc : ∀ μ ν x, T μ (T ν x) = T ν (T μ x)) (a : Fin 4 → V) :
    ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), Q ((T μ (a ν) - a ν) - (T ν (a μ) - a μ)) ((T μ (a ν) - a ν) - (T ν (a μ) - a μ)) +
      Q (∑ μ, (T' μ (a μ) - a μ)) (∑ μ, (T' μ (a μ) - a μ)) = ∑ μ, ∑ ν, Q (T μ (a ν) - a ν) (T μ (a ν) - a ν) := by
  set x : Fin 4 → Fin 4 → V := fun μ ν => T μ (a ν) - a ν with hx
  set d : Fin 4 → V := fun μ => T' μ (a μ) - a μ with hd
  have hsw : ∀ μ ν, Q (x μ ν) (x ν μ) = Q (d ν) (d μ) := fun μ ν => hodge_swap Q T T' hQ h1 hc μ ν (a ν) (a μ)
  have e1 : ∀ μ ν, Q (x μ ν - x ν μ) (x μ ν - x ν μ) = Q (x μ ν) (x μ ν) + Q (x ν μ) (x ν μ) - 2 * Q (d μ) (d ν) := fun μ ν => by
    have h2 := hsw μ ν
    have h3 := hsw ν μ
    have h4 := hs (d μ) (d ν)
    simp only [map_sub, LinearMap.sub_apply]
    linarith
  have e2 : Q (∑ μ, d μ) (∑ μ, d μ) = ∑ μ, ∑ ν, Q (d μ) (d ν) := by
    simp only [map_sum, LinearMap.sum_apply]
    exact Finset.sum_comm
  show ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), Q (x μ ν - x ν μ) (x μ ν - x ν μ) + Q (∑ μ, d μ) (∑ μ, d μ) = ∑ μ, ∑ ν, Q (x μ ν) (x μ ν)
  have e3 : ∀ μ, Q (x μ μ) (x μ μ) = Q (d μ) (d μ) := fun μ => hsw μ μ
  rw [e2]
  simp only [e1, Finset.sum_filter, Fin.sum_univ_four]
  simp only [Fin.isValue, lt_irrefl, if_false, show (0 : Fin 4) < 1 by decide, show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide, show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide,
    show (2 : Fin 4) < 3 by decide, show ¬ (1 : Fin 4) < 0 by decide, show ¬ (2 : Fin 4) < 0 by decide, show ¬ (3 : Fin 4) < 0 by decide, show ¬ (2 : Fin 4) < 1 by decide, show ¬ (3 : Fin 4) < 1 by decide,
    show ¬ (3 : Fin 4) < 2 by decide, if_true]
  have := e3 0; have := e3 1; have := e3 2; have := e3 3
  have := hs (d 0) (d 1); have := hs (d 0) (d 2); have := hs (d 0) (d 3); have := hs (d 1) (d 2); have := hs (d 1) (d 3); have := hs (d 2) (d 3)
  linarith

end hodge

/-! ## The direction of a quaternion near `1` -/

/-- The real part. -/
def reL : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap { toFun := fun x => x.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The imaginary part. -/
def imL : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap { toFun := fun x => x.im, map_add' := fun x y => Quaternion.im_add x y, map_smul' := fun c x => Quaternion.im_smul x c }

@[simp] theorem reL_apply (x : ℍ[ℝ]) : reL x = x.re := rfl
@[simp] theorem imL_apply (x : ℍ[ℝ]) : imL x = x.im := rfl

/-- `x/|x|`. -/
def nrm (x : ℍ[ℝ]) : ℍ[ℝ] := ‖x‖⁻¹ • x

theorem nrm_one : nrm 1 = 1 := by simp [nrm]

theorem nrm_qu (g : SUN 2) : nrm (qu g) = qu g := by rw [nrm, norm_qu, inv_one, one_smul]

theorem nrm_neg (x : ℍ[ℝ]) : nrm (-x) = -nrm x := by rw [nrm, nrm, norm_neg, smul_neg]

theorem qu_rt' {x : ℍ[ℝ]} (hx : x ≠ 0) : qu (rt x) = nrm x := qu_rt hx

/-- The norm at `1` has the derivative `Re`. -/
theorem strict_norm : HasStrictFDerivAt (fun x : ℍ[ℝ] => ‖x‖) reL 1 := by
  have h := (hasStrictFDerivAt_norm_sq (1 : ℍ[ℝ])).sqrt (by simp)
  have e : (fun x : ℍ[ℝ] => √(‖x‖ ^ 2)) = fun x => ‖x‖ := by funext x; exact sqrt_sq (norm_nonneg x)
  rw [e] at h
  refine h.congr_fderiv ?_
  ext x
  simp [Quaternion.inner_def]

/-- **The direction at `1` has the derivative `Im`.** -/
theorem strict_nrm : HasStrictFDerivAt nrm imL 1 := by
  have h1 : HasStrictFDerivAt (fun x : ℍ[ℝ] => ‖x‖⁻¹) (-reL) 1 := by
    have h := (hasStrictDerivAt_inv (x := (‖(1 : ℍ[ℝ])‖ : ℝ)) (by simp)).comp_hasStrictFDerivAt (1 : ℍ[ℝ]) strict_norm
    refine h.congr_fderiv ?_
    ext x
    simp
  have h := h1.smul (hasStrictFDerivAt_id (1 : ℍ[ℝ]))
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun x => ?_
  have := Quaternion.re_add_im x
  simp only [id_eq, norm_one, inv_one, one_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.neg_apply, reL_apply, imL_apply]
  nth_rewrite 1 [← this]
  rw [neg_smul, ← Quaternion.coe_one, Quaternion.smul_coe, mul_one, add_comm (x.re : ℍ[ℝ]), add_neg_cancel_right]

namespace Bg

variable {X : Type} [Fintype X] (B : Bg X)

/-- The covariant shift as a linear map. -/
def TL (μ : Fin 4) : (X → ℍ[ℝ]) →ₗ[ℝ] (X → ℍ[ℝ]) where
  toFun := B.Tq μ
  map_add' f g := by funext x; simp only [Tq, Pi.add_apply]; rw [mul_add, add_mul]
  map_smul' c f := by funext x; simp only [Tq, Pi.smul_apply, RingHom.id_apply]; rw [mul_smul_comm, smul_mul_assoc]

/-- Its inverse. -/
def TL' (μ : Fin 4) : (X → ℍ[ℝ]) →ₗ[ℝ] (X → ℍ[ℝ]) where
  toFun f x := star (qu (B.b μ ((B.τ μ).symm x))) * f ((B.τ μ).symm x) * qu (B.b μ ((B.τ μ).symm x))
  map_add' f g := by funext x; simp only [Pi.add_apply]; rw [mul_add, add_mul]
  map_smul' c f := by funext x; simp only [Pi.smul_apply, RingHom.id_apply]; rw [mul_smul_comm, smul_mul_assoc]

theorem TL_apply (μ : Fin 4) (f : X → ℍ[ℝ]) (x : X) : B.TL μ f x = qu (B.b μ x) * f (B.τ μ x) * star (qu (B.b μ x)) := rfl

theorem star_qu_mul (g : SUN 2) : star (qu g) * qu g = 1 := by rw [← qu_inv, ← qu_mul, inv_mul_cancel, qu_one]
theorem qu_mul_star (g : SUN 2) : qu g * star (qu g) = 1 := by rw [← qu_inv, ← qu_mul, mul_inv_cancel, qu_one]

theorem TL_TL' (μ : Fin 4) (f : X → ℍ[ℝ]) : B.TL μ (B.TL' μ f) = f := by
  funext x
  show qu (B.b μ x) * (star (qu (B.b μ ((B.τ μ).symm (B.τ μ x)))) * f ((B.τ μ).symm (B.τ μ x)) * qu (B.b μ ((B.τ μ).symm (B.τ μ x)))) * star (qu (B.b μ x)) = f x
  rw [Equiv.symm_apply_apply]
  calc _ = (qu (B.b μ x) * star (qu (B.b μ x))) * f x * (qu (B.b μ x) * star (qu (B.b μ x))) := by simp only [mul_assoc]
    _ = f x := by rw [qu_mul_star, one_mul, mul_one]

theorem TL'_TL (μ : Fin 4) (f : X → ℍ[ℝ]) : B.TL' μ (B.TL μ f) = f := by
  funext x
  show star (qu (B.b μ ((B.τ μ).symm x))) * (qu (B.b μ ((B.τ μ).symm x)) * f (B.τ μ ((B.τ μ).symm x)) * star (qu (B.b μ ((B.τ μ).symm x)))) * qu (B.b μ ((B.τ μ).symm x)) = f x
  rw [Equiv.apply_symm_apply]
  set b := B.b μ ((B.τ μ).symm x)
  calc _ = (star (qu b) * qu b) * f x * (star (qu b) * qu b) := by simp only [mul_assoc]
    _ = f x := by rw [star_qu_mul, one_mul, mul_one]

/-- The covariant shifts of quaternions commute. -/
theorem TL_comm (μ ν : Fin 4) (f : X → ℍ[ℝ]) : B.TL μ (B.TL ν f) = B.TL ν (B.TL μ f) := by
  funext x
  have h := congrArg qu (B.flat x μ ν)
  have hc : ∀ g : SUN 2, qu (B.s x μ ν) * qu g = qu g * qu (B.s x μ ν) := fun g => by rw [← qu_mul, ← qu_mul, B.sign.central]
  have hs : qu (B.s x μ ν) * qu (B.s x μ ν) = 1 := by rw [← qu_mul, B.sign.sq, qu_one]
  rw [qu_mul, qu_mul, qu_mul] at h
  set σ := qu (B.s x μ ν) with hσ
  -- a central unit quaternion of square one commutes with everything
  have hcen : ∀ v : ℍ[ℝ], σ * v = v * σ := fun v => by
    by_cases hv : v = 0
    · rw [hv, mul_zero, zero_mul]
    · have h2 := hc (rt v)
      rw [qu_rt hv, mul_smul_comm, smul_mul_assoc] at h2
      exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hv)) h2
  have hst : star σ = σ := by
    have h3 : star σ * σ = 1 := star_qu_mul _
    calc star σ = star σ * (σ * σ) := by rw [hs, mul_one]
      _ = σ := by rw [← mul_assoc, h3, one_mul]
  have e : ∀ (p r v : ℍ[ℝ]), p * (r * v * star r) * star p = (p * r) * v * star (p * r) := fun p r v => by
    rw [star_mul]; simp only [mul_assoc]
  show qu (B.b μ x) * (qu (B.b ν (B.τ μ x)) * f (B.τ ν (B.τ μ x)) * star (qu (B.b ν (B.τ μ x)))) * star (qu (B.b μ x)) =
    qu (B.b ν x) * (qu (B.b μ (B.τ ν x)) * f (B.τ μ (B.τ ν x)) * star (qu (B.b μ (B.τ ν x)))) * star (qu (B.b ν x))
  rw [e, e, h, B.comm ν μ]
  set A := qu (B.b ν x) * qu (B.b μ (B.τ ν x))
  rw [star_mul, hst]
  calc σ * A * f (B.τ μ (B.τ ν x)) * (star A * σ) = σ * (A * f (B.τ μ (B.τ ν x)) * star A) * σ := by simp only [mul_assoc]
    _ = A * f (B.τ μ (B.τ ν x)) * star A := by rw [hcen, mul_assoc, hs, mul_one]

/-- The scalar product of two fields. -/
def ip : (X → ℍ[ℝ]) →ₗ[ℝ] (X → ℍ[ℝ]) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => ∑ x, inner ℝ (f x) (g x)) (fun f f' g => by simp only [Pi.add_apply, inner_add_left, Finset.sum_add_distrib])
    (fun c f g => by simp only [Pi.smul_apply, real_inner_smul_left, Finset.mul_sum, smul_eq_mul])
    (fun f g g' => by simp only [Pi.add_apply, inner_add_right, Finset.sum_add_distrib]) (fun c f g => by simp only [Pi.smul_apply, real_inner_smul_right, Finset.mul_sum, smul_eq_mul])

theorem ip_apply (f g : X → ℍ[ℝ]) : ip f g = ∑ x, inner ℝ (f x) (g x) := rfl
theorem ip_self (f : X → ℍ[ℝ]) : ip f f = ∑ x, ‖f x‖ ^ 2 := by simp only [ip_apply, real_inner_self_eq_norm_sq]
theorem ip_symm (f g : X → ℍ[ℝ]) : ip f g = ip g f := by simp only [ip_apply]; exact Finset.sum_congr rfl fun x _ => real_inner_comm _ _

theorem ip_TL (μ : Fin 4) (f g : X → ℍ[ℝ]) : ip (B.TL μ f) (B.TL μ g) = ip f g := by
  simp only [ip_apply]
  rw [← Equiv.sum_comp (B.τ μ) fun x => inner ℝ (f x) (g x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [TL_apply, TL_apply, Quaternion.inner_def, Quaternion.inner_def]
  set p := qu (B.b μ x)
  have e : p * f (B.τ μ x) * star p * star (p * g (B.τ μ x) * star p) = p * (f (B.τ μ x) * star (g (B.τ μ x))) * star p := by
    rw [star_mul, star_mul, star_star]
    calc _ = p * f (B.τ μ x) * (star p * p) * star (g (B.τ μ x)) * star p := by simp only [mul_assoc]
      _ = _ := by rw [star_qu_mul, mul_one]; simp only [mul_assoc]
  have tr : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by rw [Quaternion.re_mul, Quaternion.re_mul]; ring
  rw [e, mul_assoc, tr, mul_assoc, star_qu_mul, mul_one]

/-- The shift keeps imaginary fields imaginary. -/
theorem TL_im (μ : Fin 4) (f : X → ℍ[ℝ]) : B.TL μ (fun x => (f x).im) = fun x => (B.TL μ f x).im := by
  funext x
  have h : ∀ v : ℍ[ℝ], qu (B.b μ x) * v * star (qu (B.b μ x)) = (v.re : ℍ[ℝ]) + qu (B.b μ x) * v.im * star (qu (B.b μ x)) := fun v => by
    nth_rewrite 1 [← Quaternion.re_add_im v]
    rw [mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc, qu_mul_star, mul_one]
  have hre : ∀ v : ℍ[ℝ], (qu (B.b μ x) * v.im * star (qu (B.b μ x))).re = 0 := fun v => by
    have tr : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by rw [Quaternion.re_mul, Quaternion.re_mul]; ring
    rw [tr, ← mul_assoc, star_qu_mul, one_mul, Quaternion.re_im]
  show qu (B.b μ x) * (f (B.τ μ x)).im * star (qu (B.b μ x)) = (qu (B.b μ x) * f (B.τ μ x) * star (qu (B.b μ x))).im
  rw [h (f (B.τ μ x)), Quaternion.im_add, Quaternion.im_coe, zero_add]
  have h2 := Quaternion.re_add_im (qu (B.b μ x) * (f (B.τ μ x)).im * star (qu (B.b μ x)))
  rw [hre, Quaternion.coe_zero, zero_add] at h2
  exact h2.symm

end Bg

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.hodge
#print axioms RH.TwistedTorus.strict_nrm
#print axioms RH.TwistedTorus.Bg.TL_comm
