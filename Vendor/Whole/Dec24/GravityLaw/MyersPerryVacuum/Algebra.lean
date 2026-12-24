import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The matrix identities behind the rotating hole

At one point the hole is a unit vector `K` and a matrix `P` with `2r P Pᵀ = 2r Pᵀ P = P + Pᵀ` (the inverse of `r − J`, `J`
antisymmetric, on the space it acts on). With `u = P K`, `v = Pᵀ K`, `σ = K · P K`, the gradient of the radius is `v/σ` and the
derivative of `K` is `B = P − u vᵀ/σ`. The identities here are the vacuum equations of the hole in every dimension.

On the proof path: `Core.lean` feeds the derivatives of the radius and of the null direction into them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MyersPerryVacuum

open scoped BigOperators Matrix
open Matrix

variable {D : ℕ}

/-- The matrix, direction and radius of the hole at one point. -/
structure Pt (D : ℕ) where
  P : Matrix (Fin D) (Fin D) ℝ
  K : Fin D → ℝ
  r : ℝ
  hr : r ≠ 0
  h1 : P * Pᵀ = (2 * r)⁻¹ • (P + Pᵀ)
  h2 : Pᵀ * P = (2 * r)⁻¹ • (P + Pᵀ)
  hK : K ⬝ᵥ K = 1

namespace Pt

variable (z : Pt D)

def u : Fin D → ℝ := z.P *ᵥ z.K
def v : Fin D → ℝ := z.Pᵀ *ᵥ z.K
/-- `(P + Pᵀ) K/(2r)`. -/
def w : Fin D → ℝ := (2 * z.r)⁻¹ • (z.u + z.v)
def y : Fin D → ℝ := z.Pᵀ *ᵥ z.v
def s : ℝ := z.K ⬝ᵥ z.u
def om : ℝ := z.u ⬝ᵥ z.v
/-- The derivative of the direction: `B i a = ∂_a K_i`. -/
def B : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun i a => z.P i a - z.u i * z.v a / z.s

theorem P_v : z.P *ᵥ z.v = z.w := by
  rw [v, mulVec_mulVec, z.h1, smul_mulVec, add_mulVec]; rfl
theorem PT_u : z.Pᵀ *ᵥ z.u = z.w := by
  rw [u, mulVec_mulVec, z.h2, smul_mulVec, add_mulVec]; rfl
theorem P_y : z.P *ᵥ z.y = (2 * z.r)⁻¹ • (z.w + z.y) := by
  rw [y, mulVec_mulVec, z.h1, smul_mulVec, add_mulVec, z.P_v]
theorem dot_PT (a b : Fin D → ℝ) : a ⬝ᵥ (z.Pᵀ *ᵥ b) = (z.P *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, vecMul_transpose]
theorem dot_P (a b : Fin D → ℝ) : a ⬝ᵥ (z.P *ᵥ b) = (z.Pᵀ *ᵥ a) ⬝ᵥ b := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
theorem K_v : z.K ⬝ᵥ z.v = z.s := by rw [v, dot_PT, dotProduct_comm]; rfl
theorem K_w : z.K ⬝ᵥ z.w = z.s / z.r := by
  have := z.hr
  rw [w, dotProduct_smul, dotProduct_add, z.K_v, smul_eq_mul, show z.K ⬝ᵥ z.u = z.s from rfl]; field_simp; ring
theorem u_u : z.u ⬝ᵥ z.u = z.s / z.r := by
  conv_lhs => rw [show z.u ⬝ᵥ z.u = z.u ⬝ᵥ (z.P *ᵥ z.K) from rfl, dot_P, z.PT_u, dotProduct_comm, z.K_w]
theorem v_v : z.v ⬝ᵥ z.v = z.s / z.r := by
  conv_lhs => rw [show z.v ⬝ᵥ z.v = z.v ⬝ᵥ (z.Pᵀ *ᵥ z.K) from rfl, dot_PT, z.P_v, dotProduct_comm, z.K_w]
theorem K_y : z.K ⬝ᵥ z.y = z.om := by rw [y, dot_PT]; rfl
theorem v_u : z.v ⬝ᵥ z.u = z.om := dotProduct_comm _ _
theorem v_w : z.v ⬝ᵥ z.w = (z.om + z.s / z.r) / (2 * z.r) := by
  rw [w, dotProduct_smul, dotProduct_add, z.v_v, z.v_u, smul_eq_mul]; ring
theorem v_y : z.v ⬝ᵥ z.y = (z.om + z.s / z.r) / (2 * z.r) := by rw [y, dot_PT, z.P_v, dotProduct_comm, z.v_w]

theorem w_apply (i : Fin D) : z.w i = (z.u i + z.v i) / (2 * z.r) := by
  simp only [w, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

theorem B_mul (x : Fin D → ℝ) (i : Fin D) : ∑ a, z.B i a * x a = (z.P *ᵥ x) i - z.u i * (z.v ⬝ᵥ x) / z.s := by
  have : ∀ a, z.B i a * x a = z.P i a * x a - z.u i / z.s * (z.v a * x a) := fun a => by simp only [B, of_apply]; ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [mulVec, dotProduct]; ring

theorem BT_mul (x : Fin D → ℝ) (a : Fin D) : ∑ i, z.B i a * x i = (z.Pᵀ *ᵥ x) a - z.v a * (z.u ⬝ᵥ x) / z.s := by
  have : ∀ i, z.B i a * x i = z.Pᵀ a i * x i - z.v a / z.s * (z.u i * x i) := fun i => by
    simp only [B, of_apply, transpose_apply]; ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [mulVec, dotProduct]; ring

variable (hs : z.s ≠ 0)
include hs

theorem BT_K (a : Fin D) : ∑ i, z.B i a * z.K i = 0 := by
  rw [z.BT_mul, dotProduct_comm z.u, show z.K ⬝ᵥ z.u = z.s from rfl, mul_div_assoc, div_self hs, mul_one]; exact sub_self _

theorem B_K (i : Fin D) : ∑ a, z.B i a * z.K a = 0 := by
  rw [z.B_mul, dotProduct_comm z.v, z.K_v, mul_div_assoc, div_self hs, mul_one]; exact sub_self _

theorem B_v (i : Fin D) : ∑ a, z.B i a * z.v a = (z.v i - z.u i) / (2 * z.r) := by
  have := z.hr
  rw [z.B_mul, z.P_v, z.v_v, z.w_apply]; field_simp; ring

/-- **The optical identity**: `2r B Bᵀ = B + Bᵀ`. -/
theorem B_BT (i j : Fin D) : ∑ a, z.B i a * z.B j a = (z.B i j + z.B j i) / (2 * z.r) := by
  have hr := z.hr
  have e : ∀ a, z.B i a * z.B j a = z.P i a * z.Pᵀ a j - z.u j / z.s * (z.P i a * z.v a) - z.u i / z.s * (z.P j a * z.v a)
      + z.u i * z.u j / z.s ^ 2 * (z.v a * z.v a) := fun a => by simp only [B, of_apply, transpose_apply]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have e1 : ∑ a, z.P i a * z.Pᵀ a j = (z.P i j + z.P j i) / (2 * z.r) := by
    rw [← mul_apply, z.h1]; simp only [smul_apply, add_apply, transpose_apply, smul_eq_mul]; ring
  have e2 : ∀ i, ∑ a, z.P i a * z.v a = z.w i := fun i => congrFun z.P_v i
  have e3 : ∑ a, z.v a * z.v a = z.s / z.r := z.v_v
  rw [e1, e2, e2, e3, z.w_apply, z.w_apply]; simp only [B, of_apply]; field_simp; ring

omit hs in
theorem trace_B : ∑ a, z.B a a = z.P.trace - z.om / z.s := by
  simp only [B, of_apply, Finset.sum_sub_distrib, trace, diag_apply, om, dotProduct, Finset.sum_div]

/-! ## Second derivatives -/

/-- The values at the point of `∂_b ∂_a r` and `∂_b ∂_a K_i`, with the two relations that fix them. -/
structure Jet (z : Pt D) where
  R : Fin D → Fin D → ℝ
  L : Fin D → Fin D → Fin D → ℝ
  eqL : ∀ i a b, L i a b = -(R a b * z.u i + z.v a / z.s * ∑ j, z.P i j * z.B j b + z.v b / z.s * ∑ j, z.P i j * z.B j a)
  eqK : ∀ a b, ∑ i, z.K i * L i a b = -∑ i, z.B i a * z.B i b

omit hs in
theorem vB (a : Fin D) : ∑ i, z.K i * ∑ j, z.P i j * z.B j a = ∑ j, z.B j a * z.v j := by
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [v, mulVec, dotProduct, Finset.mul_sum, transpose_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

omit hs in
theorem BT_v (a : Fin D) : ∑ j, z.B j a * z.v j = z.y a - z.v a * z.om / z.s := by
  rw [z.BT_mul]; rfl

variable {z}

omit hs in
/-- The Hessian of the radius. -/
theorem Jet.hess (t : Jet z) (a b : Fin D) : z.s * t.R a b = ∑ i, z.B i a * z.B i b
    - z.v a / z.s * (z.y b - z.v b * z.om / z.s) - z.v b / z.s * (z.y a - z.v a * z.om / z.s) := by
  have h := t.eqK a b
  have e : ∀ i, z.K i * t.L i a b = -(t.R a b * (z.K i * z.u i)) - z.v a / z.s * (z.K i * ∑ j, z.P i j * z.B j b)
      - z.v b / z.s * (z.K i * ∑ j, z.P i j * z.B j a) := fun i => by rw [t.eqL]; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, z.vB, z.BT_v] at h
  rw [show ∑ i, z.K i * z.u i = z.s from rfl] at h
  linear_combination -h

/-- The Laplacian of the radius. -/
theorem Jet.lap_r (t : Jet z) : z.s * ∑ a, t.R a a = (z.P.trace - 1 / z.r) / z.r := by
  have hr := z.hr
  have e : ∀ a, z.s * t.R a a = ∑ i, z.B i a * z.B i a - 2 / z.s * (z.v a * z.y a) + 2 * z.om / z.s ^ 2 * (z.v a * z.v a) :=
    fun a => by rw [t.hess]; ring
  have e1 : ∑ a, ∑ i, z.B i a * z.B i a = (z.P.trace - z.om / z.s) / z.r := by
    rw [Finset.sum_comm]; simp only [z.B_BT hs, ← Finset.sum_div, Finset.sum_add_distrib, z.trace_B]; field_simp; ring
  rw [Finset.mul_sum]
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e1]
  rw [show ∑ a, z.v a * z.y a = z.v ⬝ᵥ z.y from rfl, show ∑ a, z.v a * z.v a = z.v ⬝ᵥ z.v from rfl, z.v_y, z.v_v]
  field_simp; ring

/-- The Laplacian of the direction. -/
theorem Jet.lap_K (t : Jet z) (i : Fin D) : ∑ a, t.L i a a =
    -((∑ a, t.R a a) * z.u i) - (z.w i - (z.P *ᵥ z.u) i) / (z.r * z.s) := by
  have hr := z.hr
  have e : ∀ a, t.L i a a = -(t.R a a * z.u i) - 2 / z.s * ∑ j, z.P i j * (z.B j a * z.v a) := fun a => by
    rw [t.eqL]; simp only [← mul_assoc, ← Finset.sum_mul]; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm]; simp only [← Finset.mul_sum, z.B_v hs]
  have e2 : ∑ j, z.P i j * ((z.v j - z.u j) / (2 * z.r)) = (z.w i - (z.P *ᵥ z.u) i) / (2 * z.r) := by
    rw [← z.P_v]; simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e2]; field_simp

/-- The derivative of `x · ∂r`, at a position `x` with `P x = K`. -/
theorem Jet.dtau (t : Jet z) {x : Fin D → ℝ} (hx : z.P *ᵥ x = z.K) (a : Fin D) :
    z.v a / z.s + ∑ b, x b * t.R b a = (z.v a / z.r - z.w a - z.y a + 2 * z.om * z.v a / z.s) / z.s ^ 2 := by
  have hr := z.hr
  have vx : z.v ⬝ᵥ x = 1 := by rw [v, dotProduct_comm, dot_PT, hx, z.hK]
  have yx : z.y ⬝ᵥ x = z.s := by rw [y, dotProduct_comm, dot_PT, hx, z.K_v]
  have e : ∀ b, z.s * (x b * t.R b a) = ∑ i, z.B i a * (z.B i b * x b) - (z.y a - z.v a * z.om / z.s) / z.s * (z.v b * x b)
      - z.v a / z.s * (z.y b * x b) + z.v a / z.s * (z.om / z.s) * (z.v b * x b) := fun b => by
    rw [show z.s * (x b * t.R b a) = x b * (z.s * t.R b a) by ring, t.hess]
    have : ∑ i, z.B i a * (z.B i b * x b) = x b * ∑ i, z.B i b * z.B i a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  have h : z.s * ∑ b, x b * t.R b a = -(z.w a - z.v a / z.r) / z.s - (z.y a - z.v a * z.om / z.s) / z.s
      - z.v a / z.s * z.s + z.v a / z.s * (z.om / z.s) := by
    rw [Finset.mul_sum]
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ∑ b, z.v b * x b = z.v ⬝ᵥ x from rfl, show ∑ b, z.y b * x b = z.y ⬝ᵥ x from rfl, vx, yx, Finset.sum_comm]
    simp only [← Finset.mul_sum, z.B_mul, hx, vx]
    have : ∀ i, z.B i a * (z.K i - z.u i * 1 / z.s) = z.B i a * z.K i - 1 / z.s * (z.B i a * z.u i) := fun i => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, z.BT_K hs, z.BT_mul, z.PT_u, z.u_u]
    field_simp; ring
  have h' : ∑ b, x b * t.R b a = (-(z.w a - z.v a / z.r) / z.s - (z.y a - z.v a * z.om / z.s) / z.s
      - z.v a / z.s * z.s + z.v a / z.s * (z.om / z.s)) / z.s := by rw [← h]; field_simp
  rw [h']; field_simp; ring

/-- The gradient of `H` divided by `H`, `H = μ ψ(r)/σ` with `ψ′/ψ = 1/r − tr P`. -/
def gl (z : Pt D) (a : Fin D) : ℝ :=
  ((1 / z.r - z.P.trace) * z.v a + z.v a / z.r - z.w a - z.y a + 2 * z.om * z.v a / z.s) / z.s

omit hs in
/-- `K · ∂H + H div K = H/r`. -/
theorem flux (z : Pt D) (hs : z.s ≠ 0) : ∑ a, z.K a * gl z a + ∑ a, z.B a a = 1 / z.r := by
  have hr := z.hr
  have e : ∀ a, z.K a * gl z a = ((1 / z.r - z.P.trace) + 1 / z.r + 2 * z.om / z.s) / z.s * (z.K a * z.v a)
      - 1 / z.s * (z.K a * z.w a) - 1 / z.s * (z.K a * z.y a) := fun a => by unfold gl; ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, z.trace_B]
  rw [show ∑ a, z.K a * z.v a = z.K ⬝ᵥ z.v from rfl, show ∑ a, z.K a * z.w a = z.K ⬝ᵥ z.w from rfl,
    show ∑ a, z.K a * z.y a = z.K ⬝ᵥ z.y from rfl, z.K_v, z.K_w, z.K_y]
  field_simp; ring

/-- **The mixed equations**: `2 ∂H · ∂K_i + H ΔK_i = ∂_i(H/r)`, divided by `H`. -/
theorem Jet.maxwell (t : Jet z) (i : Fin D) :
    2 * ∑ a, gl z a * z.B i a + ∑ a, t.L i a a = gl z i / z.r - z.v i / z.s / z.r ^ 2 := by
  have hr := z.hr
  have e : ∀ a, gl z a * z.B i a = ((1 / z.r - z.P.trace) + 1 / z.r + 2 * z.om / z.s) / z.s * (z.B i a * z.v a)
      - 1 / (2 * z.r * z.s) * (z.B i a * z.u a) - 1 / (2 * z.r * z.s) * (z.B i a * z.v a) - 1 / z.s * (z.B i a * z.y a) := fun a => by
    unfold gl; rw [z.w_apply]; field_simp; ring
  have eR : ∑ a, t.R a a = (z.P.trace - 1 / z.r) / z.r / z.s := by rw [← t.lap_r hs]; field_simp
  rw [t.lap_K hs, eR]
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, z.B_v hs]
  rw [z.B_mul, z.B_mul, z.P_y, z.v_y, z.v_u]
  simp only [gl, Pi.smul_apply, Pi.add_apply, smul_eq_mul, z.w_apply]
  field_simp; ring

end Pt

end RH.GravityLaw.MyersPerryVacuum
