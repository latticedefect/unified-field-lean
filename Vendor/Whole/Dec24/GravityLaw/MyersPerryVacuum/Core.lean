import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.KerrSchild
import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.Algebra

/-!
# The rotating hole in Cartesian coordinates is vacuum, in every dimension

`J` is a constant matrix that does not touch the time index `o`. A radius `r` and a unit direction `K` are defined on an open set
by the implicit relation `x = (r − J) K` in space. The metric `η + H k ⊗ k` with `k = dt + K` and `H = μ ψ(r) x · ∂r`,
`ψ′/ψ = 1/r − tr (r − J)⁻¹`, solves the vacuum equations (`RotData.isVacuum`): the null direction is geodesic, `H` is harmonic,
and the remaining equations are the identities of `Algebra.lean`.

On the proof path: with `J` the matrix of the spins this is the Myers–Perry hole in Kerr–Schild form, for any number of spins.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MyersPerryVacuum

open scoped BigOperators Topology Matrix
open Filter Matrix RH.GravityLaw.Calculus

variable {D : ℕ}

local notation "pd" => coordPartial

/-- The radius `r` and direction `K` of a rotating hole on an open set of `ℝᴰ` with time index `o`: `x = (r − J) K` in space,
`|K| = 1`, and `P` the inverse of `r − J` on space, with `2r P Pᵀ = 2r Pᵀ P = P + Pᵀ`. -/
structure RotData (D : ℕ) where
  o : Fin D
  J : Matrix (Fin D) (Fin D) ℝ
  V : Set (Coord D)
  r : Coord D → ℝ
  K : Fin D → Coord D → ℝ
  P : Coord D → Matrix (Fin D) (Fin D) ℝ
  ψ : ℝ → ℝ
  isOpen : IsOpen V
  r_ne : ∀ q ∈ V, r q ≠ 0
  smooth_r : ∀ q ∈ V, ContDiffAt ℝ 3 r q
  smooth_K : ∀ a, ∀ q ∈ V, ContDiffAt ℝ 3 (K a) q
  K_o : ∀ q ∈ V, K o q = 0
  unit : ∀ q ∈ V, ∑ a, K a q * K a q = 1
  rel : ∀ q ∈ V, ∀ i, (if i = o then 0 else q i) = r q * K i q - ∑ b, J i b * K b q
  P_inv : ∀ q ∈ V, P q * (r q • (1 : Matrix (Fin D) (Fin D) ℝ) - J) = diagonal fun i => if i = o then 0 else 1
  P_o : ∀ q ∈ V, ∀ i, P q i o = 0
  h1 : ∀ q ∈ V, P q * (P q)ᵀ = (2 * r q)⁻¹ • (P q + (P q)ᵀ)
  h2 : ∀ q ∈ V, (P q)ᵀ * P q = (2 * r q)⁻¹ • (P q + (P q)ᵀ)
  smooth_ψ : ∀ q ∈ V, ContDiffAt ℝ 2 ψ (r q)
  deriv_ψ : ∀ q ∈ V, deriv ψ (r q) = ψ (r q) * (1 / r q - (P q).trace)

namespace RotData

variable (X : RotData D)

/-- The algebraic data at a point. -/
def pt {q : Coord D} (hq : q ∈ X.V) : Pt D where
  P := X.P q
  K := fun a => X.K a q
  r := X.r q
  hr := X.r_ne q hq
  h1 := X.h1 q hq
  h2 := X.h2 q hq
  hK := X.unit q hq

/-- `H = μ ψ(r) x · ∂r`. -/
def H (μ : ℝ) (q : Coord D) : ℝ := μ * (X.ψ (X.r q) * ∑ a, q a * pd a X.r q)

/-- The signs of flat spacetime with time index `o`. -/
def eps (a : Fin D) : ℝ := if a = X.o then -1 else 1

/-- The null direction `dt + K`. -/
def k (a : Fin D) (q : Coord D) : ℝ := X.K a q + if a = X.o then 1 else 0

variable {X} {q : Coord D}

theorem dr (hq : q ∈ X.V) : DifferentiableAt ℝ X.r q := (X.smooth_r q hq).differentiableAt (by norm_num)
theorem dK (hq : q ∈ X.V) (a : Fin D) : DifferentiableAt ℝ (X.K a) q := (X.smooth_K a q hq).differentiableAt (by norm_num)
theorem ddr (hq : q ∈ X.V) (i : Fin D) : ContDiffAt ℝ 2 (pd i X.r) q := contDiffAt_coordPartial (X.smooth_r q hq) (by norm_num) i
theorem ddK (hq : q ∈ X.V) (i a : Fin D) : ContDiffAt ℝ 2 (pd i (X.K a)) q :=
  contDiffAt_coordPartial (X.smooth_K a q hq) (by norm_num) i
theorem ddr' (hq : q ∈ X.V) (i : Fin D) : DifferentiableAt ℝ (pd i X.r) q := (ddr hq i).differentiableAt (by norm_num)
theorem ddK' (hq : q ∈ X.V) (i a : Fin D) : DifferentiableAt ℝ (pd i (X.K a)) q := (ddK hq i a).differentiableAt (by norm_num)

theorem pd_Ko (hq : q ∈ X.V) (a : Fin D) : pd a (X.K X.o) q = 0 := by
  rw [coordPartial_congr_of_isOpen X.isOpen (h := fun _ => 0) X.K_o hq a, coordPartial_const]

/-- `P` inverts `r − J` on vectors with no time component. -/
theorem P_solve (hq : q ∈ X.V) {c : Fin D → ℝ} (hc : c X.o = 0) (i : Fin D) :
    ∑ j, X.P q i j * (X.r q * c j - ∑ b, X.J j b * c b) = c i := by
  have h : (X.P q * (X.r q • (1 : Matrix (Fin D) (Fin D) ℝ) - X.J)) *ᵥ c = fun i => c i := by
    rw [X.P_inv q hq]; funext i; rw [mulVec_diagonal]
    by_cases hi : i = X.o
    · rw [hi, hc]; simp
    · simp [hi]
  rw [← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec] at h
  exact congrFun h i

theorem P_pos (hq : q ∈ X.V) : X.P q *ᵥ q = fun a => X.K a q := by
  funext i
  rw [← P_solve hq (c := fun a => X.K a q) (X.K_o q hq) i]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← X.rel q hq j]
  by_cases hj : j = X.o
  · rw [hj, X.P_o q hq]; simp
  · simp [hj]

theorem s_ne (hq : q ∈ X.V) : (pt X hq).s ≠ 0 := by
  intro hs
  have h1 := (pt X hq).v_v
  rw [hs, zero_div] at h1
  have h2 : (pt X hq).v = 0 := by
    funext i
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg ((pt X hq).v j)).1 h1 i (Finset.mem_univ i))
  have h3 := congrArg Matrix.transpose (X.P_inv q hq)
  rw [transpose_mul, diagonal_transpose] at h3
  have h4 : (fun a => X.K a q) = 0 := by
    have h5 : (X.r q • (1 : Matrix (Fin D) (Fin D) ℝ) - X.J)ᵀ *ᵥ (pt X hq).v = fun a => X.K a q := by
      change _ *ᵥ ((X.P q)ᵀ *ᵥ fun a => X.K a q) = _
      rw [mulVec_mulVec, h3]; funext i; rw [mulVec_diagonal]
      by_cases hi : i = X.o
      · rw [hi, X.K_o q hq]; simp
      · simp [hi]
    rw [← h5, h2, mulVec_zero]
  have h6 := X.unit q hq
  simp only [show ∀ a, X.K a q = 0 from fun a => congrFun h4 a] at h6
  norm_num at h6

/-- `Kᵢ ∂ₐKᵢ = 0`. -/
theorem K_dK (hq : q ∈ X.V) (a : Fin D) : ∑ i, X.K i q * pd a (X.K i) q = 0 := by
  have e : pd a (fun q => ∑ i, X.K i q * X.K i q) q = 0 := by
    rw [coordPartial_congr_of_isOpen X.isOpen (h := fun _ => 1) X.unit hq a, coordPartial_const]
  rw [coordPartial_sum _ fun i _ => (dK hq i).fun_mul (dK hq i)] at e
  simp only [coordPartial_mul (dK hq _) (dK hq _)] at e
  have : (2 : ℝ) * ∑ i, X.K i q * pd a (X.K i) q = 0 := by
    rw [← e, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- The relation `x = (r − J) K`, differentiated. -/
theorem rel1 (hq : q ∈ X.V) (a i : Fin D) : (if i = X.o then 0 else if a = i then (1 : ℝ) else 0) =
    pd a X.r q * X.K i q + X.r q * pd a (X.K i) q - ∑ b, X.J i b * pd a (X.K b) q := by
  have e := coordPartial_congr_of_isOpen X.isOpen (fun q hq => X.rel q hq i) hq a
  rw [coordPartial_sub ((dr hq).fun_mul (dK hq i)) (DifferentiableAt.fun_sum fun b _ => (dK hq b).const_mul _),
    coordPartial_mul (dr hq) (dK hq i), coordPartial_sum _ fun b _ => (dK hq b).const_mul _] at e
  simp only [coordPartial_const_mul] at e
  rw [show pd a X.r q * X.K i q + X.r q * pd a (X.K i) q = X.r q * pd a (X.K i) q + pd a X.r q * X.K i q by ring] at *
  rw [← e]
  split_ifs with h1 h2 <;> simp_all

theorem PdK (hq : q ∈ X.V) (a i : Fin D) : X.P q i a = pd a X.r q * (pt X hq).u i + pd a (X.K i) q := by
  have h1 : ∑ j, X.P q i j * (if j = X.o then 0 else if a = j then (1 : ℝ) else 0) = X.P q i a := by
    rw [Finset.sum_eq_single a (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    by_cases ha : a = X.o
    · rw [ha, X.P_o q hq]; simp
    · simp [ha]
  rw [← h1, ← P_solve hq (c := fun j => pd a (X.K j) q) (pd_Ko hq a) i]
  simp only [Pt.u, pt, mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rel1 hq a j]; simp only [mul_sub, Finset.mul_sum]; ring

/-- The gradient of the radius. -/
theorem pd_r (hq : q ∈ X.V) (a : Fin D) : pd a X.r q = (pt X hq).v a / (pt X hq).s := by
  rw [eq_div_iff (s_ne hq)]
  have : (pt X hq).v a = ∑ i, X.K i q * (pd a X.r q * (pt X hq).u i + pd a (X.K i) q) := by
    simp only [← PdK hq]; simp only [Pt.v, pt, mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [this]
  have e : ∀ i, X.K i q * (pd a X.r q * (pt X hq).u i + pd a (X.K i) q) =
      pd a X.r q * (X.K i q * (pt X hq).u i) + X.K i q * pd a (X.K i) q := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, K_dK hq, add_zero]; rfl

/-- The derivative of the direction. -/
theorem pd_K (hq : q ∈ X.V) (a i : Fin D) : pd a (X.K i) q = (pt X hq).B i a := by
  have h := PdK hq a i
  rw [pd_r hq] at h
  simp only [Pt.B, of_apply]
  change _ = X.P q i a - _
  rw [h]; ring

/-- The second derivatives at a point satisfy the two relations of `Pt.Jet`. -/
def jet (hq : q ∈ X.V) : (pt X hq).Jet where
  R a b := pd b (pd a X.r) q
  L i a b := pd b (pd a (X.K i)) q
  eqL i a b := by
    have hc : pd b (pd a (X.K X.o)) q = 0 := by
      rw [coordPartial_congr_of_isOpen X.isOpen (h := fun _ => 0) (fun q hq => pd_Ko hq a) hq b, coordPartial_const]
    have e : ∀ i, X.r q * pd b (pd a (X.K i)) q - ∑ j, X.J i j * pd b (pd a (X.K j)) q =
        -(pd b (pd a X.r) q * X.K i q + pd a X.r q * pd b (X.K i) q + pd b X.r q * pd a (X.K i) q) := by
      intro i
      have e := coordPartial_congr_of_isOpen X.isOpen (fun q hq => rel1 hq a i) hq b
      rw [coordPartial_const, coordPartial_sub (((ddr' hq a).fun_mul (dK hq i)).fun_add ((dr hq).fun_mul (ddK' hq a i)))
        (DifferentiableAt.fun_sum fun j _ => (ddK' hq a j).const_mul _),
        coordPartial_add ((ddr' hq a).fun_mul (dK hq i)) ((dr hq).fun_mul (ddK' hq a i)),
        coordPartial_mul (ddr' hq a) (dK hq i), coordPartial_mul (dr hq) (ddK' hq a i),
        coordPartial_sum _ fun j _ => (ddK' hq a j).const_mul _] at e
      simp only [coordPartial_const_mul] at e
      linarith
    have h := P_solve hq (c := fun j => pd b (pd a (X.K j)) q) hc i
    simp only [e] at h
    rw [← h, ← pd_r hq, ← pd_r hq]
    simp only [← pd_K hq, Pt.u, mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [pt]; ring
  eqK a b := by
    have e : pd b (fun q => ∑ i, X.K i q * pd a (X.K i) q) q = 0 := by
      rw [coordPartial_congr_of_isOpen X.isOpen (h := fun _ => 0) (fun q hq => K_dK hq a) hq b, coordPartial_const]
    rw [coordPartial_sum _ fun i _ => (dK hq i).fun_mul (ddK' hq a i)] at e
    simp only [coordPartial_mul (dK hq _) (ddK' hq a _)] at e
    simp only [← pd_K hq]
    rw [eq_neg_iff_add_eq_zero, ← e, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [pt]; ring

/-! ## The function `H` -/

theorem tau_eq (hq : q ∈ X.V) : ∑ a, q a * pd a X.r q = 1 / (pt X hq).s := by
  have h : (pt X hq).v ⬝ᵥ q = 1 := by
    rw [Pt.v, dotProduct_comm, Pt.dot_PT]
    change (X.P q *ᵥ q) ⬝ᵥ _ = 1
    rw [P_pos hq]; exact X.unit q hq
  have e : ∀ a, q a * pd a X.r q = 1 / (pt X hq).s * ((pt X hq).v a * q a) := fun a => by rw [pd_r hq]; ring
  simp only [e, ← Finset.mul_sum]
  rw [show ∑ a, (pt X hq).v a * q a = 1 from h, mul_one]

theorem H_eq (μ : ℝ) (hq : q ∈ X.V) : X.H μ q = μ * X.ψ (X.r q) / (pt X hq).s := by
  rw [H, tau_eq hq]; ring

theorem dψ (hq : q ∈ X.V) : DifferentiableAt ℝ X.ψ (X.r q) := (X.smooth_ψ q hq).differentiableAt (by norm_num)

theorem cψ (hq : q ∈ X.V) : ContDiffAt ℝ 2 (fun q => X.ψ (X.r q)) q :=
  (X.smooth_ψ q hq).comp q ((X.smooth_r q hq).of_le (by norm_num))

theorem cψd (hq : q ∈ X.V) : DifferentiableAt ℝ (fun q => X.ψ (X.r q)) q := (cψ hq).differentiableAt (by norm_num)

theorem ccoord (a : Fin D) (q : Coord D) : ContDiffAt ℝ 2 (fun q : Coord D => q a) q := (contDiff_apply ℝ ℝ a).contDiffAt

theorem smooth_H (μ : ℝ) (hq : q ∈ X.V) : ContDiffAt ℝ 2 (X.H μ) q :=
  contDiffAt_const.mul ((cψ hq).mul (ContDiffAt.sum fun a _ => (ccoord a q).mul (ddr hq a)))

theorem dcoord (a : Fin D) (q : Coord D) : DifferentiableAt ℝ (fun q : Coord D => q a) q :=
  (ccoord a q).differentiableAt (by norm_num)

theorem pd_ψ (hq : q ∈ X.V) (a : Fin D) : pd a (fun q => X.ψ (X.r q)) q =
    (pt X hq).v a / (pt X hq).s * (X.ψ (X.r q) * (1 / X.r q - (X.P q).trace)) := by
  rw [coordPartial_real_comp (dψ hq) (dr hq), X.deriv_ψ q hq, pd_r hq]
  first | done | ring

/-- The gradient of `H`. -/
theorem pd_H (μ : ℝ) (hq : q ∈ X.V) (a : Fin D) : pd a (X.H μ) q = X.H μ q * Pt.gl (pt X hq) a := by
  have hs := s_ne hq
  have dt : ∀ b, DifferentiableAt ℝ (fun q : Coord D => q b * pd b X.r q) q := fun b => (dcoord b q).fun_mul (ddr' hq b)
  have h1 : pd a (fun q => ∑ b, q b * pd b X.r q) q =
      (pt X hq).v a / (pt X hq).s + ∑ b, q b * (jet hq).R b a := by
    rw [coordPartial_sum _ fun b _ => dt b]
    simp only [coordPartial_mul (dcoord _ q) (ddr' hq _), coordPartial_coord]
    rw [← pd_r hq]
    have : ∀ b, (if a = b then (1 : ℝ) else 0) * pd b X.r q + q b * pd a (pd b X.r) q =
        (if a = b then pd b X.r q else 0) + q b * (jet hq).R b a := fun b => by simp only [jet]; split_ifs <;> ring
    first
      | (simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]; done)
      | (rw [← Finset.sum_ite_eq Finset.univ a (fun b => pd b X.r q)] <;> skip
         rw [if_pos (Finset.mem_univ a)]
         rw [show pd a X.r q = ∑ b, if a = b then pd b X.r q else 0 by simp, ← Finset.sum_add_distrib]
         refine Finset.sum_congr rfl fun b _ => ?_
         rw [← this]; ring)
  have hx : (pt X hq).P *ᵥ q = (pt X hq).K := P_pos hq
  rw [(jet hq).dtau hs hx] at h1
  have h2 : pd a (X.H μ) q = μ * (pd a (fun q => X.ψ (X.r q)) q * (∑ b, q b * pd b X.r q) +
      X.ψ (X.r q) * pd a (fun q => ∑ b, q b * pd b X.r q) q) := by
    unfold H
    rw [coordPartial_const_mul, coordPartial_mul (cψd hq) (DifferentiableAt.fun_sum fun b _ => dt b)]
  rw [h2, h1, pd_ψ hq, tau_eq hq, H_eq μ hq]
  simp only [Pt.gl]
  change _ = μ * X.ψ (X.r q) / (pt X hq).s * (((1 / X.r q - (X.P q).trace) * (pt X hq).v a + (pt X hq).v a / X.r q - _ - _ + _) / _)
  change μ * (_ + X.ψ (X.r q) * (((pt X hq).v a / X.r q - _ - _ + _) / _)) = _
  field_simp
  ring

/-- **`H` is harmonic.** -/
theorem lap_H (μ : ℝ) (hq : q ∈ X.V) : ∑ l, pd l (pd l (X.H μ)) q = 0 := by
  set W : Fin D → Coord D → ℝ := fun a q => X.ψ (X.r q) * pd a X.r q with hW
  have cW : ∀ a, ∀ q ∈ X.V, ContDiffAt ℝ 2 (W a) q := fun a q hq => (cψ hq).mul (ddr hq a)
  have dW : ∀ a, ∀ q ∈ X.V, DifferentiableAt ℝ (W a) q := fun a q hq => (cW a q hq).differentiableAt (by norm_num)
  have ddW : ∀ b a, ∀ q ∈ X.V, DifferentiableAt ℝ (pd b (W a)) q := fun b a q hq => differentiableAt_coordPartial (cW a q hq) b
  have pW : ∀ b a, ∀ q ∈ X.V, pd b (W a) q = pd b (fun q => X.ψ (X.r q)) q * pd a X.r q + X.ψ (X.r q) * pd b (pd a X.r) q := by
    intro b a q hq
    simp only [hW]
    rw [coordPartial_mul (cψd hq) (ddr' hq a)]
  have curl : ∀ b a, ∀ q ∈ X.V, pd b (W a) q = pd a (W b) q := by
    intro b a q hq
    rw [pW b a q hq, pW a b q hq, pd_ψ hq, pd_ψ hq, pd_r hq, pd_r hq,
      coordPartial_comm ((X.smooth_r q hq).of_le (by norm_num)) b a]
    ring
  have div : ∀ q ∈ X.V, ∑ a, pd a (W a) q = 0 := by
    intro q hq
    have hs := s_ne hq
    have hr := X.r_ne q hq
    have e : ∀ a, pd a (W a) q = X.ψ (X.r q) * (1 / X.r q - (X.P q).trace) / (pt X hq).s ^ 2 * ((pt X hq).v a * (pt X hq).v a)
        + X.ψ (X.r q) * (jet hq).R a a := fun a => by
      rw [pW a a q hq, pd_ψ hq, pd_r hq]; simp only [jet]; field_simp
    have e1 : ∑ a, (jet hq).R a a = ((X.P q).trace - 1 / X.r q) / X.r q / (pt X hq).s := by
      rw [eq_div_iff hs, mul_comm]; exact (jet hq).lap_r hs
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, e1]
    rw [show ∑ a, (pt X hq).v a * (pt X hq).v a = (pt X hq).s / X.r q from (pt X hq).v_v]
    field_simp; ring
  have h1 : ∀ l, ∀ q ∈ X.V, pd l (X.H μ) q = μ * (W l q + ∑ a, q a * pd l (W a) q) := by
    intro l q hq
    have e : X.H μ = fun q => μ * ∑ a, q a * W a q := by
      funext q; simp only [H, hW, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e, coordPartial_const_mul, coordPartial_sum _ fun a _ => (dcoord a q).fun_mul (dW a q hq)]
    simp only [coordPartial_mul (dcoord _ q) (dW _ q hq), coordPartial_coord]
    congr 1
    rw [show W l q = ∑ a, if l = a then W a q else 0 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have h2 : ∀ l, pd l (pd l (X.H μ)) q = μ * (2 * pd l (W l) q + ∑ a, q a * pd a (pd l (W l)) q) := by
    intro l
    rw [coordPartial_congr_of_isOpen X.isOpen (h1 l) hq l, coordPartial_const_mul,
      coordPartial_add (dW l q hq) (DifferentiableAt.fun_sum fun a _ => (dcoord a q).fun_mul (ddW l a q hq)),
      coordPartial_sum _ fun a _ => (dcoord a q).fun_mul (ddW l a q hq)]
    simp only [coordPartial_mul (dcoord _ q) (ddW l _ q hq), coordPartial_coord]
    have e : ∀ a, pd l (pd l (W a)) q = pd a (pd l (W l)) q := fun a => by
      rw [coordPartial_congr_of_isOpen X.isOpen (curl l a) hq l, coordPartial_comm (cW l q hq) l a]
    congr 1
    rw [two_mul, add_assoc]
    congr 1
    rw [show pd l (W l) q = ∑ a, if l = a then pd l (W a) q else 0 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [e]; split_ifs with h <;> [(subst h; ring); ring]
  have h3 : ∀ a, ∑ l, pd a (pd l (W l)) q = 0 := fun a => by
    rw [← coordPartial_sum _ fun l _ => ddW l l q hq, coordPartial_congr_of_isOpen X.isOpen (h := fun _ => 0) div hq a,
      coordPartial_const]
  simp only [h2, ← Finset.mul_sum, Finset.sum_add_distrib, div q hq]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h3, mul_zero, Finset.sum_const_zero, add_zero]

/-! ## The metric -/

theorem eps_sq (a : Fin D) : X.eps a * X.eps a = 1 := by unfold eps; split_ifs <;> norm_num

theorem eps_sum {f : Fin D → ℝ} (hf : f X.o = 0) : ∑ a, X.eps a * f a = ∑ a, f a :=
  Finset.sum_congr rfl fun a _ => by
    unfold eps; split_ifs with h
    · rw [h, hf]; ring
    · ring

theorem pd_k (a b : Fin D) (hq : q ∈ X.V) : pd a (X.k b) q = pd a (X.K b) q := by
  unfold k; rw [coordPartial_add (dK hq b) (differentiableAt_const _), coordPartial_const, add_zero]

theorem v_o (hq : q ∈ X.V) : (pt X hq).v X.o = 0 := by
  simp only [Pt.v, pt, mulVec, dotProduct, transpose_apply, X.P_o q hq, zero_mul, Finset.sum_const_zero]

theorem B_o (hq : q ∈ X.V) (i : Fin D) : (pt X hq).B i X.o = 0 := by
  simp only [Pt.B, of_apply, v_o hq, mul_zero, zero_div, sub_zero]; exact X.P_o q hq i

theorem u_o (hq : q ∈ X.V) : (pt X hq).u X.o = 0 := by
  -- the time row of `P` vanishes on `K` because `K` has no time component
  have h3 : ∀ b, X.P q X.o b = 0 := by
    intro b
    have h4 := PdK hq b X.o
    rw [pd_Ko hq, add_zero] at h4
    by_contra hne
    have h5 := congrFun (congrFun (X.h1 q hq) X.o) X.o
    simp only [mul_apply, Matrix.smul_apply, Matrix.add_apply, transpose_apply, X.P_o q hq, add_zero, smul_zero] at h5
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (X.P q X.o j)).1 h5 b (Finset.mem_univ b)
    exact hne (mul_self_eq_zero.1 h6)
  simp only [Pt.u, pt, mulVec, dotProduct, h3, zero_mul, Finset.sum_const_zero]

theorem gl_o (hq : q ∈ X.V) : Pt.gl (pt X hq) X.o = 0 := by
  have hy : (pt X hq).y X.o = 0 := by
    simp only [Pt.y, pt, mulVec, dotProduct, transpose_apply, X.P_o q hq, zero_mul, Finset.sum_const_zero]
  simp only [Pt.gl, Pt.w_apply, v_o hq, u_o hq, hy]; ring

/-- The metric is of Kerr–Schild type: `dt + K` is null and geodesic. -/
theorem isKS (μ : ℝ) : IsKS X.eps (X.H μ) X.k X.V where
  isOpen := X.isOpen
  sq := eps_sq
  smoothH _ hq := smooth_H μ hq
  smoothk a q hq := ((X.smooth_K a q hq).of_le (by norm_num)).add contDiffAt_const
  null q hq := by
    have e : ∀ a, X.eps a * (X.k a q * X.k a q) = X.K a q * X.K a q - if a = X.o then 1 else 0 := fun a => by
      unfold eps k; split_ifs with h
      · rw [h, X.K_o q hq]; ring
      · ring
    simp only [e, Finset.sum_sub_distrib, X.unit q hq, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  geod q hq b := by
    simp only [pd_k _ b hq, pd_K hq]
    rw [eps_sum (f := fun a => X.k a q * (pt X hq).B b a) (by rw [B_o hq, mul_zero]), ← (pt X hq).B_K (s_ne hq) b]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold k; split_ifs with h
    · rw [h, B_o hq]; ring
    · simp only [pt]; ring

/-- **The rotating hole is vacuum**, in Kerr–Schild form, for every dimension and every matrix of spins. -/
theorem isVacuum (μ : ℝ) : IsVacuum (ksMetric X.eps (X.H μ) X.k) X.V := by
  intro p hp c j
  have hKS := isKS (X := X) μ
  have hs := s_ne hp
  have hr := X.r_ne p hp
  have dHr : ∀ q ∈ X.V, DifferentiableAt ℝ (X.H μ) q := fun q hq => hKS.dH hq
  refine ricci_ks_eq_zero hKS hp (Q := fun q => X.H μ q / X.r q) ?_ ?_ ?_ ?_ c j
  · intro q hq
    have h1 : Hdot X.eps (X.H μ) X.k q = X.H μ q * ∑ a, (pt X hq).K a * Pt.gl (pt X hq) a := by
      unfold Hdot; simp only [pd_H μ hq]
      rw [eps_sum (f := fun a => X.k a q * (X.H μ q * Pt.gl (pt X hq) a)) (by rw [gl_o hq]; ring), Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold k; split_ifs with h
      · rw [h, gl_o hq]; ring
      · simp only [pt]; ring
    have h2 : expan X.eps X.k q = ∑ a, (pt X hq).B a a := by
      unfold expan; simp only [pd_k _ _ hq, pd_K hq]
      exact eps_sum (f := fun a => (pt X hq).B a a) (B_o hq _)
    have h3 := Pt.flux (pt X hq) (s_ne hq)
    rw [h1, h2, ← mul_add, h3]; simp only [pt]; ring
  · have h0 : pd X.o (pd X.o (X.H μ)) p = 0 := by
      rw [coordPartial_congr_of_isOpen X.isOpen (h := fun _ => 0) (fun q hq => by rw [pd_H μ hq, gl_o hq, mul_zero]) hp,
        coordPartial_const]
    rw [eps_sum (f := fun l => pd l (pd l (X.H μ)) p) h0, lap_H μ hp]
  · intro a
    have h0 : pd X.o (pd X.o (X.k a)) p = 0 := by
      rw [coordPartial_congr_of_isOpen X.isOpen (h := fun _ => 0) (fun q hq => by rw [pd_k _ _ hq, pd_K hq, B_o hq]) hp,
        coordPartial_const]
    rw [eps_sum (f := fun l => pd l (X.H μ) p * pd l (X.k a) p) (by rw [pd_H μ hp, gl_o hp]; ring),
      eps_sum (f := fun l => pd l (pd l (X.k a)) p) h0]
    have e1 : ∀ l, pd l (X.H μ) p * pd l (X.k a) p = X.H μ p * (Pt.gl (pt X hp) l * (pt X hp).B a l) := fun l => by
      rw [pd_H μ hp, pd_k _ _ hp, pd_K hp]; ring
    have e2 : ∀ l, pd l (pd l (X.k a)) p = (jet hp).L a l l := fun l => by
      rw [coordPartial_congr_of_isOpen X.isOpen (fun q hq => pd_k l a hq) hp l]; rfl
    have e3 : pd a (fun q => X.H μ q / X.r q) p = X.H μ p * (Pt.gl (pt X hp) a / X.r p - (pt X hp).v a / (pt X hp).s / X.r p ^ 2) := by
      rw [coordPartial_div (dHr p hp) (dr hp) hr, pd_H μ hp, pd_r hp]; field_simp
    have h := (jet hp).maxwell hs a
    simp only [e1, e2, ← Finset.mul_sum, e3]
    rw [show X.r p = (pt X hp).r from rfl, ← h]; ring
  · intro a b
    simp only [pd_k _ _ hp, pd_K hp]
    rw [eps_sum (f := fun l => (pt X hp).B a l * (pt X hp).B b l) (by rw [B_o hp]; ring), (pt X hp).B_BT hs]
    rw [show X.r p = (pt X hp).r from rfl]; field_simp; ring

end RotData

end RH.GravityLaw.MyersPerryVacuum
