import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.Core

/-!
# Every turn that commutes with the spins of a hole leaves the hole alone

A rotating hole in `D` dimensions is given by one skew matrix `J`, its spins (`RH.GravityLaw.MyersPerryVacuum.RotData`, in Kerr–Schild coordinates `η + H k ⊗ k`). The tree had its Killing fields along time and along each plane of rotation by itself (`isKilling_orbit`).

* **`isKilling_turn`**: let `A` be any skew matrix that does not touch time and commutes with `J` (`Keeps`). Then the turn `q ↦ A q` is a Killing field of the hole, for every mass.
* `mixes_only_equal`: if `J² = −diag(b²)`, such an `A` has an entry between two directions only if their spins have the same size. So with spins of different sizes only the turns inside each plane are left, and with equal spins the planes may be turned into each other.

**The idea of the proof.** The hole is made of `r` and `K` by `q = (r − J) K`. A turn that commutes with `J` carries this relation to itself, so `r` does not change along it (`flow_r`), `K` is carried along (`flow_K`) and `H`, made from `r` and `q · ∂r`, does not change (`flow_H`).

Plan: nugget 18 of `dag/plans/2027-01-02_fresh_start_nuggets.md`, `reader_F.md` N1. The statement for `U(n)` is known (Gibbons, Lü, Page, Pope 2005); the proof here is from the tree's `RotData`.

**Triviality check.** It is the symmetry of the defining equation, differentiated. The one point that is not a substitution is `flow_H`, where the second derivatives of `r` are used in both orders.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightMatter.SpinIsometry

open Matrix RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.MyersPerryVacuum RH.GravityLaw.MyersPerryVacuum.RotData

variable {D : ℕ}

local notation "pd" => coordPartial

/-- **A turn that keeps the spins**: skew, commuting with the matrix of the spins, and not touching time. -/
structure Keeps (X : RotData D) (A : Matrix (Fin D) (Fin D) ℝ) : Prop where
  skew : ∀ i j, A i j + A j i = 0
  comm : A * X.J = X.J * A
  time : ∀ i, A i X.o = 0

variable {X : RotData D} {A : Matrix (Fin D) (Fin D) ℝ} {q : Coord D}

theorem Keeps.time' (h : Keeps X A) (j : Fin D) : A X.o j = 0 := by linarith [h.skew X.o j, h.time j]

/-- A skew matrix turns every vector at a right angle to itself. -/
theorem Keeps.self (h : Keeps X A) (w : Fin D → ℝ) : (A *ᵥ w) ⬝ᵥ w = 0 := by
  have t : Aᵀ = -A := by ext i j; rw [transpose_apply, neg_apply]; linarith [h.skew i j]
  have e : w ⬝ᵥ (A *ᵥ w) = -((A *ᵥ w) ⬝ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, t, neg_mulVec, neg_dotProduct]
  rw [dotProduct_comm] at e
  linarith

/-- The direction of the light, as a vector at one point. -/
def dir (X : RotData D) (q : Coord D) : Fin D → ℝ := fun a => X.K a q

/-! ## The relation is carried to itself -/

theorem carry (h : Keeps X A) (hq : q ∈ X.V) (j : Fin D) :
    (A *ᵥ q) j = X.r q * (A *ᵥ dir X q) j - ∑ b, X.J j b * (A *ᵥ dir X q) b := by
  have c1 : ∑ b, X.J j b * (A *ᵥ dir X q) b = (A *ᵥ (X.J *ᵥ dir X q)) j := by
    show (X.J *ᵥ (A *ᵥ dir X q)) j = _
    rw [mulVec_mulVec, mulVec_mulVec, h.comm]
  rw [c1]
  simp only [mulVec, dotProduct, dir]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e := X.rel q hq b
  by_cases hb : b = X.o
  · rw [hb, h.time]; ring
  · rw [if_neg hb] at e
    rw [e]; ring

/-- `P` takes the turned position to the turned direction. -/
theorem P_turn (h : Keeps X A) (hq : q ∈ X.V) : X.P q *ᵥ (A *ᵥ q) = A *ᵥ dir X q := by
  have hc : (A *ᵥ dir X q) X.o = 0 := by
    simp only [mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [h.time', zero_mul]
  funext i
  rw [← P_solve hq hc i]
  show ∑ j, X.P q i j * (A *ᵥ q) j = _
  exact Finset.sum_congr rfl fun j _ => by rw [carry h hq j]

theorem turn_v (h : Keeps X A) (hq : q ∈ X.V) : (A *ᵥ q) ⬝ᵥ (pt X hq).v = 0 := by
  rw [Pt.v, Pt.dot_PT]
  show (X.P q *ᵥ (A *ᵥ q)) ⬝ᵥ dir X q = 0
  rw [P_turn h hq, h.self]

/-! ## What does not change along the turn -/

/-- **The radius does not change.** -/
theorem flow_r (h : Keeps X A) (hq : q ∈ X.V) : ∑ a, (A *ᵥ q) a * pd a X.r q = 0 := by
  have e : ∀ a, (A *ᵥ q) a * pd a X.r q = (pt X hq).s⁻¹ * ((A *ᵥ q) a * (pt X hq).v a) := fun a => by rw [pd_r hq]; ring
  simp only [e, ← Finset.mul_sum]
  rw [show ∑ a, (A *ᵥ q) a * (pt X hq).v a = 0 from turn_v h hq, mul_zero]

/-- **The direction is carried along.** -/
theorem flow_K (h : Keeps X A) (hq : q ∈ X.V) (i : Fin D) : ∑ a, (A *ᵥ q) a * pd a (X.K i) q = (A *ᵥ dir X q) i := by
  have e : ∀ a, (A *ᵥ q) a * pd a (X.K i) q = (pt X hq).B i a * (A *ᵥ q) a := fun a => by rw [pd_K hq]; ring
  simp only [e]
  rw [Pt.B_mul, dotProduct_comm, turn_v h hq, mul_zero, zero_div, sub_zero]
  exact congrFun (P_turn h hq) i

/-- The derivative of a linear field. -/
theorem pd_lin (A : Matrix (Fin D) (Fin D) ℝ) (a b : Fin D) (q : Coord D) : pd a (fun q => (A *ᵥ q) b) q = A b a := by
  simp only [mulVec, dotProduct]
  rw [coordPartial_sum _ fun j _ => (dcoord j q).const_mul _]
  simp only [coordPartial_const_mul, coordPartial_coord]
  simp

theorem lin_diff (A : Matrix (Fin D) (Fin D) ℝ) (b : Fin D) (q : Coord D) : DifferentiableAt ℝ (fun q : Coord D => (A *ᵥ q) b) q := by
  simp only [mulVec, dotProduct]
  exact DifferentiableAt.fun_sum fun j _ => (dcoord j q).const_mul _

/-- `flow_r`, differentiated. -/
theorem flow_r_diff (h : Keeps X A) (hq : q ∈ X.V) (b : Fin D) : ∑ a, (A *ᵥ q) a * pd b (pd a X.r) q = -∑ a, A a b * pd a X.r q := by
  have e : pd b (fun q => ∑ a, (A *ᵥ q) a * pd a X.r q) q = 0 := by
    rw [coordPartial_congr_of_isOpen X.isOpen (h := fun _ => 0) (fun q hq => flow_r h hq) hq b, coordPartial_const]
  rw [coordPartial_sum _ fun a _ => (lin_diff A a q).fun_mul (ddr' hq a)] at e
  simp only [coordPartial_mul (lin_diff A _ q) (ddr' hq _), pd_lin, Finset.sum_add_distrib] at e
  linarith

/-- The radial derivative of the radius does not change. -/
theorem flow_tau (h : Keeps X A) (hq : q ∈ X.V) : ∑ a, (A *ᵥ q) a * pd a (fun q => ∑ b, q b * pd b X.r q) q = 0 := by
  have dt : ∀ b, DifferentiableAt ℝ (fun q : Coord D => q b * pd b X.r q) q := fun b => (dcoord b q).fun_mul (ddr' hq b)
  have e : ∀ a, pd a (fun q => ∑ b, q b * pd b X.r q) q = pd a X.r q + ∑ b, q b * pd a (pd b X.r) q := fun a => by
    rw [coordPartial_sum _ fun b _ => dt b]
    simp only [coordPartial_mul (dcoord _ q) (ddr' hq _), coordPartial_coord, Finset.sum_add_distrib]
    congr 1
    simp
  have sw : ∀ a b, pd a (pd b X.r) q = pd b (pd a X.r) q := fun a b => coordPartial_comm ((X.smooth_r q hq).of_le (by norm_num)) a b
  simp only [e, mul_add, Finset.sum_add_distrib, flow_r h hq, zero_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  have f : ∀ b, ∑ a, (A *ᵥ q) a * (q b * pd a (pd b X.r) q) = -∑ a, q b * (A a b * pd a X.r q) := fun b => by
    have g := flow_r_diff h hq b
    have l : ∑ a, (A *ᵥ q) a * (q b * pd a (pd b X.r) q) = q b * ∑ a, (A *ᵥ q) a * pd b (pd a X.r) q := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [sw a b]; ring
    rw [l, g, mul_neg, Finset.mul_sum]
  simp only [f, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  have g : ∑ a, ∑ b, q b * (A a b * pd a X.r q) = ∑ a, (A *ᵥ q) a * pd a X.r q := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [g, flow_r h hq, neg_zero]

/-- **The strength of the hole's field does not change.** -/
theorem flow_H (h : Keeps X A) (μ : ℝ) (hq : q ∈ X.V) : ∑ a, (A *ᵥ q) a * pd a (X.H μ) q = 0 := by
  have dt : DifferentiableAt ℝ (fun q : Coord D => ∑ b, q b * pd b X.r q) q := DifferentiableAt.fun_sum fun b _ => (dcoord b q).fun_mul (ddr' hq b)
  have e : ∀ a, pd a (X.H μ) q = μ * (pd a (fun q => X.ψ (X.r q)) q * (∑ b, q b * pd b X.r q) + X.ψ (X.r q) * pd a (fun q => ∑ b, q b * pd b X.r q) q) := fun a => by
    unfold H
    rw [coordPartial_const_mul, coordPartial_mul (cψd hq) dt]
  have f : ∀ a, (A *ᵥ q) a * pd a (X.H μ) q =
      μ * (deriv X.ψ (X.r q) * (∑ b, q b * pd b X.r q)) * ((A *ᵥ q) a * pd a X.r q) + μ * X.ψ (X.r q) * ((A *ᵥ q) a * pd a (fun q => ∑ b, q b * pd b X.r q) q) := fun a => by
    rw [e a, coordPartial_real_comp (dψ hq) (dr hq)]; ring
  simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, flow_r h hq, flow_tau h hq, mul_zero, add_zero]

/-! ## The Killing field -/

/-- **A turn that keeps the spins keeps the hole.** -/
theorem isKilling_turn (h : Keeps X A) (μ : ℝ) : IsKilling (ksMetric X.eps (X.H μ) X.k) (fun q => A *ᵥ q) X.V := by
  intro q hq i j
  have dH : DifferentiableAt ℝ (X.H μ) q := (smooth_H μ hq).differentiableAt (by norm_num)
  have dk : ∀ a, DifferentiableAt ℝ (X.k a) q := fun a => (dK hq a).add_const _
  have pk : ∀ m a, pd m (X.k a) q = pd m (X.K a) q := fun m a => by
    show pd m (fun q => X.K a q + _) q = _
    rw [coordPartial_add (dK hq a) (differentiableAt_const _), coordPartial_const, add_zero]
  have d : ∀ m, pd m (fun q => ksMetric X.eps (X.H μ) X.k q i j) q =
      (pd m (X.H μ) q * X.k i q + X.H μ q * pd m (X.K i) q) * X.k j q + X.H μ q * X.k i q * pd m (X.K j) q := fun m => by
    show pd m (fun q => (if i = j then X.eps i else 0) + X.H μ q * X.k i q * X.k j q) q = _
    rw [coordPartial_add (differentiableAt_const _) ((dH.fun_mul (dk i)).fun_mul (dk j)), coordPartial_const, zero_add,
      coordPartial_mul (dH.fun_mul (dk i)) (dk j), coordPartial_mul dH (dk i), pk, pk]
  have s1 : ∑ m, (A *ᵥ q) m * ((pd m (X.H μ) q * X.k i q + X.H μ q * pd m (X.K i) q) * X.k j q + X.H μ q * X.k i q * pd m (X.K j) q) =
      X.H μ q * ((A *ᵥ dir X q) i * X.k j q + X.k i q * (A *ᵥ dir X q) j) := by
    rw [← flow_K h hq i, ← flow_K h hq j]
    have e : ∀ m, (A *ᵥ q) m * ((pd m (X.H μ) q * X.k i q + X.H μ q * pd m (X.K i) q) * X.k j q + X.H μ q * X.k i q * pd m (X.K j) q) =
        X.k i q * X.k j q * ((A *ᵥ q) m * pd m (X.H μ) q) + X.H μ q * X.k j q * ((A *ᵥ q) m * pd m (X.K i) q) + X.H μ q * X.k i q * ((A *ᵥ q) m * pd m (X.K j) q) := fun m => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, flow_H h μ hq]
    ring
  have kA : ∀ l, ∑ m, X.k m q * A m l = -(A *ᵥ dir X q) l := fun l => by
    simp only [mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have t := h.skew m l
    by_cases hm : m = X.o
    · rw [hm, h.time', h.time]; ring
    · simp only [RotData.k, if_neg hm, dir]; linear_combination X.K m q * t
  have g : ∀ a b, ksMetric X.eps (X.H μ) X.k q a b = (if a = b then X.eps a else 0) + X.H μ q * X.k a q * X.k b q := fun _ _ => rfl
  have s2 : ∑ m, ksMetric X.eps (X.H μ) X.k q m j * A m i = X.eps j * A j i - X.H μ q * X.k j q * (A *ᵥ dir X q) i := by
    have e : ∀ m, ksMetric X.eps (X.H μ) X.k q m j * A m i = (if m = j then X.eps m * A m i else 0) + X.H μ q * X.k j q * (X.k m q * A m i) := fun m => by
      rw [g]; split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, kA, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have s3 : ∑ m, ksMetric X.eps (X.H μ) X.k q i m * A m j = X.eps i * A i j - X.H μ q * X.k i q * (A *ᵥ dir X q) j := by
    have e : ∀ m, ksMetric X.eps (X.H μ) X.k q i m * A m j = (if i = m then X.eps i * A m j else 0) + X.H μ q * X.k i q * (X.k m q * A m j) := fun m => by
      rw [g]; split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, kA, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have s4 : X.eps j * A j i + X.eps i * A i j = 0 := by
    have t := h.skew i j
    by_cases hi : i = X.o
    · rw [hi, h.time, h.time']; ring
    · by_cases hj : j = X.o
      · rw [hj, h.time, h.time']; ring
      · simp only [RotData.eps, if_neg hi, if_neg hj]; linarith
  show ∑ m, ((A *ᵥ q) m * pd m (fun q => ksMetric X.eps (X.H μ) X.k q i j) q + ksMetric X.eps (X.H μ) X.k q m j * pd i (fun q => (A *ᵥ q) m) q +
    ksMetric X.eps (X.H μ) X.k q i m * pd j (fun q => (A *ᵥ q) m) q) = 0
  simp only [d, pd_lin, Finset.sum_add_distrib]
  rw [s1, s2, s3]
  linear_combination s4

/-- **It turns into each other only directions whose spins have the same size.** -/
theorem mixes_only_equal {J A : Matrix (Fin D) (Fin D) ℝ} {b : Fin D → ℝ} (hJ : J * J = -diagonal fun i => b i ^ 2) (h : A * J = J * A) {i j : Fin D} (hA : A i j ≠ 0) : b i ^ 2 = b j ^ 2 := by
  have e : A * (J * J) = J * J * A := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, h, Matrix.mul_assoc]
  rw [hJ, Matrix.mul_neg, Matrix.neg_mul, neg_inj] at e
  have f := congrFun (congrFun e i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at f
  exact (mul_right_cancel₀ hA f).symm

end RH.NightMatter.SpinIsometry

end

#print axioms RH.NightMatter.SpinIsometry.flow_r
#print axioms RH.NightMatter.SpinIsometry.flow_K
#print axioms RH.NightMatter.SpinIsometry.flow_H
#print axioms RH.NightMatter.SpinIsometry.isKilling_turn
#print axioms RH.NightMatter.SpinIsometry.mixes_only_equal
