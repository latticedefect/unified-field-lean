import Mathlib

/-!
# Waves with a fixed total: the state with the most room

A state of a wave over the places `ι` is a positive matrix `ρ`; its diagonal is what each place holds. Its room is `log det ρ`, the entropy of a wave with a bell curve of that spread, up to a constant. **`most_room`**: among all states with the same total, the one with the most room together with the gain `Σ l ρ` of the hops is `1/(β − l)` on each place and nothing between the places, and no other.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLagrangian

open Matrix Finset
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The room of a positive matrix is at most its trace less its size, and equal only for the matrix `1`. -/
theorem log_det_trace {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    Real.log A.det.re ≤ A.trace.re - Fintype.card ι ∧ (Real.log A.det.re = A.trace.re - Fintype.card ι → A = 1) := by
  let x := hA.isHermitian.eigenvalues
  have px : ∀ i, 0 < x i := hA.eigenvalues_pos
  have d : A.det.re = ∏ i, x i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    have : (∏ i, ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) = ((∏ i, hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by push_cast; rfl
    exact (congrArg Complex.re this).trans (Complex.ofReal_re _)
  have t : A.trace.re = ∑ i, x i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    have : (∑ i, ((hA.isHermitian.eigenvalues i : ℝ) : ℂ)) = ((∑ i, hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by push_cast; rfl
    exact (congrArg Complex.re this).trans (Complex.ofReal_re _)
  have s : ∑ i, (x i - 1) = A.trace.re - Fintype.card ι := by rw [Finset.sum_sub_distrib, t]; simp
  rw [← s, d, Real.log_prod fun i _ => (px i).ne']
  refine ⟨Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (px i), fun h => ?_⟩
  have e : ∀ i, x i = 1 := fun i => by
    by_contra hne
    have := Finset.sum_lt_sum (fun i _ => Real.log_le_sub_one_of_pos (px i)) ⟨i, Finset.mem_univ i, Real.log_lt_sub_one_of_pos (px i) hne⟩
    exact absurd h this.ne
  have z : diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) = (1 : Matrix ι ι ℂ) := by
    rw [← diagonal_one]; congr 1; funext i
    show ((x i : ℝ) : ℂ) = 1
    rw [e i]; norm_num
  rw [hA.isHermitian.spectral_theorem, z, map_one]

/-- The room of a state. -/
def room (ρ : Matrix ι ι ℂ) : ℝ := Real.log ρ.det.re

/-- What the hops give: the value `l` of each place times what it holds. -/
def gain (l : ι → ℝ) (ρ : Matrix ι ι ℂ) : ℝ := ∑ i, l i * (ρ i i).re

/-- The state at the price `β`: each place holds `1/(β − l)`. -/
def priced (l : ι → ℝ) (β : ℝ) : Matrix ι ι ℂ := diagonal fun i => ((1 / (β - l i) : ℝ) : ℂ)

theorem priced_total (l : ι → ℝ) (β : ℝ) : (priced l β).trace.re = ∑ i, 1 / (β - l i) := by
  rw [priced, trace_diagonal, Complex.re_sum]; exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

/-- **The state with the most room.** Among all states with one total, room and gain together are greatest for the state at a price, and for no other. -/
theorem most_room {l : ι → ℝ} {β : ℝ} (hl : ∀ i, l i < β) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (ht : ρ.trace.re = (priced l β).trace.re) :
    room ρ + gain l ρ ≤ room (priced l β) + gain l (priced l β) ∧ (room ρ + gain l ρ = room (priced l β) + gain l (priced l β) ↔ ρ = priced l β) := by
  have pos : ∀ i, 0 < β - l i := fun i => sub_pos.2 (hl i)
  let D : Matrix ι ι ℂ := diagonal fun i => ((√(β - l i) : ℝ) : ℂ)
  have Dh : Dᴴ = D := by
    rw [diagonal_conjTranspose]; congr 1; funext i; simp
  have Du : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, det_diagonal]
    exact (Finset.prod_ne_zero_iff.2 fun i _ => Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (pos i)).ne').isUnit
  have hA : (D * ρ * D).PosDef := by
    have h := hρ.conjTranspose_mul_mul_same (B := D) (Matrix.mulVec_injective_of_isUnit Du)
    rwa [Dh] at h
  have dD : D.det * D.det = ((∏ i, (β - l i) : ℝ) : ℂ) := by
    rw [det_diagonal, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (pos i).le]
  have ρr : ρ.det = (ρ.det.re : ℂ) := by
    have h := hρ.det_pos
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact (Complex.pos_iff.1 h).2.symm)
  have ρp : 0 < ρ.det.re := (Complex.pos_iff.1 hρ.det_pos).1
  have P : 0 < ∏ i, (β - l i) := Finset.prod_pos fun i _ => pos i
  have a : Real.log (D * ρ * D).det.re = ∑ i, Real.log (β - l i) + room ρ := by
    have : (D * ρ * D).det = (((∏ i, (β - l i)) * ρ.det.re : ℝ) : ℂ) := by
      rw [det_mul, det_mul, Complex.ofReal_mul, ← dD, ← ρr]; ring
    rw [this, Complex.ofReal_re, Real.log_mul P.ne' ρp.ne', Real.log_prod fun i _ => (pos i).ne', room]
  have b : (D * ρ * D).trace.re = β * ρ.trace.re - gain l ρ := by
    have : (D * ρ * D).trace = ∑ i, ((β - l i : ℝ) : ℂ) * ρ i i := by
      rw [trace]; refine Finset.sum_congr rfl fun i _ => ?_
      have q : ((β - l i : ℝ) : ℂ) = ((√(β - l i) : ℝ) : ℂ) * ((√(β - l i) : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (pos i).le]
      rw [diag_apply, mul_diagonal, diagonal_mul, q]; ring
    rw [this, Complex.re_sum, trace, Complex.re_sum, gain, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_ofReal_mul, diag_apply]; ring
  have r0 : room (priced l β) = -∑ i, Real.log (β - l i) := by
    have : (priced l β).det = ((∏ i, (1 / (β - l i)) : ℝ) : ℂ) := by rw [priced, det_diagonal, Complex.ofReal_prod]
    rw [room, this, Complex.ofReal_re, Real.log_prod fun i _ => (one_div_pos.2 (pos i)).ne', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [one_div, Real.log_inv]
  have g0 : β * (priced l β).trace.re - gain l (priced l β) = Fintype.card ι := by
    rw [priced_total, gain, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have : ∀ i, β * (1 / (β - l i)) - l i * (priced l β i i).re = 1 := fun i => by
      rw [priced, diagonal_apply_eq, Complex.ofReal_re]; have := (pos i).ne'; field_simp
    rw [Finset.sum_congr rfl fun i _ => this i]; simp
  obtain ⟨h1, h2⟩ := log_det_trace hA
  rw [a, b, ht] at h1 h2
  refine ⟨by linarith, fun h => ?_, fun h => by rw [h]⟩
  have one := h2 (by linarith)
  -- undo the scaling
  have inv : D * priced l β * D = 1 := by
    rw [priced, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]; congr 1
    have q := Real.mul_self_sqrt (pos i).le; have := (pos i).ne'
    calc √(β - l i) * (1 / (β - l i)) * √(β - l i) = (√(β - l i) * √(β - l i)) / (β - l i) := by ring
      _ = 1 := by rw [q]; exact div_self this
  have e := one.trans inv.symm
  exact (Du.mul_left_cancel (Du.mul_right_cancel e))

end RH.OneLagrangian

#print axioms RH.OneLagrangian.log_det_trace
#print axioms RH.OneLagrangian.most_room
