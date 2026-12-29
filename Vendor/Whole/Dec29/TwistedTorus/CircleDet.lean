import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The determinant of a lattice Laplacian over a circle of `t` steps

`A` is a symmetric matrix on the points `Y` of a slice, with eigenvalues `α ≥ m > 0`. On `t` slices glued into a circle, `lap t A = (2 − S − S⁻¹) ⊗ 1 + 1 ⊗ A`, `S` the step of the circle.

* `det_sub_step`: `det (y − S) = yᵗ − 1`.
* `det_lap`: `det (lap t A) = ∏_α (yᵗ − 1)² / yᵗ`, where `y + 1/y = 2 + α`, `y > 1`.
* **`lap_purity`**: `(det lap t A)² / det (lap (2t) A) ≥ 1 − 4 |Y| (1 + √m)^{−t}`.

Why it is here: the box at weak coupling is `1/det`, so this is the purity of the box at the period `t`: it tends to one when `t` grows at a fixed rate `log (1 + √m)`, faster than the number of points of the
slice.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTorus

open Matrix Real Finset

/-! ## One step of a circle -/

/-- The matrix of one step round the circle of `t` points: `(S f) i = f (i + 1)`. -/
def step (R : Type*) [Zero R] [One R] (t : ℕ) : Matrix (Fin t) (Fin t) R := fun i j => if j = finRotate t i then 1 else 0

theorem step_mulVec {R : Type*} [CommRing R] (t : ℕ) (f : Fin t → R) (i : Fin t) : (step R t *ᵥ f) i = f (finRotate t i) := by
  simp [step, mulVec, dotProduct]

theorem step_mul_transpose {R : Type*} [CommRing R] (t : ℕ) : step R t * (step R t)ᵀ = 1 := by
  ext i j
  rw [mul_apply, one_apply]
  simp [step, eq_comm]

/-- `det (y − S) = yᵗ − 1`, over `ℂ`. -/
theorem det_sub_step_complex {t : ℕ} (ht : 0 < t) (y : ℂ) : (y • (1 : Matrix (Fin t) (Fin t) ℂ) - step ℂ t).det = y ^ t - 1 := by
  set ζ := Complex.exp (2 * π * Complex.I / t) with hζ
  have hp : IsPrimitiveRoot ζ t := Complex.isPrimitiveRoot_exp t ht.ne'
  set V : Matrix (Fin t) (Fin t) ℂ := fun i j => (ζ ^ (j : ℕ)) ^ (i : ℕ) with hV
  have hVdet : V.det ≠ 0 := by
    have h1 : V = (vandermonde fun j : Fin t => ζ ^ (j : ℕ))ᵀ := by ext i j; simp [hV, vandermonde]
    rw [h1, det_transpose, det_vandermonde_ne_zero_iff]
    intro i j hij
    exact Fin.ext (hp.pow_inj i.2 j.2 hij)
  have hrot : ∀ (i j : Fin t), V (finRotate t i) j = ζ ^ (j : ℕ) * V i j := fun i j => by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have hz : (ζ ^ (j : ℕ)) ^ (s + 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
    by_cases hi : i = Fin.last s
    · subst hi
      rw [finRotate_last]
      simp only [hV, Fin.val_zero, pow_zero, Fin.val_last]
      rw [← pow_succ', hz]
    · have : ((finRotate (s + 1) i : Fin (s + 1)) : ℕ) = i + 1 := coe_finRotate_of_ne_last hi
      simp only [hV, this]
      rw [pow_succ']
  have hcomm : (y • (1 : Matrix (Fin t) (Fin t) ℂ) - step ℂ t) * V = V * diagonal fun j : Fin t => y - ζ ^ (j : ℕ) := by
    ext i j
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_diagonal]
    have : (step ℂ t * V) i j = V (finRotate t i) j := by simp [step, mul_apply]
    rw [Matrix.sub_apply, Matrix.smul_apply, this, hrot, smul_eq_mul]
    ring
  have h := congrArg det hcomm
  rw [det_mul, det_mul, det_diagonal, mul_comm (V.det)] at h
  have h2 := mul_right_cancel₀ hVdet h
  rw [h2]
  have h3 := congrArg (Polynomial.eval y) (Polynomial.X_pow_sub_one_eq_prod ht hp)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C] at h3
  rw [h3]
  refine Finset.prod_bij (fun j _ => ζ ^ (j : ℕ)) (fun j _ => ?_) (fun i _ j _ hij => Fin.ext (hp.pow_inj i.2 j.2 hij)) (fun η hη => ?_) fun j _ => rfl
  · rw [Polynomial.mem_nthRootsFinset ht, ← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  · have : NeZero t := ⟨ht.ne'⟩
    obtain ⟨i, hi, h⟩ := hp.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset ht 1).1 hη)
    exact ⟨⟨i, hi⟩, mem_univ _, h⟩

/-- **`det (y − S) = yᵗ − 1`.** -/
theorem det_sub_step {t : ℕ} (ht : 0 < t) (y : ℝ) : (y • (1 : Matrix (Fin t) (Fin t) ℝ) - step ℝ t).det = y ^ t - 1 := by
  have h := det_sub_step_complex ht (y : ℂ)
  have e : (y : ℂ) • (1 : Matrix (Fin t) (Fin t) ℂ) - step ℂ t = (y • (1 : Matrix (Fin t) (Fin t) ℝ) - step ℝ t).map (algebraMap ℝ ℂ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, step, one_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
  have h2 : ((y • (1 : Matrix (Fin t) (Fin t) ℝ) - step ℝ t).det : ℂ) = ((y ^ t - 1 : ℝ) : ℂ) := by
    push_cast; exact h
  exact_mod_cast h2

/-- `2 + α − S − S⁻¹`, the Laplacian of the circle plus a mass `α`. -/
def circ (t : ℕ) (α : ℝ) : Matrix (Fin t) (Fin t) ℝ := (α + 2) • 1 - step ℝ t - (step ℝ t)ᵀ

/-- For `α > 0` there is `y ≥ 1 + √α` with `y + 1/y = 2 + α`. -/
theorem exists_root_y {α : ℝ} (hα : 0 < α) : ∃ y : ℝ, 1 + √α ≤ y ∧ y ^ 2 + 1 = y * (α + 2) := by
  have h4 : 0 ≤ α ^ 2 + 4 * α := by positivity
  refine ⟨(α + 2 + √(α ^ 2 + 4 * α)) / 2, ?_, ?_⟩
  · have h1 : 2 * √α ≤ √(α ^ 2 + 4 * α) := by
      refine le_sqrt_of_sq_le ?_
      rw [mul_pow, sq_sqrt hα.le]; nlinarith [sq_nonneg α]
    linarith
  · have h2 := sq_sqrt h4
    nlinarith

theorem det_circ {t : ℕ} (ht : 0 < t) {α y : ℝ} (hy : 0 < y) (h : y ^ 2 + 1 = y * (α + 2)) : (circ t α).det = (y ^ t - 1) ^ 2 / y ^ t := by
  have h1 : (y • (1 : Matrix (Fin t) (Fin t) ℝ) - step ℝ t) * (y • (1 : Matrix (Fin t) (Fin t) ℝ) - step ℝ t)ᵀ = y • circ t α := by
    have h2 := step_mul_transpose (R := ℝ) t
    unfold circ
    rw [transpose_sub, transpose_smul, transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2, smul_sub, smul_sub, smul_smul, ← h]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, add_smul, one_smul, sq]
    abel
  have h3 := congrArg det h1
  rw [det_mul, det_transpose, det_sub_step ht, det_smul, Fintype.card_fin] at h3
  rw [eq_div_iff (pow_pos hy t).ne', sq, h3, mul_comm]

/-! ## A slice carried round the circle -/

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- `(2 − S − S⁻¹) ⊗ 1 + 1 ⊗ A`: the Laplacian on `t` slices glued into a circle. -/
def lap (t : ℕ) (A : Matrix Y Y ℝ) : Matrix (Fin t × Y) (Fin t × Y) ℝ :=
  Matrix.kroneckerMap (· * ·) (circ t 0) (1 : Matrix Y Y ℝ) + Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin t) (Fin t) ℝ) A

theorem det_lap (t : ℕ) {A : Matrix Y Y ℝ} (hA : A.IsHermitian) : (lap t A).det = ∏ i, (circ t (hA.eigenvalues i)).det := by
  set U : Matrix Y Y ℝ := (hA.eigenvectorUnitary : Matrix Y Y ℝ) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hs : A = U * diagonal hA.eigenvalues * star U := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hd : lap t (diagonal hA.eigenvalues) = blockDiagonal fun y => circ t (hA.eigenvalues y) := by
    ext ⟨i, y⟩ ⟨j, z⟩
    simp only [lap, Matrix.add_apply, kroneckerMap_apply, blockDiagonal_apply, one_apply, diagonal_apply, circ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, transpose_apply]
    by_cases h1 : y = z <;> by_cases h2 : i = j <;> simp [h1, h2] <;> ring
  have h1 : lap t A = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin t) (Fin t) ℝ) U * lap t (diagonal hA.eigenvalues) *
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin t) (Fin t) ℝ) (star U) := by
    unfold lap
    rw [Matrix.mul_add, Matrix.add_mul]
    simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hUU, ← hs]
  have h2 : (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin t) (Fin t) ℝ) U).det * (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin t) (Fin t) ℝ) (star U)).det = 1 := by
    rw [← det_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUU, Matrix.kroneckerMap_one_one _ (by simp) (by simp) (by simp), det_one]
  rw [h1, det_mul, det_mul, mul_right_comm, h2, one_mul, hd, det_blockDiagonal]

/-- The Laplacian of the glued slices is positive with `A`. -/
theorem det_lap_pos {t : ℕ} (ht : 0 < t) {A : Matrix Y Y ℝ} (hA : A.PosDef) : 0 < (lap t A).det := by
  rw [det_lap t hA.isHermitian]
  refine prod_pos fun i _ => ?_
  obtain ⟨y, hy, h⟩ := exists_root_y (hA.eigenvalues_pos i)
  have hs := sqrt_pos.2 (hA.eigenvalues_pos i)
  rw [det_circ ht (by linarith) h]
  have : 1 < y ^ t := one_lt_pow₀ (by linarith) ht.ne'
  exact div_pos (pow_pos (by linarith) 2) (by linarith)

/-- **The purity of the box at weak coupling, one eigenvalue at a time.** -/
theorem lap_purity {t : ℕ} (ht : 0 < t) {A : Matrix Y Y ℝ} (hA : A.PosDef) {m : ℝ} (hm : 0 < m) (hle : ∀ i, m ≤ hA.isHermitian.eigenvalues i) :
    1 - 4 * Fintype.card Y * ((1 + √m) ^ t)⁻¹ ≤ (lap t A).det ^ 2 / (lap (2 * t) A).det := by
  rw [det_lap t hA.isHermitian, det_lap (2 * t) hA.isHermitian, ← prod_pow, ← prod_div_distrib]
  set q := ((1 + √m) ^ t)⁻¹ with hq
  have hsm := sqrt_pos.2 hm
  have hb : 1 < (1 + √m) ^ t := one_lt_pow₀ (by linarith) ht.ne'
  have hq0 : 0 < q := inv_pos.2 (by linarith)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hb
  -- one eigenvalue
  have one : ∀ i, 1 - 4 * q ≤ (circ t (hA.isHermitian.eigenvalues i)).det ^ 2 / (circ (2 * t) (hA.isHermitian.eigenvalues i)).det ∧
      0 ≤ (circ t (hA.isHermitian.eigenvalues i)).det ^ 2 / (circ (2 * t) (hA.isHermitian.eigenvalues i)).det ∧
      (circ t (hA.isHermitian.eigenvalues i)).det ^ 2 / (circ (2 * t) (hA.isHermitian.eigenvalues i)).det ≤ 1 := fun i => by
    obtain ⟨y, hy, h⟩ := exists_root_y (hA.eigenvalues_pos i)
    have hs : √m ≤ √(hA.isHermitian.eigenvalues i) := sqrt_le_sqrt (hle i)
    have hy0 : 0 < y := by linarith
    rw [det_circ ht hy0 h, det_circ (by omega) hy0 h, mul_comm 2 t, pow_mul]
    set Q := y ^ t with hQ
    have hQb : (1 + √m) ^ t ≤ Q := pow_le_pow_left₀ (by linarith) (by linarith) t
    have hQ1 : 1 < Q := hb.trans_le hQb
    have e : ((Q - 1) ^ 2 / Q) ^ 2 / ((Q ^ 2 - 1) ^ 2 / Q ^ 2) = ((Q - 1) / (Q + 1)) ^ 2 := by
      have h1 : Q - 1 ≠ 0 := by linarith
      have h2 : Q + 1 ≠ 0 := by linarith
      have h3 : Q ≠ 0 := by linarith
      rw [show Q ^ 2 - 1 = (Q - 1) * (Q + 1) by ring]
      field_simp
    rw [e]
    refine ⟨?_, sq_nonneg _, pow_le_one₀ (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith))⟩
    have hqQ : Q⁻¹ ≤ q := inv_anti₀ (by linarith) hQb
    have h5 : 1 - 2 * Q⁻¹ ≤ (Q - 1) / (Q + 1) := by
      rw [le_div_iff₀ (by linarith)]
      have : Q⁻¹ * Q = 1 := inv_mul_cancel₀ (by linarith)
      nlinarith [inv_pos.2 (show 0 < Q by linarith)]
    have h6 : 0 ≤ (Q - 1) / (Q + 1) := div_nonneg (by linarith) (by linarith)
    nlinarith [inv_pos.2 (show 0 < Q by linarith), sq_nonneg (1 - (Q - 1) / (Q + 1))]
  -- the product
  set a : Y → ℝ := fun i => (circ t (hA.isHermitian.eigenvalues i)).det ^ 2 / (circ (2 * t) (hA.isHermitian.eigenvalues i)).det with ha
  have hprod : ∀ s : Finset Y, 1 - 4 * s.card * q ≤ ∏ i ∈ s, a i ∧ 0 ≤ ∏ i ∈ s, a i ∧ ∏ i ∈ s, a i ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      obtain ⟨a1, a2, a3⟩ := one i
      obtain ⟨b1, b2, b3⟩ := ih
      rw [prod_insert hi, card_insert_of_notMem hi]
      refine ⟨?_, mul_nonneg a2 b2, mul_le_one₀ a3 b2 b3⟩
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 a3) (sub_nonneg.2 b3)]
  exact (hprod univ).1

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.lap_purity
