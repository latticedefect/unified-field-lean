import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.Core
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# The matrix of the spins

Coordinates of `ℝ^{2+(n+n)}` split as time, one axis, and `n` planes: `iT`, `iR`, `iY j`, `iF j`. The block matrices `blk`, the
antisymmetric matrix `spinJ a` that turns the `j`-th plane at rate `a j`, and the inverse `spinP a r` of `r − J` on space, with the
identity `2r P Pᵀ = P + Pᵀ`.

On the proof path: these supply `RotData` for the Myers–Perry hole with `n` arbitrary spins.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MyersPerryVacuum

open scoped BigOperators Matrix
open Matrix

variable {n : ℕ}

/-- The time index. -/
def iT (n : ℕ) : Fin (2 + (n + n)) := Fin.castAdd (n + n) 0
/-- The radial index in the hole's coordinates, the axis in Cartesian ones. -/
def iR (n : ℕ) : Fin (2 + (n + n)) := Fin.castAdd (n + n) 1
/-- The index of the `j`-th latitude, or of the first coordinate of the `j`-th plane. -/
def iY (j : Fin n) : Fin (2 + (n + n)) := Fin.natAdd 2 (Fin.castAdd n j)
/-- The index of the `j`-th phase, or of the second coordinate of the `j`-th plane. -/
def iF (j : Fin n) : Fin (2 + (n + n)) := Fin.natAdd 2 (Fin.natAdd n j)

theorem sumD {M : Type*} [AddCommMonoid M] (f : Fin (2 + (n + n)) → M) :
    ∑ a, f a = f (iT n) + f (iR n) + (∑ j, f (iY j) + ∑ j, f (iF j)) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_two]; rfl

theorem casesD {C : Fin (2 + (n + n)) → Prop} (hT : C (iT n)) (hR : C (iR n)) (hY : ∀ j, C (iY j)) (hF : ∀ j, C (iF j))
    (a : Fin (2 + (n + n))) : C a := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a
  · fin_cases i
    · exact hT
    · exact hR
  · exact Fin.addCases hY hF i

/-- The vector with components `t`, `z`, `x j`, `y j`. -/
def vec (t z : ℝ) (x y : Fin n → ℝ) : Fin (2 + (n + n)) → ℝ := Fin.append ![t, z] (Fin.append x y)

@[simp] theorem vec_T (t z : ℝ) (x y : Fin n → ℝ) : vec t z x y (iT n) = t := by simp [vec, iT]
@[simp] theorem vec_R (t z : ℝ) (x y : Fin n → ℝ) : vec t z x y (iR n) = z := by simp [vec, iR]
@[simp] theorem vec_Y (t z : ℝ) (x y : Fin n → ℝ) (j : Fin n) : vec t z x y (iY j) = x j := by
  rw [vec, iY, Fin.append_right, Fin.append_left]
@[simp] theorem vec_F (t z : ℝ) (x y : Fin n → ℝ) (j : Fin n) : vec t z x y (iF j) = y j := by
  rw [vec, iF, Fin.append_right, Fin.append_right]

@[simp] theorem iR_ne_iT : iR n ≠ iT n := by simp [iR, iT, Fin.ext_iff]
@[simp] theorem iY_ne_iT (j : Fin n) : iY j ≠ iT n := by simp [iY, iT, Fin.ext_iff]
@[simp] theorem iF_ne_iT (j : Fin n) : iF j ≠ iT n := by simp [iF, iT, Fin.ext_iff]
@[simp] theorem iT_ne_iR : iT n ≠ iR n := iR_ne_iT.symm
@[simp] theorem iT_ne_iY (j : Fin n) : iT n ≠ iY j := (iY_ne_iT j).symm
@[simp] theorem iT_ne_iF (j : Fin n) : iT n ≠ iF j := (iF_ne_iT j).symm
@[simp] theorem iY_ne_iR (j : Fin n) : iY j ≠ iR n := by simp [iY, iR, Fin.ext_iff]; omega
@[simp] theorem iF_ne_iR (j : Fin n) : iF j ≠ iR n := by simp [iF, iR, Fin.ext_iff]; omega
@[simp] theorem iR_ne_iY (j : Fin n) : iR n ≠ iY j := (iY_ne_iR j).symm
@[simp] theorem iR_ne_iF (j : Fin n) : iR n ≠ iF j := (iF_ne_iR j).symm
@[simp] theorem iY_ne_iF (j l : Fin n) : iY j ≠ iF l := by simp [iY, iF, Fin.ext_iff]; omega
@[simp] theorem iF_ne_iY (j l : Fin n) : iF j ≠ iY l := (iY_ne_iF l j).symm
@[simp] theorem iY_inj (j l : Fin n) : iY j = iY l ↔ j = l := by simp [iY, Fin.ext_iff]
@[simp] theorem iF_inj (j l : Fin n) : iF j = iF l ↔ j = l := by simp [iF, Fin.ext_iff]

/-- The splitting of the indices. -/
def eD (n : ℕ) : Fin (2 + (n + n)) ≃ Fin 2 ⊕ (Fin n ⊕ Fin n) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)

@[simp] theorem eD_T : eD n (iT n) = Sum.inl 0 := by simp [eD, iT]
@[simp] theorem eD_R : eD n (iR n) = Sum.inl 1 := by simp [eD, iR]
@[simp] theorem eD_Y (j : Fin n) : eD n (iY j) = Sum.inr (Sum.inl j) := by simp [eD, iY]
@[simp] theorem eD_F (j : Fin n) : eD n (iF j) = Sum.inr (Sum.inr j) := by
  simp only [eD, iF, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr]

/-- The matrix with entries `t`, `z` on time and axis and the `2 × 2` block `(A j, B j; C j, E j)` on the `j`-th plane. -/
def blk (t z : ℝ) (A B C E : Fin n → ℝ) : Matrix (Fin (2 + (n + n))) (Fin (2 + (n + n))) ℝ :=
  (fromBlocks (diagonal ![t, z]) 0 0 (fromBlocks (diagonal A) (diagonal B) (diagonal C) (diagonal E))).submatrix (eD n) (eD n)

theorem blk_mul (t z : ℝ) (A B C E : Fin n → ℝ) (t' z' : ℝ) (A' B' C' E' : Fin n → ℝ) :
    blk t z A B C E * blk t' z' A' B' C' E' = blk (t * t') (z * z') (fun j => A j * A' j + B j * C' j)
      (fun j => A j * B' j + B j * E' j) (fun j => C j * A' j + E j * C' j) (fun j => C j * B' j + E j * E' j) := by
  unfold blk
  rw [submatrix_mul_equiv, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, diagonal_mul_diagonal, diagonal_add]
  congr 3
  funext i; fin_cases i <;> rfl

theorem blk_transpose (t z : ℝ) (A B C E : Fin n → ℝ) : (blk t z A B C E)ᵀ = blk t z A C B E := by
  unfold blk; rw [transpose_submatrix, fromBlocks_transpose, fromBlocks_transpose]; simp

theorem blk_add (t z : ℝ) (A B C E : Fin n → ℝ) (t' z' : ℝ) (A' B' C' E' : Fin n → ℝ) :
    blk t z A B C E + blk t' z' A' B' C' E' = blk (t + t') (z + z') (fun j => A j + A' j) (fun j => B j + B' j)
      (fun j => C j + C' j) (fun j => E j + E' j) := by
  ext i k
  induction i using casesD <;> induction k using casesD <;> simp [blk, diagonal_apply] <;> split_ifs <;> simp

theorem blk_smul (c t z : ℝ) (A B C E : Fin n → ℝ) :
    c • blk t z A B C E = blk (c * t) (c * z) (fun j => c * A j) (fun j => c * B j) (fun j => c * C j) (fun j => c * E j) := by
  ext i k
  induction i using casesD <;> induction k using casesD <;>
    simp [blk, diagonal_apply]

theorem blk_one : (1 : Matrix (Fin (2 + (n + n))) (Fin (2 + (n + n))) ℝ) = blk 1 1 1 0 0 1 := by
  ext i k
  induction i using casesD <;> induction k using casesD <;>
    simp [blk, diagonal_apply, one_apply]

theorem blk_mulVec (t z : ℝ) (A B C E : Fin n → ℝ) (c : Fin (2 + (n + n)) → ℝ) :
    blk t z A B C E *ᵥ c = vec (t * c (iT n)) (z * c (iR n)) (fun j => A j * c (iY j) + B j * c (iF j))
      (fun j => C j * c (iY j) + E j * c (iF j)) := by
  funext i
  simp only [mulVec, dotProduct]
  rw [sumD]
  induction i using casesD <;> simp [blk, diagonal_apply]

theorem blk_trace (t z : ℝ) (A B C E : Fin n → ℝ) : (blk t z A B C E).trace = t + z + (∑ j, A j + ∑ j, E j) := by
  rw [trace, sumD]; simp [blk]

/-- The generator of the rotations with rate `a j` in the `j`-th plane. -/
def spinJ (a : Fin n → ℝ) : Matrix (Fin (2 + (n + n))) (Fin (2 + (n + n))) ℝ := blk 0 0 0 (fun j => -a j) a 0

/-- The inverse of `r − J` on space. -/
def spinP (a : Fin n → ℝ) (r : ℝ) : Matrix (Fin (2 + (n + n))) (Fin (2 + (n + n))) ℝ :=
  blk 0 (1 / r) (fun j => r / (r ^ 2 + a j ^ 2)) (fun j => -a j / (r ^ 2 + a j ^ 2)) (fun j => a j / (r ^ 2 + a j ^ 2))
    (fun j => r / (r ^ 2 + a j ^ 2))

theorem quadPos {r : ℝ} (hr : r ≠ 0) (x : ℝ) : 0 < r ^ 2 + x ^ 2 := by positivity

variable (a : Fin n → ℝ) {r : ℝ}

theorem spinJ_transpose : (spinJ a)ᵀ = -spinJ a := by
  rw [spinJ, blk_transpose, ← neg_one_smul ℝ, blk_smul]
  congr 1 <;> first | (funext j; simp) | simp

theorem spinP_inv (hr : r ≠ 0) : spinP a r * (r • (1 : Matrix (Fin (2 + (n + n))) (Fin (2 + (n + n))) ℝ) - spinJ a) =
    diagonal fun i => if i = iT n then 0 else 1 := by
  have h1 : (diagonal fun i => if i = iT n then (0 : ℝ) else 1) = blk 0 1 1 0 0 1 := by
    ext i k
    induction i using casesD <;> induction k using casesD <;>
      simp [blk, diagonal_apply, one_apply]
  rw [h1, sub_eq_add_neg, ← neg_one_smul ℝ (spinJ a), spinJ, blk_one, blk_smul, blk_smul, blk_add, spinP, blk_mul]
  have hp := fun j => (quadPos hr (a j)).ne'
  congr 1
  · ring
  · field_simp; ring
  all_goals (funext j; have := hp j; simp only [Pi.one_apply, Pi.zero_apply]; field_simp; ring)

theorem spinP_h1 (hr : r ≠ 0) : spinP a r * (spinP a r)ᵀ = (2 * r)⁻¹ • (spinP a r + (spinP a r)ᵀ) := by
  have hp := fun j => (quadPos hr (a j)).ne'
  rw [spinP, blk_transpose, blk_mul, blk_add, blk_smul]
  congr 1
  · ring
  · field_simp; ring
  all_goals (funext j; have := hp j; field_simp; ring)

theorem spinP_h2 (hr : r ≠ 0) : (spinP a r)ᵀ * spinP a r = (2 * r)⁻¹ • (spinP a r + (spinP a r)ᵀ) := by
  have hp := fun j => (quadPos hr (a j)).ne'
  rw [spinP, blk_transpose, blk_mul, blk_add, blk_smul]
  congr 1
  · ring
  · field_simp; ring
  all_goals (funext j; have := hp j; field_simp; ring)

theorem spinP_o (i : Fin (2 + (n + n))) : spinP a r i (iT n) = 0 := by
  induction i using casesD <;> simp [spinP, blk]

theorem spinP_trace : (spinP a r).trace = 1 / r + 2 * ∑ j, r / (r ^ 2 + a j ^ 2) := by
  rw [spinP, blk_trace]; ring

/-- `1/∏ (s² + a j²)`. -/
def psi (a : Fin n → ℝ) (s : ℝ) : ℝ := (∏ j, (s ^ 2 + a j ^ 2))⁻¹

theorem prod_ne (hr : r ≠ 0) : ∏ j, (r ^ 2 + a j ^ 2) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (quadPos hr (a j)).ne'

theorem contDiff_Pi (k : WithTop ℕ∞) : ContDiff ℝ k fun s : ℝ => ∏ j, (s ^ 2 + a j ^ 2) :=
  _root_.contDiff_prod fun j _ => (contDiff_id.pow 2).add contDiff_const

theorem psi_smooth (hr : r ≠ 0) : ContDiffAt ℝ 2 (psi a) r :=
  (contDiff_Pi a 2).contDiffAt.inv (prod_ne a hr)

theorem deriv_psi (hr : r ≠ 0) : deriv (psi a) r = psi a r * (1 / r - (spinP a r).trace) := by
  have hd : ∀ j, HasDerivAt (fun s : ℝ => s ^ 2 + a j ^ 2) (2 * r) r := fun j => by
    simpa using (hasDerivAt_pow 2 r).add_const (a j ^ 2)
  have h1 : logDeriv (fun s : ℝ => ∏ j, (s ^ 2 + a j ^ 2)) r = ∑ j, 2 * r / (r ^ 2 + a j ^ 2) := by
    rw [logDeriv_prod (s := Finset.univ) (f := fun j s => s ^ 2 + a j ^ 2) (fun j _ => (quadPos hr (a j)).ne')
      (fun j _ => (hd j).differentiableAt)]
    exact Finset.sum_congr rfl fun j _ => by rw [logDeriv_apply, (hd j).deriv]
  have h2 : deriv (fun s : ℝ => ∏ j, (s ^ 2 + a j ^ 2)) r = (∑ j, 2 * r / (r ^ 2 + a j ^ 2)) * ∏ j, (r ^ 2 + a j ^ 2) := by
    rw [← h1, logDeriv_apply, div_mul_cancel₀ _ (prod_ne a hr)]
  have h3 : HasDerivAt (psi a) (-(deriv (fun s : ℝ => ∏ j, (s ^ 2 + a j ^ 2)) r) / (∏ j, (r ^ 2 + a j ^ 2)) ^ 2) r :=
    (((contDiff_Pi a 1).differentiable (by norm_num) r).hasDerivAt).inv (prod_ne a hr)
  have hP := prod_ne a hr
  rw [h3.deriv, h2, spinP_trace, psi]
  have h4 : ∑ j, 2 * r / (r ^ 2 + a j ^ 2) = 2 * ∑ j, r / (r ^ 2 + a j ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h4]; field_simp; ring

end RH.GravityLaw.MyersPerryVacuum
