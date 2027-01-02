import Mathlib

/-!
# (I), part 4a: the characteristic polynomial of `x` is `(minpoly x)^{[L : F(x)]}`

Tom, 2027-01-02: "Go on to I.4".

On the ordered-root cover `X_a` the twisted Frobenius `σ ∘ Fr` is the Frobenius of a twisted form `Y_a` over `F`, whose `F`-points are
the `x ∈ L` with `charpoly_F(x) ≡ a (mod g)` (the Weil restriction of `𝔸¹` from `L`, cut by the cover's condition). The untwisted trace
formula (Stacks 03V2) then applies to `Y_a`. This file proves the identity that makes `#Y_a(F) = S_a(1)`, which Mathlib does not have:

* **`charpoly_blockDiagonal_const`**: `charpoly(diag(M, …, M)) = charpoly(M)^m`;
* **`charpoly_leftMulMatrix_eq`**: for any field extension `L/F` of finite degree and `x ∈ L` integral, in any basis of `L` over `F`,
  `charpoly(x) = (minpoly x)^{[L : F] / deg}`; through the tower `F ⊆ F(x) ⊆ L`, Mathlib's `smulTower_leftMulMatrix_algebraMap` (the
  matrix of `x` is block diagonal) and `charpoly_leftMulMatrix` (in a power basis it is the minimal polynomial).
-/

set_option autoImplicit false

noncomputable section

open Polynomial Matrix Algebra IntermediateField

namespace RH.ClassComparison

/-- **The characteristic polynomial of a constant block diagonal matrix.** -/
theorem charpoly_blockDiagonal_const {R : Type*} [CommRing R] {m o : Type*} [Fintype m] [DecidableEq m]
    [Fintype o] [DecidableEq o] (M : Matrix m m R) :
    (blockDiagonal fun _ : o => M).charpoly = M.charpoly ^ Fintype.card o := by
  unfold Matrix.charpoly
  have e : charmatrix (blockDiagonal fun _ : o => M) = blockDiagonal fun _ : o => charmatrix M := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [charmatrix_apply, blockDiagonal_apply]
    by_cases hk : k = k'
    · subst hk
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [hk]
  rw [e, det_blockDiagonal, Finset.prod_const, Finset.card_univ]

variable (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L] [FiniteDimensional F L]

/-- **`charpoly(x) = (minpoly x)^{[L : F] / deg}`**, in any basis of `L` over `F`. -/
theorem charpoly_leftMulMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F L) (x : L) :
    (leftMulMatrix b x).charpoly = (minpoly F x) ^ (Module.finrank F L / (minpoly F x).natDegree) := by
  classical
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  set K := F⟮x⟯ with hK
  let c := Module.finBasis K L
  -- the characteristic polynomial does not depend on the basis
  have e1 : (leftMulMatrix b x).charpoly = (Algebra.lmul F L x).charpoly := by
    rw [Algebra.leftMulMatrix_apply]; exact LinearMap.charpoly_toMatrix _ b
  have hx' : algebraMap K L (IntermediateField.AdjoinSimple.gen F x) = x := IntermediateField.AdjoinSimple.algebraMap_gen F x
  have e2 : (leftMulMatrix ((IntermediateField.adjoin.powerBasis hx).basis.smulTower c)
      (algebraMap K L (IntermediateField.AdjoinSimple.gen F x))).charpoly = (Algebra.lmul F L x).charpoly := by
    rw [hx', Algebra.leftMulMatrix_apply]; exact LinearMap.charpoly_toMatrix _ _
  rw [e1, ← e2]
  rw [smulTower_leftMulMatrix_algebraMap, charpoly_blockDiagonal_const, Fintype.card_fin]
  have h1 : (leftMulMatrix (IntermediateField.adjoin.powerBasis hx).basis
      (IntermediateField.AdjoinSimple.gen F x)).charpoly = minpoly F x := by
    exact (charpoly_leftMulMatrix (IntermediateField.adjoin.powerBasis hx)).trans (IntermediateField.minpoly_gen F x)
  rw [h1]
  congr 1
  have hd : Module.finrank F K = (minpoly F x).natDegree := IntermediateField.adjoin.finrank hx
  have hd0 : 0 < (minpoly F x).natDegree := minpoly.natDegree_pos hx
  rw [← Module.finrank_mul_finrank F K L, hd, Nat.mul_div_cancel_left _ hd0]

end RH.ClassComparison

#print axioms RH.ClassComparison.charpoly_blockDiagonal_const
#print axioms RH.ClassComparison.charpoly_leftMulMatrix_eq
