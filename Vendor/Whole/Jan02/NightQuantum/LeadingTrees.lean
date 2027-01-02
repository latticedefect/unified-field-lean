import Vendor.Whole.Jan01.NetworkTrees.MassTrees

/-!
# On a network the leading coefficient at the centre is a determinant, and it counts trees

**OpenAI's sentence** (curve XV; item 14 of `dag/plans/2026-12-31_openai_dec31_list.md`): the first coefficient of `L(A, s)` at the centre that is not zero is a determinant of the flow with its states at rest taken out. Here is the finite case, on the networks.

Take a network `B` whose rows add to `N`, and the polynomial `D(X) = det (X + N − B)` (`D`). `X = 0` is where light is: `N − B` takes a constant to 0.

* **`centre_zero`**: `D(0) = 0`.
* **`leading_is_trees`**: the coefficient of `X` in `D` is the number of rooted spanning trees, `Σ_j treeCount B j`. It is also the cusp determinant `Tr adj(N − B)` (`leading_is_cuspDet`), and, where the spectrum splits, the product of the gaps of all waves that are not light: `RH.ShtukaMassLaw.trace_adjugate_eq_prod`.
* **`one_light`**: if that number is not 0, then the constants are the only light there is, and **`order_one`**: the order of `D` at the centre is exactly 1.

**What was there**, used by name: `RH.ShtukaMassLaw.charpoly_coeff_one` (the linear coefficient is `Tr adj`, up to a sign) and Kirchhoff's theorem `RH.NetworkTrees.matrix_tree`. So half of `leading_is_trees` was there. At every prime level the number of trees has bounds that are not 0, `RH.HoleNetwork.trees_every_level`; that is not imported here.

**What it teaches.** The first coefficient counts the ways to join all places without a loop. If there is any such way, there is one light and the order at the centre is one. (For a network with several lights nothing is said here.)

**What it is not.** Nothing joins this to the coefficient of an elliptic curve in `RH.StrongBSD`. For a curve the determinant has infinitely many factors and has to be regularised, and that is not done.

**Triviality check.** Linear algebra. The content is that the two theorems of the tree are the two halves of the finite case.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.LeadingTrees

open Matrix Finset Polynomial RH.NetworkTrees

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- **The determinant of the network about light**: `det (X + N − B)`. -/
def D (B : Matrix ι ι R) (N : R) : R[X] := ((X + C N) • (1 : Matrix ι ι R[X]) - B.map C).det

theorem D_eq_charpoly (B : Matrix ι ι R) (N : R) : D B N = (-(N • (1 : Matrix ι ι R) - B)).charpoly := by
  rw [D, Matrix.charpoly]
  congr 1
  ext i j : 2
  by_cases h : i = j
  · subst h
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.map_apply, charmatrix_apply_eq, Matrix.neg_apply, C_neg, C_sub]
    ring_nf
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul, mul_zero, Matrix.map_apply, charmatrix_apply_ne _ _ _ h, Matrix.neg_apply, zero_sub, neg_neg]

variable (B : Matrix ι ι R) (N : R) (hrow : ∀ i, ∑ k, B i k = N)

include hrow

theorem constant_is_light : (N • (1 : Matrix ι ι R) - B) *ᵥ (fun _ => 1) = 0 := by
  funext i
  rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, mulVec, dotProduct]
  simp [hrow i]

/-- **The determinant is zero where light is.** -/
theorem centre_zero [Nonempty ι] : (D B N).coeff 0 = 0 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have h := congrArg (fun v => (N • (1 : Matrix ι ι R) - B).adjugate *ᵥ v) (constant_is_light B N hrow)
  simp only [mulVec_mulVec, adjugate_mul, mulVec_zero, smul_mulVec, one_mulVec] at h
  have d : (N • (1 : Matrix ι ι R) - B).det = 0 := by simpa using congrFun h i
  rw [D_eq_charpoly, coeff_zero_eq_eval_zero, eval_charpoly, map_zero, zero_sub, neg_neg, d]

/-- **The leading coefficient is the number of rooted spanning trees.** -/
theorem leading_is_trees [Nonempty ι] : (D B N).coeff 1 = ∑ j, treeCount B j := by
  have s : ((-1 : R) ^ (Fintype.card ι - 1)) * (-1) ^ (Fintype.card ι - 1) = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have a : (-(N • (1 : Matrix ι ι R) - B)).adjugate = (-1 : R) ^ (Fintype.card ι - 1) • (N • (1 : Matrix ι ι R) - B).adjugate := by
    rw [← adjugate_smul, neg_one_smul]
  rw [D_eq_charpoly, RH.ShtukaMassLaw.charpoly_coeff_one, a, trace_smul, smul_eq_mul, ← mul_assoc, s, one_mul, Matrix.trace]
  exact sum_congr rfl fun j _ => matrix_tree B N hrow j

/-- The same number is the cusp determinant of the mass laws. -/
theorem leading_is_cuspDet [Nonempty ι] : (D B N).coeff 1 = RH.ShtukaMassLaw.cuspDet N B := by
  rw [leading_is_trees B N hrow]
  exact (sum_congr rfl fun j _ => (matrix_tree B N hrow j).symm)

/-- **If there are trees, the constants are the only light.** -/
theorem one_light [IsDomain R] (h : ∑ j, treeCount B j ≠ 0) {v : ι → R} (hv : B *ᵥ v = N • v) (i j : ι) : v i = v j := by
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [← matrix_tree B N hrow k, adjugate_apply] at hk
  have w0 : (fun i => v i - v k) = 0 := by
    refine eq_zero_of_mulVec_eq_zero hk ?_
    funext i
    by_cases hi : i = k
    · subst hi
      rw [mulVec, updateRow_self]
      simp
    · rw [mulVec, updateRow_ne hi]
      have e : ∀ l, (N • (1 : Matrix ι ι R) - B) i l * (v l - v k) = (N • (1 : Matrix ι ι R) - B) i l * v l - (N • (1 : Matrix ι ι R) - B) i l * v k := fun l => by ring
      show ∑ l, (N • (1 : Matrix ι ι R) - B) i l * (v l - v k) = 0
      simp only [e, sum_sub_distrib, ← sum_mul]
      have a1 : ∑ l, (N • (1 : Matrix ι ι R) - B) i l * v l = 0 := by
        have : ((N • (1 : Matrix ι ι R) - B) *ᵥ v) i = 0 := by rw [sub_mulVec, smul_mulVec, one_mulVec, hv, sub_self]; rfl
        exact this
      have a2 : ∑ l, (N • (1 : Matrix ι ι R) - B) i l = 0 := by
        have := congrFun (constant_is_light B N hrow) i
        simpa only [mulVec, dotProduct, mul_one, Pi.zero_apply] using this
      rw [a1, a2, zero_mul, sub_zero]
  have hi := congrFun w0 i
  have hj := congrFun w0 j
  exact (sub_eq_zero.1 hi).trans (sub_eq_zero.1 hj).symm

/-- **If there are trees, the order at the centre is 1.** -/
theorem order_one [Nonempty ι] [IsDomain R] (h : ∑ j, treeCount B j ≠ 0) : (D B N).rootMultiplicity 0 = 1 := by
  have c1 : (D B N).coeff 1 ≠ 0 := by rw [leading_is_trees B N hrow]; exact h
  rw [rootMultiplicity_eq_natTrailingDegree']
  refine le_antisymm (natTrailingDegree_le_of_ne_zero c1) (le_natTrailingDegree (fun e => c1 (by rw [e, coeff_zero])) fun m hm => ?_)
  rw [Nat.lt_one_iff.1 hm]; exact centre_zero B N hrow

end RH.NightQuantum.LeadingTrees

#print axioms RH.NightQuantum.LeadingTrees.centre_zero
#print axioms RH.NightQuantum.LeadingTrees.leading_is_trees
#print axioms RH.NightQuantum.LeadingTrees.leading_is_cuspDet
#print axioms RH.NightQuantum.LeadingTrees.one_light
#print axioms RH.NightQuantum.LeadingTrees.order_one
