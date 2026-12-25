/-
  Vendor/Whole/Dec25/GrassmannLevels/Levels.lean

  The Grassmann levels of the tree, on the Plücker coordinates (Tom 2026-12-25: "what about our work and
  what it unlocks").

  The tree had the Grassmann determinant over the primes (`RH.Sections.grass`, `eulerDet`, `primeDiag`,
  `esym_primeDiag`, 2026-11-14/15), OpenAI's compound matrices and `cauchyBinet`, and three rows left open:
  ym_gap `PLAN.md` §G, G4 ("Higher Grassmann levels: the Gram determinant of `k` vectors, the `k`-th
  exterior power, and the trace identity", to do) and G3 ("the general minor needs the Cauchy–Schwarz
  inequality for the Gram determinant form", to do); and the register's item of 2026-10-22, "the Grassmann
  product's degree-2 Plücker defect `x_p x_q x_r x_s ≠ 0` (not a Grassmannian point)", which never reached
  Lean. With `GrassmannJoin` and `PluckerRelation` (2026-12-25) they are theorems.

  The levels (G4):
  * `trace_compound_eq_sum_minors`, **`trace_compound_eq_esym`**: for every square matrix `M`, the trace of
    `M` on the `k`-th compound (the `k`-th exterior power, in Plücker coordinates) is the tree's
    `RH.WalkCounts.esym M k`, the degree-`k` term of `det(1 − u M)`.
  * `compound_pow`, `trace_compound_pow`: the same for every power, `tr (∧ᵏ M)ʲ = e_k(Mʲ)`.
  * **`eulerDet_eq_sum_trace_compound`**: the Grassmann determinant over the primes,
    `∏_{p ∈ S} (1 − p^{-s})`, is `Σ_k (−1)^k tr ∧ᵏ(primeDiag S s)`: the alternating sum over the levels
    `Gr(k, S)` of the trace of the torus element `p ↦ p^{-s}`.

  Gram determinants (G4, G3):
  * `det_mul_transpose`: the determinant of the cross Gram matrix of two `k`-tuples of vectors is the inner
    product of their Plücker coordinates.
  * `det_gram_eq_sum_sq`, `det_gram_nonneg`: the Gram determinant of `k` vectors is the sum of the squares of
    its Plücker coordinates. `det_gram_two`: for two vectors it is `‖u‖² ‖v‖² − ⟪u, v⟫²`, ym_gap's `gramDet`
    in coordinates.
  * **`det_cross_gram_sq_le`**: Cauchy–Schwarz for Gram determinants,
    `det(A Bᵀ)² ≤ det(A Aᵀ) · det(B Bᵀ)`. This is the inequality G3 asks for, for real vectors in
    coordinates. On ym_gap's own `gramDet`, in a complex inner product space, it is
    `GramForm.norm_sq_crossGram_le`, beside this file.

  What the tree already had of Plücker and Cauchy–Binet, and how it sits under the general statements:
  * `DesertAngularKernel.plucker` (lattice collaboration, V110; vendored beside this file as
    `AngularKernel`): the relation for plane vectors. `coupling_eq_minor`: its `coupling` is the two-row
    `minor`. **`angular_plucker_of_three_term`**: it is `RH.GrassmannJoin.plucker_three_term` with two rows.
  * `Matrix.cauchyBinet`, `compound_mul` (OpenAI's ERH port): used by name throughout. The lattice
    collaboration's three-row `orderedSum_det3_mul` (`V312Triads`) is the same identity for three rows; not
    wired here.

  The Plücker defect (register, 2026-10-22):
  * **`grassmann_weights_defect`**: if six minors of a matrix equal the Grassmann weights `x_p x_q ∏ x_u`,
    then `x_a x_b x_c x_d (∏ x_u)² = 0`. The three-term relation turns the weights into `Q = 2 Q`.
  * **`primes_weights_not_plucker`**: over a set of primes no matrix has them: the weights `∏_{p ∈ T} p^{-s}`
    are the Plücker coordinates of no point of the Grassmannian, in any degree `k ≥ 2`. The degree-`k` term
    of the Grassmann determinant is the trace over all the coordinates (`trace_compound_eq_esym`), not the
    value at a point; a point enters with the squares of its own coordinates as weights
    (`RH.GrassmannJoin.det_gram_diagonal`).
-/

import Vendor.Whole.Dec25.AmplituhedronABL.GrassmannJoin
import Theorems.Thm_RH_Sections_sum_powerset_signed_prod
import Definitions.Def_U63_SectionsLevel
import Vendor.Whole.Dec25.GrassmannLevels.AngularKernel
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

set_option autoImplicit false

namespace RH.GrassmannLevels

open Matrix OAI.NumberTheory.Transcendence RH.GrassmannJoin
open Set (powersetCard)

section Levels

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace of the `k`-th compound is the sum of the principal `k × k` minors. -/
theorem trace_compound_eq_sum_minors (M : Matrix n n R) (k : ℕ) :
    (M.compound k).trace = ∑ s ∈ (Finset.univ : Finset n).powersetCard k,
      (M.submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, compound_apply]
  refine Finset.sum_bij (fun I _ => I.val) (by simp) (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · intro s hs
    exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
  · intro I _
    rw [← det_submatrix_equiv_self (enumSubEquiv I) (M.submatrix _ _)]
    rfl

/-- **The Grassmann levels.** The trace of `M` on the `k`-th compound is the tree's `esym M k`, the
degree-`k` term of `det(1 − u M)`. -/
theorem trace_compound_eq_esym (M : Matrix n n R) (k : ℕ) :
    (M.compound k).trace = RH.WalkCounts.esym M k := by
  rw [trace_compound_eq_sum_minors]
  unfold RH.WalkCounts.esym Matrix.charpolyRev
  have h : (1 - (Polynomial.X : Polynomial R) • M.map Polynomial.C)
      = 1 + (Polynomial.X : Polynomial R) • (-M).map Polynomial.C := by
    ext i j
    simp [sub_eq_add_neg]
  rw [h, Matrix.coeff_det_one_add_X_smul_eq_sum_minors, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hcard : Fintype.card s = k := by
    rw [Fintype.card_coe]
    exact (Finset.mem_powersetCard.mp hs).2
  rw [show (-M).submatrix (Subtype.val : s → n) (Subtype.val : s → n)
      = -(M.submatrix Subtype.val Subtype.val) from rfl, Matrix.det_neg, hcard, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul]
  simp

/-- The compound of a power is the power of the compound. -/
theorem compound_pow (M : Matrix n n R) (k j : ℕ) : (M ^ j).compound k = (M.compound k) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, compound_mul, ih, pow_succ]

/-- The trace identity at every level and every power: `tr (∧ᵏ M)ʲ = e_k(Mʲ)`. -/
theorem trace_compound_pow (M : Matrix n n R) (k j : ℕ) :
    ((M.compound k) ^ j).trace = RH.WalkCounts.esym (M ^ j) k := by
  rw [← compound_pow, trace_compound_eq_esym]

end Levels

section Primes

/-- **The Grassmann determinant over the primes is the alternating sum of the traces on the levels.** -/
theorem eulerDet_eq_sum_trace_compound (S : Finset ℕ) (s : ℂ) :
    RH.Sections.eulerDet S s
      = ∑ k ∈ Finset.range (S.card + 1),
          (-1 : ℂ) ^ k * ((RH.Sections.primeDiag S s).compound k).trace := by
  unfold RH.Sections.eulerDet
  rw [← RH.Sections.sum_powerset_signed_prod S (fun p => ((p : ℕ) : ℂ) ^ (-s)),
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (S.card + 1))
      (fun T hT => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT))))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trace_compound_primeDiag, Finset.mul_sum, Finset.powersetCard_eq_filter]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [(Finset.mem_filter.mp hT).2]

end Primes

section Gram

variable {n : Type*} [Fintype n] {k : ℕ}

/-- The determinant of the cross Gram matrix of two `k`-tuples of vectors is the inner product of their
Plücker coordinates. -/
theorem det_mul_transpose {R : Type*} [CommRing R] (A B : Matrix (Fin k) n R) :
    (A * Bᵀ).det = ∑ I : powersetCard n k, pluck A I * pluck B I := by
  rw [cauchyBinet A Bᵀ]
  refine Finset.sum_congr rfl fun I _ => ?_
  unfold pluck
  rw [← Matrix.transpose_submatrix, det_transpose]

/-- **The Gram determinant of `k` vectors is the sum of the squares of its Plücker coordinates.** -/
theorem det_gram_eq_sum_sq {R : Type*} [CommRing R] (A : Matrix (Fin k) n R) :
    (A * Aᵀ).det = ∑ I : powersetCard n k, pluck A I ^ 2 := by
  rw [det_mul_transpose]
  exact Finset.sum_congr rfl fun I _ => (sq _).symm

/-- The Gram determinant of `k` real vectors is nonnegative. -/
theorem det_gram_nonneg (A : Matrix (Fin k) n ℝ) : 0 ≤ (A * Aᵀ).det := by
  rw [det_gram_eq_sum_sq]
  exact Finset.sum_nonneg fun I _ => sq_nonneg _

/-- **Cauchy–Schwarz for Gram determinants.** -/
theorem det_cross_gram_sq_le (A B : Matrix (Fin k) n ℝ) :
    (A * Bᵀ).det ^ 2 ≤ (A * Aᵀ).det * (B * Bᵀ).det := by
  rw [det_mul_transpose, det_gram_eq_sum_sq, det_gram_eq_sum_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- For two vectors the Gram determinant is `‖u‖² ‖v‖² − ⟪u, v⟫²`. -/
theorem det_gram_two (A : Matrix (Fin 2) n ℝ) :
    (A * Aᵀ).det = (∑ i, A 0 i ^ 2) * (∑ i, A 1 i ^ 2) - (∑ i, A 0 i * A 1 i) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have h : ∑ i, A 1 i * A 0 i = ∑ i, A 0 i * A 1 i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h]
  simp only [sq]

end Gram

section Defect

/-- **The Plücker defect of the Grassmann weights.** If the six minors of the three-term relation equal
the weights `x p * x q * ∏ x (u i)`, then `x a * x b * x c * x d * (∏ x (u i))² = 0`. -/
theorem grassmann_weights_defect {R : Type*} [CommRing R] {n : Type*} {m : ℕ}
    (C : Matrix (Fin (m + 2)) n R) (x : n → R) (a b c d : n) (u : Fin m → n)
    (hac : minor C (Fin.cons a (Fin.cons c u)) = x a * x c * ∏ i, x (u i))
    (hbd : minor C (Fin.cons b (Fin.cons d u)) = x b * x d * ∏ i, x (u i))
    (hab : minor C (Fin.cons a (Fin.cons b u)) = x a * x b * ∏ i, x (u i))
    (hcd : minor C (Fin.cons c (Fin.cons d u)) = x c * x d * ∏ i, x (u i))
    (had : minor C (Fin.cons a (Fin.cons d u)) = x a * x d * ∏ i, x (u i))
    (hbc : minor C (Fin.cons b (Fin.cons c u)) = x b * x c * ∏ i, x (u i)) :
    x a * x b * x c * x d * (∏ i, x (u i)) ^ 2 = 0 := by
  have T := plucker_three_term C a b c d u
  rw [hac, hbd, hab, hcd, had, hbc] at T
  linear_combination -T

/-- **The Grassmann term of the primes is the Plücker vector of no matrix.** For a set `S` of primes, four
of them `a, b, c, d` and `m` more `u`, no matrix with `m + 2` rows has its six minors on `(p, q, u)` equal
to the weights `p^{-s} q^{-s} ∏ u_i^{-s}`. -/
theorem primes_weights_not_plucker (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (s : ℂ) {m : ℕ}
    (C : Matrix (Fin (m + 2)) S ℂ) (a b c d : S) (u : Fin m → S)
    (h : ∀ p q : S, minor C (Fin.cons p (Fin.cons q u))
      = ((p : ℕ) : ℂ) ^ (-s) * ((q : ℕ) : ℂ) ^ (-s) * ∏ i, (((u i : S) : ℕ) : ℂ) ^ (-s)) : False := by
  have hw : ∀ p : S, (((p : S) : ℕ) : ℂ) ^ (-s) ≠ 0 := fun p =>
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (hS p p.2).ne_zero))
  have H := grassmann_weights_defect C (fun p : S => ((p : ℕ) : ℂ) ^ (-s)) a b c d u
    (h a c) (h b d) (h a b) (h c d) (h a d) (h b c)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hw a) (hw b)) (hw c)) (hw d))
    (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ => hw (u i)))) H

end Defect

section Plane

/-- The matrix with two rows whose columns are the plane vectors `p i`. -/
def planeMatrix {n : Type*} (p : n → ℤ × ℤ) : Matrix (Fin 2) n ℤ :=
  Matrix.of ![fun i => (p i).1, fun i => (p i).2]

/-- The lattice collaboration's `DesertAngularKernel.coupling` is the two-row minor. -/
theorem coupling_eq_minor {n : Type*} (p : n → ℤ × ℤ) (i j : n) :
    DesertAngularKernel.coupling (p i) (p j) = minor (planeMatrix p) ![i, j] := by
  simp [minor, planeMatrix, DesertAngularKernel.coupling, Matrix.det_fin_two]
  ring

/-- **The tree's plane Plücker identity `DesertAngularKernel.plucker` is `plucker_three_term` with two
rows**: derived here from the general relation. -/
theorem angular_plucker_of_three_term (u v w z : ℤ × ℤ) :
    DesertAngularKernel.coupling u v * DesertAngularKernel.coupling w z
      - DesertAngularKernel.coupling u w * DesertAngularKernel.coupling v z
      + DesertAngularKernel.coupling u z * DesertAngularKernel.coupling v w = 0 := by
  have T := plucker_three_term (planeMatrix ![u, v, w, z]) 0 1 2 3 ![]
  simp [minor, planeMatrix, Matrix.det_fin_two] at T
  simp only [DesertAngularKernel.coupling]
  linear_combination -T

end Plane

end RH.GrassmannLevels

#print axioms RH.GrassmannLevels.trace_compound_eq_esym
#print axioms RH.GrassmannLevels.eulerDet_eq_sum_trace_compound
#print axioms RH.GrassmannLevels.det_cross_gram_sq_le
#print axioms RH.GrassmannLevels.primes_weights_not_plucker
#print axioms RH.GrassmannLevels.angular_plucker_of_three_term
