/-
  Vendor/Whole/Dec25/AmplituhedronABL/GrassmannJoin.lean

  The amplituhedron's objects on the tree's own Grassmannian (Tom 2026-12-25: "we have the grassmianian
  already before but yeah see if it joins").

  What the tree had, used here by name:
  * the Grassmann determinant over the primes, by degree: `RH.Sections.primeDiag`, `RH.WalkCounts.esym`,
    `RH.Sections.esym_diagonal`, `RH.Sections.esym_primeDiag` (sealed, 2026-11-15);
  * the Plücker coordinates as a matrix of minors and Cauchy–Binet: `Matrix.compound`,
    `Matrix.compound_diagonal`, `Matrix.cauchyBinet`, `enumSub`, `prod_enumSub`
    (`OAI.NumberTheory.Transcendence.Shared.Compound`, OpenAI's ERH port).

  The joins:
  1. `pluck C I`, the maximal minors of a `k × n` matrix `C`: the Plücker coordinates of its row space, a
     point of `Gr(k, n)`, each up to the sign of OpenAI's fixed enumeration `enumSub I` of the columns
     (any enumeration, not the increasing one). `pluckOrd C I`: the same minor with the columns in
     increasing order, for an ordered column type; `pluck_sq`: the two have the same square;
     `cauchyBinet_ord`: Cauchy–Binet in the increasing order.
  2. `pluck_mul_diagonal`: the torus acts on them by the Grassmann weights,
     `pluck (C * diagonal d) I = pluck C I * ∏_{x ∈ I} d x`. At `d p = p^{-s}` this is `primeDiag`
     (`pluck_mul_primeDiag`). It is the torus under which positroid varieties are invariant (the hypothesis
     "T-invariant" of the paper's Theorem 2.1).
  3. `trace_compound_diagonal`, `trace_compound_primeDiag`: the degree-`k` term of the tree's Grassmann
     determinant, `Σ_{T ⊆ S, #T = k} ∏_{p ∈ T} p^{-s}`, is the trace of that torus element on the Plücker
     coordinates, one term for each coordinate.
  4. `det_gram_diagonal`: for a point `C`, `det (C * diagonal d * Cᵀ) = Σ_I (pluck C I)² ∏_{x ∈ I} d x`: the
     same sum, each term weighted by the square of the point's Plücker coordinate, so supported on the
     bases of its matroid. `det_gram_diagonal_nonneg`: nonnegative for nonnegative weights.
  5. `pluck_mul`, `pluckOrd_mul`: the amplituhedron's map `C ↦ C * Z` on Plücker coordinates,
     `pluckOrd (C * Z) J = Σ_I pluckOrd C I * det Z_{I,J}`. `pluckOrd_mul_nonneg`, `pluckOrd_mul_pos`: a
     totally nonnegative `C` (maximal minors in increasing column order nonnegative) and a `Z` whose
     `k × k` minors are nonnegative give a totally nonnegative `C * Z`, and positive ones give `C * Z` of
     rank `k`. (The amplituhedron asks less of `Z`: its maximal minors positive. Under that hypothesis the
     image is not totally nonnegative and this file says nothing.)
  6. `commFieldOfField`: Henry's own field class `AmplituhedronABL.CommField` from a Mathlib field, so his
     ten field identities hold over `ℚ`, `ℝ`, `ℂ` (`gluing_transition_complex`).

  Not joined: his bounded affine permutations (`AmplituhedronABL.BAP`) have no counterpart in the tree. His
  `TNNPluckerData` takes a three-term relation and the basis exchange as a hypothesis (`exchange_plucker`);
  the relations themselves, for the maximal minors, are proved in `PluckerRelation` (`grassmannPlucker`,
  `plucker_three_term`, `interior_zero_loop`), whose `minor` is this file's `pluckOrd` on the increasing
  enumeration (`pluckOrd_eq_minor`).
-/

import OAI.NumberTheory.Transcendence.Shared.Compound
import Theorems.Thm_RH_Sections_esym_diagonal
import Theorems.Thm_RH_Sections_esym_primeDiag
import Vendor.Whole.Dec25.AmplituhedronABL.BasisL050AndAlgebra
import Vendor.Whole.Dec25.AmplituhedronABL.PluckerRelation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

set_option autoImplicit false

namespace RH.GrassmannJoin

open Matrix OAI.NumberTheory.Transcendence
open Set (powersetCard)

section Ring

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-- The Plücker coordinates of the row space of `C`: its maximal minors, one for each `k`-element set of
columns. -/
noncomputable def pluck (C : Matrix (Fin k) n R) (I : powersetCard n k) : R :=
  (C.submatrix id (enumSub I)).det

/-- **The torus acts on the Plücker coordinates by the Grassmann weights.** -/
theorem pluck_mul_diagonal (C : Matrix (Fin k) n R) (d : n → R) (I : powersetCard n k) :
    pluck (C * diagonal d) I = pluck C I * ∏ x ∈ I.val, d x := by
  unfold pluck
  have h : (C * diagonal d).submatrix id (enumSub I)
      = C.submatrix id (enumSub I) * diagonal (fun i => d (enumSub I i)) := by
    ext i j
    simp [Matrix.mul_diagonal]
  rw [h, det_mul, det_diagonal, prod_enumSub]

omit [DecidableEq n] in
/-- **The map `C ↦ C * Z` on Plücker coordinates** (Cauchy–Binet). -/
theorem pluck_mul {q : Type*} [Fintype q] [DecidableEq q] (C : Matrix (Fin k) n R) (Z : Matrix n q R)
    (J : powersetCard q k) :
    pluck (C * Z) J = ∑ I : powersetCard n k, pluck C I * (Z.submatrix (enumSub I) (enumSub J)).det := by
  unfold pluck
  have h : (C * Z).submatrix id (enumSub J) = C * Z.submatrix id (enumSub J) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, cauchyBinet]
  rfl

/-- **The weighted Gram determinant of a point of the Grassmannian** is the sum over the `k`-element sets
of the square of its Plücker coordinate times the Grassmann weight. -/
theorem det_gram_diagonal (C : Matrix (Fin k) n R) (d : n → R) :
    (C * diagonal d * Cᵀ).det = ∑ I : powersetCard n k, pluck C I ^ 2 * ∏ x ∈ I.val, d x := by
  rw [cauchyBinet (C * diagonal d) Cᵀ]
  refine Finset.sum_congr rfl fun I _ => ?_
  have h1 : ((C * diagonal d).submatrix id (enumSub I)).det = pluck C I * ∏ x ∈ I.val, d x :=
    pluck_mul_diagonal C d I
  have h2 : (Cᵀ.submatrix (enumSub I) id).det = pluck C I := by
    unfold pluck
    rw [← Matrix.transpose_submatrix, det_transpose]
  rw [h1, h2]
  ring

/-- The sum of the Grassmann weights over the `k`-element sets is the tree's elementary symmetric
function of the diagonal matrix (`RH.Sections.esym_diagonal`). -/
theorem sum_weights_eq_esym (d : n → R) (k : ℕ) :
    ∑ I : powersetCard n k, ∏ x ∈ I.val, d x = RH.WalkCounts.esym (diagonal d) k := by
  rw [RH.Sections.esym_diagonal]
  refine Finset.sum_bij (fun I _ => I.val) (by simp) (fun _ _ _ _ => Subtype.ext) ?_ (fun _ _ => rfl)
  intro s hs
  exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩

/-- **The degree-`k` term of the Grassmann determinant is the trace of the torus element on the Plücker
coordinates.** -/
theorem trace_compound_diagonal (d : n → R) (k : ℕ) :
    ((diagonal d).compound k).trace = RH.WalkCounts.esym (diagonal d) k := by
  rw [compound_diagonal, Matrix.trace_diagonal, sum_weights_eq_esym]

end Ring

section Primes

/-- The Plücker coordinates of a point over the primes of `S`, moved by the tree's `primeDiag`: each is
multiplied by `∏_{p ∈ I} p^{-s}`. -/
theorem pluck_mul_primeDiag (S : Finset ℕ) (s : ℂ) {k : ℕ} (C : Matrix (Fin k) S ℂ)
    (I : powersetCard S k) :
    pluck (C * RH.Sections.primeDiag S s) I = pluck C I * ∏ p ∈ I.val, ((p : ℕ) : ℂ) ^ (-s) :=
  pluck_mul_diagonal C _ I

/-- **The tree's Grassmann term over the primes** (`RH.Sections.esym_primeDiag`) is the trace of
`primeDiag` on the Plücker coordinates. -/
theorem trace_compound_primeDiag (S : Finset ℕ) (s : ℂ) (k : ℕ) :
    ((RH.Sections.primeDiag S s).compound k).trace
      = ∑ T ∈ Finset.powersetCard k S, ∏ p ∈ T, ((p : ℕ) : ℂ) ^ (-s) := by
  rw [← RH.Sections.esym_primeDiag]
  exact trace_compound_diagonal _ k

/-- The Gram determinant of a point over the primes of `S`, weighted by `primeDiag`. -/
theorem det_gram_primeDiag (S : Finset ℕ) (s : ℂ) {k : ℕ} (C : Matrix (Fin k) S ℂ) :
    (C * RH.Sections.primeDiag S s * Cᵀ).det
      = ∑ I : powersetCard S k, pluck C I ^ 2 * ∏ p ∈ I.val, ((p : ℕ) : ℂ) ^ (-s) :=
  det_gram_diagonal C _

end Primes

section Ordered

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [LinearOrder n] {k : ℕ}

omit [Fintype n] [LinearOrder n] in
/-- A member of `powersetCard n k` has `k` elements. -/
theorem card_val (I : powersetCard n k) : I.val.card = k := I.2

/-- The increasing enumeration of a `k`-element set of columns. -/
noncomputable def ordSub (I : powersetCard n k) : Fin k ↪ n :=
  (I.val.orderEmbOfFin (card_val I)).toEmbedding

omit [Fintype n] in
/-- OpenAI's enumeration of a set is the increasing one after a permutation. -/
theorem exists_perm_enumSub (I : powersetCard n k) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, enumSub I i = ordSub I (σ i) := by
  refine ⟨(enumSubEquiv I).trans (I.val.orderIsoOfFin (card_val I)).toEquiv.symm, fun i => ?_⟩
  show enumSub I i
    = (I.val.orderEmbOfFin (card_val I)) ((I.val.orderIsoOfFin (card_val I)).symm (enumSubEquiv I i))
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply, coe_enumSubEquiv]

omit [Fintype n] in
/-- A product of a column minor and the matching row minor does not depend on the enumeration. -/
theorem det_enumSub_mul (A : Matrix (Fin k) n R) (B : Matrix n (Fin k) R) (I : powersetCard n k) :
    (A.submatrix id (enumSub I)).det * (B.submatrix (enumSub I) id).det
      = (A.submatrix id (ordSub I)).det * (B.submatrix (ordSub I) id).det := by
  obtain ⟨σ, hσ⟩ := exists_perm_enumSub I
  have hA : A.submatrix id (enumSub I) = (A.submatrix id (ordSub I)).submatrix id σ := by
    ext i j
    simp [hσ j]
  have hB : B.submatrix (enumSub I) id = (B.submatrix (ordSub I) id).submatrix σ id := by
    ext i j
    simp [hσ i]
  rw [← det_mul, ← det_mul, hA, hB, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- **Cauchy–Binet with the columns in increasing order.** -/
theorem cauchyBinet_ord (A : Matrix (Fin k) n R) (B : Matrix n (Fin k) R) :
    (A * B).det
      = ∑ I : powersetCard n k, (A.submatrix id (ordSub I)).det * (B.submatrix (ordSub I) id).det := by
  rw [cauchyBinet]
  exact Finset.sum_congr rfl fun I _ => det_enumSub_mul A B I

/-- The Plücker coordinates with the columns in increasing order. -/
noncomputable def pluckOrd (C : Matrix (Fin k) n R) (I : powersetCard n k) : R :=
  (C.submatrix id (ordSub I)).det

omit [Fintype n] in
/-- `pluck` and `pluckOrd` differ by a sign. -/
theorem pluck_sq (C : Matrix (Fin k) n R) (I : powersetCard n k) : pluck C I ^ 2 = pluckOrd C I ^ 2 := by
  have h := det_enumSub_mul C Cᵀ I
  rw [← Matrix.transpose_submatrix, det_transpose, ← Matrix.transpose_submatrix, det_transpose] at h
  unfold pluck pluckOrd
  rw [sq, sq]
  exact h

omit [Fintype n] in
/-- `pluckOrd` is the `minor` of `PluckerRelation` on the increasing enumeration of the set. -/
theorem pluckOrd_eq_minor (C : Matrix (Fin k) n R) (I : powersetCard n k) :
    pluckOrd C I = minor C (ordSub I) :=
  rfl

/-- **The map `C ↦ C * Z` on Plücker coordinates, columns in increasing order.** -/
theorem pluckOrd_mul {q : Type*} [Fintype q] [LinearOrder q] (C : Matrix (Fin k) n R) (Z : Matrix n q R)
    (J : powersetCard q k) :
    pluckOrd (C * Z) J
      = ∑ I : powersetCard n k, pluckOrd C I * (Z.submatrix (ordSub I) (ordSub J)).det := by
  unfold pluckOrd
  have h : (C * Z).submatrix id (ordSub J) = C * Z.submatrix id (ordSub J) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, cauchyBinet_ord]
  rfl

end Ordered

section Order

variable {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-- For nonnegative weights the weighted Gram determinant of a real point is nonnegative. -/
theorem det_gram_diagonal_nonneg (C : Matrix (Fin k) n ℝ) (d : n → ℝ) (hd : ∀ x, 0 ≤ d x) :
    0 ≤ (C * diagonal d * Cᵀ).det := by
  rw [det_gram_diagonal]
  exact Finset.sum_nonneg fun I _ => mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun x _ => hd x)

end Order

section TotallyNonnegative

variable {n : Type*} [Fintype n] [LinearOrder n] {q : Type*} [Fintype q] [LinearOrder q] {k : ℕ}

/-- **Total nonnegativity is kept by `C ↦ C * Z`** when the `k × k` minors of `Z` are nonnegative. All
minors have their rows and columns in increasing order. -/
theorem pluckOrd_mul_nonneg (C : Matrix (Fin k) n ℝ) (Z : Matrix n q ℝ) (hC : ∀ I, 0 ≤ pluckOrd C I)
    (hZ : ∀ (I : powersetCard n k) (J : powersetCard q k),
      0 ≤ (Z.submatrix (ordSub I) (ordSub J)).det) (J : powersetCard q k) :
    0 ≤ pluckOrd (C * Z) J := by
  rw [pluckOrd_mul]
  exact Finset.sum_nonneg fun I _ => mul_nonneg (hC I) (hZ I J)

/-- **The image has rank `k`:** a totally nonnegative `C` with one positive Plücker coordinate, and a `Z`
whose `k × k` minors are positive, give every Plücker coordinate of `C * Z` positive. -/
theorem pluckOrd_mul_pos (C : Matrix (Fin k) n ℝ) (Z : Matrix n q ℝ) (hC : ∀ I, 0 ≤ pluckOrd C I)
    (I₀ : powersetCard n k) (hI₀ : 0 < pluckOrd C I₀)
    (hZ : ∀ (I : powersetCard n k) (J : powersetCard q k),
      0 < (Z.submatrix (ordSub I) (ordSub J)).det) (J : powersetCard q k) :
    0 < pluckOrd (C * Z) J := by
  rw [pluckOrd_mul]
  exact Finset.sum_pos' (fun I _ => mul_nonneg (hC I) (hZ I J).le)
    ⟨I₀, Finset.mem_univ _, mul_pos hI₀ (hZ I₀ J)⟩

end TotallyNonnegative

section Henry

/-- Henry's field class from a Mathlib field. A definition, not an instance. -/
@[reducible] def commFieldOfField (K : Type) [Field K] : AmplituhedronABL.CommField K where
  inv := fun a => a⁻¹
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  sub_eq_add_neg := sub_eq_add_neg
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  inv_mul_cancel := fun _ ha => inv_mul_cancel₀ ha
  zero_ne_one := zero_ne_one

/-- His gluing identity of Theorem 7.1 (`r₁ = 1`), over `ℂ`. -/
theorem gluing_transition_complex (t c1 cj : ℂ) (ht : t ≠ 0) :
    (0 - c1 * t⁻¹ * 1 = -t⁻¹ * c1) ∧ (c1 - c1 * t⁻¹ * t = 0) ∧ (cj - c1 * t⁻¹ * 0 = cj) :=
  @AmplituhedronABL.thm_7_1_r1_gluing_transition ℂ (commFieldOfField ℂ) t c1 cj ht

end Henry

end RH.GrassmannJoin

#print axioms RH.GrassmannJoin.trace_compound_primeDiag
#print axioms RH.GrassmannJoin.det_gram_diagonal
#print axioms RH.GrassmannJoin.cauchyBinet_ord
#print axioms RH.GrassmannJoin.pluckOrd_mul_pos
#print axioms RH.GrassmannJoin.gluing_transition_complex
