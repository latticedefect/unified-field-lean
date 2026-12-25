/-
  Vendor/Whole/Dec25/AmplituhedronABL/PluckerRelation.lean

  The Grassmann–Plücker relations for the maximal minors of a matrix (Tom 2026-12-25: "Prove Plücker").

  Searched first, all of disk: the tree had the Plücker relation of a rank-one kernel
  (`OAI.Bridge.Corner.collective_plucker`), a predicate on pair symbols (`Plucker`, OpenAI's BSD port), and
  the plane case (`DesertAngularKernel.plucker`); Mathlib has none. No relation for the maximal minors of a
  `k × n` matrix. Proved here over any commutative ring, on Mathlib only.

  * `minor C g`: the determinant of the columns `g 0, …, g (k-1)` of `C`, in that order.
  * `sum_mul_det_succAbove`: `k + 1` vectors in rank `k`. The alternating sum over the omitted column of
    (entry) × (minor of the rest) is zero.
  * **`grassmannPlucker`**: the exchange relation. For `k + 2` columns `y` and `k` columns `x` of a matrix
    with `k + 1` rows, `Σ_i (-1)^i · minor(y without y_i) · minor(y_i, x) = 0`.
  * `minor_cons_succAbove`: moving column `i` to the front costs `(-1)^i`.
  * **`plucker_three_term`**: `[a c u][b d u] = [a b u][c d u] + [a d u][b c u]`.
  * `plucker_three_term_insert`: the same with the fourth column `d = h j` left in its place inside
    `h`. No sign appears, so for increasing columns `a < b < c < h 0 < h 1 < …` all six minors are the
    minors in increasing order.
  * **`interior_zero_loop`**: for a real matrix, if the minor on `(b, h)` vanishes, the minors on `(a, h)`
    and `(c, h)` are positive, and the minors on `(a, b, h without h j)` and `(b, c, h without h j)` are
    nonnegative, then every maximal minor containing column `b` vanishes. This is the statement of
    Lemma 6.2 of Kias Henry's paper (Zenodo 10.5281/zenodo.25606793), for an actual matrix, with the basis
    exchange and the Plücker relation proved instead of assumed, and without his hypothesis on the first
    row.
  * `loopMatrix_loop`: the hypotheses of `interior_zero_loop` hold for an explicit `2 × 4` matrix, so it
    is not vacuous.
  * `henry_relation_fails`: the relation displayed in that paper's proof of Lemma 6.2 and assumed in his
    Lean (`TNNPluckerData.exchange_plucker`),
    `Δ_{0 r₁} Δ_{m t} + Δ_{0 t} Δ_{m r₁} = Δ_{0 m} Δ_{r₁ t}`, is not the Plücker relation: it fails for
    the totally positive matrix `!![1, 1, 1, 1; 0, 1, 2, 3]`, where the true relation
    `Δ_{0 r₁} Δ_{m t} = Δ_{0 m} Δ_{r₁ t} + Δ_{0 t} Δ_{m r₁}` holds (`plucker_example`). His lemma's
    conclusion is `interior_zero_loop`; with the true relation the contradiction is immediate.
-/

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace RH.GrassmannJoin

open Matrix

variable {R : Type*} [CommRing R] {n : Type*}

/-- The minor of `C` on the columns `g 0, …, g (k - 1)`, in that order. -/
def minor {k : ℕ} (C : Matrix (Fin k) n R) (g : Fin k → n) : R :=
  (C.submatrix id g).det

/-! ### Index lemmas -/

theorem cons_comp_succAbove_zero {l : ℕ} (p : n) (w : Fin l → n) :
    (Fin.cons p w : Fin (l + 1) → n) ∘ (0 : Fin (l + 1)).succAbove = w := by
  funext j
  simp

theorem cons_comp_succ_succAbove {l : ℕ} (p : n) (w : Fin (l + 1) → n) (i : Fin (l + 1)) :
    (Fin.cons p w : Fin (l + 2) → n) ∘ (Fin.succ i).succAbove = Fin.cons p (w ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun j' => ?_) j
  · simp
  · simp

/-! ### The exchange relation -/

/-- `k + 1` vectors in rank `k`: the alternating sum, over the omitted column, of its entry in a fixed row
times the minor of the remaining columns, is zero. -/
theorem sum_mul_det_succAbove {k : ℕ} (Y : Matrix (Fin k) (Fin (k + 1)) R) (r : Fin k) :
    ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * Y r i * (Y.submatrix id i.succAbove).det = 0 := by
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) R := Matrix.of (Fin.cons (Y r) fun s => Y s)
  have hrow : N 0 = N (Fin.succ r) := by
    funext j
    simp [N]
  have h0 : N.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero r).symm hrow
  rw [Matrix.det_succ_row_zero] at h0
  have hsub : ∀ j : Fin (k + 1), N.submatrix Fin.succ j.succAbove = Y.submatrix id j.succAbove := by
    intro j
    ext a b
    simp [N]
  have h00 : ∀ j : Fin (k + 1), N 0 j = Y r j := by
    intro j
    simp [N]
  simp only [hsub, h00] at h0
  exact h0

/-- **The Grassmann–Plücker relation.** For a matrix with `k + 1` rows, `k + 2` columns `y` and `k`
columns `x`: the alternating sum over `i` of the minor on `y` without `y i` times the minor on
`(y i, x)` is zero. -/
theorem grassmannPlucker {k : ℕ} (C : Matrix (Fin (k + 1)) n R) (y : Fin (k + 2) → n) (x : Fin k → n) :
    ∑ i : Fin (k + 2), (-1) ^ (i : ℕ) * minor C (y ∘ i.succAbove) * minor C (Fin.cons (y i) x) = 0 := by
  classical
  let Y : Matrix (Fin (k + 1)) (Fin (k + 2)) R := C.submatrix id y
  let F : Matrix (Fin (k + 1)) (Fin (k + 1)) R := C.submatrix id (Fin.cons (y 0) x)
  have hminor : ∀ c : n, minor C (Fin.cons c x) = Matrix.cramer F (fun r => C r c) 0 := by
    intro c
    rw [Matrix.cramer_apply]
    unfold minor
    congr 1
    ext r j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [F]
    · simp [F]
  have hvec : (∑ i : Fin (k + 2),
      ((-1) ^ (i : ℕ) * (Y.submatrix id i.succAbove).det) • (fun r => C r (y i))) = 0 := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← sum_mul_det_succAbove Y r]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Y, submatrix_apply, id_eq]
    ring
  calc ∑ i : Fin (k + 2), (-1) ^ (i : ℕ) * minor C (y ∘ i.succAbove) * minor C (Fin.cons (y i) x)
      = ∑ i : Fin (k + 2), Matrix.cramer F
          (((-1) ^ (i : ℕ) * (Y.submatrix id i.succAbove).det) • (fun r => C r (y i))) 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hminor, map_smul]
        rfl
    _ = Matrix.cramer F (∑ i : Fin (k + 2),
          ((-1) ^ (i : ℕ) * (Y.submatrix id i.succAbove).det) • (fun r => C r (y i))) 0 := by
        rw [map_sum, Finset.sum_apply]
    _ = 0 := by
        rw [hvec, map_zero]
        rfl

/-! ### Moving a column -/

/-- Moving column `i` to the front multiplies the minor by `(-1)^i`. -/
theorem minor_cons_succAbove {k : ℕ} (C : Matrix (Fin (k + 1)) n R) (f : Fin (k + 1) → n)
    (i : Fin (k + 1)) :
    minor C (Fin.cons (f i) (f ∘ i.succAbove)) = (-1) ^ (i : ℕ) * minor C f := by
  have h : (Fin.cons (f i) (f ∘ i.succAbove) : Fin (k + 1) → n) = f ∘ (Fin.cycleRange i).symm := by
    funext j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp
    · simp
  have hm : C.submatrix id (f ∘ (Fin.cycleRange i).symm)
      = (C.submatrix id f).submatrix id (Fin.cycleRange i).symm := rfl
  unfold minor
  rw [h, hm, Matrix.det_permute', Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  simp

/-- Exchanging the first two columns changes the sign. -/
theorem minor_swap {m : ℕ} (C : Matrix (Fin (m + 2)) n R) (p q : n) (u : Fin m → n) :
    minor C (Fin.cons p (Fin.cons q u)) = -minor C (Fin.cons q (Fin.cons p u)) := by
  have h := minor_cons_succAbove C (Fin.cons q (Fin.cons p u)) (Fin.succ 0)
  rw [cons_comp_succ_succAbove, cons_comp_succAbove_zero] at h
  simpa using h

/-- A column repeated among the others gives a zero minor. -/
theorem minor_cons_cons_self {m : ℕ} (C : Matrix (Fin (m + 2)) n R) (p : n) (u : Fin m → n) (j : Fin m) :
    minor C (Fin.cons (u j) (Fin.cons p u)) = 0 := by
  unfold minor
  refine Matrix.det_zero_of_column_eq (i := 0) (j := Fin.succ (Fin.succ j)) (Fin.succ_ne_zero _).symm ?_
  intro r
  simp

/-- With the column `h j` taken out of `h` and put second, the minor changes by `(-1)^j`. -/
theorem minor_cons_cons_succAbove {m : ℕ} (C : Matrix (Fin (m + 2)) n R) (p : n) (h : Fin (m + 1) → n)
    (j : Fin (m + 1)) :
    minor C (Fin.cons p (Fin.cons (h j) (h ∘ j.succAbove))) = (-1) ^ (j : ℕ) * minor C (Fin.cons p h) := by
  have h1 := minor_cons_succAbove C (Fin.cons p h) (Fin.succ j)
  rw [cons_comp_succ_succAbove] at h1
  rw [minor_swap]
  simp only [Fin.cons_succ, Fin.val_succ, pow_succ] at h1
  rw [h1]
  ring

/-! ### The three-term relation -/

/-- **The three-term Plücker relation.** `[a c u][b d u] = [a b u][c d u] + [a d u][b c u]`. -/
theorem plucker_three_term {m : ℕ} (C : Matrix (Fin (m + 2)) n R) (a b c d : n) (u : Fin m → n) :
    minor C (Fin.cons a (Fin.cons c u)) * minor C (Fin.cons b (Fin.cons d u))
      = minor C (Fin.cons a (Fin.cons b u)) * minor C (Fin.cons c (Fin.cons d u))
        + minor C (Fin.cons a (Fin.cons d u)) * minor C (Fin.cons b (Fin.cons c u)) := by
  have H := grassmannPlucker C (Fin.cons b (Fin.cons c (Fin.cons d u))) (Fin.cons a u)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at H
  have htail : ∑ j : Fin m, (-1 : R) ^ ((Fin.succ (Fin.succ (Fin.succ j)) : Fin (m + 3)) : ℕ)
      * minor C ((Fin.cons b (Fin.cons c (Fin.cons d u)) : Fin (m + 3) → n)
          ∘ (Fin.succ (Fin.succ (Fin.succ j))).succAbove)
      * minor C (Fin.cons ((Fin.cons b (Fin.cons c (Fin.cons d u)) : Fin (m + 3) → n)
          (Fin.succ (Fin.succ (Fin.succ j)))) (Fin.cons a u)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Fin.cons_succ]
    rw [minor_cons_cons_self]
    ring
  rw [htail] at H
  have e0 : ((Fin.cons b (Fin.cons c (Fin.cons d u)) : Fin (m + 3) → n) ∘ (0 : Fin (m + 3)).succAbove)
      = Fin.cons c (Fin.cons d u) := cons_comp_succAbove_zero _ _
  have e1 : ((Fin.cons b (Fin.cons c (Fin.cons d u)) : Fin (m + 3) → n) ∘ (Fin.succ 0).succAbove)
      = Fin.cons b (Fin.cons d u) := by
    rw [cons_comp_succ_succAbove, cons_comp_succAbove_zero]
  have e2 : ((Fin.cons b (Fin.cons c (Fin.cons d u)) : Fin (m + 3) → n)
      ∘ (Fin.succ (Fin.succ 0)).succAbove) = Fin.cons b (Fin.cons c u) := by
    rw [cons_comp_succ_succAbove, cons_comp_succ_succAbove, cons_comp_succAbove_zero]
  rw [e0, e1, e2] at H
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, one_mul, add_zero] at H
  rw [minor_swap C b a u, minor_swap C c a u, minor_swap C d a u] at H
  linear_combination H

/-- **The three-term relation with the fourth column left in place.** For `h` and a position `j` in it,
with `u` the columns of `h` other than `h j`:
`[a c u] · [b h] = [a b u] · [c h] + [a h] · [b c u]`. -/
theorem plucker_three_term_insert {m : ℕ} (C : Matrix (Fin (m + 2)) n R) (a b c : n)
    (h : Fin (m + 1) → n) (j : Fin (m + 1)) :
    minor C (Fin.cons a (Fin.cons c (h ∘ j.succAbove))) * minor C (Fin.cons b h)
      = minor C (Fin.cons a (Fin.cons b (h ∘ j.succAbove))) * minor C (Fin.cons c h)
        + minor C (Fin.cons a h) * minor C (Fin.cons b (Fin.cons c (h ∘ j.succAbove))) := by
  have T := plucker_three_term C a b c (h j) (h ∘ j.succAbove)
  rw [minor_cons_cons_succAbove C b h j, minor_cons_cons_succAbove C c h j,
    minor_cons_cons_succAbove C a h j] at T
  have hs : ((-1 : R) ^ (j : ℕ)) * ((-1) ^ (j : ℕ)) = 1 := by
    rw [← mul_pow]
    simp
  linear_combination ((-1 : R) ^ (j : ℕ)) * T
    - (minor C (Fin.cons a (Fin.cons c (h ∘ j.succAbove))) * minor C (Fin.cons b h)
        - minor C (Fin.cons a (Fin.cons b (h ∘ j.succAbove))) * minor C (Fin.cons c h)
        - minor C (Fin.cons a h) * minor C (Fin.cons b (Fin.cons c (h ∘ j.succAbove)))) * hs

/-! ### Real matrices: the loop lemma -/

/-- The two minors next to a vanishing one vanish, under nonnegativity. -/
theorem minor_eq_zero_of_nonneg {m : ℕ} (C : Matrix (Fin (m + 2)) n ℝ) (a b c : n)
    (h : Fin (m + 1) → n) (hb : minor C (Fin.cons b h) = 0) (ha : 0 < minor C (Fin.cons a h))
    (hc : 0 < minor C (Fin.cons c h)) (j : Fin (m + 1))
    (hab : 0 ≤ minor C (Fin.cons a (Fin.cons b (h ∘ j.succAbove))))
    (hbc : 0 ≤ minor C (Fin.cons b (Fin.cons c (h ∘ j.succAbove)))) :
    minor C (Fin.cons a (Fin.cons b (h ∘ j.succAbove))) = 0
      ∧ minor C (Fin.cons b (Fin.cons c (h ∘ j.succAbove))) = 0 := by
  have T := plucker_three_term_insert C a b c h j
  rw [hb, mul_zero] at T
  have h1 : 0 ≤ minor C (Fin.cons a (Fin.cons b (h ∘ j.succAbove))) * minor C (Fin.cons c h) :=
    mul_nonneg hab hc.le
  have h2 : 0 ≤ minor C (Fin.cons a h) * minor C (Fin.cons b (Fin.cons c (h ∘ j.succAbove))) :=
    mul_nonneg ha.le hbc
  have h1' : minor C (Fin.cons a (Fin.cons b (h ∘ j.succAbove))) * minor C (Fin.cons c h) = 0 := by
    linarith
  have h2' : minor C (Fin.cons a h) * minor C (Fin.cons b (Fin.cons c (h ∘ j.succAbove))) = 0 := by
    linarith
  exact ⟨(mul_eq_zero.mp h1').resolve_right hc.ne', (mul_eq_zero.mp h2').resolve_left ha.ne'⟩

/-- **A column whose minor vanishes between two positive ones is a loop.** For a real matrix with `m + 2`
rows, columns `a, b, c` and `m + 1` further columns `h`: if the minor on `(b, h)` is zero, the minors on
`(a, h)` and `(c, h)` are positive, and for every `j` the minors on `(a, b, h without h j)` and
`(b, c, h without h j)` are nonnegative, then every maximal minor that contains column `b` is zero. -/
theorem interior_zero_loop {m : ℕ} (C : Matrix (Fin (m + 2)) n ℝ) (a b c : n) (h : Fin (m + 1) → n)
    (hb : minor C (Fin.cons b h) = 0) (ha : 0 < minor C (Fin.cons a h))
    (hc : 0 < minor C (Fin.cons c h))
    (hab : ∀ j : Fin (m + 1), 0 ≤ minor C (Fin.cons a (Fin.cons b (h ∘ j.succAbove))))
    (hbc : ∀ j : Fin (m + 1), 0 ≤ minor C (Fin.cons b (Fin.cons c (h ∘ j.succAbove))))
    (x : Fin (m + 1) → n) : minor C (Fin.cons b x) = 0 := by
  have H := grassmannPlucker C (Fin.cons b (Fin.cons a h)) x
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at H
  have htail : ∑ j : Fin (m + 1), (-1 : ℝ) ^ ((Fin.succ (Fin.succ j) : Fin (m + 3)) : ℕ)
      * minor C ((Fin.cons b (Fin.cons a h) : Fin (m + 3) → n) ∘ (Fin.succ (Fin.succ j)).succAbove)
      * minor C (Fin.cons ((Fin.cons b (Fin.cons a h) : Fin (m + 3) → n) (Fin.succ (Fin.succ j))) x)
      = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [cons_comp_succ_succAbove, cons_comp_succ_succAbove, minor_swap,
      (minor_eq_zero_of_nonneg C a b c h hb ha hc j (hab j) (hbc j)).1]
    ring
  rw [htail] at H
  have e0 : ((Fin.cons b (Fin.cons a h) : Fin (m + 3) → n) ∘ (0 : Fin (m + 3)).succAbove)
      = Fin.cons a h := cons_comp_succAbove_zero _ _
  have e1 : ((Fin.cons b (Fin.cons a h) : Fin (m + 3) → n) ∘ (Fin.succ 0).succAbove)
      = Fin.cons b h := by
    rw [cons_comp_succ_succAbove, cons_comp_succAbove_zero]
  rw [e0, e1, hb] at H
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero] at H
  exact (mul_eq_zero.mp H).resolve_left ha.ne'

/-- A real `2 × 4` matrix whose column `1` is zero. -/
def loopMatrix : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 1, 0; 0, 0, 0, 1]

/-- `interior_zero_loop` is not vacuous: its hypotheses hold for `loopMatrix` with `(a, b, c) = (0, 1, 2)`
and `h = (3)`, and it returns that every minor containing column `1` is zero. -/
theorem loopMatrix_loop (x : Fin 1 → Fin 4) : minor loopMatrix (Fin.cons 1 x) = 0 :=
  interior_zero_loop loopMatrix 0 1 2 ![3]
    (by simp [minor, loopMatrix, Matrix.det_fin_two])
    (by simp [minor, loopMatrix, Matrix.det_fin_two])
    (by simp [minor, loopMatrix, Matrix.det_fin_two])
    (fun j => by simp [minor, loopMatrix, Matrix.det_fin_two])
    (fun j => by simp [minor, loopMatrix, Matrix.det_fin_two])
    x

/-! ### The relation displayed in Henry's Lemma 6.2 -/

/-- A totally positive `2 × 4` matrix: its minor on columns `i < j` is `j - i`. -/
def lineMatrix : Matrix (Fin 2) (Fin 4) ℤ := !![1, 1, 1, 1; 0, 1, 2, 3]

/-- The Plücker relation on it, columns `0 < 1 < 2 < 3`: `Δ₀₂ Δ₁₃ = Δ₀₁ Δ₂₃ + Δ₀₃ Δ₁₂`, that is `4 = 1 + 3`. -/
theorem plucker_example :
    minor lineMatrix ![0, 2] * minor lineMatrix ![1, 3]
      = minor lineMatrix ![0, 1] * minor lineMatrix ![2, 3]
        + minor lineMatrix ![0, 3] * minor lineMatrix ![1, 2] := by
  simp [minor, lineMatrix, Matrix.det_fin_two]

/-- The relation displayed in the proof of Lemma 6.2 of Henry's paper, with `(0, m, r₁, t) = (0, 1, 2, 3)`
and `T' = ∅`: `Δ₀₂ Δ₁₃ + Δ₀₃ Δ₁₂ = Δ₀₁ Δ₂₃`. On this matrix it reads `4 + 3 = 1`. -/
theorem henry_relation_fails :
    minor lineMatrix ![0, 2] * minor lineMatrix ![1, 3]
      + minor lineMatrix ![0, 3] * minor lineMatrix ![1, 2]
      ≠ minor lineMatrix ![0, 1] * minor lineMatrix ![2, 3] := by
  simp [minor, lineMatrix, Matrix.det_fin_two]

end RH.GrassmannJoin

#print axioms RH.GrassmannJoin.grassmannPlucker
#print axioms RH.GrassmannJoin.plucker_three_term
#print axioms RH.GrassmannJoin.plucker_three_term_insert
#print axioms RH.GrassmannJoin.interior_zero_loop
#print axioms RH.GrassmannJoin.loopMatrix_loop
#print axioms RH.GrassmannJoin.henry_relation_fails
