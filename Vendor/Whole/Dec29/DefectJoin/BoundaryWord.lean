import Vendor.Whole.Dec29.DefectJoin.TreeChain

/-!
# The boundary word of a triangulation in `SL₂(ℤ)`: `Π S T^{count_j} = −1`

**What the tree had**, used by name: the walk round the boundary of a triangulation in Popa–Zagier's moves (`walk`,
`walkStep`, `walk_around`, `TreeChain.lean`); `tri_bench` (the same relation as a bench of real lenses, `PenroseLenses.lean`).

* `toMat`, `stPow k = (0 −1; 1 k)`; **`stPow_eq`**: `stPow k = S Tᵏ` with `S = (0 −1; 1 0)`, `T = (1 1; 0 1)`.
* **`toMat_walkStep`**: a step of the walk is right multiplication by `S T^k`; `toMat_walk`: after `j` vertices the walk is the
  start times `S T^{c_0} ⋯ S T^{c_{j−1}}`.
* **`boundary_word`**: for every triangulation of every polygon, `Π_{j=0}^{n−1} S T^{count_j} = −1` in `SL₂(ℤ)`.
* **`quiddity_word`**: the same as `Π_j T^{count_j} S = Π_j (count_j −1; 1 0) = −1`, Conway and Coxeter's relation for the frieze
  whose quiddity row is the numbers of triangles at the vertices.

**What it teaches.** The amplituhedron's lens bench (`tri_bench`, real lenses of power `2 − count_j`) and Popa–Zagier's tree
moves are one word: walking round the polygon in the modular group, `S` crosses a side and `T^{count_j}` turns round the cusp
`v_j` through its triangles; once round is `−1`, the centre of `SL₂(ℤ)`.

**Triviality check.** `boundary_word` is Conway–Coxeter's theorem (1973), not new; `tri_bench` has it over `ℝ` as lenses. What
is proved here is that it is the walk on Popa–Zagier's tree (`walk_around`), integer matrices, with the base cancelled by its
inverse. `stPow_eq` and `quiddity_word` are rewritings of it in the generators.
-/

set_option autoImplicit false

namespace RH.DefectJoin

open RH.DeuringCount RH.PositiveGeometry Matrix

/-- A matrix `(a b; c d)` as a `2 × 2` integer matrix. -/
def toMat (γ : Quad) : Matrix (Fin 2) (Fin 2) ℤ := !![γ.1, γ.2.1; γ.2.2.1, γ.2.2.2]

/-- `S Tᵏ = (0 −1; 1 k)`. -/
def stPow (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, k]

/-- `S = (0 −1; 1 0)`. -/
def sMat : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]

/-- `T = (1 1; 0 1)`. -/
def tMat : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

theorem tMat_pow : ∀ k : ℕ, tMat ^ k = !![1, (k : ℤ); 0, 1]
  | 0 => by rw [pow_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp
  | k + 1 => by
    rw [pow_succ, tMat_pow k, tMat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- **`stPow k` is `S Tᵏ`.** -/
theorem stPow_eq (k : ℕ) : stPow k = sMat * tMat ^ k := by
  rw [tMat_pow, stPow, sMat]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem mulT_iter (γ : Quad) : ∀ k : ℕ,
    mulT^[k] γ = (γ.1, γ.2.1 + (k : ℤ) * γ.1, γ.2.2.1, γ.2.2.2 + (k : ℤ) * γ.2.2.1)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', mulT_iter γ k]
    simp only [mulT, Prod.mk.injEq, true_and]
    push_cast
    constructor <;> ring

/-- **A step of the walk is right multiplication by `S Tᵏ`.** -/
theorem toMat_walkStep (k : ℕ) (γ : Quad) : toMat (walkStep k γ) = toMat γ * stPow k := by
  rw [walkStep, mulT_iter]
  simp only [toMat, stPow, mulS]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- After `j` vertices the walk is its start times `S T^{c_0} ⋯ S T^{c_{j−1}}`. -/
theorem toMat_walk (T : Tri) (u w : ℤ × ℤ) : ∀ j : ℕ,
    toMat (walk T u w j) = toMat (walk T u w 0) * ((List.range j).map fun i => stPow (T.count i)).prod
  | 0 => by simp
  | j + 1 => by
    rw [show walk T u w (j + 1) = walkStep (T.count j) (walk T u w j) from rfl, toMat_walkStep, toMat_walk T u w j,
      List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_assoc]

theorem toMat_negQ (γ : Quad) : toMat (negQ γ) = -toMat γ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **The boundary word of every triangulation is `−1`**: `Π_{j=0}^{n−1} S T^{count_j} = −1` in `SL₂(ℤ)`. -/
theorem boundary_word (T : Tri) : ((List.range (T.sides + 1)).map fun i => stPow (T.count i)).prod = -1 := by
  set A := toMat (walk T (1, 0) (0, 1) 0) with hA
  set P := ((List.range (T.sides + 1)).map fun i => stPow (T.count i)).prod
  have h1 : A * P = -A := by
    rw [← toMat_walk, walk_around, toMat_negQ]
  have hA' : A = !![0, 1; -1, 0] := by
    rw [hA]; ext i j; fin_cases i <;> fin_cases j <;> simp [toMat, walk, quadOf]
  have hBA : !![0, -1; 1, 0] * A = 1 := by
    rw [hA']; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  calc P = !![0, -1; 1, 0] * A * P := by rw [hBA, one_mul]
    _ = !![0, -1; 1, 0] * (A * P) := mul_assoc _ _ _
    _ = -1 := by rw [h1, mul_neg, hBA]

/-- Conjugation commutes with products. -/
theorem prod_map_conj (P Q : Matrix (Fin 2) (Fin 2) ℤ) (hQP : Q * P = 1) (hPQ : P * Q = 1) :
    ∀ l : List (Matrix (Fin 2) (Fin 2) ℤ), (l.map fun x => P * x * Q).prod = P * l.prod * Q
  | [] => by simp [hPQ]
  | a :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_conj P Q hQP hPQ l, List.prod_cons]
    calc P * a * Q * (P * l.prod * Q) = P * a * (Q * P) * l.prod * Q := by simp only [mul_assoc]
      _ = P * (a * l.prod) * Q := by rw [hQP, mul_one]; simp only [mul_assoc]

/-- **Conway–Coxeter's relation for the frieze of a triangulation**: `Π_j (count_j −1; 1 0) = −1`. -/
theorem quiddity_word (T : Tri) :
    ((List.range (T.sides + 1)).map fun i => !![(T.count i : ℤ), -1; 1, 0]).prod = -1 := by
  have hconj : ∀ k : ℤ, !![k, -1; 1, 0] = !![0, 1; -1, 0] * stPow k * sMat := by
    intro k
    simp only [stPow, sMat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : sMat * !![0, 1; -1, 0] = 1 := by
    simp only [sMat]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : !![0, 1; -1, 0] * sMat = 1 := by
    simp only [sMat]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e : ((List.range (T.sides + 1)).map fun i => !![(T.count i : ℤ), -1; 1, 0]) =
      ((List.range (T.sides + 1)).map fun i => stPow (T.count i)).map fun x => !![0, 1; -1, 0] * x * sMat := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => hconj _
  rw [e, prod_map_conj _ _ h1 h2, boundary_word, mul_neg, mul_one, neg_mul, h2]

end RH.DefectJoin
