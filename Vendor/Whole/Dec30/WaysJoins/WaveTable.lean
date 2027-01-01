import Vendor.Whole.Dec30.WaysJoins.SecondRegge

/-!
# What two edges of a simplex give together

Tom, 2026-12-31: "Prove a long wave loads the lattice by its energy, as light does; position conditions later".

* `rest`, `sum_rest`: the three triangles with an edge. `pr`, `sum_pairs`: the ten edges of a simplex.
* **`both_table`**: what two edges of a simplex, `x` and `y`, give together to the second order of Regge's equation of the edge `e`, over both directions of each and both orders: `384 bothT e x y`, 1000 whole numbers of which 577 are not 0 and none is above 18. **`both_symm`**: they do not depend on the order of the three edges.

Fourth of the seven files of `LongWaveLoad.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. The three terms of an edge -/

/-- For each edge from `i` to `j`: the third vertex of a triangle with it, and the other two. -/
def restL : List (List (Fin 5 × Fin 5 × Fin 5)) := [
  [], [(2, 3, 4), (3, 2, 4), (4, 2, 3)], [(1, 3, 4), (3, 1, 4), (4, 1, 3)], [(1, 2, 4), (2, 1, 4), (4, 1, 2)], [(1, 2, 3), (2, 1, 3), (3, 1, 2)],
  [(2, 3, 4), (3, 2, 4), (4, 2, 3)], [], [(0, 3, 4), (3, 0, 4), (4, 0, 3)], [(0, 2, 4), (2, 0, 4), (4, 0, 2)], [(0, 2, 3), (2, 0, 3), (3, 0, 2)],
  [(1, 3, 4), (3, 1, 4), (4, 1, 3)], [(0, 3, 4), (3, 0, 4), (4, 0, 3)], [], [(0, 1, 4), (1, 0, 4), (4, 0, 1)], [(0, 1, 3), (1, 0, 3), (3, 0, 1)],
  [(1, 2, 4), (2, 1, 4), (4, 1, 2)], [(0, 2, 4), (2, 0, 4), (4, 0, 2)], [(0, 1, 4), (1, 0, 4), (4, 0, 1)], [], [(0, 1, 2), (1, 0, 2), (2, 0, 1)],
  [(1, 2, 3), (2, 1, 3), (3, 1, 2)], [(0, 2, 3), (2, 0, 3), (3, 0, 2)], [(0, 1, 3), (1, 0, 3), (3, 0, 1)], [(0, 1, 2), (1, 0, 2), (2, 0, 1)], []]
def rest (i j : Fin 5) : List (Fin 5 × Fin 5 × Fin 5) := restL.getD (5 * i.val + j.val) []

theorem rest_five (i j l m n : Fin 5) : five i j l m n = decide ((l, m, n) ∈ rest i j) := by
  have := all_five (p := fun i j l m n => five i j l m n == decide ((l, m, n) ∈ rest i j)) (by decide +kernel) i j l m n
  exact eq_of_beq this

theorem rest_nodup : ∀ i j, (rest i j).Nodup := by decide +kernel

theorem sum_rest {M : Type*} [AddCommMonoid M] (i j : Fin 5) (f : Fin 5 → Fin 5 → Fin 5 → M) : (∑ l, ∑ m, ∑ n, if five i j l m n then f l m n else 0) = ((rest i j).map fun t => f t.1 t.2.1 t.2.2).sum := by
  rw [← List.sum_toFinset (fun t : Fin 5 × Fin 5 × Fin 5 => f t.1 t.2.1 t.2.2) (rest_nodup i j)]
  have e : (rest i j).toFinset = Finset.univ.filter fun t : Fin 5 × Fin 5 × Fin 5 => five i j t.1 t.2.1 t.2.2 = true := by
    ext ⟨l, m, n⟩; simp [rest_five]
  rw [e, Finset.sum_filter, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type]

/-! ## 2. The ten edges -/

/-- The ten edges of a simplex. -/
def pr : Fin 10 → Fin 5 × Fin 5 := ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

theorem sum_pairs {M : Type*} [AddCommMonoid M] (g : Fin 5 → Fin 5 → M) (g0 : ∀ p, g p p = 0) : ∑ p, ∑ q, g p q = ∑ x, (g (pr x).1 (pr x).2 + g (pr x).2 (pr x).1) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, pr]
  simp [g0]; abel

/-- What two edges give to Regge's equation of a third, with every edge in both directions and in both orders. -/
def bothZ (e x y : Fin 10) : ℤ :=
  let k := fun i j p q r s => ((rest i j).map fun t => twoZ i j t.1 t.2.1 t.2.2 p q r s + twoZ i j t.1 t.2.1 t.2.2 r s p q).sum
  let k2 := fun p q r s => k (pr e).1 (pr e).2 p q r s + k (pr e).2 (pr e).1 p q r s
  let k3 := fun r s => k2 (pr x).1 (pr x).2 r s + k2 (pr x).2 (pr x).1 r s
  k3 (pr y).1 (pr y).2 + k3 (pr y).2 (pr y).1

/-- The same numbers over 384, written out: for each of the ten edges a table of ten rows. -/
def bothL : List (List (List ℤ)) := [
[[18, -9, -9, -9, -9, -9, -9, 6, 6, 6],
   [-9, 0, 6, 6, 0, 6, 6, 0, 0, -6],
   [-9, 6, 0, 6, 6, 0, 6, 0, -6, 0],
   [-9, 6, 6, 0, 6, 6, 0, -6, 0, 0],
   [-9, 0, 6, 6, 0, 6, 6, 0, 0, -6],
   [-9, 6, 0, 6, 6, 0, 6, 0, -6, 0],
   [-9, 6, 6, 0, 6, 6, 0, -6, 0, 0],
   [6, 0, 0, -6, 0, 0, -6, 0, 0, 0],
   [6, 0, -6, 0, 0, -6, 0, 0, 0, 0],
   [6, -6, 0, 0, -6, 0, 0, 0, 0, 0]],
  [[-9, 0, 6, 6, 0, 6, 6, 0, 0, -6],
   [0, 3, -1, -1, 0, 0, 0, -1, -1, 3],
   [6, -1, -1, -9, 0, 0, -6, -3, 3, 3],
   [6, -1, -9, -1, 0, -6, 0, 3, -3, 3],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [6, 0, 0, -6, 0, 0, -6, 0, 0, 0],
   [6, 0, -6, 0, 0, -6, 0, 0, 0, 0],
   [0, -1, -3, 3, 0, 0, 0, -1, -3, 3],
   [0, -1, 3, -3, 0, 0, 0, -3, -1, 3],
   [-6, 3, 3, 3, 0, 0, 0, 3, 3, 3]],
  [[-9, 6, 0, 6, 6, 0, 6, 0, -6, 0],
   [6, -1, -1, -9, 0, 0, -6, -3, 3, 3],
   [0, -1, 3, -1, 0, 0, 0, -1, 3, -1],
   [6, -9, -1, -1, -6, 0, 0, 3, 3, -3],
   [6, 0, 0, -6, 0, 0, -6, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [6, -6, 0, 0, -6, 0, 0, 0, 0, 0],
   [0, -3, -1, 3, 0, 0, 0, -1, 3, -3],
   [-6, 3, 3, 3, 0, 0, 0, 3, 3, 3],
   [0, 3, -1, -3, 0, 0, 0, -3, 3, -1]],
  [[-9, 6, 6, 0, 6, 6, 0, -6, 0, 0],
   [6, -1, -9, -1, 0, -6, 0, 3, -3, 3],
   [6, -9, -1, -1, -6, 0, 0, 3, 3, -3],
   [0, -1, -1, 3, 0, 0, 0, 3, -1, -1],
   [6, 0, -6, 0, 0, -6, 0, 0, 0, 0],
   [6, -6, 0, 0, -6, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [-6, 3, 3, 3, 0, 0, 0, 3, 3, 3],
   [0, -3, 3, -1, 0, 0, 0, 3, -1, -3],
   [0, 3, -3, -1, 0, 0, 0, 3, -3, -1]],
  [[-9, 0, 6, 6, 0, 6, 6, 0, 0, -6],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [6, 0, 0, -6, 0, 0, -6, 0, 0, 0],
   [6, 0, -6, 0, 0, -6, 0, 0, 0, 0],
   [0, 0, 0, 0, 3, -1, -1, -1, -1, 3],
   [6, 0, 0, -6, -1, -1, -9, -3, 3, 3],
   [6, 0, -6, 0, -1, -9, -1, 3, -3, 3],
   [0, 0, 0, 0, -1, -3, 3, -1, -3, 3],
   [0, 0, 0, 0, -1, 3, -3, -3, -1, 3],
   [-6, 0, 0, 0, 3, 3, 3, 3, 3, 3]],
  [[-9, 6, 0, 6, 6, 0, 6, 0, -6, 0],
   [6, 0, 0, -6, 0, 0, -6, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [6, -6, 0, 0, -6, 0, 0, 0, 0, 0],
   [6, 0, 0, -6, -1, -1, -9, -3, 3, 3],
   [0, 0, 0, 0, -1, 3, -1, -1, 3, -1],
   [6, -6, 0, 0, -9, -1, -1, 3, 3, -3],
   [0, 0, 0, 0, -3, -1, 3, -1, 3, -3],
   [-6, 0, 0, 0, 3, 3, 3, 3, 3, 3],
   [0, 0, 0, 0, 3, -1, -3, -3, 3, -1]],
  [[-9, 6, 6, 0, 6, 6, 0, -6, 0, 0],
   [6, 0, -6, 0, 0, -6, 0, 0, 0, 0],
   [6, -6, 0, 0, -6, 0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [6, 0, -6, 0, -1, -9, -1, 3, -3, 3],
   [6, -6, 0, 0, -9, -1, -1, 3, 3, -3],
   [0, 0, 0, 0, -1, -1, 3, 3, -1, -1],
   [-6, 0, 0, 0, 3, 3, 3, 3, 3, 3],
   [0, 0, 0, 0, -3, 3, -1, 3, -1, -3],
   [0, 0, 0, 0, 3, -3, -1, 3, -3, -1]],
  [[6, 0, 0, -6, 0, 0, -6, 0, 0, 0],
   [0, -1, -3, 3, 0, 0, 0, -1, -3, 3],
   [0, -3, -1, 3, 0, 0, 0, -1, 3, -3],
   [-6, 3, 3, 3, 0, 0, 0, 3, 3, 3],
   [0, 0, 0, 0, -1, -3, 3, -1, -3, 3],
   [0, 0, 0, 0, -3, -1, 3, -1, 3, -3],
   [-6, 0, 0, 0, 3, 3, 3, 3, 3, 3],
   [0, -1, -1, 3, -1, -1, 3, 6, -2, -2],
   [0, -3, 3, 3, -3, 3, 3, -2, -2, -6],
   [0, 3, -3, 3, 3, -3, 3, -2, -6, -2]],
  [[6, 0, -6, 0, 0, -6, 0, 0, 0, 0],
   [0, -1, 3, -3, 0, 0, 0, -3, -1, 3],
   [-6, 3, 3, 3, 0, 0, 0, 3, 3, 3],
   [0, -3, 3, -1, 0, 0, 0, 3, -1, -3],
   [0, 0, 0, 0, -1, 3, -3, -3, -1, 3],
   [-6, 0, 0, 0, 3, 3, 3, 3, 3, 3],
   [0, 0, 0, 0, -3, 3, -1, 3, -1, -3],
   [0, -3, 3, 3, -3, 3, 3, -2, -2, -6],
   [0, -1, 3, -1, -1, 3, -1, -2, 6, -2],
   [0, 3, 3, -3, 3, 3, -3, -6, -2, -2]],
  [[6, -6, 0, 0, -6, 0, 0, 0, 0, 0],
   [-6, 3, 3, 3, 0, 0, 0, 3, 3, 3],
   [0, 3, -1, -3, 0, 0, 0, -3, 3, -1],
   [0, 3, -3, -1, 0, 0, 0, 3, -3, -1],
   [-6, 0, 0, 0, 3, 3, 3, 3, 3, 3],
   [0, 0, 0, 0, 3, -1, -3, -3, 3, -1],
   [0, 0, 0, 0, 3, -3, -1, 3, -3, -1],
   [0, 3, -3, 3, 3, -3, 3, -2, -6, -2],
   [0, 3, 3, -3, 3, 3, -3, -6, -2, -2],
   [0, 3, -1, -1, 3, -1, -1, -2, -2, 6]]]
def bothT (e x y : Fin 10) : ℤ := ((bothL.getD e.val []).getD x.val []).getD y.val 0

/-- **The table**: 1000 whole numbers, 577 of them not 0 and none above 18. -/
theorem both_table (e x y : Fin 10) : bothZ e x y = 384 * bothT e x y := by
  have t : ((List.finRange 10).all fun e => (List.finRange 10).all fun x => (List.finRange 10).all fun y => decide (bothZ e x y = 384 * bothT e x y)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 t e (List.mem_finRange e)) x (List.mem_finRange x)) y (List.mem_finRange y))

/-- **The table is the same for its three edges in any order.** It is one third derivative of Regge's action. -/
theorem both_symm (e x y : Fin 10) : bothT e x y = bothT x e y ∧ bothT e x y = bothT e y x := by
  have t : ((List.finRange 10).all fun e => (List.finRange 10).all fun x => (List.finRange 10).all fun y => decide (bothT e x y = bothT x e y ∧ bothT e x y = bothT e y x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 t e (List.mem_finRange e)) x (List.mem_finRange x)) y (List.mem_finRange y))

end RH.WaysJoins
