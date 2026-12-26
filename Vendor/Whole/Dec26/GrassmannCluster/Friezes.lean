import Vendor.Whole.Dec26.GrassmannCluster.Ladder
import Vendor.Whole.Dec25.PositiveGeometry.LensIndex

/-!
# The `Gr(2, n)` seed is the fan triangulation: the frieze and the lens form

Tom 2026-12-26: "lets do the simple one first 3".

`RH.PositiveGeometry` (`Dec25/PositiveGeometry`) has the triangulations of a polygon (`Tri`), their frieze vectors
(`Tri.vec`, a whole point of the positive Grassmannian `Gr(2, n)` with unit boundary minors, `exists_unique_tri`), and the
lens form of a triangulation (`RH.LensIndex.rowForm`: `Σ cⱼ xⱼ² − 2 Σ xⱼ xⱼ₊₁`, `cⱼ` the triangles at vertex `j`), with
exactly one negative square (`tri_index_one`). The rectangle seed of `Gr(2, n)` (`grid 1 (n − 3)`) is the fan: the
diagonals from vertex `0`.

* `fan k`: the fan triangulation of the `(k + 2)`-gon from vertex `0`; `fan_sides`, `fan_count` (`k, 1, 2, …, 2, 1`
  triangles at the vertices).
* **`fan_diagonals_one`**: at the fan's frieze point every diagonal from vertex `0` has minor `1`: the initial cluster of
  the rectangle seed is `1`, and the frieze is the cluster algebra evaluated there (Conway–Coxeter).
* **`fan_lens_form`**: on the `k − 1` interior vertices `2, …, k` the lens form of the fan is the all-plus form of the
  `Gr(2, k + 2)` seed `grid 1 (k − 1)` with alternating signs, the `A_{k−1}` Cartan form: the Grassmannian's cluster
  lattice is the lens form of its seed's triangulation, and the one negative square of `tri_index_one` lies outside it.
-/

set_option autoImplicit false

namespace RH.GrassmannCluster

open Finset RH.PositiveGeometry RH.LensIndex

/-- The fan triangulation of the `(k + 2)`-gon: all diagonals from vertex `0`. -/
def fan : ℕ → Tri
  | 0 => .side
  | k + 1 => .tri (fan k) .side

theorem fan_sides : ∀ k, (fan k).sides = k + 1
  | 0 => rfl
  | k + 1 => by simp only [fan, Tri.sides, fan_sides k]

/-- The triangles at the vertices of the fan: `k` at vertex `0`, `1` at vertex `1`, `2` at `2, …, k`, `1` at `k + 1`. -/
theorem fan_count (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    (fan k).count j = if j = 0 then k else if j = 1 then 1 else if j ≤ k then 2 else if j = k + 1 then 1 else 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [fan, Tri.count, Tri.sides]
      rcases j with _ | _ | _ | j <;> simp
    · have ih' := ih hk0
      simp only [fan, Tri.count, Tri.sides, fan_sides k, ih']
      by_cases hj : j ≤ k + 1
      · simp only [hj, if_true]
        split_ifs <;> omega
      · simp only [hj, if_false]
        split_ifs <;> omega

/-- **The fan's diagonals are `1`**: from any base `u, w` with `dt u w = 1`, every minor `dt (v 0) (v j)`, `1 ≤ j`, of the
fan's frieze is `1`. -/
theorem fan_diagonals_one : ∀ (k : ℕ) (u w : ℤ × ℤ), dt u w = 1 → ∀ j, 1 ≤ j → j ≤ k + 1 →
    dt u ((fan k).vec u w j) = 1
  | 0, u, w, h, j, h1, h2 => by
    have : j = 1 := by omega
    subst this
    simp [fan, Tri.vec, h]
  | k + 1, u, w, h, j, h1, h2 => by
    simp only [fan, Tri.vec, fan_sides k]
    split_ifs with hj hj'
    · exact fan_diagonals_one k u (u + w) (by rw [dt_add_left, h]) j h1 hj
    · omega
    · exact h

/-- The lens form of the fan, on vectors supported on the interior vertices `2, …, m + 1`. -/
theorem fan_rowForm_interior (m : ℕ) (x : ℕ → ℝ) (h0 : x 0 = 0) (h1 : x 1 = 0) (hk1 : x (m + 2) = 0) :
    rowForm (fan (m + 1)) x = 2 * ∑ a ∈ range m, x (a + 2) ^ 2 - 2 * ∑ a ∈ range (m - 1), x (a + 2) * x (a + 3) := by
  simp only [rowForm, fan_sides (m + 1)]
  have hsq : ∑ j ∈ range (m + 1 + 1 + 1), ((fan (m + 1)).count j : ℝ) * x j ^ 2 = 2 * ∑ a ∈ range m, x (a + 2) ^ 2 := by
    rw [show m + 1 + 1 + 1 = (2 + m) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_add, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, show 2 + m = m + 2 by ring, hk1, Finset.mul_sum]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    have := mem_range.1 ha
    rw [fan_count (m + 1) (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 2 + a = a + 2 by ring]
    push_cast
    ring
  have hx : ∑ j ∈ range (m + 1 + 1), x j * x (j + 1) = ∑ a ∈ range (m - 1), x (a + 2) * x (a + 3) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Finset.sum_range_succ, h0, h1]
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      rw [show p + 1 + 1 + 1 = (2 + p) + 1 by ring, Finset.sum_range_succ, Finset.sum_range_add,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1,
        show 2 + p + 1 = p + 1 + 2 by ring, hk1, show p + 1 - 1 = p by omega]
      simp only [zero_mul, mul_zero, zero_add, add_zero]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [show 2 + a = a + 2 by ring, show a + 2 + 1 = a + 3 by ring]
  rw [hsq, hx]

/-- The all-plus form of the `Gr(2, m + 3)` seed is the path: `2` on the diagonal, `1` between neighbours. -/
theorem allPlus_grid1 (m : ℕ) (a b : Fin (1 * m)) :
    allPlus (grid 1 m) a b = if (a : ℕ) = b then 2 else if (b : ℕ) = a + 1 ∨ (a : ℕ) = b + 1 then 1 else 0 := by
  have ha : (a : ℕ) < m := by have := a.isLt; simpa using this
  have hb : (b : ℕ) < m := by have := b.isLt; simpa using this
  simp only [allPlus, grid, arrow, Matrix.of_apply, Fin.ext_iff, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  split_ifs <;>
    (try simp only [false_and, true_and, false_or, or_false, and_true, true_or, or_true, and_false] at *) <;>
    first | omega | simp

theorem sum_range_ite (n j : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range n, (if k = j then f k else 0) = if j < n then f j else 0 := by
  rw [Finset.sum_ite_eq']; simp [Finset.mem_range]

/-- **The Grassmannian's cluster lattice is the lens form of its seed's triangulation**: on the interior vertices of the
fan, the tree's lens form (`RH.LensIndex.rowForm`) is the all-plus form of the `Gr(2, m + 3)` seed `grid 1 m`, with the
alternating signs `(−1)^a`: the `A_m` Cartan form. -/
theorem fan_lens_form (m : ℕ) (x : ℕ → ℝ) (h0 : x 0 = 0) (h1 : x 1 = 0) (hk1 : x (m + 2) = 0) :
    rowForm (fan (m + 1)) x = ∑ a : Fin (1 * m), ∑ b : Fin (1 * m),
      ((-1 : ℝ) ^ (a : ℕ) * x (a + 2)) * ((allPlus (grid 1 m) a b : ℤ) : ℝ) * ((-1 : ℝ) ^ (b : ℕ) * x (b + 2)) := by
  rw [fan_rowForm_interior m x h0 h1 hk1]
  simp only [allPlus_grid1]
  set F : ℕ → ℕ → ℝ := fun a b => ((-1 : ℝ) ^ a * x (a + 2)) *
    ((if a = b then 2 else if b = a + 1 ∨ a = b + 1 then 1 else 0 : ℤ) : ℝ) * ((-1 : ℝ) ^ b * x (b + 2)) with hF
  have hsum : ∀ a : Fin (1 * m), ∑ b : Fin (1 * m), ((-1 : ℝ) ^ (a : ℕ) * x (a + 2)) *
      ((if (a : ℕ) = b then 2 else if (b : ℕ) = a + 1 ∨ (a : ℕ) = b + 1 then 1 else 0 : ℤ) : ℝ) *
      ((-1 : ℝ) ^ (b : ℕ) * x (b + 2)) = ∑ b ∈ range (1 * m), F a b := by
    intro a
    exact Fin.sum_univ_eq_sum_range (F a) (1 * m)
  rw [Finset.sum_congr rfl (fun a _ => hsum a), Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range (1 * m), F a b),
    Nat.one_mul]
  have hsgn : ∀ a : ℕ, (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := fun a => by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hpt : ∀ a b : ℕ, F a b = (if b = a then 2 * x (a + 2) ^ 2 else 0) + (if b = a + 1 then -(x (a + 2) * x (b + 2)) else 0) +
      (if b + 1 = a then -(x (a + 2) * x (b + 2)) else 0) := by
    intro a b
    simp only [hF]
    by_cases e : b = a
    · rw [e]
      split_ifs <;> try omega
      push_cast
      linear_combination (2 * x (a + 2) ^ 2) * hsgn a
    · by_cases e1 : b = a + 1
      · rw [e1]
        split_ifs <;> try omega
        push_cast
        rw [pow_succ]
        linear_combination (-(x (a + 2) * x (a + 1 + 2))) * hsgn a
      · by_cases e2 : b + 1 = a
        · rw [← e2]
          split_ifs <;> try omega
          push_cast
          rw [pow_succ]
          linear_combination (-(x (b + 1 + 2) * x (b + 2))) * hsgn b
        · split_ifs <;> try omega
          push_cast
          ring
  simp only [hpt, Finset.sum_add_distrib, sum_range_ite]
  have e1 : ∑ a ∈ range m, (if a < m then 2 * x (a + 2) ^ 2 else 0) = 2 * ∑ a ∈ range m, x (a + 2) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a ha => if_pos (mem_range.1 ha))
  have e2 : ∑ a ∈ range m, (if a + 1 < m then -(x (a + 2) * x (a + 1 + 2)) else 0) =
      -∑ a ∈ range (m - 1), x (a + 2) * x (a + 3) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      rw [Finset.sum_range_succ, if_neg (by omega), add_zero, show p + 1 - 1 = p by omega, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun a ha => by
        rw [if_pos (by have := mem_range.1 ha; omega), show a + 1 + 2 = a + 3 by ring])
  have e3 : ∑ a ∈ range m, ∑ b ∈ range m, (if b + 1 = a then -(x (a + 2) * x (b + 2)) else 0) =
      -∑ a ∈ range (m - 1), x (a + 2) * x (a + 3) := by
    rw [Finset.sum_comm]
    have : ∀ b ∈ range m, ∑ a ∈ range m, (if b + 1 = a then -(x (a + 2) * x (b + 2)) else 0) =
        if b + 1 < m then -(x (b + 1 + 2) * x (b + 2)) else 0 := by
      intro b _
      rw [Finset.sum_ite_eq]; simp [Finset.mem_range]
    rw [Finset.sum_congr rfl this]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
      rw [Finset.sum_range_succ, if_neg (by omega), add_zero, show p + 1 - 1 = p by omega, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun a ha => by
        rw [if_pos (by have := mem_range.1 ha; omega), show a + 1 + 2 = a + 3 by ring] <;> ring)
  rw [e1, e2, e3]
  ring

end RH.GrassmannCluster
