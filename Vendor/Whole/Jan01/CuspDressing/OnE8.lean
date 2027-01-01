import Vendor.Whole.Dec30.ThesisDirac.OneWilson
import Vendor.Whole.Nov01.E8Theta

/-!
# The one Wilson operator on `E₈`: it does not carry over, and what is left is its `D₄` inside

Tom, 2027-01-01: "chase the 24 vs 240, put the operator on E8". The operator (`RH.ThesisDirac.oneWilson`) lives on the 24 ways of `D₄`. A wave at rest has the factor
`1 − tB + 2t²` because, seen along the axis of time, each way goes one step forward, one back, or none.

* **`no_such_time`**: `E₈` has no axis like that. If a linear height takes only the values `−1, 0, 1` on its 240 roots, it is zero. So for every time some root goes further than
  one step, and the factor of a wave at rest has higher powers of `t`.
* **`ways_in_e8`**: the 24 ways of `D₄` are roots of `E₈`, in four of its eight directions.

**By numbers, outside Lean.** The operator built on the 240 ways, for the two basic axes on which no root goes further than two steps (roots by step `14, 64, 84, 64, 14` and `1, 56, 126, 56, 1`),
with Wilson's `r = 1, 2, 3`: the value of `α⁻¹` is from `137.0352` to `137.0481`, and once `350`. None is near `137.036` to the fifth figure.

**What it does to the reading.** That the electron's operator is one on `E₈` is refuted. What is left is an electron that moves on the `D₄` in `E₈`, where each way is one of the 240 and has
the share `1/240`. Against that too: the operator's step of time has 6 ways forward, and nothing says why the loops have the share of one way and not of six (`137.0358668`).
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.CuspDressing

open RH.Thesis.PackingE8

/-- The height of a vector, in the doubled coordinates of `e8RootsDbl`. -/
def height (a : Fin 8 → ℝ) (v : Fin 8 → ℤ) : ℝ := ∑ i, a i * (v i : ℝ) / 2

theorem mem_roots {v : Fin 8 → ℤ} : v ∈ e8RootsDbl ↔
    ((∀ i, v i = -2 ∨ v i = 0 ∨ v i = 2) ∨ ∀ i, v i = -1 ∨ v i = 1) ∧ InE8 v ∧ ∑ i, v i ^ 2 = 8 := by
  simp only [e8RootsDbl, Finset.mem_union, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- `2 (e_i + s e_j)`, a root for `i ≠ j`, `s = ±1`. -/
def two (i j : Fin 8) (s : Bool) : Fin 8 → ℤ := fun k => if k = i then 2 else if k = j then (if s then 2 else -2) else 0

theorem two_mem : ∀ i j : Fin 8, i ≠ j → ∀ s, two i j s ∈ e8RootsDbl := by
  intro i j h s
  rw [mem_roots]
  revert h; revert i j s
  decide +kernel

theorem height_two (a : Fin 8 → ℝ) {i j : Fin 8} (h : i ≠ j) (s : Bool) : height a (two i j s) = a i + (if s then a j else -a j) := by
  have e : ∀ k, a k * (two i j s k : ℝ) / 2 = (if k = i then a i else 0) + (if k = j then (if s then a j else -a j) else 0) := fun k => by
    unfold two
    by_cases h1 : k = i
    · subst h1; simp [h]
    · by_cases h2 : k = j
      · subst h2; cases s <;> simp [h1] <;> ring
      · simp [h1, h2]
  rw [height, Finset.sum_congr rfl fun k _ => e k, Finset.sum_add_distrib, Finset.sum_ite_eq' , Finset.sum_ite_eq']
  simp

/-- **`E₈` has no time with single steps only.** -/
theorem no_such_time {a : Fin 8 → ℝ} (h : ∀ v ∈ e8RootsDbl, height a v = -1 ∨ height a v = 0 ∨ height a v = 1) : a = 0 := by
  have plus : ∀ i j, i ≠ j → a i + a j = -1 ∨ a i + a j = 0 ∨ a i + a j = 1 := fun i j hij => by
    have := h _ (two_mem i j hij true); rwa [height_two a hij, if_pos rfl] at this
  have minus : ∀ i j, i ≠ j → a i - a j = -1 ∨ a i - a j = 0 ∨ a i - a j = 1 := fun i j hij => by
    have := h _ (two_mem i j hij false); rw [height_two a hij] at this; simpa [sub_eq_add_neg] using this
  -- one entry of size 1 makes the others 0
  have alone : ∀ i, (a i = 1 ∨ a i = -1) → ∀ j, j ≠ i → a j = 0 := fun i hi j hj => by
    have p := plus i j hj.symm; have m := minus i j hj.symm
    rcases hi with hi | hi <;> rcases p with p | p | p <;> rcases m with m | m | m <;> linarith
  have ones : (fun _ => 1 : Fin 8 → ℤ) ∈ e8RootsDbl := by rw [mem_roots]; decide +kernel
  have noOne : ∀ i, a i ≠ 1 ∧ a i ≠ -1 := fun i => by
    by_contra hc
    have hi : a i = 1 ∨ a i = -1 := by by_contra hh; exact hc (not_or.mp hh)
    have s : height a (fun _ => 1) = a i / 2 := by
      rw [height, Finset.sum_eq_single i (fun j _ hj => by rw [alone i hi j hj]; simp) (by simp)]; simp
    have := h _ ones; rw [s] at this
    rcases hi with hi | hi <;> rw [hi] at this <;> norm_num at this
  have vals : ∀ i, a i = 0 ∨ a i = 1 / 2 ∨ a i = -1 / 2 := fun i => by
    obtain ⟨j, hj⟩ := exists_ne i
    have p := plus i j hj.symm; have m := minus i j hj.symm
    have n := noOne i
    rcases p with p | p | p <;> rcases m with m | m | m <;>
      first
      | exact absurd (by linarith : a i = 1) n.1
      | exact absurd (by linarith : a i = -1) n.2
      | exact Or.inl (by linarith)
      | exact Or.inr (Or.inl (by linarith))
      | exact Or.inr (Or.inr (by linarith))
  by_cases h0 : a 0 = 0
  · funext j
    by_cases hj : j = 0
    · rw [hj, h0]; rfl
    · have p := plus 0 j (Ne.symm hj); have n := noOne j
      rw [h0, zero_add] at p
      rcases p with p | p | p
      · exact absurd p n.2
      · exact p
      · exact absurd p n.1
  · -- all entries are ±1/2: the signs, or the signs with the first turned, are a root of height 2 or 3/2
    exfalso
    have half : ∀ j, a j = 1 / 2 ∨ a j = -1 / 2 := fun j => by
      by_cases hj : j = 0
      · subst hj; exact (vals 0).resolve_left h0
      · have p := plus 0 j (Ne.symm hj)
        rcases (vals 0).resolve_left h0 with h1 | h1 <;> rcases vals j with h2 | h2 | h2 <;>
          first
          | exact Or.inl h2
          | exact Or.inr h2
          | (exfalso; rw [h1, h2] at p; norm_num at p)
    choose n hn using fun j => show ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ a j = n / 2 from
      (half j).elim (fun h => ⟨1, Or.inl rfl, by rw [h]; norm_num⟩) fun h => ⟨-1, Or.inr rfl, by rw [h]; norm_num⟩
    have key : ∀ n : Fin 8 → ℤ, (∀ j, n j = 1 ∨ n j = -1) → n ∈ e8RootsDbl ∨ Function.update n 0 (-n 0) ∈ e8RootsDbl := by
      intro n hn
      have b : ∃ b : Fin 8 → Bool, n = fun j => if b j then 1 else -1 :=
        ⟨fun j => decide (n j = 1), funext fun j => by rcases hn j with h | h <;> simp [h]⟩
      obtain ⟨b, rfl⟩ := b
      rw [mem_roots, mem_roots]
      revert b
      decide +kernel
    have sq : ∀ j, (n j : ℝ) * n j = 1 := fun j => by rcases (hn j).1 with h | h <;> rw [h] <;> norm_num
    rcases key n fun j => (hn j).1 with k | k
    · have s : height a n = 2 := by
        rw [height, Finset.sum_congr rfl fun j _ => show a j * (n j : ℝ) / 2 = 1 / 4 by rw [(hn j).2]; linear_combination (1 / 4) * sq j]
        norm_num
      have := h _ k; rw [s] at this; norm_num at this
    · have s : height a (Function.update n 0 (-n 0)) = 3 / 2 := by
        rw [height, Fin.sum_univ_succ, Finset.sum_congr rfl fun (j : Fin 7) _ =>
          show a j.succ * (Function.update n 0 (-n 0) j.succ : ℝ) / 2 = 1 / 4 by
            rw [Function.update_of_ne (Fin.succ_ne_zero j), (hn _).2]; linear_combination (1 / 4) * sq j.succ]
        rw [Function.update_self, (hn 0).2]; push_cast
        have := sq 0
        norm_num; linear_combination (-1 / 4) * this
      have := h _ k; rw [s] at this; norm_num at this

/-- The way of `D₄` as a vector of `E₈`, in doubled coordinates. -/
def inE8 (v : Fin 4 → ℤ) : Fin 8 → ℤ := ![2 * v 0, 2 * v 1, 2 * v 2, 2 * v 3, 0, 0, 0, 0]

/-- **The 24 ways of the operator are roots of `E₈`.** -/
theorem ways_in_e8 : ∀ v ∈ RH.ThesisDirac.ways, inE8 v ∈ e8RootsDbl := by
  intro v hv
  rw [mem_roots]
  revert v
  rw [RH.ThesisDirac.ways_list]
  decide +kernel

end RH.CuspDressing

end

#print axioms RH.CuspDressing.no_such_time
#print axioms RH.CuspDressing.ways_in_e8
