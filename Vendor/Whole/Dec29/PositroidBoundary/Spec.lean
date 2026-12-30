import Mathlib
import Vendor.Whole.Dec29.PositroidBoundary.Cells

/-!
# `cells k n` is exactly the set of decorated permutations of type `(k, n)`, for every `k` and `n`

arXiv:1212.5605, §3 and §5.1: a decorated permutation of type `(k, n)` is `σ` with `a ≤ σ(a) ≤ a + n`, a permutation of the labels
mod `n`, and `k = (1/n) Σ (σ(a) − a)`. In windows from `0`:

* `IsCell k n f`: `f` has length `n`, `i ≤ f(i) ≤ i + n`, the residues `f(i) mod n` are distinct, and `Σ (f(i) − i) = k n`.
* **`mem_cells_iff`**: `f ∈ cells k n ↔ IsCell k n f`, for every `k`, `n`. So the lists the kernel runs over in `Cells.lean`,
  `CW.lean`, `CWLarge.lean`, `CWThreeSix.lean` are the paper's labels, all of them and only them.
* `mem_gen`: the specification of the generator, by induction on the number of positions left.

**Triviality check.** Proved by induction over the generator's recursion, not by evaluating it; it holds for every `n`, also where the
kernel could not list the cells.
-/

set_option autoImplicit false

namespace RH.PositroidBoundary

/-- The window `f` takes, at its `j`-th place, a value in `[off + j, off + j + n]`. -/
def Bnd (n off : Nat) (f : List Nat) : Prop := ∀ j < f.length, off + j ≤ f.getD j 0 ∧ f.getD j 0 ≤ off + j + n

/-- **A decorated permutation of type `(k, n)`**, as a window. -/
def IsCell (k n : Nat) (f : List Nat) : Prop :=
  f.length = n ∧ Bnd n 0 f ∧ (f.map (· % n)).Nodup ∧ exc f = k * n

theorem bnd_nil (n off : Nat) : Bnd n off [] := fun j hj => absurd hj (by simp)

theorem bnd_cons (n off x : Nat) (t : List Nat) :
    Bnd n off (x :: t) ↔ (off ≤ x ∧ x ≤ off + n) ∧ Bnd n (off + 1) t := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun j hj => ?_⟩
    have := h (j + 1) (by simp; omega)
    simp only [List.getD_cons_succ] at this
    constructor <;> omega
  · rintro ⟨h0, ht⟩ j hj
    cases j with
    | zero => simpa using h0
    | succ j =>
      have := ht j (by simp at hj; omega)
      simp only [List.getD_cons_succ]
      constructor <;> omega

/-- **The generator's specification**: with `m ≤ n` positions left, `gen n m used` lists exactly the windows of length `m` with values
in range at the positions `n − m, …, n − 1`, distinct residues, none of them in `used`. -/
theorem mem_gen (n : Nat) : ∀ (m : Nat) (used f : List Nat), m ≤ n →
    (f ∈ gen n m used ↔ f.length = m ∧ Bnd n (n - m) f ∧ (f.map (· % n)).Nodup ∧ ∀ x ∈ f, x % n ∉ used)
  | 0, used, f, _ => by
    simp only [gen, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, bnd_nil _ _, List.nodup_nil, fun x hx => absurd hx (by simp)⟩
    · rintro ⟨h, -⟩
      exact List.eq_nil_of_length_eq_zero h
  | m + 1, used, f, hm => by
    rw [gen, List.mem_flatMap]
    constructor
    · rintro ⟨d, hd, hf⟩
      rw [List.mem_range] at hd
      by_cases hc : used.contains ((n - (m + 1) + d) % n) = true
      · rw [if_pos hc] at hf
        simp at hf
      · rw [if_neg hc] at hf
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
        rw [mem_gen n m _ t (by omega)] at ht
        obtain ⟨hl, hb, hn, hu⟩ := ht
        have hc' : (n - (m + 1) + d) % n ∉ used := fun h => hc (List.contains_iff_mem.mpr h)
        refine ⟨by simp [hl], ?_, ?_, ?_⟩
        · rw [bnd_cons]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have : n - (m + 1) + 1 = n - m := by omega
          rw [this]
          exact hb
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_, hn⟩
          obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hmem
          exact hu y hy (by rw [hyeq]; exact List.mem_cons_self ..)
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hc'
          · exact fun h => hu y hy (List.mem_cons_of_mem _ h)
    · rintro ⟨hl, hb, hn, hu⟩
      match f, hl, hb, hn, hu with
      | x :: t, hl, hb, hn, hu =>
        rw [bnd_cons] at hb
        rw [List.map_cons, List.nodup_cons] at hn
        have hx : n - (m + 1) + (x - (n - (m + 1))) = x := by omega
        refine ⟨x - (n - (m + 1)), List.mem_range.mpr (by omega), ?_⟩
        have hxu : x % n ∉ used := hu x (List.mem_cons_self ..)
        rw [hx, if_neg (fun h => hxu (List.contains_iff_mem.mp h))]
        refine List.mem_map.mpr ⟨t, ?_, rfl⟩
        rw [mem_gen n m _ t (by omega)]
        refine ⟨by simpa using hl, ?_, hn.2, fun y hy hmem => ?_⟩
        · have : n - (m + 1) + 1 = n - m := by omega
          rw [← this]
          exact hb.2
        · rcases List.mem_cons.mp hmem with h | h
          · exact hn.1 (List.mem_map.mpr ⟨y, hy, h⟩)
          · exact hu y (List.mem_cons_of_mem _ hy) h

/-- **`cells k n` is the set of decorated permutations of type `(k, n)`.** -/
theorem mem_cells_iff {k n : Nat} {f : List Nat} : f ∈ cells k n ↔ IsCell k n f := by
  unfold cells IsCell
  rw [List.mem_filter, mem_gen n n [] f le_rfl, Nat.sub_self]
  simp only [List.not_mem_nil, not_false_eq_true, implies_true, and_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2, h3⟩, h4⟩

end RH.PositroidBoundary
