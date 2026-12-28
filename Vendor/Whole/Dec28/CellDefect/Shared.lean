import Vendor.Whole.Dec28.CellDefect.Glue
import Vendor.Whole.Dec23.CubeGlue.LatticeCode

/-!
# Glued cells that share what they exchange: the defects still add, on the faces of the lattice in four dimensions

Tom, 2026-12-28: "you can glue it in 4d and also defects as well maybe you are lost here buddy".

In `Glue.lean` the ways of different cells are free of each other. When the lattice is glued in four dimensions they are not: what is exchanged on the faces has to close up at every link. That rule is the tree's code `RH.CubeGlue.faceCode`, and the six faces of a cube are the smallest word that obeys it (`cubeWord_mem`, `cubeWord_weight`).

* **`code_lose`**: let the ways be the words of any linear code over `ℤ/2` that contains the words `v j`, each on `k` cells and no two on a common cell. Then four copies agree with a chance of at most `exp (-(7/2) (m (1 - m))ᵏ · #j)`, `m` the least distance of the places from the two ends.
* `even_apart`, `card_even`: on a lattice of even side the cubes at the even sites, in three of the directions, have no face in common, and there are `L⁴/2` of them.
* **`shared_in_four_dims`**: so on the `6 L⁴` faces, with the rule at every link, four copies agree with a chance of at most `exp (-(7/4) (m (1 - m))⁶ L⁴)`.

**What it says.** The rule makes the ways of the cells depend on each other all over the lattice, and the defects add up nevertheless, one for each cube that can be turned over by itself. The copies come to disagree with certainty as the lattice grows, at every place of the cells away from the ends.

**What is not here.** The weights are free: one place `x` for each face, the same whatever the neighbours do, and signs `±1` only. The weights of SU(2) are not of that form. This is the disagreement of the ways to exchange, not of the states of the box: the gap needs the copies of the box to agree (`Glue.uniformGap_of_four`), and that is not touched.

**Triviality check.** The bound uses only moves that are free of each other, so it is not sharp. That the words of the code are bound together is dealt with by averaging over the moves; no independence is assumed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CellDefect

open Real Set Finset StatementsV3 RH.CubeGlue

section Rule

variable {F J : Type*} [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]

/-- The two ways at a cell, `0` and `1` of `ℤ/2`. -/
def way (x : ℝ) (b : ZMod 2) : ℝ := if b = 0 then x else 1 - x

lemma bit (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

lemma way_add (x : ℝ) (b : ZMod 2) : way x b + way x (b + 1) = 1 := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases bit b with h | h <;> subst h <;> simp [way, h2]

lemma way_mul (x : ℝ) (b : ZMod 2) : way x b * way x (b + 1) = x * (1 - x) := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases bit b with h | h <;> subst h <;> simp [way, h2]
  ring

lemma way_pos {x m : ℝ} (hm : 0 < m) (hx : x ∈ Icc m (1 - m)) (b : ZMod 2) : 0 < way x b := by
  unfold way; split_ifs
  · linarith [hx.1]
  · linarith [hx.2]

lemma way_le {x m : ℝ} (hm : 0 < m) (hx : x ∈ Icc m (1 - m)) (b : ZMod 2) : way x b ≤ 1 := by
  have := way_add x b; have := way_pos hm hx (b + 1); linarith

/-- The weight of a word. -/
def word (x : F → ℝ) (w : F → ZMod 2) : ℝ := ∏ f, way (x f) (w f)

/-- The cells of a move. -/
def cellsOf (v : F → ZMod 2) : Finset F := Finset.univ.filter fun f => v f ≠ 0

lemma mem_cellsOf {v : F → ZMod 2} {f : F} : f ∈ cellsOf v ↔ v f ≠ 0 := by simp [cellsOf]

/-- Some of the moves made. -/
def moved (v : J → F → ZMod 2) (b : J → ZMod 2) : F → ZMod 2 := ∑ j, b j • v j

variable {v : J → F → ZMod 2}

lemma moved_on (hd : ∀ f j j', v j f ≠ 0 → v j' f ≠ 0 → j = j') {f : F} {j : J} (hf : v j f ≠ 0) (b : J → ZMod 2) : moved v b f = b j := by
  have h1 : v j f = 1 := (bit _).resolve_left hf
  unfold moved
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [Pi.smul_apply, h1, smul_eq_mul, mul_one]
  · intro j' _ hne
    have : v j' f = 0 := by
      by_contra h; exact hne (hd f j' j h hf)
    rw [Pi.smul_apply, this, smul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma moved_off {f : F} (h : ∀ j, v j f = 0) (b : J → ZMod 2) : moved v b f = 0 := by
  unfold moved
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [Pi.smul_apply, h j, smul_zero]

/-- The cells no move touches. -/
def still (v : J → F → ZMod 2) : Finset F := Finset.univ \ Finset.univ.biUnion fun j => cellsOf (v j)

lemma word_moved (hd : ∀ f j j', v j f ≠ 0 → v j' f ≠ 0 → j = j') (x : F → ℝ) (w : F → ZMod 2) (b : J → ZMod 2) :
    word x (w + moved v b) = (∏ f ∈ still v, way (x f) (w f)) * ∏ j, ∏ f ∈ cellsOf (v j), way (x f) (w f + b j) := by
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) fun j => cellsOf (v j) := fun j _ j' _ hne =>
    Finset.disjoint_left.2 fun f h1 h2 => hne (hd f j j' (mem_cellsOf.1 h1) (mem_cellsOf.1 h2))
  unfold word still
  rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.biUnion fun j => cellsOf (v j))), Finset.prod_biUnion hdis]
  congr 1
  · refine Finset.prod_congr rfl fun f hf => ?_
    have h : ∀ j, v j f = 0 := fun j => by
      by_contra h
      exact (Finset.mem_sdiff.1 hf).2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, mem_cellsOf.2 h⟩)
    rw [Pi.add_apply, moved_off h, add_zero]
  · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun f hf => ?_
    rw [Pi.add_apply, moved_on hd (mem_cellsOf.1 hf)]

lemma sum_moves (H : J → ZMod 2 → ℝ) : ∑ b : J → ZMod 2, ∏ j, H j (b j) = ∏ j, (H j 0 + H j 1) := by
  have h2 : ∀ g : ZMod 2 → ℝ, ∑ β, g β = g 0 + g 1 := fun g => Fin.sum_univ_two (f := (g : Fin 2 → ℝ))
  simp only [← h2]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- Two weights with the sum at most 1. -/
lemma keep_pair {A B c : ℝ} (hA : 0 < A) (hB : 0 < B) (hs : A + B ≤ 1) (hc : c ≤ A * B) : A ^ 4 + B ^ 4 ≤ exp (-(7 / 2 * c)) * (A + B) ^ 4 := by
  have h0 : 0 < A + B := by positivity
  have hx : A / (A + B) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one h0]; linarith⟩
  have h1 := keep_le hx
  have e1 : 1 - A / (A + B) = B / (A + B) := by field_simp; ring
  rw [e1] at h1
  have h2 : A ^ 4 + B ^ 4 = ((A / (A + B)) ^ 4 + (B / (A + B)) ^ 4) * (A + B) ^ 4 := by field_simp
  have h3 : c ≤ A / (A + B) * (B / (A + B)) := by
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    have h4 : (A + B) * (A + B) ≤ 1 := by nlinarith
    rcases le_total c 0 with hn | hp
    · nlinarith [mul_pos hA hB, mul_pos h0 h0]
    · nlinarith
  rw [h2]
  refine mul_le_mul_of_nonneg_right (h1.trans (exp_le_exp.2 ?_)) (by positivity)
  linarith

/-- **Around one word**: turning over the moves in all ways. -/
lemma around {m : ℝ} (hm : 0 < m) {x : F → ℝ} (hx : ∀ f, x f ∈ Icc m (1 - m)) (hd : ∀ f j j', v j f ≠ 0 → v j' f ≠ 0 → j = j') {k : ℕ} (hk : ∀ j, (cellsOf (v j)).card = k) (hk0 : k ≠ 0) (w : F → ZMod 2) :
    ∑ b, word x (w + moved v b) ^ 4 ≤ exp (-(7 / 2 * (m * (1 - m)) ^ k)) ^ Fintype.card J * (∑ b, word x (w + moved v b)) ^ 4 := by
  set R := ∏ f ∈ still v, way (x f) (w f) with hR
  set H : J → ZMod 2 → ℝ := fun j β => ∏ f ∈ cellsOf (v j), way (x f) (w f + β) with hH
  have hH0 : ∀ j β, 0 < H j β := fun j β => Finset.prod_pos fun f _ => way_pos hm (hx f) _
  have e1 : ∑ b, word x (w + moved v b) ^ 4 = R ^ 4 * ∏ j, (H j 0 ^ 4 + H j 1 ^ 4) := by
    rw [← sum_moves fun j β => H j β ^ 4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [word_moved hd, mul_pow, Finset.prod_pow]
  have e2 : ∑ b, word x (w + moved v b) = R * ∏ j, (H j 0 + H j 1) := by
    rw [← sum_moves H, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => word_moved hd x w b
  have key : ∀ j, H j 0 ^ 4 + H j 1 ^ 4 ≤ exp (-(7 / 2 * (m * (1 - m)) ^ k)) * (H j 0 + H j 1) ^ 4 := fun j => by
    refine keep_pair (hH0 j 0) (hH0 j 1) ?_ ?_
    · obtain ⟨f, hf⟩ := Finset.card_pos.1 (by rw [hk j]; omega : 0 < (cellsOf (v j)).card)
      have b1 : ∀ β, H j β ≤ way (x f) (w f + β) := fun β => by
        simp only [hH]
        rw [← Finset.mul_prod_erase _ _ hf]
        exact mul_le_of_le_one_right (way_pos hm (hx f) _).le (Finset.prod_le_one (fun g _ => (way_pos hm (hx g) _).le) fun g _ => way_le hm (hx g) _)
      have h1 := b1 0
      have h2 := b1 1
      rw [add_zero] at h1
      linarith [way_add (x f) (w f)]
    · simp only [hH]
      rw [← Finset.prod_mul_distrib, ← hk j, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun f _ => ?_) fun f _ => ?_
      · have := (hx f).1; have := (hx f).2
        exact mul_nonneg hm.le (by linarith)
      · rw [add_zero, way_mul]
        nlinarith [mul_nonneg (sub_nonneg.2 (hx f).1) (sub_nonneg.2 (hx f).2)]
  have hR0 : 0 ≤ R := Finset.prod_nonneg fun f _ => (way_pos hm (hx f) _).le
  have step : ∏ j, (H j 0 ^ 4 + H j 1 ^ 4) ≤ exp (-(7 / 2 * (m * (1 - m)) ^ k)) ^ Fintype.card J * (∏ j, (H j 0 + H j 1)) ^ 4 := by
    refine (Finset.prod_le_prod (fun j _ => add_nonneg (pow_nonneg (hH0 j 0).le 4) (pow_nonneg (hH0 j 1).le 4)) fun j _ => key j).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_pow]
  rw [e1, e2]
  calc R ^ 4 * ∏ j, (H j 0 ^ 4 + H j 1 ^ 4) ≤ R ^ 4 * (exp (-(7 / 2 * (m * (1 - m)) ^ k)) ^ Fintype.card J * (∏ j, (H j 0 + H j 1)) ^ 4) := mul_le_mul_of_nonneg_left step (pow_nonneg hR0 4)
    _ = _ := by ring

/-- **The defects add under any linear rule**, one for each move that can be made by itself. -/
theorem code_lose (W : Submodule (ZMod 2) (F → ZMod 2)) [Fintype W] (hv : ∀ j, v j ∈ W) (hd : ∀ f j j', v j f ≠ 0 → v j' f ≠ 0 → j = j') {k : ℕ} (hk : ∀ j, (cellsOf (v j)).card = k) (hk0 : k ≠ 0)
    {m : ℝ} (hm : 0 < m) {x : F → ℝ} (hx : ∀ f, x f ∈ Icc m (1 - m)) :
    agree (fun w : W => word x w) ≤ exp (-(7 / 2 * (m * (1 - m)) ^ k * Fintype.card J)) := by
  have hmem : ∀ b, moved v b ∈ W := fun b => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hv j)
  have pos : ∀ w : F → ZMod 2, 0 < word x w := fun w => Finset.prod_pos fun f _ => way_pos hm (hx f) _
  set E := exp (-(7 / 2 * (m * (1 - m)) ^ k)) ^ Fintype.card J with hE
  have hE0 : 0 < E := by positivity
  have eE : exp (-(7 / 2 * (m * (1 - m)) ^ k * Fintype.card J)) = E := by rw [hE, ← exp_nat_mul]; congr 1; ring
  rw [eE]
  set Z := ∑ w : W, word x w with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun w _ => pos _) ⟨(0 : W), Finset.mem_univ _⟩
  have g0 : (0 : ℝ) < Fintype.card (J → ZMod 2) := by exact_mod_cast Fintype.card_pos
  -- every word is reached as often as there are choices of moves
  have reach : ∀ φ : (F → ZMod 2) → ℝ, ∑ w : W, ∑ b, φ (w + moved v b) = Fintype.card (J → ZMod 2) * ∑ w : W, φ w := fun φ => by
    rw [Finset.sum_comm]
    have : ∀ b, ∑ w : W, φ (w + moved v b) = ∑ w : W, φ w := fun b => Equiv.sum_comp (Equiv.addRight (⟨moved v b, hmem b⟩ : W)) fun w : W => φ w
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- the words around one word are different
  have inj : Function.Injective fun b => moved v b := fun b b' h => by
    funext j
    obtain ⟨f, hf⟩ := Finset.card_pos.1 (by rw [hk j]; omega : 0 < (cellsOf (v j)).card)
    have h1 := congrFun h f
    simp only [moved_on hd (mem_cellsOf.1 hf)] at h1
    exact h1
  have small : ∀ w : W, ∑ b, word x (w + moved v b) ≤ Z := fun w => by
    have hinj : Function.Injective fun b => w + (⟨moved v b, hmem b⟩ : W) := fun b b' h => inj (congrArg Subtype.val (add_left_cancel h))
    have h1 : ∑ b, word x (w + moved v b) = ∑ u ∈ Finset.univ.image fun b => w + (⟨moved v b, hmem b⟩ : W), word x u := by
      rw [Finset.sum_image fun b _ b' _ h => hinj h]; rfl
    rw [h1]
    exact Finset.sum_le_univ_sum_of_nonneg fun u => (pos _).le
  have main : (Fintype.card (J → ZMod 2) : ℝ) * ∑ w : W, word x w ^ 4 ≤ Fintype.card (J → ZMod 2) * (E * Z ^ 4) := by
    rw [← reach fun w => word x w ^ 4]
    calc ∑ w : W, ∑ b, word x (w + moved v b) ^ 4 ≤ ∑ w : W, E * Z ^ 3 * ∑ b, word x (w + moved v b) := Finset.sum_le_sum fun w _ => by
          refine (around hm hx hd hk hk0 w).trans ?_
          have s0 : 0 ≤ ∑ b, word x (w + moved v b) := Finset.sum_nonneg fun b _ => (pos _).le
          have s1 := pow_le_pow_left₀ s0 (small w) 3
          calc E * (∑ b, word x (w + moved v b)) ^ 4 = E * ((∑ b, word x (w + moved v b)) ^ 3 * ∑ b, word x (w + moved v b)) := by ring
            _ ≤ E * (Z ^ 3 * ∑ b, word x (w + moved v b)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s1 s0) hE0.le
            _ = _ := by ring
      _ = E * Z ^ 3 * (Fintype.card (J → ZMod 2) * Z) := by rw [← Finset.mul_sum, reach (word x)]
      _ = _ := by ring
  unfold agree
  rw [← hZ, div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left main g0

end Rule

/-! ### The lattice in four dimensions -/

section Lattice

variable {L : ℕ} [NeZero L]

/-- Even or odd, by the first three coordinates. -/
def par (hL : 2 ∣ L) (x : LatticeSite L) : ZMod 2 := ZMod.castHom hL (ZMod 2) (x 0 + x 1 + x 2)

omit [NeZero L] in
lemma par_shift (hL : 2 ∣ L) (x : LatticeSite L) {i : Fin 4} (hi : i = 0 ∨ i = 1 ∨ i = 2) : par hL (latticeShift x i) = par hL x + 1 := by
  unfold par
  rw [← map_one (ZMod.castHom hL (ZMod 2)), ← map_add]
  congr 1
  rcases hi with rfl | rfl | rfl <;> simp [latticeShift] <;> ring

/-- The cube at `x` in the first three directions. -/
def cubeAt (x : LatticeSite L) : Face L → ZMod 2 := cubeWord (ZMod 2) x (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 2 by decide)

lemma cubeAt_face {x : LatticeSite L} {p : Face L} (h : cubeAt x p ≠ 0) :
    ∃ i : Fin 4, (i = 0 ∨ i = 1 ∨ i = 2) ∧ (p.2.1 = (0, 1) ∧ i = 2 ∨ p.2.1 = (0, 2) ∧ i = 1 ∨ p.2.1 = (1, 2) ∧ i = 0) ∧ (p.1 = x ∨ p.1 = latticeShift x i) := by
  by_contra hc
  push Not at hc
  refine h ?_
  have z : ∀ q : Face L, p ≠ q → (one q : Face L → ZMod 2) p = 0 := fun q hq => by unfold one; exact Pi.single_eq_of_ne hq 1
  have a1 : (one (latticeShift x 2, ⟨(0, 1), by decide⟩) : Face L → ZMod 2) p = 0 := z _ (by rintro rfl; exact (hc 2 (by decide) (Or.inl ⟨rfl, rfl⟩)).2 rfl)
  have a2 : (one (x, ⟨(0, 1), by decide⟩) : Face L → ZMod 2) p = 0 := z _ (by rintro rfl; exact (hc 2 (by decide) (Or.inl ⟨rfl, rfl⟩)).1 rfl)
  have a3 : (one (x, ⟨(0, 2), by decide⟩) : Face L → ZMod 2) p = 0 := z _ (by rintro rfl; exact (hc 1 (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩))).1 rfl)
  have a4 : (one (latticeShift x 1, ⟨(0, 2), by decide⟩) : Face L → ZMod 2) p = 0 := z _ (by rintro rfl; exact (hc 1 (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩))).2 rfl)
  have a5 : (one (latticeShift x 0, ⟨(1, 2), by decide⟩) : Face L → ZMod 2) p = 0 := z _ (by rintro rfl; exact (hc 0 (by decide) (Or.inr (Or.inr ⟨rfl, rfl⟩))).2 rfl)
  have a6 : (one (x, ⟨(1, 2), by decide⟩) : Face L → ZMod 2) p = 0 := z _ (by rintro rfl; exact (hc 0 (by decide) (Or.inr (Or.inr ⟨rfl, rfl⟩))).1 rfl)
  unfold cubeAt cubeWord
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [a1, a2, a3, a4, a5, a6]
  simp

omit [NeZero L] in
lemma shift_inj (i : Fin 4) {x y : LatticeSite L} (h : latticeShift x i = latticeShift y i) : x = y := add_right_cancel h

/-- **Cubes at even sites have no face in common.** -/
theorem even_apart (hL : 2 ∣ L) {x y : LatticeSite L} (hx : par hL x = 0) (hy : par hL y = 0) {p : Face L} (h1 : cubeAt x p ≠ 0) (h2 : cubeAt y p ≠ 0) : x = y := by
  obtain ⟨i, hi, ci, ei⟩ := cubeAt_face h1
  obtain ⟨j, hj, cj, ej⟩ := cubeAt_face h2
  have hij : i = j := by
    rcases ci with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases cj with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> first | rfl | (rw [a] at b; exact absurd b (by decide))
  subst hij
  have one0 : (1 : ZMod 2) ≠ 0 := by decide
  rcases ei with e | e <;> rcases ej with e' | e'
  · exact e.symm.trans e'
  · have := congrArg (par hL) (e.symm.trans e')
    rw [par_shift hL y hi, hx, hy, zero_add] at this
    exact absurd this.symm one0
  · have := congrArg (par hL) (e.symm.trans e')
    rw [par_shift hL x hi, hx, hy, zero_add] at this
    exact absurd this one0
  · exact shift_inj i (e.symm.trans e')

/-- There are `L⁴/2` even sites. -/
theorem card_even (hL : 2 ∣ L) : 2 * Fintype.card {x : LatticeSite L // par hL x = 0} = L ^ 4 := by
  classical
  have h1 : Fintype.card {x : LatticeSite L // par hL x = 0} = Fintype.card {x : LatticeSite L // ¬ par hL x = 0} := by
    have s0 : Function.Injective fun x : LatticeSite L => latticeShift x 0 := fun x y h => shift_inj 0 h
    refine Fintype.card_congr ((Equiv.ofBijective _ (Finite.injective_iff_bijective.1 s0)).subtypeEquiv fun x => ?_)
    show _ ↔ ¬ par hL (latticeShift x 0) = 0
    rw [par_shift hL x (Or.inl rfl)]
    generalize par hL x = b
    revert b; decide
  have h2 := Fintype.card_subtype_compl fun x : LatticeSite L => par hL x = 0
  have h3 := Fintype.card_subtype_le fun x : LatticeSite L => par hL x = 0
  have h4 : Fintype.card (LatticeSite L) = L ^ 4 := by
    show Fintype.card (Fin 4 → ZMod L) = _
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  omega

/-- **On the lattice in four dimensions, with the rule at every link**: four copies agree with a chance of at most `exp (-(7/4) (m (1 - m))⁶ L⁴)`. -/
theorem shared_in_four_dims (hL : 2 ∣ L) [Fintype (faceCode (ZMod 2) L)] {m : ℝ} (hm : 0 < m) {x : Face L → ℝ} (hx : ∀ f, x f ∈ Icc m (1 - m)) :
    agree (fun w : faceCode (ZMod 2) L => word x w) ≤ exp (-(7 / 4 * (m * (1 - m)) ^ 6 * (L : ℝ) ^ 4)) := by
  classical
  have hL2 : 2 ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hL
  have h := code_lose (J := {x : LatticeSite L // par hL x = 0}) (v := fun j => cubeAt j.1) (faceCode (ZMod 2) L) (fun j => cubeWord_mem _ _ _) (fun f j j' h1 h2 => Subtype.ext (even_apart hL j.2 j'.2 h1 h2))
    (k := 6) (fun j => by unfold cellsOf cubeAt; convert cubeWord_weight (R := ZMod 2) hL2 j.1 _ _) (by norm_num) hm hx
  refine h.trans (le_of_eq ?_)
  have hc : (2 : ℝ) * Fintype.card {x : LatticeSite L // par hL x = 0} = (L : ℝ) ^ 4 := by exact_mod_cast card_even hL
  congr 2
  rw [← hc]; ring

end Lattice

end RH.CellDefect

end
