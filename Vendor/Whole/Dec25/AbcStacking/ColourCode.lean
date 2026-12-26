import Vendor.Whole.Dec25.AbcStacking.ColourStack

/-!
# The distance of a code is the gap of its colours, and a code heals stacking faults

Tom, 2026-12-25: "3 is color … 111 is time and there we have likely our codes", "Push, keep chasing".

`ColourStack.lean` has the three layers of the close-packed crystal as the three colours, and the tetracode's words as the steps of four crystals. Here are any number `n` of crystals and any code `C` of words over
`ℤ/3` that says which colours may appear together. A state is a place `z i` in each crystal, `Glued C` if its colours `word z` are a word of `C`; `size z = Σ quad (z i)` is its squared length times `3/2`.

* **`weight_le_size`**, **`lightest_iff`**: a state has at least the size of the number of its coloured crystals, and exactly that size when each coloured crystal is in one of the three states of its colour and
  the others are at rest. `card_lightest`: there are `3^weight` of these, the product of the dimensions of the colour fluxes (`lightest_dim`).
* **`gap_is_distance`**: so if every word of `C` but zero has at least `d` letters, every coloured state has size at least `d`; `colourless_size`: a colourless state that is not at rest has size at least `3`, the
  size of a step inside a layer.
* **`whole_iff`**: the squared length `2/3 · size` is a whole number exactly when the number of coloured crystals is a multiple of three. So a code all of whose words have such weights gives only whole lengths.
* **The tetracode** (`tetracode_gap`): `d = 3`: its lightest coloured states are as light as a step in a layer, and are the coloured roots of `E₈`.
* **The ternary Golay code** (`golay`, twelve crystals): **`golay_weights`**: `729` words, `264, 440, 24` of the weights `6, 9, 12` and no other but zero. **`golay_gap`**: every coloured state has size at least `6`,
  twice that of a step in a layer. `golay_count`: the lightest coloured states and the pairs of steps in two layers are `264 · 3⁶ + 66 · 36 = 194832 = 196560 − 24 · 72`.
* **Healing.** `heals`: if at most `t` crystals are at fault and `2t < d`, the word is known. **`tetracode_perfect`**: any colours of four crystals are at most one fault away from a word of the tetracode, and from
  exactly one: every single fault has exactly one repair.

**Triviality check.** All of this is Conway and Sloane's construction of lattices from ternary codes (*Sphere packings, lattices and groups*, chapter 7), known. New in the tree are the general statement, that the
distance of the code is the gap, and the reading with colours and faults. `golay_count` is arithmetic beside two counts; that `194832` is the number of vectors of squared length `4` in the Niemeier lattice with `72` roots
is cited.

What is not here: a mass gap of a quantum field, which has nothing to do with this one: here colour is a label of a lattice and `size` a length. No Hamiltonian that heals; no Leech lattice, which is not glued from `A₂`.
-/

set_option autoImplicit false

namespace RH.ColourStack

open RH.ColourGlue

variable {n : ℕ}

/-! ## 1. States of `n` crystals -/

/-- The colours of a state. -/
def word (z : Fin n → ℤ × ℤ) : Fin n → ZMod 3 := fun i => (((z i).1 - (z i).2 : ℤ) : ZMod 3)

/-- The squared length, times `3/2`. -/
def size (z : Fin n → ℤ × ℤ) : ℤ := ∑ i, quad (z i)

/-- The number of coloured crystals. -/
def weight (w : Fin n → ZMod 3) : ℕ := (Finset.univ.filter fun i => w i ≠ 0).card

/-- The colours are a word of the code. -/
def Glued (C : Set (Fin n → ZMod 3)) (z : Fin n → ℤ × ℤ) : Prop := word z ∈ C

theorem weight_eq_sum (w : Fin n → ZMod 3) : (weight w : ℤ) = ∑ i, if w i = 0 then (0 : ℤ) else 1 := by
  rw [weight, Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by by_cases h : w i = 0 <;> simp [h]

/-- One crystal: the size is at least one if it is coloured. -/
theorem one_le_quad {z : ℤ × ℤ} (h : ((z.1 - z.2 : ℤ) : ZMod 3) ≠ 0) : 1 ≤ quad z := by
  have h0 := quad_nonneg z
  rcases h0.lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    apply h
    rw [quad_eq_zero h1.symm]
    simp

theorem letter_le_quad (z : ℤ × ℤ) : (if ((z.1 - z.2 : ℤ) : ZMod 3) = 0 then (0 : ℤ) else 1) ≤ quad z := by
  split_ifs with h
  · exact quad_nonneg z
  · exact one_le_quad h

theorem letter_eq_quad (z : ℤ × ℤ) (a : ZMod 3) : z ∈ states a ↔ ((z.1 - z.2 : ℤ) : ZMod 3) = a ∧ quad z = if a = 0 then 0 else 1 := by
  constructor
  · intro h
    exact ⟨(quad_of_mem h).2, (quad_of_mem h).1⟩
  · rintro ⟨h1, h2⟩
    by_cases ha : a = 0
    · rw [if_pos ha] at h2
      rw [quad_eq_zero h2, ha]
      decide
    · rw [if_neg ha] at h2
      rw [← h1]
      exact mem_states_of_quad h2

/-- **The size is at least the number of coloured crystals.** -/
theorem weight_le_size (z : Fin n → ℤ × ℤ) : (weight (word z) : ℤ) ≤ size z := by
  rw [weight_eq_sum]
  exact Finset.sum_le_sum fun i _ => letter_le_quad (z i)

/-- **The lightest states of a word**: a state of its colour in each coloured crystal, and rest in the others. -/
theorem lightest_iff (w : Fin n → ZMod 3) (z : Fin n → ℤ × ℤ) : (word z = w ∧ size z = weight w) ↔ ∀ i, z i ∈ states (w i) := by
  constructor
  · rintro ⟨rfl, h⟩ i
    rw [weight_eq_sum] at h
    have h2 := (Finset.sum_eq_sum_iff_of_le fun i _ => letter_le_quad (z i)).1 h.symm i (Finset.mem_univ i)
    exact (letter_eq_quad _ _).2 ⟨rfl, h2.symm⟩
  · intro h
    have h1 := fun i => (letter_eq_quad _ _).1 (h i)
    refine ⟨funext fun i => (h1 i).1, ?_⟩
    rw [weight_eq_sum]
    exact Finset.sum_congr rfl fun i _ => (h1 i).2

/-- There are `3^weight` of them. -/
theorem card_lightest (w : Fin n → ZMod 3) : (Fintype.piFinset fun i => states (w i)).card = 3 ^ weight w := by
  rw [Fintype.card_piFinset, weight, ← Finset.prod_const, Finset.prod_filter]
  exact Finset.prod_congr rfl fun i _ => by rw [card_states]; by_cases h : w i = 0 <;> simp [h]

/-- The product of the dimensions of the colour fluxes of SU(3). -/
theorem lightest_dim (w : Fin n → ZMod 3) : ∏ i, (colours (w i)).dim = 3 ^ weight w := by
  rw [← card_lightest, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun i _ => (card_states_eq_dim _).symm

/-! ## 2. The gap -/

/-- **The distance of the code is the gap of its colours.** -/
theorem gap_is_distance {C : Set (Fin n → ZMod 3)} {d : ℕ} (hd : ∀ w ∈ C, w ≠ 0 → d ≤ weight w) {z : Fin n → ℤ × ℤ} (hz : Glued C z) (hc : word z ≠ 0) : (d : ℤ) ≤ size z :=
  (Int.ofNat_le.2 (hd _ hz hc)).trans (weight_le_size z)

theorem quad_three {z : ℤ × ℤ} (h : ((z.1 - z.2 : ℤ) : ZMod 3) = 0) (h0 : z ≠ (0, 0)) : 3 ≤ quad z := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 h
  have h1 := quad_nonneg z
  have h2 : quad z ≠ 0 := fun k => h0 (quad_eq_zero k)
  have h3 : quad z = 3 * (3 * k ^ 2 + z.1 * z.2) := by
    have : z.1 = z.2 + 3 * k := by push_cast at hk; linarith
    unfold quad
    rw [this]
    ring
  omega

/-- **A colourless state that is not at rest has at least the size of a step in a layer.** -/
theorem colourless_size {z : Fin n → ℤ × ℤ} (h : word z = 0) (h0 : ∃ i, z i ≠ (0, 0)) : 3 ≤ size z := by
  obtain ⟨i, hi⟩ := h0
  exact (quad_three (congrFun h i) hi).trans (Finset.single_le_sum (f := fun i => quad (z i)) (fun j _ => quad_nonneg _) (Finset.mem_univ i))

/-- **The squared length is whole exactly when the number of coloured crystals is a multiple of three.** -/
theorem whole_iff (z : Fin n → ℤ × ℤ) : (3 : ℤ) ∣ size z ↔ 3 ∣ weight (word z) := by
  have h1 : ((size z : ℤ) : ZMod 3) = ((weight (word z) : ℤ) : ZMod 3) := by
    rw [weight_eq_sum, size]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ((quad (z i) : ℤ) : ZMod 3) = (word z i) ^ 2 := by
      have e : quad (z i) = ((z i).1 - (z i).2) ^ 2 + 3 * ((z i).1 * (z i).2) := by unfold quad; ring
      rw [e]
      unfold word
      push_cast
      rw [three_zero, zero_mul, add_zero]
    have h3 : ∀ a : ZMod 3, a ^ 2 = if a = 0 then 0 else 1 := by decide
    rw [h2, h3]
  have a : ((size z : ℤ) : ZMod 3) = 0 ↔ (3 : ℤ) ∣ size z := ZMod.intCast_zmod_eq_zero_iff_dvd _ 3
  rw [← a, h1, Int.cast_natCast]
  exact ZMod.natCast_eq_zero_iff _ 3

/-- For the tetracode every coloured state has at least the size of a step in a layer. -/
theorem tetracode_gap {z : Fin 4 → ℤ × ℤ} (hz : Glued (tetracode : Set (Fin 4 → ZMod 3)) z) (hc : word z ≠ 0) : 3 ≤ size z := by
  have := gap_is_distance (d := 3) (fun w hw h0 => (tetracode_weight hw h0).ge) hz hc
  exact_mod_cast this

/-! ## 3. The ternary Golay code -/

/-- The words of the ternary Golay code of length twelve, by their first six letters. -/
def golay (c : Fin 6 → ZMod 3) : Fin 12 → ZMod 3 :=
  ![c 0, c 1, c 2, c 3, c 4, c 5, c 1 + c 2 + c 3 + c 4 + c 5, c 0 + c 2 + 2 * c 3 + 2 * c 4 + c 5, c 0 + c 1 + c 3 + 2 * c 4 + 2 * c 5,
    c 0 + 2 * c 1 + c 2 + c 4 + 2 * c 5, c 0 + 2 * c 1 + 2 * c 2 + c 3 + c 5, c 0 + c 1 + 2 * c 2 + 2 * c 3 + c 4]

/-- One word, counted at its weight. -/
def tally (k : ℕ) : ℕ × ℕ × ℕ × ℕ := (if k = 0 then 1 else 0, if k = 6 then 1 else 0, if k = 9 then 1 else 0, if k = 12 then 1 else 0)

theorem golay_tally : ∑ c, tally (weight (golay c)) = (1, 264, 440, 24) := by decide +kernel

/-- **Its words have the weights `0, 6, 9, 12`**: `1, 264, 440, 24` of them. -/
theorem golay_weights : (Finset.univ.filter fun c => weight (golay c) = 0).card = 1 ∧ (Finset.univ.filter fun c => weight (golay c) = 6).card = 264 ∧
    (Finset.univ.filter fun c => weight (golay c) = 9).card = 440 ∧ (Finset.univ.filter fun c => weight (golay c) = 12).card = 24 := by
  have h := golay_tally
  simp only [tally, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at h
  simp only [Finset.card_filter]
  exact h

theorem golay_distance : ∀ c : Fin 6 → ZMod 3, golay c ≠ 0 → 6 ≤ weight (golay c) ∧ 3 ∣ weight (golay c) := by decide +kernel

/-- **Twelve crystals glued by the Golay code: every coloured state has at least twice the size of a step in a layer.** -/
theorem golay_gap {z : Fin 12 → ℤ × ℤ} (hz : Glued (Set.range golay) z) (hc : word z ≠ 0) : 6 ≤ size z := by
  have := gap_is_distance (d := 6) (C := Set.range golay) (by rintro _ ⟨c, rfl⟩ h0; exact (golay_distance c h0).1) hz hc
  exact_mod_cast this

/-- The lightest coloured states, with the pairs of steps in two layers. -/
theorem golay_count : ∑ c ∈ Finset.univ.filter (fun c => weight (golay c) = 6), (Fintype.piFinset fun i => states (golay c i)).card = 192456 ∧
    192456 + Nat.choose 12 2 * (6 * 6) = 194832 ∧ 194832 = 196560 - 24 * 72 := by
  refine ⟨?_, by decide, by norm_num⟩
  rw [Finset.sum_congr rfl fun c hc => by rw [card_lightest, (Finset.mem_filter.1 hc).2], Finset.sum_const, golay_weights.2.1]
  norm_num

/-! ## 4. Healing -/

theorem weight_sub_le (u v : Fin n → ZMod 3) : weight (u - v) ≤ weight u + weight v := by
  unfold weight
  refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le _ _)
  have h := (Finset.mem_filter.1 hi).2
  by_contra k
  rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at k
  have k1 : u i = 0 := by by_contra q; exact k.1 ⟨Finset.mem_univ _, q⟩
  have k2 : v i = 0 := by by_contra q; exact k.2 ⟨Finset.mem_univ _, q⟩
  exact h (by rw [Pi.sub_apply, k1, k2, sub_zero])

/-- **At most `t` faults in a code of distance more than `2t` leave no doubt about the word.** -/
theorem heals {C : AddSubgroup (Fin n → ZMod 3)} {d t : ℕ} (hd : ∀ w ∈ C, w ≠ 0 → d ≤ weight w) (ht : 2 * t < d) {w w' e e' : Fin n → ZMod 3} (hw : w ∈ C) (hw' : w' ∈ C)
    (he : weight e ≤ t) (he' : weight e' ≤ t) (h : w + e = w' + e') : w = w' := by
  by_contra hne
  have h1 : w - w' = e' - e := by rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
  have h2 := hd _ (C.sub_mem hw hw') (sub_ne_zero.2 hne)
  rw [h1] at h2
  have := weight_sub_le e' e
  omega

theorem tetracode_ball : ∀ v : Fin 4 → ZMod 3, (Finset.univ.filter fun p : ZMod 3 × ZMod 3 => weight (v - RH.ColourGlue.word p.1 p.2) ≤ 1).card = 1 := by decide +kernel

/-- **The tetracode is perfect**: any four colours are at most one fault away from exactly one word. -/
theorem tetracode_perfect (v : Fin 4 → ZMod 3) : ∃! w, w ∈ tetracode ∧ weight (v - w) ≤ 1 := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (tetracode_ball v)
  have h1 : p ∈ Finset.univ.filter fun p : ZMod 3 × ZMod 3 => weight (v - RH.ColourGlue.word p.1 p.2) ≤ 1 := by rw [hp]; exact Finset.mem_singleton_self p
  refine ⟨RH.ColourGlue.word p.1 p.2, ⟨word_mem _ _, (Finset.mem_filter.1 h1).2⟩, ?_⟩
  rintro w ⟨hw, hd⟩
  have h2 : (w 0, w 1) ∈ Finset.univ.filter fun p : ZMod 3 × ZMod 3 => weight (v - RH.ColourGlue.word p.1 p.2) ≤ 1 := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [eq_word hw] at hd
    exact hd
  rw [hp, Finset.mem_singleton] at h2
  rw [eq_word hw, ← h2]

end RH.ColourStack

#print axioms RH.ColourStack.weight_le_size
#print axioms RH.ColourStack.lightest_iff
#print axioms RH.ColourStack.card_lightest
#print axioms RH.ColourStack.lightest_dim
#print axioms RH.ColourStack.gap_is_distance
#print axioms RH.ColourStack.colourless_size
#print axioms RH.ColourStack.whole_iff
#print axioms RH.ColourStack.tetracode_gap
#print axioms RH.ColourStack.golay_weights
#print axioms RH.ColourStack.golay_distance
#print axioms RH.ColourStack.golay_gap
#print axioms RH.ColourStack.golay_count
#print axioms RH.ColourStack.heals
#print axioms RH.ColourStack.tetracode_perfect
