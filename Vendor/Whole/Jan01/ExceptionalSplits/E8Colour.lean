import Vendor.Whole.Dec30.ThesisCh8.Roots
import Vendor.Whole.Dec30.ThesisCh8.Generations

/-!
# `E₈ ⊃ (SU(3) × E₆)/ℤ₃` on the tree's roots: `240 = 72 + 6 + 162`, and the 162 split `81 + 81` by triality

Mined from OpenAI's release of 31 December 2026, *The arithmetic tensor curve*, paper XXIV ("Strict transfer reduced to two
tests for split `E₈`"), §1.2. To descend from `E₈` to `E₆` they rotate the relative centre by `2π/3`. This file proves on
the tree's roots the split that rotation acts on. `Dec30/ThesisCh8/Roots.lean` lists it under "not in Lean here", because
a kernel enumeration of the 240 roots peaked at 16 GB.

**Used by name.** `RH.GluedGenus.e8RootsDbl` (the 240 roots, doubled coordinates) and `RH.GluedGenus.InE8Dbl`;
`RH.ThesisCh8.neutral`, `colourA2`, `matter` (`Roots.lean`; `neutral_iff_orth` there identifies `neutral` with the roots
orthogonal to the colour `A₂`); `RH.ThesisCh8.lift` (`Generations.lean`).

**How it is proved, without enumerating the roots.** A vector of `ℤ⁸` is its first three coordinates (the colour part
`s`) and its last five (`y`). **`split`**: for every predicate `P s y`, the roots with `P` number
`Σ_{s ∈ {−2,0,2}³} #{y ∈ {−2,0,2}⁵ : |s|² + |y|² = 8, P} + Σ_{s ∈ {±1}³} #{y ∈ {±1}⁵ : Σs + Σy ≡ 0 (4), P}`.
The proof is structural: the even roots are the vectors in `{−2,0,2}⁸` of norm 8, whose sum is then `≡ 0 (mod 4)`
(`even_sum`); the odd roots are `{±1}⁸` with sum `≡ 0 (mod 4)`. When `P` depends on `s` alone, every fibre is one of four
tail counts, `#{y : |y|² = 8, 4, 0, −4} = 40, 10, 1, 0`, and `16` for the odd ones. Each is decided on at most 243
vectors. The remaining sums run over 27 and 8 prefixes.

**What is proved here** (no hypothesis):
* **`card_total`**: `e8RootsDbl.card = 240`.
* **`neutral_card`**: `neutral.card = 72`, the `E₆` roots.
* **`colour_card`**: `colourA2.card = 6`, the `SU(3)` roots.
* **`matter_eq`**: a root is a matter root exactly when `x₀ + x₁ + x₂ ≢ 0 (mod 3)`: the colour triality is nonzero on
  matter and zero on the adjoint `78 + 8` roots.
* **`matter_card`**: `matter.card = 162`; **`matter_one`**, **`matter_two`**: 81 roots of triality `1` and 81 of
  triality `2` (`(27, 3)` and `(27̄, 3̄)`).

**What it teaches.** The `ℤ₃` that XXIV rotates by is the tree's colour centre: it is trivial on the `72 + 6` roots of
`E₆ × SU(3)` and it is `±1` on the 162 others. So `E₈ ⊃ (SU(3) × E₆)/ℤ₃`, exactly as `Roots.lean`'s notes said, now a
theorem.

**What is not proved here.** The split into the 27 weights of each triplet weight (27 per weight), the sectors `40, 96, 66,
38`, and the moments of `Roots.lean`'s notes.
-/

set_option autoImplicit false

namespace RH.ExceptionalSplits

open Finset RH.GluedGenus RH.ThesisCh8

/-! ## 1. Colour part and tail -/

def E3 : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => ({-2, 0, 2} : Finset ℤ)
def O3 : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => ({-1, 1} : Finset ℤ)
def E5 : Finset (Fin 5 → ℤ) := Fintype.piFinset fun _ => ({-2, 0, 2} : Finset ℤ)
def O5 : Finset (Fin 5 → ℤ) := Fintype.piFinset fun _ => ({-1, 1} : Finset ℤ)

def pre (x : Fin 8 → ℤ) : Fin 3 → ℤ := ![x 0, x 1, x 2]
def tail (x : Fin 8 → ℤ) : Fin 5 → ℤ := ![x 3, x 4, x 5, x 6, x 7]

def sq3 (s : Fin 3 → ℤ) : ℤ := ∑ i, s i ^ 2
def sm3 (s : Fin 3 → ℤ) : ℤ := ∑ i, s i
def sq5 (y : Fin 5 → ℤ) : ℤ := ∑ i, y i ^ 2
def sm5 (y : Fin 5 → ℤ) : ℤ := ∑ i, y i

theorem lift_pre_tail (x : Fin 8 → ℤ) : lift (pre x) (tail x) = x := by
  funext i; fin_cases i <;> rfl

theorem pre_lift (s : Fin 3 → ℤ) (y : Fin 5 → ℤ) : pre (lift s y) = s := by
  funext i; fin_cases i <;> rfl

theorem tail_lift (s : Fin 3 → ℤ) (y : Fin 5 → ℤ) : tail (lift s y) = y := by
  funext i; fin_cases i <;> rfl

theorem sq_split (x : Fin 8 → ℤ) : ∑ i, x i ^ 2 = sq3 (pre x) + sq5 (tail x) := by
  simp only [Fin.sum_univ_eight, sq3, sq5, Fin.sum_univ_three, Fin.sum_univ_five, pre, tail]
  simp; ring

theorem sm_split (x : Fin 8 → ℤ) : ∑ i, x i = sm3 (pre x) + sm5 (tail x) := by
  simp only [Fin.sum_univ_eight, sm3, sm5, Fin.sum_univ_three, Fin.sum_univ_five, pre, tail]
  simp; ring

theorem mem_pi8 (S : Finset ℤ) (x : Fin 8 → ℤ) : x ∈ Fintype.piFinset (fun _ : Fin 8 => S) ↔
    pre x ∈ Fintype.piFinset (fun _ : Fin 3 => S) ∧ tail x ∈ Fintype.piFinset (fun _ : Fin 5 => S) := by
  simp only [Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i => by fin_cases i <;> exact h _, fun i => by fin_cases i <;> exact h _⟩
  · rintro ⟨h1, h2⟩ i
    fin_cases i
    exacts [h1 0, h1 1, h1 2, h2 0, h2 1, h2 2, h2 3, h2 4]

/-! ## 2. The two kinds of roots -/

/-- The integer roots, as in `e8RootsDbl`. -/
def evenPart : Finset (Fin 8 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 8 => ({-2, 0, 2} : Finset ℤ)).filter fun x => InE8Dbl x ∧ ∑ i, x i ^ 2 = 8
/-- The half-integer roots, as in `e8RootsDbl`. -/
def oddPart : Finset (Fin 8 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 8 => ({-1, 1} : Finset ℤ)).filter fun x => InE8Dbl x ∧ ∑ i, x i ^ 2 = 8

theorem e8_eq : e8RootsDbl = evenPart ∪ oddPart := rfl

theorem even_coord {a : ℤ} (h : a ∈ ({-2, 0, 2} : Finset ℤ)) : a % 2 = 0 ∧ (2 * a - a ^ 2) % 8 = 0 := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> norm_num

theorem odd_coord {a : ℤ} (h : a ∈ ({-1, 1} : Finset ℤ)) : a % 2 = 1 ∧ a ^ 2 = 1 := by
  simp only [mem_insert, mem_singleton] at h
  rcases h with rfl | rfl <;> norm_num

/-- **An integer vector of norm 8 has sum `≡ 0 (mod 4)`.** -/
theorem even_sum {x : Fin 8 → ℤ} (h : ∀ i, x i ∈ ({-2, 0, 2} : Finset ℤ)) (hs : ∑ i, x i ^ 2 = 8) :
    (∑ i, x i) % 4 = 0 := by
  have c := fun i => (even_coord (h i)).2
  rw [Fin.sum_univ_eight] at hs ⊢
  have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3
  have c4 := c 4; have c5 := c 5; have c6 := c 6; have c7 := c 7
  generalize x 0 ^ 2 = q0 at hs c0
  generalize x 1 ^ 2 = q1 at hs c1
  generalize x 2 ^ 2 = q2 at hs c2
  generalize x 3 ^ 2 = q3 at hs c3
  generalize x 4 ^ 2 = q4 at hs c4
  generalize x 5 ^ 2 = q5 at hs c5
  generalize x 6 ^ 2 = q6 at hs c6
  generalize x 7 ^ 2 = q7 at hs c7
  omega

theorem mem_even (x : Fin 8 → ℤ) : x ∈ evenPart ↔
    x ∈ Fintype.piFinset (fun _ : Fin 8 => ({-2, 0, 2} : Finset ℤ)) ∧ ∑ i, x i ^ 2 = 8 := by
  unfold evenPart
  rw [mem_filter]
  constructor
  · rintro ⟨h, -, hs⟩; exact ⟨h, hs⟩
  · rintro ⟨h, hs⟩
    have h' := Fintype.mem_piFinset.1 h
    refine ⟨h, ⟨fun i => ?_, even_sum h' hs⟩, hs⟩
    rw [(even_coord (h' i)).1, (even_coord (h' 0)).1]

theorem mem_odd8 (x : Fin 8 → ℤ) : x ∈ oddPart ↔
    x ∈ Fintype.piFinset (fun _ : Fin 8 => ({-1, 1} : Finset ℤ)) ∧ (∑ i, x i) % 4 = 0 := by
  unfold oddPart
  rw [mem_filter]
  constructor
  · rintro ⟨h, ⟨-, hs⟩, -⟩; exact ⟨h, hs⟩
  · rintro ⟨h, hs⟩
    have h' := Fintype.mem_piFinset.1 h
    refine ⟨h, ⟨fun i => ?_, hs⟩, ?_⟩
    · rw [(odd_coord (h' i)).1, (odd_coord (h' 0)).1]
    · simp only [fun i => (odd_coord (h' i)).2]; simp

theorem even_odd_disjoint : Disjoint evenPart oddPart := by
  rw [disjoint_left]
  intro x h1 h2
  have a := Fintype.mem_piFinset.1 ((mem_even x).1 h1).1 0
  have b := Fintype.mem_piFinset.1 ((mem_odd8 x).1 h2).1 0
  simp only [mem_insert, mem_singleton] at a b
  omega

/-! ## 3. Counting by the colour part -/

theorem card_filter_product {α β : Type*} (A : Finset α) (B : Finset β) (R : α × β → Prop) [DecidablePred R] :
    ((A ×ˢ B).filter R).card = ∑ a ∈ A, (B.filter fun b => R (a, b)).card := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun a _ => (card_filter _ _).symm

theorem lift_injective : Function.Injective fun p : (Fin 3 → ℤ) × (Fin 5 → ℤ) => lift p.1 p.2 := by
  intro p q h
  have h1 := congrArg pre h
  have h2 := congrArg tail h
  simp only [pre_lift, tail_lift] at h1 h2
  exact Prod.ext h1 h2

theorem even_filter (P : (Fin 3 → ℤ) → (Fin 5 → ℤ) → Prop) [∀ s y, Decidable (P s y)] :
    evenPart.filter (fun x => P (pre x) (tail x)) =
      ((E3 ×ˢ E5).filter fun p => sq3 p.1 + sq5 p.2 = 8 ∧ P p.1 p.2).image fun p => lift p.1 p.2 := by
  ext x
  simp only [mem_filter, mem_image, mem_product, mem_even, mem_pi8]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hs⟩, hp⟩
    exact ⟨(pre x, tail x), ⟨⟨h1, h2⟩, by rw [← sq_split]; exact hs, hp⟩, lift_pre_tail x⟩
  · rintro ⟨p, ⟨⟨h1, h2⟩, hs, hp⟩, rfl⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [pre_lift]; exact h1
    · rw [tail_lift]; exact h2
    · rw [sq_split, pre_lift, tail_lift]; exact hs
    · rw [pre_lift, tail_lift]; exact hp

theorem odd_filter (P : (Fin 3 → ℤ) → (Fin 5 → ℤ) → Prop) [∀ s y, Decidable (P s y)] :
    oddPart.filter (fun x => P (pre x) (tail x)) =
      ((O3 ×ˢ O5).filter fun p => (sm3 p.1 + sm5 p.2) % 4 = 0 ∧ P p.1 p.2).image fun p => lift p.1 p.2 := by
  ext x
  simp only [mem_filter, mem_image, mem_product, mem_odd8, mem_pi8]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hs⟩, hp⟩
    exact ⟨(pre x, tail x), ⟨⟨h1, h2⟩, by rw [← sm_split]; exact hs, hp⟩, lift_pre_tail x⟩
  · rintro ⟨p, ⟨⟨h1, h2⟩, hs, hp⟩, rfl⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [pre_lift]; exact h1
    · rw [tail_lift]; exact h2
    · rw [sm_split, pre_lift, tail_lift]; exact hs
    · rw [pre_lift, tail_lift]; exact hp

/-- **The roots with `P` counted by their colour part.** -/
theorem split (P : (Fin 3 → ℤ) → (Fin 5 → ℤ) → Prop) [∀ s y, Decidable (P s y)] :
    (e8RootsDbl.filter fun x => P (pre x) (tail x)).card =
      (∑ s ∈ E3, (E5.filter fun y => sq3 s + sq5 y = 8 ∧ P s y).card) +
        ∑ s ∈ O3, (O5.filter fun y => (sm3 s + sm5 y) % 4 = 0 ∧ P s y).card := by
  rw [e8_eq, filter_union, card_union_of_disjoint (disjoint_filter_filter even_odd_disjoint), even_filter, odd_filter,
    card_image_of_injective _ lift_injective, card_image_of_injective _ lift_injective, card_filter_product,
    card_filter_product]

/-! ## 4. The tail counts -/

/-- The number of even tails completing a colour part of norm `n`. -/
def tE (n : ℤ) : ℕ := (E5.filter fun y => n + sq5 y = 8).card
/-- The same with the tail zero. -/
def tEz (n : ℤ) : ℕ := (E5.filter fun y => n + sq5 y = 8 ∧ y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0).card
/-- The number of odd tails completing a colour part of sum `t`. -/
def tO (t : ℤ) : ℕ := (O5.filter fun y => (t + sm5 y) % 4 = 0).card

theorem tE_0 : tE 0 = 40 := by decide +kernel
theorem tE_4 : tE 4 = 10 := by decide +kernel
theorem tE_8 : tE 8 = 1 := by decide +kernel
theorem tE_12 : tE 12 = 0 := by decide +kernel
theorem tEz_0 : tEz 0 = 0 := by decide +kernel
theorem tEz_4 : tEz 4 = 0 := by decide +kernel
theorem tEz_8 : tEz 8 = 1 := by decide +kernel
theorem tEz_12 : tEz 12 = 0 := by decide +kernel
theorem tO_m3 : tO (-3) = 16 := by decide +kernel
theorem tO_m1 : tO (-1) = 16 := by decide +kernel
theorem tO_1 : tO 1 = 16 := by decide +kernel
theorem tO_3 : tO 3 = 16 := by decide +kernel

theorem sq3_vals : ∀ s ∈ E3, sq3 s = 0 ∨ sq3 s = 4 ∨ sq3 s = 8 ∨ sq3 s = 12 := by decide +kernel
theorem sm3_vals : ∀ s ∈ O3, sm3 s = -3 ∨ sm3 s = -1 ∨ sm3 s = 1 ∨ sm3 s = 3 := by decide +kernel

/-- The even count as a function of the colour norm. -/
def gE (n : ℤ) : ℕ := if n = 0 then 40 else if n = 4 then 10 else if n = 8 then 1 else 0
def gEz (n : ℤ) : ℕ := if n = 8 then 1 else 0

theorem tE_eq {s : Fin 3 → ℤ} (hs : s ∈ E3) : tE (sq3 s) = gE (sq3 s) := by
  rcases sq3_vals s hs with h | h | h | h <;> rw [h] <;> simp [gE, tE_0, tE_4, tE_8, tE_12]

theorem tEz_eq {s : Fin 3 → ℤ} (hs : s ∈ E3) : tEz (sq3 s) = gEz (sq3 s) := by
  rcases sq3_vals s hs with h | h | h | h <;> rw [h] <;> simp [gEz, tEz_0, tEz_4, tEz_8, tEz_12]

theorem tO_eq {s : Fin 3 → ℤ} (hs : s ∈ O3) : tO (sm3 s) = 16 := by
  rcases sm3_vals s hs with h | h | h | h <;> rw [h]
  exacts [tO_m3, tO_m1, tO_1, tO_3]

/-- **Roots counted by a condition on the colour part alone.** -/
theorem count_pre (Q : (Fin 3 → ℤ) → Prop) [DecidablePred Q] :
    (e8RootsDbl.filter fun x => Q (pre x)).card =
      (∑ s ∈ E3, if Q s then gE (sq3 s) else 0) + ∑ s ∈ O3, if Q s then 16 else 0 := by
  refine (split (fun s (_ : Fin 5 → ℤ) => Q s)).trans ?_
  beta_reduce
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun s hs => ?_
    by_cases hq : Q s
    · simp only [hq, and_true, if_true]; exact tE_eq hs
    · simp [hq]
  · refine sum_congr rfl fun s hs => ?_
    by_cases hq : Q s
    · simp only [hq, and_true, if_true]; exact tO_eq hs
    · simp [hq]

/-! ## 5. The split -/

/-- **240 roots.** -/
theorem card_total : e8RootsDbl.card = 240 := by
  have h := count_pre (fun _ => True)
  rw [filter_true_of_mem (fun _ _ => trivial)] at h
  exact h.trans (by decide +kernel)

/-- **72 neutral roots, the roots of `E₆`.** -/
theorem neutral_card : neutral.card = 72 := by
  have e : neutral = e8RootsDbl.filter fun x => (fun s : Fin 3 → ℤ => s 0 = s 1 ∧ s 1 = s 2) (pre x) :=
    filter_congr fun _ _ => Iff.rfl
  rw [e]; exact (count_pre (fun s : Fin 3 → ℤ => s 0 = s 1 ∧ s 1 = s 2)).trans (by decide +kernel)

/-- **6 colour roots, the roots of `SU(3)`.** -/
theorem colour_card : colourA2.card = 6 := by
  let P : (Fin 3 → ℤ) → (Fin 5 → ℤ) → Prop :=
    fun s y => y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ s 0 + s 1 + s 2 = 0
  have e : colourA2 = e8RootsDbl.filter fun x => P (pre x) (tail x) := filter_congr fun _ _ => Iff.rfl
  rw [e]
  refine (split P).trans ?_
  have hE : ∀ s ∈ E3, (E5.filter fun y => sq3 s + sq5 y = 8 ∧ P s y).card =
      if s 0 + s 1 + s 2 = 0 then gEz (sq3 s) else 0 := by
    intro s hs
    by_cases hq : s 0 + s 1 + s 2 = 0
    · rw [if_pos hq, ← tEz_eq hs]
      unfold tEz
      exact congrArg Finset.card (filter_congr fun y _ => by simp only [P, hq, and_true])
    · rw [if_neg hq, card_eq_zero, filter_eq_empty_iff]
      intro y _ h; exact hq h.2.2.2.2.2.2
  have hO : ∀ s ∈ O3, (O5.filter fun y => (sm3 s + sm5 y) % 4 = 0 ∧ P s y).card = 0 := by
    intro s _
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy h
    have := Fintype.mem_piFinset.1 hy 0
    simp only [mem_insert, mem_singleton] at this
    have h0 : y 0 = 0 := h.2.1
    omega
  rw [sum_congr rfl hE, sum_congr rfl hO, sum_const_zero, add_zero]
  decide +kernel

/-- The matter roots with zero triality: none (a helper). -/
def zeroTrialityMatter : Finset (Fin 8 → ℤ) :=
  e8RootsDbl.filter fun x => (fun (s : Fin 3 → ℤ) (y : Fin 5 → ℤ) =>
    ¬ (s 0 = s 1 ∧ s 1 = s 2) ∧ ¬ (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ s 0 + s 1 + s 2 = 0) ∧
      (s 0 + s 1 + s 2) % 3 = 0) (pre x) (tail x)

theorem zero_prefix : ∀ s ∈ E3, ¬ (s 0 = s 1 ∧ s 1 = s 2) → (s 0 + s 1 + s 2) % 3 = 0 →
    sq3 s = 8 ∧ s 0 + s 1 + s 2 = 0 := by decide +kernel

theorem zero_prefix_odd : ∀ s ∈ O3, ¬ (s 0 = s 1 ∧ s 1 = s 2) → ¬ (s 0 + s 1 + s 2) % 3 = 0 := by decide +kernel

theorem tail_zero {y : Fin 5 → ℤ} (h : sq5 y = 0) : y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 := by
  simp only [sq5, Fin.sum_univ_five] at h
  have a0 := sq_nonneg (y 0); have a1 := sq_nonneg (y 1); have a2 := sq_nonneg (y 2)
  have a3 := sq_nonneg (y 3); have a4 := sq_nonneg (y 4)
  refine ⟨pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
    pow_eq_zero_iff two_ne_zero |>.1 (by linarith), pow_eq_zero_iff two_ne_zero |>.1 (by linarith),
    pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩

theorem zeroTrialityMatter_empty : zeroTrialityMatter = ∅ := by
  rw [← card_eq_zero, zeroTrialityMatter]
  refine (split (fun (s : Fin 3 → ℤ) (y : Fin 5 → ℤ) =>
    ¬ (s 0 = s 1 ∧ s 1 = s 2) ∧ ¬ (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ s 0 + s 1 + s 2 = 0) ∧
      (s 0 + s 1 + s 2) % 3 = 0)).trans ?_
  beta_reduce
  have hE : ∀ s ∈ E3, (E5.filter fun y => sq3 s + sq5 y = 8 ∧ (¬ (s 0 = s 1 ∧ s 1 = s 2) ∧
      ¬ (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ s 0 + s 1 + s 2 = 0) ∧ (s 0 + s 1 + s 2) % 3 = 0)).card = 0 := by
    intro s hs
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro y - ⟨h8, hn, hc, h3⟩
    obtain ⟨hsq, hsum⟩ := zero_prefix s hs hn h3
    obtain ⟨t0, t1, t2, t3, t4⟩ := tail_zero (show sq5 y = 0 by linarith)
    exact hc ⟨t0, t1, t2, t3, t4, hsum⟩
  have hO : ∀ s ∈ O3, (O5.filter fun y => (sm3 s + sm5 y) % 4 = 0 ∧ (¬ (s 0 = s 1 ∧ s 1 = s 2) ∧
      ¬ (y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0 ∧ s 0 + s 1 + s 2 = 0) ∧ (s 0 + s 1 + s 2) % 3 = 0)).card = 0 := by
    intro s hs
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro y - ⟨-, hn, -, h3⟩
    exact zero_prefix_odd s hs hn h3
  simp only [sum_congr rfl hE, sum_congr rfl hO, sum_const_zero, add_zero]

/-- **A root is a matter root exactly when its colour triality `x₀ + x₁ + x₂ mod 3` is nonzero.** -/
theorem matter_eq : matter = e8RootsDbl.filter fun x => (x 0 + x 1 + x 2) % 3 ≠ 0 := by
  ext x
  simp only [matter, mem_filter]
  constructor
  · rintro ⟨hx, hn, hc⟩
    refine ⟨hx, fun h3 => ?_⟩
    have hm : x ∈ zeroTrialityMatter := mem_filter.2 ⟨hx, hn, hc, h3⟩
    rw [zeroTrialityMatter_empty] at hm
    exact absurd hm (Finset.notMem_empty x)
  · rintro ⟨hx, h3⟩
    refine ⟨hx, fun h => h3 (by omega), fun h => h3 (by omega)⟩

/-- **162 matter roots.** -/
theorem matter_card : matter.card = 162 := by
  have e : (e8RootsDbl.filter fun x => (x 0 + x 1 + x 2) % 3 ≠ 0) =
      e8RootsDbl.filter fun x => (fun s : Fin 3 → ℤ => (s 0 + s 1 + s 2) % 3 ≠ 0) (pre x) :=
    filter_congr fun _ _ => Iff.rfl
  rw [matter_eq, e]
  exact (count_pre (fun s : Fin 3 → ℤ => (s 0 + s 1 + s 2) % 3 ≠ 0)).trans (by decide +kernel)

/-- **81 matter roots of triality 1.** -/
theorem matter_one : (matter.filter fun x => (x 0 + x 1 + x 2) % 3 = 1).card = 81 := by
  have e : (matter.filter fun x => (x 0 + x 1 + x 2) % 3 = 1) =
      e8RootsDbl.filter fun x => (fun s : Fin 3 → ℤ => (s 0 + s 1 + s 2) % 3 = 1) (pre x) := by
    rw [matter_eq, filter_filter]
    exact filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨by change (x 0 + x 1 + x 2) % 3 = 1 at h; omega, h⟩⟩
  rw [e]
  exact (count_pre (fun s : Fin 3 → ℤ => (s 0 + s 1 + s 2) % 3 = 1)).trans (by decide +kernel)

/-- **81 matter roots of triality 2.** -/
theorem matter_two : (matter.filter fun x => (x 0 + x 1 + x 2) % 3 = 2).card = 81 := by
  have e : (matter.filter fun x => (x 0 + x 1 + x 2) % 3 = 2) =
      e8RootsDbl.filter fun x => (fun s : Fin 3 → ℤ => (s 0 + s 1 + s 2) % 3 = 2) (pre x) := by
    rw [matter_eq, filter_filter]
    exact filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨by change (x 0 + x 1 + x 2) % 3 = 2 at h; omega, h⟩⟩
  rw [e]
  exact (count_pre (fun s : Fin 3 → ℤ => (s 0 + s 1 + s 2) % 3 = 2)).trans (by decide +kernel)

end RH.ExceptionalSplits

#print axioms RH.ExceptionalSplits.split
#print axioms RH.ExceptionalSplits.card_total
#print axioms RH.ExceptionalSplits.neutral_card
#print axioms RH.ExceptionalSplits.colour_card
#print axioms RH.ExceptionalSplits.matter_eq
#print axioms RH.ExceptionalSplits.matter_card
#print axioms RH.ExceptionalSplits.matter_one
#print axioms RH.ExceptionalSplits.matter_two
