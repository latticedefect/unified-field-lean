import Mathlib
import Vendor.Whole.Dec29.WeilES.EisensteinWeights
import Vendor.Whole.Dec30.TwinPrime.Pellet

/-!
# The twin count of `𝔽_q[t]` in degree 3, reduced to one surface

For `q` prime to `6`, let `N₂(q, 3)` count the monic cubics `f` over `𝔽_q` with `f` and `f + 1` both irreducible.

* **`card_twin_cubic`**: `N₂(q, 3) = q · M`, `M` the number of depressed pairs `(A, B)` with `x³ + Ax + B` and
  `x³ + Ax + B + 1` both without a root. The shift is the tree's `RH.WeilES.shiftEquiv`
  (`Vendor/Whole/Dec29/WeilES/EisensteinWeights.lean`): every monic cubic is one translate of one depressed cubic.
* **`three_rootless`**: for every `(A, B)`, `3 · [x³ + Ax + B has no root] = 3 − 3 r + R`, with `r` the number of roots
  and `R` the number of ordered pairs `(x₁, x₂) ≠ 0` with `x³ + Ax + B = (x − x₁)(x − x₂)(x + x₁ + x₂)`.
  The pairs over a root `x₁` are the roots of the quotient `x² + x₁x + x₁² + A`, which are the other roots, and `x₁`
  itself when `x₁` is a double root.
* **`nine_depTwin`**: `9 M = |W*| + 3 (q − 4 + 2κ)`, where `κ = #{a : a³ = 1}` and
  `W* = {(x, y) : x, y ≠ 0, Q(x) = Q(y), P(y) = P(x) + 1}`, `Q = x₁² + x₁x₂ + x₂²`, `P = x₁x₂(x₁ + x₂)`.
  The cross terms are counted through `(x − y₁)(x − y₂)(x + y₁ + y₂) = c`, which has `(q − 1)²` solutions for `c ≠ 0`.

So the degree-3 twin count is `q (|W*| + 3(q − 4 + 2κ)) / 9`: everything beyond a polynomial is the point count of the
surface `W`. Computed: `|W| = (q − 2)²` for `q ≡ 2 mod 3` and `(q − 2)² + J(χ, χ)² + J(χ̄, χ̄)²` for `q ≡ 1 mod 3`,
`χ` a cubic character (proved in the next file).
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime

section Depressed

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `x³ + A x + B` has no root. -/
def Rootless (A B : F) : Prop := ∀ x : F, x ^ 3 + A * x + B ≠ 0

instance (A B : F) : Decidable (Rootless A B) := by unfold Rootless; infer_instance

/-- `Q(x₁, x₂) = x₁² + x₁x₂ + x₂²`. -/
def cQ (x : F × F) : F := x.1 ^ 2 + x.1 * x.2 + x.2 ^ 2

/-- `P(x₁, x₂) = x₁x₂(x₁ + x₂)`. -/
def cP (x : F × F) : F := x.1 * x.2 * (x.1 + x.2)

/-- The roots of `x³ + A x + B`. -/
def rootSet (A B : F) : Finset F := univ.filter fun x => x ^ 3 + A * x + B = 0

/-- The ordered root pairs `(x₁, x₂) ≠ 0`: `x³ + Ax + B = (x − x₁)(x − x₂)(x + x₁ + x₂)`. -/
def pairSet (A B : F) : Finset (F × F) := univ.filter fun x => x ≠ 0 ∧ -cQ x = A ∧ cP x = B

/-- The roots of the quotient `x₂² + x₁x₂ + x₁² + A`. -/
def quadSet (A x₁ : F) : Finset F := univ.filter fun x₂ => x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A = 0

/-- The depressed twin count `M`. -/
def depTwin : Finset (F × F) := univ.filter fun AB => Rootless AB.1 AB.2 ∧ Rootless AB.1 (AB.2 + 1)

/-- The surface `W*`. -/
def surfW : Finset ((F × F) × (F × F)) :=
  univ.filter fun w => w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ cQ w.1 = cQ w.2 ∧ cP w.2 = cP w.1 + 1

/-- `κ_c = #{a : a³ = c}`. -/
def cubeRoots (c : F) : ℕ := (univ.filter fun a : F => a ^ 3 = c).card

theorem mem_quadSet {A x₁ x₂ : F} : x₂ ∈ quadSet A x₁ ↔ x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A = 0 := by
  simp [quadSet]

theorem mem_rootSet {A B x : F} : x ∈ rootSet A B ↔ x ^ 3 + A * x + B = 0 := by simp [rootSet]

theorem quadSet_vieta {A x₁ u : F} (hu : u ∈ quadSet A x₁) : -x₁ - u ∈ quadSet A x₁ := by
  rw [mem_quadSet] at hu ⊢; linear_combination hu

theorem quadSet_two {A x₁ u v : F} (hu : u ∈ quadSet A x₁) (hv : v ∈ quadSet A x₁) :
    v = u ∨ v = -x₁ - u := by
  rw [mem_quadSet] at hu hv
  have h : (v - u) * (v - (-x₁ - u)) = 0 := by linear_combination hv - hu
  rcases mul_eq_zero.1 h with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

theorem quadSet_card_le (A x₁ : F) : (quadSet A x₁).card ≤ 2 := by
  rcases (quadSet A x₁).eq_empty_or_nonempty with h | ⟨u, hu⟩
  · simp [h]
  · have hsub : quadSet A x₁ ⊆ {u, -x₁ - u} := fun v hv => by
      rcases quadSet_two hu hv with h | h <;> simp [h]
    exact (card_le_card hsub).trans card_le_two

/-- Off `x₁`, the quotient's roots are the cubic's roots. -/
theorem mem_quadSet_iff_of_ne {A B x₁ x₂ : F} (hx : x₁ ∈ rootSet A B) (hne : x₂ ≠ x₁) :
    x₂ ∈ quadSet A x₁ ↔ x₂ ∈ rootSet A B := by
  rw [mem_rootSet] at hx
  rw [mem_quadSet, mem_rootSet]
  have e : (x₂ - x₁) * (x₂ ^ 2 + x₁ * x₂ + x₁ ^ 2 + A) = x₂ ^ 3 + A * x₂ + B := by
    linear_combination -hx
  constructor
  · intro h; rw [← e, h, mul_zero]
  · intro h; rw [h] at e
    exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hne)

theorem self_mem_quadSet {A x₁ : F} : x₁ ∈ quadSet A x₁ ↔ 3 * x₁ ^ 2 + A = 0 := by
  rw [mem_quadSet]; constructor <;> intro h <;> linear_combination h

theorem quadSet_card {A B x₁ : F} (hx : x₁ ∈ rootSet A B) :
    (quadSet A x₁).card = ((rootSet A B).erase x₁).card + if 3 * x₁ ^ 2 + A = 0 then 1 else 0 := by
  have herase : (quadSet A x₁).erase x₁ = (rootSet A B).erase x₁ := by
    ext x₂; simp only [mem_erase]
    constructor
    · rintro ⟨hne, h⟩; exact ⟨hne, (mem_quadSet_iff_of_ne hx hne).1 h⟩
    · rintro ⟨hne, h⟩; exact ⟨hne, (mem_quadSet_iff_of_ne hx hne).2 h⟩
  by_cases h3 : 3 * x₁ ^ 2 + A = 0
  · rw [if_pos h3, ← herase, card_erase_add_one (self_mem_quadSet.2 h3)]
  · rw [if_neg h3, add_zero, ← herase, erase_eq_of_notMem (fun h => h3 (self_mem_quadSet.1 h))]

theorem mem_pairs_iff {A B : F} (x : F × F) :
    (-cQ x = A ∧ cP x = B) ↔ x.1 ∈ rootSet A B ∧ x.2 ∈ quadSet A x.1 := by
  obtain ⟨x₁, x₂⟩ := x
  simp only [mem_rootSet, mem_quadSet, cQ, cP]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination (-x₁) * h1 - h2, by linear_combination -h1⟩
  · rintro ⟨hr, hq⟩
    exact ⟨by linear_combination -hq, by linear_combination (-1 : F) * hr + x₁ * hq⟩

theorem pairSet_card_add (A B : F) :
    ((pairSet A B).card : ℤ) + (if A = 0 ∧ B = 0 then 1 else 0) =
      ∑ x₁ ∈ rootSet A B, ((quadSet A x₁).card : ℤ) := by
  set S0 := univ.filter fun x : F × F => -cQ x = A ∧ cP x = B with hS0
  have hpair : pairSet A B = S0.erase 0 := by
    ext x
    simp only [pairSet, hS0, mem_erase, mem_filter, mem_univ, true_and]
  have h0 : (0 : F × F) ∈ S0 ↔ A = 0 ∧ B = 0 := by
    rw [hS0, mem_filter]
    simp only [mem_univ, true_and, cQ, cP, Prod.fst_zero, Prod.snd_zero]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1]; ring, by rw [← h2]; ring⟩
    · rintro ⟨rfl, rfl⟩; constructor <;> ring
  have hS0card : (S0.card : ℤ) = ∑ x₁ ∈ rootSet A B, ((quadSet A x₁).card : ℤ) := by
    have hS : S0 = univ.filter fun x : F × F => x.1 ∈ rootSet A B ∧ x.2 ∈ quadSet A x.1 := by
      ext x; simp only [hS0, mem_filter, mem_univ, true_and, mem_pairs_iff]
    rw [hS, card_filter, Nat.cast_sum, Fintype.sum_prod_type, ← Finset.sum_filter_add_sum_filter_not univ
      (fun x₁ => x₁ ∈ rootSet A B)]
    have h1 : ∑ x₁ ∈ univ.filter (fun x₁ => x₁ ∈ rootSet A B),
        ∑ x₂ : F, (((if x₁ ∈ rootSet A B ∧ x₂ ∈ quadSet A x₁ then 1 else 0 : ℕ)) : ℤ) =
        ∑ x₁ ∈ rootSet A B, ((quadSet A x₁).card : ℤ) := by
      rw [filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun x₁ hx => ?_
      simp only [hx, true_and]
      rw [← Nat.cast_sum, ← card_filter, filter_mem_eq_inter, univ_inter]
    have h2 : ∑ x₁ ∈ univ.filter (fun x₁ => x₁ ∉ rootSet A B),
        ∑ x₂ : F, (((if x₁ ∈ rootSet A B ∧ x₂ ∈ quadSet A x₁ then 1 else 0 : ℕ)) : ℤ) = 0 := by
      refine sum_eq_zero fun x₁ hx => ?_
      rw [mem_filter] at hx
      simp [hx.2]
    rw [h1, h2, add_zero]
  by_cases h : A = 0 ∧ B = 0
  · rw [if_pos h, hpair, ← hS0card, ← Nat.cast_one, ← Nat.cast_add, card_erase_add_one (h0.2 h)]
  · rw [if_neg h, add_zero, hpair, ← hS0card, erase_eq_of_notMem (fun h' => h (h0.1 h'))]

theorem rootSet_zero_zero {x : F} (hx : x ∈ rootSet (0 : F) 0) : x = 0 := by
  rw [mem_rootSet] at hx
  simpa using hx

/-- **`3 · [no root] = 3 − 3r + R`** for every depressed cubic. -/
theorem three_rootless (h3 : (3 : F) ≠ 0) (A B : F) :
    3 * (if Rootless A B then (1 : ℤ) else 0) = 3 - 3 * ((rootSet A B).card : ℤ) + (pairSet A B).card := by
  set Z := rootSet A B with hZ
  have hfib := pairSet_card_add A B
  rw [← hZ] at hfib
  have hsum : ∑ x₁ ∈ Z, ((quadSet A x₁).card : ℤ) =
      ∑ x₁ ∈ Z, (((Z.card : ℤ) - 1) + if 3 * x₁ ^ 2 + A = 0 then 1 else 0) := by
    refine sum_congr rfl fun x₁ hx => ?_
    rw [quadSet_card hx, card_erase_of_mem hx]
    push_cast [Nat.cast_sub (card_pos.2 ⟨x₁, hx⟩)]
    split_ifs <;> simp
  rw [hsum, sum_add_distrib, sum_const, nsmul_eq_mul] at hfib
  set m : ℤ := ∑ x₁ ∈ Z, (if 3 * x₁ ^ 2 + A = 0 then (1 : ℤ) else 0) with hm
  have hrl : Rootless A B ↔ Z = ∅ := by
    rw [Rootless, eq_empty_iff_forall_notMem]
    simp [hZ, mem_rootSet]
  have hzero : A = 0 ∧ B = 0 → Z ⊆ {0} := by
    rintro ⟨rfl, rfl⟩ x hx; rw [mem_singleton]; exact rootSet_zero_zero hx
  rcases Z.eq_empty_or_nonempty with hE | ⟨a, ha⟩
  · have hAB : ¬ (A = 0 ∧ B = 0) := by
      rintro ⟨rfl, rfl⟩
      have : (0 : F) ∈ Z := by rw [hZ, mem_rootSet]; ring
      rw [hE] at this; exact absurd this (notMem_empty _)
    have hm0 : m = 0 := by rw [hm, hE, sum_empty]
    rw [if_pos (hrl.2 hE)]
    rw [if_neg hAB, add_zero, hm0, hE] at hfib
    simp only [hE, card_empty] at hfib ⊢
    push_cast at hfib ⊢
    linarith
  · have hnot : ¬ Rootless A B := fun h => by rw [hrl.1 h] at ha; exact notMem_empty _ ha
    rw [if_neg hnot, mul_zero]
    -- the bound on each quotient
    have hbound : ∀ x₁ ∈ Z, (Z.card : ℤ) - 1 + (if 3 * x₁ ^ 2 + A = 0 then 1 else 0) ≤ 2 := by
      intro x₁ hx
      have := quadSet_card_le A x₁
      rw [quadSet_card hx, card_erase_of_mem hx] at this
      have hpos := card_pos.2 ⟨x₁, hx⟩
      split_ifs at this ⊢ <;> omega
    have hr1 : 1 ≤ Z.card := card_pos.2 ⟨a, ha⟩
    have hr3 : Z.card ≤ 3 := by
      have := hbound a ha; split_ifs at this <;> omega
    interval_cases hr : Z.card
    · -- one root: `m = [A = 0 ∧ B = 0]`
      obtain ⟨b, hb⟩ := card_eq_one.1 hr
      have hab : a = b := by rw [hb] at ha; simpa using ha
      subst hab
      have hm1 : m = if 3 * a ^ 2 + A = 0 then 1 else 0 := by rw [hm, hb, sum_singleton]
      have key : (3 * a ^ 2 + A = 0) ↔ (A = 0 ∧ B = 0) := by
        constructor
        · intro he
          have hq : a ∈ quadSet A a := self_mem_quadSet.2 he
          have hv := quadSet_vieta hq
          have h2a : -a - a = a := by
            by_contra hne
            have := (mem_quadSet_iff_of_ne ha hne).1 hv
            rw [← hZ, hb, mem_singleton] at this
            exact hne this
          have ha0 : a = 0 := by
            have : (3 : F) * a = 0 := by linear_combination -h2a
            exact (mul_eq_zero.1 this).resolve_left h3
          have hA : A = 0 := by rw [ha0] at he; simpa using he
          have hr := ha; rw [hZ, mem_rootSet, ha0, hA] at hr
          exact ⟨hA, by simpa using hr⟩
        · intro hAB
          have := hzero hAB ha; rw [mem_singleton] at this
          rw [this, hAB.1]; ring
      rw [hm1] at hfib
      by_cases he : 3 * a ^ 2 + A = 0
      · rw [if_pos he, if_pos (key.1 he)] at hfib; push_cast at hfib ⊢; linarith
      · rw [if_neg he, if_neg (fun h => he (key.2 h))] at hfib; push_cast at hfib ⊢; linarith
    · -- two roots: exactly one is double
      obtain ⟨u, v, huv, hZuv⟩ := card_eq_two.1 hr
      have hu : u ∈ Z := by rw [hZuv]; simp
      have hv : v ∈ Z := by rw [hZuv]; simp
      have hAB : ¬ (A = 0 ∧ B = 0) := fun h => by
        have h1 := hzero h hu; have h2 := hzero h hv
        rw [mem_singleton] at h1 h2; exact huv (h1.trans h2.symm)
      -- for `w ∈ {u, v}` with partner `w'`: double ↔ `w' = −2w`, simple ↔ `w = −2w'`
      have side : ∀ w w' : F, w ∈ Z → w' ∈ Z → w ≠ w' → (∀ z ∈ Z, z = w ∨ z = w') →
          ((3 * w ^ 2 + A = 0) → w' = -2 * w) ∧ (¬ (3 * w ^ 2 + A = 0) → w = -2 * w') := by
        intro w w' hw hw' hne hall
        have hw'q : w' ∈ quadSet A w := (mem_quadSet_iff_of_ne hw (Ne.symm hne)).2 hw'
        constructor
        · intro he
          have hwq : w ∈ quadSet A w := self_mem_quadSet.2 he
          rcases quadSet_two hw'q hwq with h | h
          · exact absurd h hne
          · linear_combination h
        · intro he
          have hv' := quadSet_vieta hw'q
          have hne2 : -w - w' ≠ w := fun h => by rw [h] at hv'; exact he (self_mem_quadSet.1 hv')
          have := (mem_quadSet_iff_of_ne hw hne2).1 hv'
          rcases hall _ this with h | h
          · exact absurd h hne2
          · linear_combination -h
      have hallZ : ∀ z ∈ Z, z = u ∨ z = v := by intro z hz; rw [hZuv] at hz; simpa using hz
      have su := side u v hu hv huv hallZ
      have sv := side v u hv hu (Ne.symm huv) (fun z hz => (hallZ z hz).symm)
      have hmuv : m = (if 3 * u ^ 2 + A = 0 then 1 else 0) + (if 3 * v ^ 2 + A = 0 then 1 else 0) := by
        rw [hm, hZuv, sum_pair huv]
      have hone : (if 3 * u ^ 2 + A = 0 then (1 : ℤ) else 0) + (if 3 * v ^ 2 + A = 0 then 1 else 0) = 1 := by
        by_cases eu : 3 * u ^ 2 + A = 0 <;> by_cases ev : 3 * v ^ 2 + A = 0
        · exfalso
          have h1 := su.1 eu; have h2 := sv.1 ev
          have : (3 : F) * u = 0 := by linear_combination 2 * h1 - h2
          have hu0 := (mul_eq_zero.1 this).resolve_left h3
          exact huv (by rw [hu0] at h1 ⊢; simpa using h1.symm)
        · simp [eu, ev]
        · simp [eu, ev]
        · exfalso
          have h1 := su.2 eu; have h2 := sv.2 ev
          have : (3 : F) * u = 0 := by linear_combination -h1 + 2 * h2
          have hu0 := (mul_eq_zero.1 this).resolve_left h3
          exact huv (by rw [hu0] at h2; rw [hu0]; simpa using h2.symm)
      rw [hmuv, hone, if_neg hAB, add_zero] at hfib
      push_cast at hfib ⊢
      linarith
    · -- three roots: none is double
      have hm0 : m = 0 := by
        rw [hm]; refine sum_eq_zero fun x₁ hx => ?_
        have := hbound x₁ hx
        split_ifs at this ⊢ with h
        · norm_num at this
        · rfl
      have hAB : ¬ (A = 0 ∧ B = 0) := fun h => by
        have := card_le_card (hzero h); rw [hr, card_singleton] at this; omega
      rw [hm0, if_neg hAB, add_zero] at hfib
      push_cast at hfib ⊢
      linarith

/-! ## The sums over `(A, B)` -/

theorem card_rootSet_eq (A B : F) :
    ((rootSet A B).card : ℤ) = ∑ x : F, if B = -(x ^ 3 + A * x) then 1 else 0 := by
  rw [rootSet, card_filter]; push_cast
  refine sum_congr rfl fun x _ => if_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩ rfl rfl

theorem card_pairSet_eq (A B : F) :
    ((pairSet A B).card : ℤ) = ∑ x : F × F, if x ≠ 0 ∧ A = -cQ x ∧ B = cP x then 1 else 0 := by
  rw [pairSet, card_filter]; push_cast
  refine sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1.symm, h2.symm⟩
  · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1.symm, h2.symm⟩

theorem sum_rootSet : ∑ A : F, ∑ B : F, ((rootSet A B).card : ℤ) = (Fintype.card F : ℤ) ^ 2 := by
  simp_rw [card_rootSet_eq]
  rw [sum_congr rfl fun A _ => sum_comm]
  simp [sq]

theorem sum_pairSet : ∑ A : F, ∑ B : F, ((pairSet A B).card : ℤ) = (Fintype.card F : ℤ) ^ 2 - 1 := by
  simp_rw [card_pairSet_eq]
  rw [sum_congr rfl fun A _ => sum_comm, sum_comm]
  have h : ∀ x : F × F, ∑ A : F, ∑ B : F, (if x ≠ 0 ∧ A = -cQ x ∧ B = cP x then (1 : ℤ) else 0) =
      if x ≠ 0 then 1 else 0 := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx, ite_and]
  rw [sum_congr rfl fun x _ => h x, sum_boole, filter_ne' univ (0 : F × F), card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_prod, Nat.cast_sub (Nat.mul_pos Fintype.card_pos Fintype.card_pos), Nat.cast_mul,
    Nat.cast_one]
  ring

theorem sum_shift (g : F → F → ℤ) : ∑ A : F, ∑ B : F, g A (B + 1) = ∑ A : F, ∑ B : F, g A B :=
  sum_congr rfl fun A _ => Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl

theorem sum_rootSet_shift : ∑ A : F, ∑ B : F, ((rootSet A (B + 1)).card : ℤ) = (Fintype.card F : ℤ) ^ 2 := by
  rw [← sum_rootSet]; exact sum_shift (fun A B => ((rootSet A B).card : ℤ))

theorem sum_pairSet_shift :
    ∑ A : F, ∑ B : F, ((pairSet A (B + 1)).card : ℤ) = (Fintype.card F : ℤ) ^ 2 - 1 := by
  rw [← sum_pairSet]; exact sum_shift (fun A B => ((pairSet A B).card : ℤ))

theorem sum_rootSet_rootSet (h1 : (1 : F) ≠ 0) :
    ∑ A : F, ∑ B : F, ((rootSet A B).card : ℤ) * (rootSet A (B + 1)).card =
      (Fintype.card F : ℤ) ^ 2 - Fintype.card F := by
  have e : ∀ A B : F, ((rootSet A B).card : ℤ) * (rootSet A (B + 1)).card =
      ∑ x : F, ∑ y : F, if B = -(x ^ 3 + A * x) then (if y ^ 3 + A * y - (x ^ 3 + A * x) + 1 = 0 then 1 else 0)
        else 0 := by
    intro A B
    rw [card_rootSet_eq, card_rootSet_eq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hB : B = -(x ^ 3 + A * x)
    · rw [if_pos hB, one_mul, if_pos hB]
      exact if_congr ⟨fun h => by linear_combination h - hB, fun h => by linear_combination h + hB⟩ rfl rfl
    · rw [if_neg hB, zero_mul, if_neg hB]
  simp_rw [e]
  have hA : ∀ x y : F, ∑ A : F, ∑ B : F, (if B = -(x ^ 3 + A * x) then
      (if y ^ 3 + A * y - (x ^ 3 + A * x) + 1 = 0 then (1 : ℤ) else 0) else 0) = if x = y then 0 else 1 := by
    intro x y
    simp only [sum_ite_eq', mem_univ, if_true]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      refine sum_eq_zero fun A _ => if_neg ?_
      intro h; apply h1; linear_combination h
    · rw [if_neg hxy]
      have hne : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
      rw [sum_eq_single ((x ^ 3 - y ^ 3 - 1) / (y - x))]
      · rw [if_pos]; field_simp; ring
      · intro A _ hA; rw [if_neg]; intro h; apply hA
        field_simp; linear_combination h
      · simp
  rw [sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_comm]
  rw [sum_congr rfl fun A _ => sum_comm, sum_comm]
  rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_comm]
  rw [sum_congr rfl fun x _ => sum_comm]
  simp_rw [hA]
  have row1 : ∀ x : F, ∑ y : F, (if y = x then (0 : ℤ) else 1) = (Fintype.card F : ℤ) - 1 := by
    intro x
    rw [← Finset.sum_erase_add _ _ (mem_univ x), if_pos rfl, add_zero,
      Finset.sum_congr rfl (fun y hy => if_neg (Finset.ne_of_mem_erase hy)), sum_const,
      card_erase_of_mem (mem_univ x), card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos,
      Nat.cast_one]
  have row2 : ∀ x : F, ∑ y : F, (if x = y then (0 : ℤ) else 1) = (Fintype.card F : ℤ) - 1 := by
    intro x; rw [← row1 x]; exact sum_congr rfl fun y _ => by simp only [eq_comm]
  first | simp only [row1] | simp only [row2]
  rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **`#{(x, y) : (x − y₁)(x − y₂)(x + y₁ + y₂) = c} = (q − 1)²`** for `c ≠ 0`. -/
theorem card_triple_prod (h3 : (3 : F) ≠ 0) {c : F} (hc : c ≠ 0) :
    ∑ x : F, ∑ y : F × F, (if (x - y.1) * (x - y.2) * (x + y.1 + y.2) = c then (1 : ℤ) else 0) =
      ((Fintype.card F : ℤ) - 1) ^ 2 := by
  let e : F × (F × F) ≃ F × (F × F) :=
    { toFun := fun w => (w.1, (w.1 - w.2.1, w.1 - w.2.2))
      invFun := fun w => (w.1, (w.1 - w.2.1, w.1 - w.2.2))
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  rw [show (∑ x : F, ∑ y : F × F, (if (x - y.1) * (x - y.2) * (x + y.1 + y.2) = c then (1 : ℤ) else 0)) =
      ∑ w : F × (F × F), (if (w.1 - w.2.1) * (w.1 - w.2.2) * (w.1 + w.2.1 + w.2.2) = c then (1 : ℤ) else 0) from
    (Fintype.sum_prod_type (fun w : F × (F × F) =>
      if (w.1 - w.2.1) * (w.1 - w.2.2) * (w.1 + w.2.1 + w.2.2) = c then (1 : ℤ) else 0)).symm]
  rw [← Fintype.sum_equiv e (fun w => if w.2.1 * w.2.2 * (3 * w.1 - w.2.1 - w.2.2) = c then (1 : ℤ) else 0) _
    (fun w => by simp only [e, Equiv.coe_fn_mk]; congr 1; apply propext; constructor <;> intro h <;>
      linear_combination h)]
  rw [Fintype.sum_prod_type, sum_comm, Fintype.sum_prod_type]
  have h : ∀ a b : F, ∑ x : F, (if a * b * (3 * x - a - b) = c then (1 : ℤ) else 0) =
      if a ≠ 0 ∧ b ≠ 0 then 1 else 0 := by
    intro a b
    by_cases hab : a ≠ 0 ∧ b ≠ 0
    · rw [if_pos hab]
      obtain ⟨ha, hb⟩ := hab
      rw [sum_eq_single ((c / (a * b) + a + b) / 3)]
      · rw [if_pos]; field_simp; ring
      · intro x _ hx; rw [if_neg]; intro h; apply hx; field_simp; linear_combination h
      · simp
    · rw [if_neg hab]
      refine sum_eq_zero fun x _ => if_neg ?_
      intro h; apply hc; rw [← h]
      rcases not_and_or.1 hab with ha | hb
      · rw [not_not.1 ha]; ring
      · rw [not_not.1 hb]; ring
  simp_rw [h]
  rw [show (∑ a : F, ∑ b : F, (if a ≠ 0 ∧ b ≠ 0 then (1 : ℤ) else 0)) =
      ∑ w : F × F, (if w.1 ≠ 0 ∧ w.2 ≠ 0 then (1 : ℤ) else 0) from
    (Fintype.sum_prod_type (fun w : F × F => if w.1 ≠ 0 ∧ w.2 ≠ 0 then (1 : ℤ) else 0)).symm, sum_boole]
  have : (univ.filter fun w : F × F => w.1 ≠ 0 ∧ w.2 ≠ 0) = (univ.erase 0) ×ˢ (univ.erase 0) := by
    ext w; simp
  rw [this, card_product, card_erase_of_mem (mem_univ _), card_univ]
  push_cast [Nat.cast_sub (Fintype.card_pos (α := F))]; ring

theorem card_triple_prod_ne (h3 : (3 : F) ≠ 0) {c : F} (hc : c ≠ 0) :
    ∑ x : F, ∑ y : F × F, (if y ≠ 0 ∧ (x - y.1) * (x - y.2) * (x + y.1 + y.2) = c then (1 : ℤ) else 0) =
      ((Fintype.card F : ℤ) - 1) ^ 2 - cubeRoots c := by
  rw [← card_triple_prod h3 hc]
  have : ∀ x : F, ∑ y : F × F, (if y ≠ 0 ∧ (x - y.1) * (x - y.2) * (x + y.1 + y.2) = c then (1 : ℤ) else 0) =
      ∑ y : F × F, (if (x - y.1) * (x - y.2) * (x + y.1 + y.2) = c then (1 : ℤ) else 0) -
        if x ^ 3 = c then 1 else 0 := by
    intro x
    have hx3 : (x - (0 : F × F).1) * (x - (0 : F × F).2) * (x + (0 : F × F).1 + (0 : F × F).2) = x ^ 3 := by
      simp; ring
    rw [← sum_erase_add _ _ (mem_univ (0 : F × F)),
      ← sum_erase_add (univ : Finset (F × F)) _ (mem_univ (0 : F × F)), hx3]
    simp only [ne_eq, not_true_eq_false, false_and, if_false, add_zero, add_sub_cancel_right]
    refine sum_congr rfl fun y hy => ?_
    rw [mem_erase] at hy
    simp [hy.1]
  rw [sum_congr rfl fun x _ => this x, sum_sub_distrib, cubeRoots, card_filter]; push_cast; rfl

theorem cubeRoots_neg (c : F) : cubeRoots (-c) = cubeRoots c := by
  unfold cubeRoots
  refine card_bij (fun a _ => -a) (fun a ha => ?_) (fun a _ b _ h => neg_injective h) (fun b hb => ⟨-b, ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and] at ha ⊢; linear_combination -ha
  · simp only [mem_filter, mem_univ, true_and] at hb ⊢; linear_combination -hb
  · simp

theorem sum_rootSet_pairSet (h3 : (3 : F) ≠ 0) :
    ∑ A : F, ∑ B : F, ((rootSet A B).card : ℤ) * (pairSet A (B + 1)).card =
      ((Fintype.card F : ℤ) - 1) ^ 2 - cubeRoots (1 : F) := by
  rw [← card_triple_prod_ne h3 one_ne_zero]
  have e : ∀ A B : F, ((rootSet A B).card : ℤ) * (pairSet A (B + 1)).card =
      ∑ x : F, ∑ y : F × F, if B = -(x ^ 3 + A * x) ∧ (y ≠ 0 ∧ A = -cQ y ∧ B + 1 = cP y) then 1 else 0 := by
    intro A B
    rw [card_rootSet_eq, card_pairSet_eq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [ite_zero_mul_ite_zero, one_mul]
  simp_rw [e]
  rw [sum_congr rfl fun A _ => sum_comm, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun A _ => sum_comm, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y = 0
  · simp [hy]
  · rw [sum_eq_single (-cQ y)]
    · rw [sum_eq_single (cP y - 1)]
      · simp only [hy, ne_eq, not_false_eq_true, true_and, sub_add_cancel, and_true]
        refine if_congr ?_ rfl rfl
        simp only [cQ, cP]
        constructor <;> intro h <;> linear_combination h
      · intro B _ hB; rw [if_neg]; rintro ⟨-, -, -, h⟩; exact hB (by linear_combination h)
      · simp
    · intro A _ hA; refine sum_eq_zero fun B _ => if_neg ?_; rintro ⟨-, -, h, -⟩; exact hA h
    · simp

theorem sum_pairSet_rootSet (h3 : (3 : F) ≠ 0) :
    ∑ A : F, ∑ B : F, ((pairSet A B).card : ℤ) * (rootSet A (B + 1)).card =
      ((Fintype.card F : ℤ) - 1) ^ 2 - cubeRoots (1 : F) := by
  rw [← cubeRoots_neg, ← card_triple_prod_ne h3 (neg_ne_zero.2 one_ne_zero)]
  have e : ∀ A B : F, ((pairSet A B).card : ℤ) * (rootSet A (B + 1)).card =
      ∑ y : F, ∑ x : F × F, if B + 1 = -(y ^ 3 + A * y) ∧ (x ≠ 0 ∧ A = -cQ x ∧ B = cP x) then 1 else 0 := by
    intro A B
    rw [card_rootSet_eq, card_pairSet_eq, mul_comm, sum_mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [ite_zero_mul_ite_zero, one_mul]
  simp_rw [e]
  rw [sum_congr rfl fun A _ => sum_comm, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_congr rfl fun A _ => sum_comm, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = 0
  · simp [hx]
  · rw [sum_eq_single (-cQ x)]
    · rw [sum_eq_single (cP x)]
      · simp only [hx, ne_eq, not_false_eq_true, true_and, and_true]
        refine if_congr ?_ rfl rfl
        simp only [cQ, cP]
        constructor <;> intro h <;> linear_combination h
      · intro B _ hB; rw [if_neg]; rintro ⟨-, -, -, h⟩; exact hB h
      · simp
    · intro A _ hA; refine sum_eq_zero fun B _ => if_neg ?_; rintro ⟨-, -, h, -⟩; exact hA h
    · simp

theorem sum_pairSet_pairSet :
    ∑ A : F, ∑ B : F, ((pairSet A B).card : ℤ) * (pairSet A (B + 1)).card = (surfW : Finset ((F × F) × (F × F))).card := by
  have e : ∀ A B : F, ((pairSet A B).card : ℤ) * (pairSet A (B + 1)).card =
      ∑ x : F × F, ∑ y : F × F, if (x ≠ 0 ∧ A = -cQ x ∧ B = cP x) ∧ (y ≠ 0 ∧ A = -cQ y ∧ B + 1 = cP y)
        then 1 else 0 := by
    intro A B
    rw [card_pairSet_eq, card_pairSet_eq, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [ite_zero_mul_ite_zero, one_mul]
  simp_rw [e]
  rw [surfW, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  rw [sum_congr rfl fun A _ => sum_comm, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun A _ => sum_comm, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (-cQ x)]
  · rw [sum_eq_single (cP x)]
    · push_cast
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨⟨hx, -, -⟩, hy, h1, h2⟩; exact ⟨hx, hy, neg_injective h1, h2.symm⟩
      · rintro ⟨hx, hy, h1, h2⟩; exact ⟨⟨hx, rfl, rfl⟩, hy, by rw [h1], h2.symm⟩
    · intro B _ hB; rw [if_neg]; rintro ⟨⟨-, -, h⟩, -⟩; exact hB h
    · simp
  · intro A _ hA; refine sum_eq_zero fun B _ => if_neg ?_; rintro ⟨⟨-, h, -⟩, -⟩; exact hA h
  · simp

/-- **`9 M = |W*| + 3 (q − 4 + 2κ)`.** -/
theorem nine_depTwin (h3 : (3 : F) ≠ 0) :
    9 * ((depTwin : Finset (F × F)).card : ℤ) =
      ((surfW : Finset ((F × F) × (F × F))).card : ℤ) + 3 * ((Fintype.card F : ℤ) - 4 + 2 * cubeRoots (1 : F)) := by
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have hpt : ∀ A B : F, 9 * (if Rootless A B ∧ Rootless A (B + 1) then (1 : ℤ) else 0) =
      (3 - 3 * ((rootSet A B).card : ℤ) + (pairSet A B).card) *
        (3 - 3 * ((rootSet A (B + 1)).card : ℤ) + (pairSet A (B + 1)).card) := by
    intro A B
    rw [← three_rootless h3, ← three_rootless h3, ite_and]
    split_ifs <;> ring
  rw [depTwin, card_filter, Nat.cast_sum, Fintype.sum_prod_type, mul_sum]
  simp_rw [mul_sum]
  push_cast
  rw [sum_congr rfl fun A _ => sum_congr rfl fun B _ => hpt A B]
  have expand : ∀ A B : F, (3 - 3 * ((rootSet A B).card : ℤ) + (pairSet A B).card) *
        (3 - 3 * ((rootSet A (B + 1)).card : ℤ) + (pairSet A (B + 1)).card) =
      9 - 9 * ((rootSet A B).card : ℤ) - 9 * (rootSet A (B + 1)).card + 3 * (pairSet A B).card +
        3 * (pairSet A (B + 1)).card + 9 * (((rootSet A B).card : ℤ) * (rootSet A (B + 1)).card) -
        3 * (((rootSet A B).card : ℤ) * (pairSet A (B + 1)).card) -
        3 * (((pairSet A B).card : ℤ) * (rootSet A (B + 1)).card) +
        ((pairSet A B).card : ℤ) * (pairSet A (B + 1)).card := fun A B => by ring
  simp_rw [expand]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  rw [sum_rootSet_shift, sum_pairSet_shift, sum_rootSet, sum_pairSet, sum_rootSet_rootSet h1,
    sum_rootSet_pairSet h3, sum_pairSet_rootSet h3, sum_pairSet_pairSet]
  ring

end Depressed

section Shift

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The monic cubic `X³ + aX² + bX + c` at `t = (a, b, c)`. -/
def cubicPoly (t : F × F × F) : F[X] := X ^ 3 + C t.1 * X ^ 2 + C t.2.1 * X + C t.2.2

theorem cubicPoly_eval (t : F × F × F) (x : F) : (cubicPoly t).eval x = RH.WeilES.cub t x := by
  simp [cubicPoly, RH.WeilES.cub]

theorem cubicPoly_monic_natDegree (t : F × F × F) : (cubicPoly t).Monic ∧ (cubicPoly t).natDegree = 3 := by
  have e : cubicPoly t = C 1 * X ^ 3 + C t.1 * X ^ 2 + C t.2.1 * X + C t.2.2 := by simp [cubicPoly]
  rw [e]
  exact ⟨leadingCoeff_cubic one_ne_zero, natDegree_cubic one_ne_zero⟩

theorem cubicPoly_add_one (t : F × F × F) : cubicPoly t + 1 = cubicPoly (t.1, t.2.1, t.2.2 + 1) := by
  simp only [cubicPoly, C_add, C_1]; ring

theorem irreducible_cubicPoly_iff (t : F × F × F) :
    Irreducible (cubicPoly t) ↔ ∀ x, RH.WeilES.cub t x ≠ 0 := by
  obtain ⟨hm, hd⟩ := cubicPoly_monic_natDegree t
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  simp only [mem_roots hm.ne_zero, IsRoot.def, cubicPoly_eval]

theorem isTwinPairFq_cubicPoly_iff (t : F × F × F) :
    IsTwinPairFq (cubicPoly t) ↔ (∀ x, RH.WeilES.cub t x + 0 ≠ 0) ∧ (∀ x, RH.WeilES.cub t x + 1 ≠ 0) := by
  rw [IsTwinPairFq, cubicPoly_add_one, irreducible_cubicPoly_iff, irreducible_cubicPoly_iff]
  have e : ∀ x, RH.WeilES.cub (t.1, t.2.1, t.2.2 + 1) x = RH.WeilES.cub t x + 1 := fun x => by
    simp only [RH.WeilES.cub]; ring
  simp only [e, add_zero]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨(cubicPoly_monic_natDegree t).1, h.1, h.2⟩⟩

theorem cub_shiftEquiv (h3 : (3 : F) ≠ 0) (u : F × F × F) (x : F) :
    RH.WeilES.cub (RH.WeilES.shiftEquiv h3 u) x = (x + u.1) ^ 3 + u.2.1 * (x + u.1) + u.2.2 := by
  simp only [RH.WeilES.shiftEquiv, Equiv.coe_fn_mk, RH.WeilES.cub]; ring

theorem rootless_shift_iff (h3 : (3 : F) ≠ 0) (u : F × F × F) (e : F) :
    (∀ x, RH.WeilES.cub (RH.WeilES.shiftEquiv h3 u) x + e ≠ 0) ↔ Rootless u.2.1 (u.2.2 + e) := by
  constructor
  · intro h y
    have h1 := h (y - u.1)
    rwa [cub_shiftEquiv, show (y - u.1 + u.1) ^ 3 + u.2.1 * (y - u.1 + u.1) + u.2.2 + e =
      y ^ 3 + u.2.1 * y + (u.2.2 + e) by ring] at h1
  · intro h x
    rw [cub_shiftEquiv, show (x + u.1) ^ 3 + u.2.1 * (x + u.1) + u.2.2 + e =
      (x + u.1) ^ 3 + u.2.1 * (x + u.1) + (u.2.2 + e) by ring]
    exact h (x + u.1)

open Classical in
/-- **The degree-3 twin count is `q` times the depressed one**: `N₂(q, 3) = q · M`, by `RH.WeilES.shiftEquiv`. -/
theorem card_twin_cubic (h3 : (3 : F) ≠ 0) :
    ((univ.filter fun t : F × F × F => IsTwinPairFq (cubicPoly t)).card : ℤ) =
      Fintype.card F * ((depTwin : Finset (F × F)).card : ℤ) := by
  have key : ∀ u : F × F × F, (if IsTwinPairFq (cubicPoly (RH.WeilES.shiftEquiv h3 u)) then (1 : ℤ) else 0) =
      if Rootless u.2.1 u.2.2 ∧ Rootless u.2.1 (u.2.2 + 1) then 1 else 0 := by
    intro u
    refine if_congr ?_ rfl rfl
    rw [isTwinPairFq_cubicPoly_iff, rootless_shift_iff h3 u 0, rootless_shift_iff h3 u 1, add_zero]
  rw [card_filter, Nat.cast_sum]
  push_cast
  rw [← Fintype.sum_equiv (RH.WeilES.shiftEquiv h3)
    (fun u => if IsTwinPairFq (cubicPoly (RH.WeilES.shiftEquiv h3 u)) then (1 : ℤ) else 0) _ (fun u => rfl)]
  rw [sum_congr rfl fun u _ => key u, Fintype.sum_prod_type]
  simp only [depTwin, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.card_univ (α := F), ← nsmul_eq_mul, ← Finset.sum_const]

open Classical in
/-- **The degree-3 twin count, reduced to the surface `W*`**:
`9 · N₂(q, 3) = q (|W*| + 3 (q − 4 + 2κ))`, `κ = #{a : a³ = 1}`. -/
theorem nine_card_twin_cubic (h3 : (3 : F) ≠ 0) :
    9 * ((univ.filter fun t : F × F × F => IsTwinPairFq (cubicPoly t)).card : ℤ) =
      Fintype.card F * (((surfW : Finset ((F × F) × (F × F))).card : ℤ) +
        3 * ((Fintype.card F : ℤ) - 4 + 2 * cubeRoots (1 : F))) := by
  rw [card_twin_cubic h3, ← nine_depTwin h3]; ring

end Shift

end RH.TwinPrime
