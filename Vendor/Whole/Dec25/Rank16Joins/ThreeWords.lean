import Mathlib
import Vendor.Whole.Dec25.Rank16Joins.OddRefl
import Vendor.Whole.Dec25.Rank16Joins.ThreeData

/-!
# The classes of `E8/3E8` and the reflection words that join them

Data and kernel checks for the `p = 3` count (`CountThree.lean`). `E8` is the first (or second) block of
`E8 ⊕ E8 = latA H2` (Construction A of Hamming ⊕ Hamming, `RH.D16Rung.H2`), and `E8/3E8 = 𝔽₃⁸` with the sum of squares.

* `posRoots`: the 120 roots of `E8` up to sign, in Construction A coordinates (`(±2, 0⁷)` and `(±1)⁴` on the 14 planes
  of the Hamming code); `rootCoefLo`, `rootCoefHi`: their coordinates in the certified basis `BH` of `E8 ⊕ E8`
  (`RH.D16Rung.BH`, `TwoNeighbours.lean`), on the first and the second block.
* `ty`: the five classes of `𝔽₃⁸`: `0`; the 2240 nonzero isotropic vectors; the 240 classes of roots; the 1920 other
  vectors with `u · u = 1`; the 2160 vectors with `u · u = 2` (`card_ty3`, `card_ty4`).
* `T8`, `applyW`, `wordOf`, `word_ok`: the reflection in a root acts on `𝔽₃⁸` by `u ↦ u + (u · ρ̄) ρ̄`; each class is one
  orbit, and `wordTrie` holds, for every `u`, a word of at most four reflections carrying `u` to the class's
  representative `rep8 (ty u)` (checked by the kernel for all 6561 vectors).
* `class_rep`: with `RH.Rank16Joins.classE8E8_Tp`, whether the 3-neighbour of the line `(u, w)` of `(E8 ⊕ E8)/3` is
  `E8 ⊕ E8` depends only on `(ty u, ty w)`.

Words and tables were found by a breadth-first search in Sage; the kernel checks them, nothing else is taken from it.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.Rank16Joins

open Finset Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.D16Rung

/-! ## 1. Data -/

def rootAt (k : ℕ) : Fin 8 → ℤ := posRoots.getD k 0
def coefLo (k : ℕ) : Fin 16 → ℤ := fun i => (rootCoefLo.getD k []).getD i.val 0
def coefHi (k : ℕ) : Fin 16 → ℤ := fun i => (rootCoefHi.getD k []).getD i.val 0

/-- The reflection in `ρ` on `𝔽₃⁸`. -/
def T8 (ρ : Fin 8 → ℤ) (u : Fin 8 → ZMod 3) : Fin 8 → ZMod 3 :=
  u + (u ⬝ᵥ fun i => (ρ i : ZMod 3)) • fun i => (ρ i : ZMod 3)

/-- A word of reflections, applied left to right. -/
def applyW (l : List ℕ) (u : Fin 8 → ZMod 3) : Fin 8 → ZMod 3 := l.foldl (fun x k => T8 (rootAt k) x) u

/-- The word of `u`, read from the trie by the digits of `u`. -/
def wordOf (u : Fin 8 → ZMod 3) : List ℕ :=
  (((((((wordTrie.getD (u 0).val []).getD (u 1).val []).getD (u 2).val []).getD (u 3).val []).getD (u 4).val
    []).getD (u 5).val []).getD (u 6).val []).getD (u 7).val []

def nzc (u : Fin 8 → ZMod 3) (i : Fin 8) : ℕ := if u i = 0 then 0 else 1

/-- The three nonconstant rows of the Hamming code. -/
def hrow : Fin 3 → Fin 8 → ℕ := ![![0, 1, 0, 1, 0, 1, 0, 1], ![0, 0, 1, 1, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1, 1, 1]]

/-- The support of `u` is a point, or a plane of the Hamming code. -/
def isRootCl (u : Fin 8 → ZMod 3) : Bool :=
  (∑ i, nzc u i == 1) || ((∑ i, nzc u i == 4) && ((∑ i, nzc u i * hrow 0 i) % 2 == 0) &&
    ((∑ i, nzc u i * hrow 1 i) % 2 == 0) && ((∑ i, nzc u i * hrow 2 i) % 2 == 0))

/-- **The five classes of `𝔽₃⁸`.** -/
def ty (u : Fin 8 → ZMod 3) : Fin 5 :=
  if u = 0 then 0 else if u ⬝ᵥ u = 0 then 1 else if u ⬝ᵥ u = 1 then (if isRootCl u then 2 else 3) else 4

/-- `u · u` from the class. -/
def qOf : Fin 5 → ZMod 3 := ![0, 0, 1, 1, 2]

theorem ty_spec (u : Fin 8 → ZMod 3) : (u = 0 ↔ ty u = 0) ∧ u ⬝ᵥ u = qOf (ty u) := by
  have h2 : ∀ x : ZMod 3, x ≠ 0 → x ≠ 1 → x = 2 := by decide
  unfold ty
  by_cases h0 : u = 0
  · simp [h0, qOf]
  · simp only [h0, if_false]
    by_cases h1 : u ⬝ᵥ u = 0
    · simp [h1, qOf]
    · simp only [h1, if_false]
      by_cases h3 : u ⬝ᵥ u = 1
      · by_cases hr : isRootCl u <;> simp [h3, hr, qOf]
      · simp only [h3, if_false]
        refine ⟨by simp, ?_⟩
        rw [h2 _ h1 h3]
        rfl

/-! ## 2. Kernel checks -/

/-- `𝔽₃⁸` read from a number below `3⁸`. -/
def toU (a : Fin (3 ^ 8)) : Fin 8 → ZMod 3 := finFunctionFinEquiv.symm a

theorem toU_surj (u : Fin 8 → ZMod 3) : toU (finFunctionFinEquiv (m := 3) (n := 8) u) = u :=
  finFunctionFinEquiv.symm_apply_apply u

theorem roots_ok : ∀ k : Fin 120, coefLo k ᵥ* BH = Fin.append (rootAt k) (0 : Fin 8 → ℤ) ∧ coefHi k ᵥ* BH = Fin.append (0 : Fin 8 → ℤ) (rootAt k) ∧
    rootAt k ⬝ᵥ rootAt k = 4 := by decide +kernel

/-- The vector of `𝔽₃⁸` with number `r + 729 j` (mod `3⁸`). -/
def idx (j : ℕ) (r : Fin 729) : Fin (3 ^ 8) :=
  ⟨(r.val + 729 * j) % 6561, lt_of_lt_of_eq (Nat.mod_lt _ (by norm_num)) (by norm_num)⟩

/-- The word of `toU a` carries it to its representative, and uses only the 120 roots. -/
def WordOK (a : Fin (3 ^ 8)) : Prop :=
  applyW (wordOf (toU a)) (toU a) = rep8 (ty (toU a)) ∧ ∀ k ∈ wordOf (toU a), k < 120

instance : DecidablePred WordOK := fun a => by unfold WordOK; infer_instance

theorem word_p0 : ∀ r : Fin 729, WordOK (idx 0 r) := by decide +kernel
theorem word_p1 : ∀ r : Fin 729, WordOK (idx 1 r) := by decide +kernel
theorem word_p2 : ∀ r : Fin 729, WordOK (idx 2 r) := by decide +kernel
theorem word_p3 : ∀ r : Fin 729, WordOK (idx 3 r) := by decide +kernel
theorem word_p4 : ∀ r : Fin 729, WordOK (idx 4 r) := by decide +kernel
theorem word_p5 : ∀ r : Fin 729, WordOK (idx 5 r) := by decide +kernel
theorem word_p6 : ∀ r : Fin 729, WordOK (idx 6 r) := by decide +kernel
theorem word_p7 : ∀ r : Fin 729, WordOK (idx 7 r) := by decide +kernel
theorem word_p8 : ∀ r : Fin 729, WordOK (idx 8 r) := by decide +kernel

theorem word_ok_fin (a : Fin (3 ^ 8)) : WordOK a := by
  have key : ∀ j : ℕ, j < 9 → ∀ r : Fin 729, WordOK (idx j r) := by
    intro j hj r
    interval_cases j
    exacts [word_p0 r, word_p1 r, word_p2 r, word_p3 r, word_p4 r, word_p5 r, word_p6 r, word_p7 r, word_p8 r]
  have ha : a = idx (a.val / 729) ⟨a.val % 729, by omega⟩ := by
    apply Fin.ext
    simp only [idx]
    have h : (a : ℕ) < 6561 := a.isLt
    rw [Nat.mod_eq_of_lt (show (a : ℕ) % 729 + 729 * ((a : ℕ) / 729) < 6561 by omega)]
    omega
  rw [ha]
  exact key _ (by have h : (a : ℕ) < 6561 := a.isLt; omega) _

theorem word_ok (u : Fin 8 → ZMod 3) : applyW (wordOf u) u = rep8 (ty u) ∧ ∀ k ∈ wordOf u, k < 120 := by
  have := word_ok_fin (finFunctionFinEquiv (m := 3) (n := 8) u)
  unfold WordOK at this
  rwa [toU_surj] at this

/-- The vectors of class `k` among the numbers `729 j, …, 729 j + 728`. -/
def pc (k : Fin 5) (j : ℕ) : ℕ := (univ.filter fun r : Fin 729 => ty (toU (idx j r)) = k).card

theorem pc3_0 : pc 3 0 = 192 := by decide +kernel
theorem pc3_1 : pc 3 1 = 192 := by decide +kernel
theorem pc3_2 : pc 3 2 = 192 := by decide +kernel
theorem pc3_3 : pc 3 3 = 192 := by decide +kernel
theorem pc3_4 : pc 3 4 = 240 := by decide +kernel
theorem pc3_5 : pc 3 5 = 240 := by decide +kernel
theorem pc3_6 : pc 3 6 = 192 := by decide +kernel
theorem pc3_7 : pc 3 7 = 240 := by decide +kernel
theorem pc3_8 : pc 3 8 = 240 := by decide +kernel
theorem pc4_0 : pc 4 0 = 252 := by decide +kernel
theorem pc4_1 : pc 4 1 = 252 := by decide +kernel
theorem pc4_2 : pc 4 2 = 252 := by decide +kernel
theorem pc4_3 : pc 4 3 = 252 := by decide +kernel
theorem pc4_4 : pc 4 4 = 225 := by decide +kernel
theorem pc4_5 : pc 4 5 = 225 := by decide +kernel
theorem pc4_6 : pc 4 6 = 252 := by decide +kernel
theorem pc4_7 : pc 4 7 = 225 := by decide +kernel
theorem pc4_8 : pc 4 8 = 225 := by decide +kernel

theorem card_split (k : Fin 5) : (univ.filter fun a : Fin (3 ^ 8) => ty (toU a) = k).card = ∑ j ∈ range 9, pc k j := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a : Fin (3 ^ 8) => a.val / 729) (t := range 9) (fun a _ => by
    have h : (a : ℕ) < 6561 := a.isLt
    exact Finset.mem_range.2 (show (a : ℕ) / 729 < 9 by omega))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  unfold pc
  symm
  refine Finset.card_bij' (fun r _ => idx j r) (fun a _ => ⟨a.val % 729, by omega⟩) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    refine ⟨hr, ?_⟩
    simp only [idx]
    have := r.isLt
    rw [Nat.mod_eq_of_lt (show (r : ℕ) + 729 * j < 6561 by omega)]
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    obtain ⟨ha1, ha2⟩ := ha
    have e : idx j ⟨a.val % 729, by omega⟩ = a := by
      apply Fin.ext
      simp only [idx]
      have h : (a : ℕ) < 6561 := a.isLt
      rw [Nat.mod_eq_of_lt (show (a : ℕ) % 729 + 729 * j < 6561 by omega)]
      omega
    rw [e]
    exact ha1
  · intro r _
    apply Fin.ext
    simp only [idx]
    have := r.isLt
    rw [Nat.mod_eq_of_lt (show (r : ℕ) + 729 * j < 6561 by omega)]
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨-, ha2⟩ := ha
    apply Fin.ext
    simp only [idx]
    have h : (a : ℕ) < 6561 := a.isLt
    rw [Nat.mod_eq_of_lt (show (a : ℕ) % 729 + 729 * j < 6561 by omega)]
    omega

theorem card_ty_fin3 : (univ.filter fun a : Fin (3 ^ 8) => ty (toU a) = 3).card = 1920 := by
  rw [card_split]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pc3_0, pc3_1, pc3_2, pc3_3, pc3_4, pc3_5, pc3_6, pc3_7,
    pc3_8]

theorem card_ty_fin4 : (univ.filter fun a : Fin (3 ^ 8) => ty (toU a) = 4).card = 2160 := by
  rw [card_split]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pc4_0, pc4_1, pc4_2, pc4_3, pc4_4, pc4_5, pc4_6, pc4_7,
    pc4_8]

theorem card_ty (k : Fin 5) : (univ.filter fun u : Fin 8 → ZMod 3 => ty u = k).card =
    (univ.filter fun a : Fin (3 ^ 8) => ty (toU a) = k).card := by
  refine Finset.card_bij' (fun u _ => finFunctionFinEquiv (m := 3) (n := 8) u) (fun a _ => toU a) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [toU_surj]
    exact hu
  · intro a ha
    simpa using ha
  · intro u _
    exact toU_surj u
  · intro a _
    exact finFunctionFinEquiv.apply_symm_apply a

theorem card_ty3 : (univ.filter fun u : Fin 8 → ZMod 3 => ty u = 3).card = 1920 := by rw [card_ty, card_ty_fin3]
theorem card_ty4 : (univ.filter fun u : Fin 8 → ZMod 3 => ty u = 4).card = 2160 := by rw [card_ty, card_ty_fin4]

/-! ## 3. The class of a line depends only on the classes of its halves -/

theorem Tp3 (rb x : Fin 16 → ZMod 3) : Tp rb x = x + (x ⬝ᵥ rb) • rb := by
  have h2 : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
  have h : ∀ c : ZMod 3, -(2 * c) = c := by decide
  rw [Tp, sub_eq_add_neg, ← neg_smul, h2, h]

theorem dot_append (u w x y : Fin 8 → ZMod 3) :
    (Fin.append u w : Fin 16 → ZMod 3) ⬝ᵥ Fin.append x y = u ⬝ᵥ x + w ⬝ᵥ y := by
  show ∑ i : Fin (8 + 8), Fin.append u w i * Fin.append x y i = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, dotProduct]

theorem redModP_append (a b : Fin 8 → ℤ) :
    redModP 16 3 (Fin.append a b) = Fin.append (fun i => (a i : ZMod 3)) (fun i => (b i : ZMod 3)) := by
  funext i
  refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i <;>
    simp only [redModP_apply, Fin.append_left, Fin.append_right]

theorem Tp_lo (ρ : Fin 8 → ℤ) (u w : Fin 8 → ZMod 3) :
    Tp (redModP 16 3 (Fin.append ρ (0 : Fin 8 → ℤ))) (Fin.append u w) = Fin.append (T8 ρ u) w := by
  rw [Tp3, redModP_append, dot_append]
  funext i
  refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.append_left, Fin.append_right] <;> simp [T8]

theorem Tp_hi (ρ : Fin 8 → ℤ) (u w : Fin 8 → ZMod 3) :
    Tp (redModP 16 3 (Fin.append (0 : Fin 8 → ℤ) ρ)) (Fin.append u w) = Fin.append u (T8 ρ w) := by
  rw [Tp3, redModP_append, dot_append]
  funext i
  refine Fin.addCases (m := 8) (n := 8) (fun j => ?_) (fun j => ?_) i <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.append_left, Fin.append_right] <;> simp [T8]

theorem root_lo (k : ℕ) (hk : k < 120) :
    Fin.append (rootAt k) (0 : Fin 8 → ℤ) ∈ constrA H2 ∧ Fin.append (rootAt k) (0 : Fin 8 → ℤ) ⬝ᵥ Fin.append (rootAt k) (0 : Fin 8 → ℤ) = 4 := by
  obtain ⟨h1, -, h3⟩ := roots_ok ⟨k, hk⟩
  refine ⟨?_, ?_⟩
  · rw [← h1]
    exact certH.mem _
  · rw [show (Fin.append (rootAt k) (0 : Fin 8 → ℤ) : Fin 16 → ℤ) ⬝ᵥ Fin.append (rootAt k) (0 : Fin 8 → ℤ) = rootAt k ⬝ᵥ rootAt k by
      show ∑ i : Fin (8 + 8), _ = _
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add]
      rfl]
    exact h3

theorem root_hi (k : ℕ) (hk : k < 120) :
    Fin.append (0 : Fin 8 → ℤ) (rootAt k) ∈ constrA H2 ∧ Fin.append (0 : Fin 8 → ℤ) (rootAt k) ⬝ᵥ Fin.append (0 : Fin 8 → ℤ) (rootAt k) = 4 := by
  obtain ⟨-, h2, h3⟩ := roots_ok ⟨k, hk⟩
  refine ⟨?_, ?_⟩
  · rw [← h2]
    exact certH.mem _
  · rw [show (Fin.append (0 : Fin 8 → ℤ) (rootAt k) : Fin 16 → ℤ) ⬝ᵥ Fin.append (0 : Fin 8 → ℤ) (rootAt k) = rootAt k ⬝ᵥ rootAt k by
      show ∑ i : Fin (8 + 8), _ = _
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add]
      rfl]
    exact h3

theorem class_word_lo (l : List ℕ) (hl : ∀ k ∈ l, k < 120) (u w : Fin 8 → ZMod 3) :
    ClassE8E8 3 H2 (Fin.append (applyW l u) w) ↔ ClassE8E8 3 H2 (Fin.append u w) := by
  induction l generalizing u with
  | nil => rfl
  | cons k l ih =>
    have hk := hl k (List.mem_cons_self ..)
    obtain ⟨hr, hrr⟩ := root_lo k hk
    rw [show applyW (k :: l) u = applyW l (T8 (rootAt k) u) from rfl,
      ih (fun k' h => hl k' (List.mem_cons_of_mem _ h)), ← Tp_lo]
    exact classE8E8_Tp certH (by decide) hr hrr _

theorem class_word_hi (l : List ℕ) (hl : ∀ k ∈ l, k < 120) (u w : Fin 8 → ZMod 3) :
    ClassE8E8 3 H2 (Fin.append u (applyW l w)) ↔ ClassE8E8 3 H2 (Fin.append u w) := by
  induction l generalizing w with
  | nil => rfl
  | cons k l ih =>
    have hk := hl k (List.mem_cons_self ..)
    obtain ⟨hr, hrr⟩ := root_hi k hk
    rw [show applyW (k :: l) w = applyW l (T8 (rootAt k) w) from rfl,
      ih (fun k' h => hl k' (List.mem_cons_of_mem _ h)), ← Tp_hi]
    exact classE8E8_Tp certH (by decide) hr hrr _

/-- **The class of the line `(u, w)` is the class of `(rep (ty u), rep (ty w))`.** -/
theorem class_rep (u w : Fin 8 → ZMod 3) :
    ClassE8E8 3 H2 (Fin.append u w) ↔ ClassE8E8 3 H2 (Fin.append (rep8 (ty u)) (rep8 (ty w))) := by
  obtain ⟨hu, hul⟩ := word_ok u
  obtain ⟨hw, hwl⟩ := word_ok w
  rw [← hu, ← hw, class_word_lo _ hul, class_word_hi _ hwl]

end RH.Rank16Joins

#print axioms RH.Rank16Joins.ty_spec
#print axioms RH.Rank16Joins.roots_ok
#print axioms RH.Rank16Joins.word_ok
#print axioms RH.Rank16Joins.card_ty3
#print axioms RH.Rank16Joins.card_ty4
#print axioms RH.Rank16Joins.class_rep
