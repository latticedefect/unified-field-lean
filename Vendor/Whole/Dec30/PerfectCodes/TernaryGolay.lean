import Vendor.Whole.Dec23.CubeGlue.Tetracode
import Vendor.Whole.Dec29.AmplituhedronCodes.FlipTiling

/-!
# The ternary Golay code `[11, 6, 5]` is perfect, and so is the tetracode: the four perfect codes side by side

Tom, 2026-12-30: "Ternary Golay in Lean / Prove [11,6,5] over 𝔽₃ perfect beside ham7 and golay23, so the code side is solid".

**In plain words.** A perfect code is a set of words such that every word of the space is within `t` letter changes of exactly one of them:
the balls of radius `t` round the codewords tile the space. The ternary Golay code is 729 words of length 11 over three letters, and every
one of the `3¹¹` words is within two changes of exactly one of them: `3⁶ · (1 + 11·2 + 55·4) = 3¹¹`.

**Its shape** (`docs/SEARCH_VOCABULARY.md`): *a count, a main term and an error* with no error: the ball count times the number of codewords
is the whole space exactly, a sphere packing that is also a covering.

**Searched** (`sh scripts/search_tree.sh`, after its fix of 20:09): `ternary Golay`, `Fin 11 → ZMod 3`, `ZMod 3`, `177147`, `729 * 243`,
`243`, `perfect code`, `tetracode`, `Fin 4 → ZMod 3`, `sphere-packing bound`, `coset leader`; and `perfect`, `Golay`, `Hamming`, `IsPerfect`,
`Tietäväinen`, `van Lint`. **Same as, or used, by name:**
* `RH.AmplituhedronCodes.perfect_of_card`, `ham7_perfect`, `golay23_perfect` (`Vendor/Whole/Dec29/AmplituhedronCodes/FlipTiling.lean`:125, 320,
  324): the binary perfect-code lemma and the two binary perfect codes, radii 1 and 3. `SmallCodes.lean`:8–10 cites Tietäväinen and van Lint.
  The lemma there is over `ZMod 2` (`wt`, `rowCode` of `RH.CodeLadder` are binary), so the ternary one is proved here, the same argument.
* `RH.ColourGlue.tetracode`, `tetracode_weight` (`Vendor/Whole/Dec23/CubeGlue/Tetracode.lean`:31, 61): the tetracode `[4, 2, 3]` over `ℤ/3`, the
  ternary Hamming code, which glues the four `SU(3)` colour fluxes of `E₈` (`RH.PackingJoins` `ColourKissing.lean`). It was not shown perfect.
* No ternary Golay code was in the tree's Lean.

## What is here

* `wt3`, `wt3_sub_le`; **`card_supp`**: `2^|S|` ternary words have support exactly `S`; **`card_ball3`**: the ball of radius `t` in `𝔽₃^N` has
  `Σ_{i ≤ t} (N choose i) 2^i` words.
* **`perfect3_of_card`**: over `ℤ/3`, a linear code whose nonzero words have weight at least `2t + 1` and with `|C| · |ball| = 3^N` tiles the space:
  every word is `c + e` with `c ∈ C` and `e` of weight at most `t`, uniquely.
* `golay11Gen` (Sage's systematic generator of `codes.GolayCode(GF(3), extended=False)`), `code3`, **`golay11_card`** (`3⁶` words),
  **`golay11_dist`** (weight at least 5, by the kernel over the 729 words), **`golay11_weight_five`** (a word of weight 5), and
  **`golay11_perfect`**: every word of length 11 is within two changes of exactly one codeword.
* **`tetracode_card`**, **`tetracode_perfect`**: every word of length 4 over `ℤ/3` is within one change of exactly one tetracode word,
  `9 · (1 + 4·2) = 3⁴`.
* **`perfect_codes`**: the four together, radii `t = 1, 1, 2, 3`, minimum distances `2t + 1 = 3, 3, 5, 7`.

**What it teaches.** The perfect codes the tree uses for its lattices (Hamming for `E₈`, the tetracode for `E₈`'s colour glue, Golay for Leech)
now have their ternary partner in Lean, and the minimum distances of the nontrivial perfect codes, `3, 5, 7`, are all proved here. That
these are all the nontrivial perfect codes with these alphabets is Tietäväinen–van Lint, cited, not proved.

**Not here.** Tietäväinen–van Lint. The extended ternary Golay code `[12, 6, 6]` and its lattice. The reading of chapter 7 work of 2026-12-30 that
pairs these distances with the down-type quarks (`memory`, hypothesis H2): speculative physics, not stated in Lean.

Standard axioms (`PerfectCodes/Axioms.lean`).
-/

set_option autoImplicit false

namespace RH.PerfectCodes

open Finset Matrix

/-! ## 1. Ternary words -/

/-- The weight of a ternary word: its number of nonzero letters. -/
def wt3 {N : ℕ} (w : Fin N → ZMod 3) : ℕ := #{i | w i ≠ 0}

theorem wt3_sub_le {N : ℕ} (u v : Fin N → ZMod 3) : wt3 (u - v) ≤ wt3 u + wt3 v := by
  unfold wt3
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, Pi.sub_apply, mem_union] at hi ⊢
  by_contra h
  push Not at h
  exact hi (by rw [h.1, h.2, sub_zero])

theorem z3_ne_zero_iff (x : ZMod 3) : x ≠ 0 ↔ x ∈ ({1, 2} : Finset (ZMod 3)) := by revert x; decide

/-- **`2^|S|` words have support exactly `S`.** -/
theorem card_supp {N : ℕ} (S : Finset (Fin N)) :
    #{e : Fin N → ZMod 3 | (univ.filter fun i => e i ≠ 0) = S} = 2 ^ S.card := by
  have h : ({e : Fin N → ZMod 3 | (univ.filter fun i => e i ≠ 0) = S} : Finset _) =
      Fintype.piFinset (fun i => if i ∈ S then ({1, 2} : Finset (ZMod 3)) else {0}) := by
    ext e
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro rfl i
      by_cases hi : e i = 0
      · simp [hi]
      · simp only [mem_filter, mem_univ, true_and, if_pos hi]
        exact (z3_ne_zero_iff _).1 hi
    · intro h
      ext i
      simp only [mem_filter, mem_univ, true_and]
      have hi := h i
      by_cases hS : i ∈ S
      · rw [if_pos hS] at hi
        exact ⟨fun _ => hS, fun _ => (z3_ne_zero_iff _).2 hi⟩
      · rw [if_neg hS, mem_singleton] at hi
        exact ⟨fun h0 => absurd hi h0, fun h => absurd h hS⟩
  rw [h, Fintype.card_piFinset]
  have e : ∀ i, (if i ∈ S then ({1, 2} : Finset (ZMod 3)) else {0}).card = if i ∈ S then 2 else 1 := fun i => by
    split_ifs <;> rfl
  simp only [e]
  rw [Finset.prod_ite_mem univ S (fun _ => 2), univ_inter, prod_const]

/-- **The ball of radius `t`** in `𝔽₃^N` has `Σ_{i ≤ t} (N choose i) 2^i` words. -/
theorem card_ball3 (N t : ℕ) :
    #{e : Fin N → ZMod 3 | wt3 e ≤ t} = ∑ i ∈ range (t + 1), N.choose i * 2 ^ i := by
  classical
  set T : Finset (Finset (Fin N)) := univ.filter fun S => S.card ≤ t with hT
  have h1 : #{e : Fin N → ZMod 3 | wt3 e ≤ t} = ∑ S ∈ T, 2 ^ S.card := by
    rw [card_eq_sum_card_fiberwise (f := fun e : Fin N → ZMod 3 => univ.filter fun i => e i ≠ 0) (t := T) (fun e he => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
      simpa [hT, wt3] using he)]
    refine sum_congr rfl fun S hS => ?_
    rw [← card_supp S]
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, hT] at hS ⊢
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      unfold wt3
      rw [h]
      exact hS
  rw [h1, ← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (t + 1)) (fun S hS => by
    simp only [hT, mem_filter, mem_univ, true_and] at hS
    exact mem_range.2 (Nat.lt_succ_of_le hS))]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ t := Nat.le_of_lt_succ (mem_range.1 hi)
  have h2 : (T.filter fun S => S.card = i) = powersetCard i univ := by
    ext S
    simp only [hT, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hi', h⟩⟩
  rw [sum_congr rfl (fun S hS => by rw [(mem_filter.1 hS).2]), sum_const, h2, card_powersetCard, card_univ,
    Fintype.card_fin, smul_eq_mul]

/-! ## 2. The ternary perfect-code lemma -/

/-- **A ternary code that fills the space with its balls tiles it.** Nonzero words of weight at least `2t + 1` and `|C| · |ball| = 3^N`:
every word is a codeword plus a word of weight at most `t`, uniquely. -/
theorem perfect3_of_card {N t : ℕ} (C : Submodule (ZMod 3) (Fin N → ZMod 3))
    (hd : ∀ c ∈ C, c ≠ 0 → 2 * t + 1 ≤ wt3 c)
    (hcard : Nat.card C * ∑ i ∈ range (t + 1), N.choose i * 2 ^ i = 3 ^ N) (w : Fin N → ZMod 3) :
    ∃! c, c ∈ C ∧ wt3 (w - c) ≤ t := by
  classical
  set CF : Finset (Fin N → ZMod 3) := (C : Set (Fin N → ZMod 3)).toFinset with hCF
  set B : Finset (Fin N → ZMod 3) := univ.filter fun e => wt3 e ≤ t with hB
  have hinj : Set.InjOn (fun p : (Fin N → ZMod 3) × (Fin N → ZMod 3) => p.1 + p.2) (CF ×ˢ B : Finset _) := by
    rintro ⟨c, e⟩ hce ⟨c', e'⟩ hce' h
    simp only [coe_product, Set.mem_prod, hCF, Set.coe_toFinset, SetLike.mem_coe, hB, coe_filter, mem_univ,
      true_and, Set.mem_ofPred_eq] at hce hce'
    simp only at h
    have hcc : c - c' = e' - e := by
      rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    have hc : c - c' = 0 := by
      by_contra hne
      have h1 := hd _ (C.sub_mem hce.1 hce'.1) hne
      rw [hcc] at h1
      have h2 := wt3_sub_le e' e
      omega
    have hceq : c = c' := sub_eq_zero.1 hc
    subst hceq
    have he : e = e' := add_left_cancel h
    rw [he]
  have hcardCF : CF.card = Nat.card C := by
    rw [hCF, ← Nat.card_eq_card_toFinset]
    rfl
  have hcardB : B.card = ∑ i ∈ range (t + 1), N.choose i * 2 ^ i := card_ball3 N t
  have himg : (CF ×ˢ B).image (fun p => p.1 + p.2) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_image_of_injOn hinj, card_product, hcardCF, hcardB, hcard, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hw : w ∈ (CF ×ˢ B).image (fun p => p.1 + p.2) := himg ▸ mem_univ w
  obtain ⟨⟨c, e⟩, hce, hsum⟩ := mem_image.1 hw
  simp only [mem_product, hCF, Set.mem_toFinset, SetLike.mem_coe, hB, mem_filter, mem_univ, true_and] at hce
  simp only at hsum
  refine ⟨c, ⟨hce.1, ?_⟩, fun c' hc' => ?_⟩
  · rw [← hsum, add_sub_cancel_left]
    exact hce.2
  · have h1 : (c', w - c') ∈ CF ×ˢ B := by
      simp only [mem_product, hCF, Set.mem_toFinset, SetLike.mem_coe, hB, mem_filter, mem_univ, true_and]
      exact hc'
    have h2 : (c, e) ∈ CF ×ˢ B := by
      simp only [mem_product, hCF, Set.mem_toFinset, SetLike.mem_coe, hB, mem_filter, mem_univ, true_and]
      exact hce
    have := hinj h1 h2 (by simp only; rw [hsum, add_sub_cancel])
    exact (Prod.mk.inj this).1

/-! ## 3. The ternary Golay code `[11, 6, 5]` -/

/-- The row space of a ternary generator matrix. -/
def code3 {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 3)) : Submodule (ZMod 3) (Fin n → ZMod 3) :=
  LinearMap.range (Matrix.vecMulLinear G)

theorem finrank_code3 {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 3)) (R : Matrix (Fin n) (Fin k) (ZMod 3)) (hR : G * R = 1) :
    Module.finrank (ZMod 3) (code3 G) = k := by
  have hinj : Function.Injective (Matrix.vecMulLinear G) := fun v w h => by
    have h' := congrArg (· ᵥ* R) h
    simpa [Matrix.vecMul_vecMul, hR] using h'
  rw [code3, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- **The ternary Golay code**: Sage's systematic generator of `codes.GolayCode(GF(3), extended=False)`. -/
def golay11Gen : Matrix (Fin 6) (Fin 11) (ZMod 3) :=
  !![1, 0, 0, 0, 0, 0, 2, 0, 1, 2, 1; 0, 1, 0, 0, 0, 0, 1, 2, 2, 2, 1; 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1;
     0, 0, 0, 1, 0, 0, 1, 1, 0, 2, 2; 0, 0, 0, 0, 1, 0, 2, 1, 2, 2, 0; 0, 0, 0, 0, 0, 1, 0, 2, 1, 2, 2]

/-- A right inverse: the first six columns are the identity. -/
def golay11R : Matrix (Fin 11) (Fin 6) (ZMod 3) := Matrix.of fun i j => if (i : ℕ) = j then 1 else 0

theorem golay11_R : golay11Gen * golay11R = 1 := by decide +kernel

theorem golay11_card : Nat.card (code3 golay11Gen) = 729 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3), finrank_code3 golay11Gen golay11R golay11_R, Nat.card_zmod]
  norm_num

theorem golay11_words : ∀ v : Fin 6 → ZMod 3, v ᵥ* golay11Gen ≠ 0 → 5 ≤ wt3 (v ᵥ* golay11Gen) := by decide +kernel

/-- **The ternary Golay code has distance 5.** -/
theorem golay11_dist : ∀ c ∈ code3 golay11Gen, c ≠ 0 → 2 * 2 + 1 ≤ wt3 c := by
  rintro c ⟨v, rfl⟩ hc
  exact golay11_words v hc

/-- It has a word of weight exactly 5 (its first row), so its distance is 5. -/
theorem golay11_weight_five : ∃ c ∈ code3 golay11Gen, wt3 c = 5 :=
  ⟨![1, 0, 0, 0, 0, 0] ᵥ* golay11Gen, ⟨![1, 0, 0, 0, 0, 0], rfl⟩, by decide +kernel⟩

/-- **The ternary Golay code is perfect**: every word of length 11 over `ℤ/3` is within two changes of exactly one codeword,
`3⁶ · (1 + 22 + 220) = 3¹¹`. -/
theorem golay11_perfect (w : Fin 11 → ZMod 3) : ∃! c, c ∈ code3 golay11Gen ∧ wt3 (w - c) ≤ 2 :=
  perfect3_of_card _ golay11_dist (by rw [golay11_card]; decide) w

/-! ## 4. The tetracode, the ternary Hamming code -/

/-- The tetracode has nine words: `(a, b) ↦ (a, b, a + b, a + 2b)`. -/
def tetracodeEquiv : (Fin 2 → ZMod 3) ≃ RH.ColourGlue.tetracode where
  toFun v := ⟨![v 0, v 1, v 0 + v 1, v 0 + 2 * v 1], by
    show (![v 0, v 1, v 0 + v 1, v 0 + 2 * v 1] : Fin 4 → ZMod 3) 2 = _ ∧ _
    exact ⟨rfl, rfl⟩⟩
  invFun w := ![w.1 0, w.1 1]
  left_inv v := by
    funext i; fin_cases i <;> rfl
  right_inv w := by
    obtain ⟨w, h2, h3⟩ := w
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact h2.symm
    · exact h3.symm

theorem tetracode_card : Nat.card RH.ColourGlue.tetracode = 9 := by
  rw [← Nat.card_congr tetracodeEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  norm_num

theorem tetracode_dist : ∀ c ∈ RH.ColourGlue.tetracode, c ≠ 0 → 2 * 1 + 1 ≤ wt3 c := fun c hc h0 => by
  have := RH.ColourGlue.tetracode_weight hc h0
  unfold wt3
  omega

/-- **The tetracode is perfect**: every word of length 4 over `ℤ/3` is within one change of exactly one tetracode word,
`9 · (1 + 8) = 3⁴`. -/
theorem tetracode_perfect (w : Fin 4 → ZMod 3) : ∃! c, c ∈ RH.ColourGlue.tetracode ∧ wt3 (w - c) ≤ 1 :=
  perfect3_of_card _ tetracode_dist (by rw [tetracode_card]; decide) w

/-! ## 5. The four perfect codes -/

open RH.AmplituhedronCodes RH.CodeLadder RH.OpenAIERH.Tensor in
/-- **The perfect codes of the tree, side by side**: the binary Hamming code and the tetracode correct one change (distance 3), the ternary
Golay code two (distance 5), the binary Golay code three (distance 7). -/
theorem perfect_codes :
    (∀ w : Fin 7 → ZMod 2, ∃! c, c ∈ rowCode ham7Gen ∧ wt (w + c) ≤ 1) ∧
      (∀ w : Fin 4 → ZMod 3, ∃! c, c ∈ RH.ColourGlue.tetracode ∧ wt3 (w - c) ≤ 1) ∧
      (∀ w : Fin 11 → ZMod 3, ∃! c, c ∈ code3 golay11Gen ∧ wt3 (w - c) ≤ 2) ∧
      (∀ w : Fin 23 → ZMod 2, ∃! c, c ∈ rowCode golay23Gen ∧ wt (w + c) ≤ 3) ∧
      (∀ c ∈ code3 golay11Gen, c ≠ 0 → 5 ≤ wt3 c) ∧ (∃ c ∈ code3 golay11Gen, wt3 c = 5) ∧
      (∀ c ∈ rowCode golay23Gen, c ≠ 0 → 7 ≤ wt c) :=
  ⟨ham7_perfect, tetracode_perfect, golay11_perfect, golay23_perfect, golay11_dist, golay11_weight_five, golay23_dist⟩

end RH.PerfectCodes
