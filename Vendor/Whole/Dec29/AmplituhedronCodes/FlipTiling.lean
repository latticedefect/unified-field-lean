import Vendor.Whole.Dec14.CodeLadder.CodeLadder
import Vendor.Whole.Dec28.ArkaniHamed.FlipCount

/-!
# The amplituhedron's binary code is tiled by the Hamming code at 8 brackets and by the Golay code at 24

Tom, 2026-12-29: "yuo need to read some of Nima work on the amplitude dron and the codes and connect it to our lean hamming, golay and
the codes from e8 geometry".

Arkani-Hamed, Thomas and Trnka (arXiv:1704.05069, §5 "The Amplituhedron As Binary Code") describe the amplituhedron by the signs of one
sequence of brackets: a point has exactly `k` sign flips. Their §7 triangulates the `m = 1` amplituhedron by the slots of the flips: one
cell for each choice `i₁ < ⋯ < i_k` of `k` slots among `n − 1`, `Y = ∏ (Z_{iα} + x_α Z_{iα+1})`, form `∏ dlog x_α` ((7.1)-(7.4)). Their
§11: `Z_a ↦ (−1)^a Z_a` exchanges agreement and flip in every slot, `k ↦ n − m − k`.

Here a sign word is a word over `F₂` (one for each negative bracket) and its **flip word** (`flip`) has a one in slot `i` exactly where the
signs at `i` and `i + 1` differ. So the cells of the `m = 1` amplituhedron are the flip words of weight `k`, and the number of flips of a
real sequence is the weight of the flip word of its signs (`nflips_eq_wt`). On the tree's amplituhedron, where the number of flips is
proved to be exactly `k` for `m = 2` and `m = 4` (`RH.ArkaniHamedJoin.flips_two`, `flips_four`), the flip word of every point has weight
exactly `k` (`amplituhedron_word_two`, `amplituhedron_word_four`).

**Perfect codes** (`perfect_of_card`). A binary linear code whose nonzero words have weight at least `2t + 1`, and whose size times the
number of words of weight at most `t` is `2^N`, tiles `F₂^N`: every word is a codeword plus a word of weight at most `t`, uniquely. The
number of words of weight at most `t` is `Σ_{i ≤ t} (N choose i)` (`card_ball`).

* **The Hamming code** `ham7Gen`, the tree's `E₈` code `hamGen` with its first coordinate deleted: 16 words (`ham7_card`), weight at least
  3 (`ham7_dist`), `16 · (1 + 7) = 2⁷`, so it tiles (`ham7_perfect`).
* **The Golay code** `golay23Gen`, the tree's `golayGen` with its last coordinate deleted: 4096 words (`golay23_card`), weight at least 7
  from the tree's `golay_minWeight` (`golay23_dist`), `4096 · (1 + 23 + 253 + 1771) = 2²³`, so it tiles (`golay23_perfect`).

**The join.**
* `eight_signs`, `resign_eight`: every word of 8 signs, read as the signs of 8 brackets, is a word with at most one flip, re-signed by a
  word whose flips are a Hamming word, and that Hamming word is unique. The words with at most one flip are the cells of the `m = 1`
  amplituhedron with `k ≤ 1`.
* `twentyfour_signs`, `resign_twentyfour`: the same for 24 signs, the Golay code and at most three flips, the cells with `k ≤ 3`.
* `parity_flips`: the parity of §11 adds the all-ones word to the flip word, `k ↦ N − k`; both codes contain the all-ones word
  (`ones_ham7`, `ones_golay23`), so the parity is a translation by a codeword and maps the tiling to itself.
* `amplituhedron_leader_nine`, `amplituhedron_leader_twentyfive`: for every point of the tree's `m = 2` amplituhedron with 9 particles and
  `k ≤ 1` (25 particles and `k ≤ 3`), where no bracket of its sequence is zero, the codeword nearest its flip word is `0`: the amplituhedron's
  points read the coset leaders.
* `ham7_extend`, `golay23_extend`: the deleted coordinate is the parity of the others, so the extended codes are the tree's codes of
  `E₈` (`RH.OpenAIERH.Tensor.constructionA_e8`, through `rowCode_hamGen`) and of the Golay lattice (`golay_even_unimodular`).

**What it says.** The sign data of `n` brackets, modulo the overall sign, is `F₂^{n−1}`. The amplituhedron's cells with few flips are the
Hamming balls around the all-plus word, and exactly at `n = 8` (radius 1) and `n = 24` (radius 3) translates of the ball by a linear code
fill the space with no overlap; the codes are Hamming's and Golay's, whose extensions give `E₈` and, by Leech's twist, the Leech lattice.

**What is not here.** That every flip word of weight `k` is read by some point (Karp–Williams for `m = 1`; the converse of `flips_two`, open
in the paper, p. 40). The `m = 4` tilings need 11 and 27 particles; they are the same statements, `amplituhedron_word_four`.

**Triviality check.** `flip` is the difference operator, so `nflips_eq_wt` is the count of sign changes rewritten. The content is the
perfection of the two codes, proved here from their distances and sizes: for the Golay code from the tree's minimum weight 8.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AmplituhedronCodes

open Matrix Finset RH.OpenAIERH.Tensor RH.CodeLadder

/-! ## 1. Words over `F₂` -/

theorem z2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl

theorem vec_add_self {N : ℕ} (x : Fin N → ZMod 2) : x + x = 0 := funext fun i => z2_add_self (x i)

theorem eq_of_add_eq_zero {N : ℕ} {x y : Fin N → ZMod 2} (h : x + y = 0) : x = y := by
  have : x = x + (y + y) := by rw [vec_add_self, add_zero]
  rw [this, ← add_assoc, h, zero_add]

theorem z2_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by revert x; decide

/-- Weights are subadditive. -/
theorem wt_add_le {N : ℕ} (u v : Fin N → ZMod 2) : wt (u + v) ≤ wt u + wt v := by
  unfold wt
  refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, Pi.add_apply, mem_union] at hi ⊢
  by_contra h
  push Not at h
  exact hi (by rw [h.1, h.2, add_zero])

/-- The support of a word. -/
def supp {N : ℕ} (e : Fin N → ZMod 2) : Finset (Fin N) := univ.filter fun i => e i ≠ 0

/-- The word with a given support. -/
def ofSet {N : ℕ} (S : Finset (Fin N)) : Fin N → ZMod 2 := fun i => if i ∈ S then 1 else 0

theorem supp_ofSet {N : ℕ} (S : Finset (Fin N)) : supp (ofSet S) = S := by
  ext i
  by_cases h : i ∈ S <;> simp [supp, ofSet, h]

theorem ofSet_supp {N : ℕ} (e : Fin N → ZMod 2) : ofSet (supp e) = e := by
  funext i
  simp only [ofSet, supp, mem_filter, mem_univ, true_and]
  split_ifs with h
  · exact ((z2_ne_zero_iff _).1 h).symm
  · push Not at h
    exact h.symm

/-- **The ball of radius `t`** has `Σ_{i ≤ t} (N choose i)` words. -/
theorem card_ball (N t : ℕ) : #{e : Fin N → ZMod 2 | wt e ≤ t} = ∑ i ∈ range (t + 1), N.choose i := by
  have h1 : #{e : Fin N → ZMod 2 | wt e ≤ t} = #{S : Finset (Fin N) | S.card ≤ t} := by
    refine card_bij' (fun e _ => supp e) (fun S _ => ofSet S) (fun e he => ?_) (fun S hS => ?_)
      (fun e _ => ofSet_supp e) (fun S _ => supp_ofSet S)
    · simpa [wt, supp] using he
    · simp only [mem_filter, mem_univ, true_and] at hS ⊢
      show (supp (ofSet S)).card ≤ t
      rwa [supp_ofSet]
  rw [h1, card_eq_sum_card_fiberwise (f := Finset.card) (t := range (t + 1)) (fun S hS => by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS
    exact mem_range.2 (Nat.lt_succ_of_le hS))]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ t := Nat.le_of_lt_succ (mem_range.1 hi)
  have h2 : ({S ∈ ({S : Finset (Fin N) | S.card ≤ t} : Finset _) | S.card = i} : Finset _) = powersetCard i univ := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hi', h⟩⟩
  rw [h2, card_powersetCard, card_univ, Fintype.card_fin]

/-! ## 2. Perfect codes -/

/-- **A code that fills the space with its balls tiles it.** Nonzero words of weight at least `2t + 1` and
`|C| · |ball| = 2^N`: every word is a codeword plus a word of weight at most `t`, uniquely. -/
theorem perfect_of_card {N t : ℕ} (C : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hd : ∀ c ∈ C, c ≠ 0 → 2 * t + 1 ≤ wt c)
    (hcard : Nat.card C * ∑ i ∈ range (t + 1), N.choose i = 2 ^ N) (w : Fin N → ZMod 2) :
    ∃! c, c ∈ C ∧ wt (w + c) ≤ t := by
  classical
  set CF : Finset (Fin N → ZMod 2) := (C : Set (Fin N → ZMod 2)).toFinset with hCF
  set B : Finset (Fin N → ZMod 2) := univ.filter fun e => wt e ≤ t with hB
  have hinj : Set.InjOn (fun p : (Fin N → ZMod 2) × (Fin N → ZMod 2) => p.1 + p.2) (CF ×ˢ B : Finset _) := by
    rintro ⟨c, e⟩ hce ⟨c', e'⟩ hce' h
    simp only [coe_product, Set.mem_prod, hCF, Set.coe_toFinset, SetLike.mem_coe, hB, coe_filter, mem_univ,
      true_and, Set.mem_ofPred_eq] at hce hce'
    simp only at h
    have hcc : c + c' = e + e' := by
      have h2 : c + e + (c' + e) = c' + e' + (c' + e) := by rw [h]
      have l : c + e + (c' + e) = c + c' := by
        rw [show c + e + (c' + e) = c + c' + (e + e) by abel, vec_add_self, add_zero]
      have r : c' + e' + (c' + e) = e + e' := by
        rw [show c' + e' + (c' + e) = (c' + c') + (e + e') by abel, vec_add_self, zero_add]
      rw [← l, h2, r]
    have hc : c + c' = 0 := by
      by_contra hne
      have := hd _ (C.add_mem hce.1 hce'.1) hne
      rw [hcc] at this
      have := wt_add_le e e'
      omega
    have := eq_of_add_eq_zero hc
    subst this
    have he : e = e' := by
      have : c + (c + e) = c + (c + e') := by rw [h]
      rwa [← add_assoc, ← add_assoc, vec_add_self, zero_add, zero_add] at this
    rw [he]
  have hcardCF : CF.card = Nat.card C := by
    rw [hCF, ← Nat.card_eq_card_toFinset]
    rfl
  have hcardB : B.card = ∑ i ∈ range (t + 1), N.choose i := card_ball N t
  have himg : (CF ×ˢ B).image (fun p => p.1 + p.2) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_image_of_injOn hinj, card_product, hcardCF, hcardB, hcard, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hw : w ∈ (CF ×ˢ B).image (fun p => p.1 + p.2) := himg ▸ mem_univ w
  obtain ⟨⟨c, e⟩, hce, hsum⟩ := mem_image.1 hw
  simp only [mem_product, hCF, Set.mem_toFinset, SetLike.mem_coe, hB, mem_filter, mem_univ, true_and] at hce
  simp only at hsum
  refine ⟨c, ⟨hce.1, ?_⟩, fun c' hc' => ?_⟩
  · rw [← hsum, show c + e + c = e + (c + c) by abel, vec_add_self, add_zero]
    exact hce.2
  · have h1 : (c', w + c') ∈ CF ×ˢ B := by
      simp only [mem_product, hCF, Set.mem_toFinset, SetLike.mem_coe, hB, mem_filter, mem_univ, true_and]
      exact hc'
    have h2 : (c, e) ∈ CF ×ˢ B := by
      simp only [mem_product, hCF, Set.mem_toFinset, SetLike.mem_coe, hB, mem_filter, mem_univ, true_and]
      exact hce
    have := hinj h1 h2 (by
      simp only
      rw [hsum, show c' + (w + c') = w + (c' + c') by abel, vec_add_self, add_zero])
    exact (Prod.mk.inj this).1

/-! ## 3. Sign words and flip words -/

/-- **The flip word** of a sign word: a one in slot `i` exactly where the signs at `i` and `i + 1` differ. -/
def flip {N : ℕ} (s : Fin (N + 1) → ZMod 2) : Fin N → ZMod 2 := fun i => s i.castSucc + s i.succ

theorem flip_add {N : ℕ} (s s' : Fin (N + 1) → ZMod 2) : flip (s + s') = flip s + flip s' := by
  funext i
  simp only [flip, Pi.add_apply]
  ring

/-- The sign word starting with `+` whose flips are the given ones. -/
def integ {N : ℕ} (c : Fin N → ZMod 2) : Fin (N + 1) → ZMod 2 := fun j => ∑ i : Fin N, if (i : ℕ) < j then c i else 0

theorem flip_integ {N : ℕ} (c : Fin N → ZMod 2) : flip (integ c) = c := by
  funext i
  simp only [flip, integ, Fin.val_castSucc, Fin.val_succ, ← sum_add_distrib]
  rw [sum_eq_single i]
  · simp
  · intro b _ hb
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hb) with h | h
    · rw [if_pos h, if_pos (by omega), z2_add_self]
    · rw [if_neg (by omega), if_neg (by omega), add_zero]
  · simp

theorem flip_surjective {N : ℕ} : Function.Surjective (flip (N := N)) := fun c => ⟨integ c, flip_integ c⟩

/-- The sign word of a real sequence: a one where the term is negative. -/
def sgnW (a : ℕ → ℝ) (N : ℕ) : Fin (N + 1) → ZMod 2 := fun j => if a j < 0 then 1 else 0

theorem sgn_flip_iff {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((if x < 0 then 1 else 0 : ZMod 2) + (if y < 0 then 1 else 0) ≠ 0) ↔ x * y < 0 := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · simp only [if_pos hx, if_pos hy]
    exact ⟨fun h => absurd (z2_add_self 1) h, fun h => absurd h (not_lt.2 (mul_pos_of_neg_of_neg hx hy).le)⟩
  · simp only [if_pos hx, if_neg (not_lt.2 hy.le), add_zero]
    exact ⟨fun _ => mul_neg_of_neg_of_pos hx hy, fun _ => one_ne_zero⟩
  · simp only [if_neg (not_lt.2 hx.le), if_pos hy, zero_add]
    exact ⟨fun _ => mul_neg_of_pos_of_neg hx hy, fun _ => one_ne_zero⟩
  · simp only [if_neg (not_lt.2 hx.le), if_neg (not_lt.2 hy.le), add_zero]
    exact ⟨fun h => absurd rfl h, fun h => absurd h (not_lt.2 (mul_pos hx hy).le)⟩

/-- **The number of flips is the weight of the flip word** of the signs. -/
theorem nflips_eq_wt (a : ℕ → ℝ) (N : ℕ) (h : ∀ j ≤ N, a j ≠ 0) :
    RH.ArkaniHamedJoin.nflips a N = wt (flip (sgnW a N)) := by
  unfold RH.ArkaniHamedJoin.nflips wt
  symm
  refine card_bij (fun i _ => (i : ℕ)) (fun i hi => ?_) (fun i _ j _ hij => Fin.ext hij) (fun j hj => ?_)
  · have hi' := (mem_filter.1 hi).2
    simp only [flip, sgnW, Fin.val_castSucc, Fin.val_succ] at hi'
    exact mem_filter.2 ⟨mem_range.2 i.isLt, (sgn_flip_iff (h _ (by omega)) (h _ (by omega))).1 hi'⟩
  · obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
    have hj1' := mem_range.1 hj1
    refine ⟨⟨j, hj1'⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    simp only [flip, sgnW, Fin.val_castSucc, Fin.val_succ]
    exact (sgn_flip_iff (h _ (by omega)) (h _ (by omega))).2 hj2

/-- The alternating sign word, `Z_a ↦ (−1)^a Z_a` of §11. -/
def alt (N : ℕ) : Fin (N + 1) → ZMod 2 := fun j => ((j : ℕ) : ZMod 2)

theorem flip_alt (N : ℕ) : flip (alt N) = fun _ => 1 := by
  funext i
  simp only [flip, alt, Fin.val_castSucc, Fin.val_succ]
  push_cast
  rw [← add_assoc, z2_add_self, zero_add]

theorem wt_add_ones {N : ℕ} (w : Fin N → ZMod 2) : wt (w + fun _ => 1) = N - wt w := by
  unfold wt
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun i => w i ≠ 0)
  rw [card_univ, Fintype.card_fin] at h
  have e : (univ.filter fun i => (w + ((fun _ => 1) : Fin N → ZMod 2)) i ≠ 0) = univ.filter fun i => ¬ w i ≠ 0 := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Pi.add_apply, not_not]
    generalize w i = x
    revert x
    decide
  rw [e]
  omega

/-- **Parity exchanges `k` and `N − k`** (arXiv:1704.05069, §11): re-signing by `(−1)^a` adds the all-ones word to the flip word. -/
theorem parity_flips {N : ℕ} (s : Fin (N + 1) → ZMod 2) : wt (flip (s + alt N)) = N - wt (flip s) := by
  rw [flip_add, flip_alt, wt_add_ones]

/-! ## 4. The two codes -/

/-- **The Hamming code of length 7**: the tree's `E₈` code `hamGen` (`RM(1, 3)`) with its first coordinate deleted. -/
def ham7Gen : Matrix (Fin 4) (Fin 7) (ZMod 2) := hamGen.submatrix id Fin.succ

/-- **The Golay code of length 23**: the tree's `golayGen` with its last coordinate deleted. -/
def golay23Gen : Matrix (Fin 12) (Fin 23) (ZMod 2) := golayGen.submatrix id Fin.castSucc

/-- A right inverse of `ham7Gen`. -/
def ham7R : Matrix (Fin 7) (Fin 4) (ZMod 2) :=
  !![1, 0, 1, 1; 1, 1, 0, 0; 1, 1, 1, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]

theorem ham7_R : ham7Gen * ham7R = 1 := by decide +kernel

/-- A right inverse of `golay23Gen`: its first twelve columns are the identity. -/
def golay23R : Matrix (Fin 23) (Fin 12) (ZMod 2) := Matrix.of fun i j => if (i : ℕ) = j then 1 else 0

theorem golay23_R : golay23Gen * golay23R = 1 := by decide +kernel

theorem ham7_card : Nat.card (rowCode ham7Gen) = 16 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_rowCode ham7Gen ham7R ham7_R, Nat.card_zmod]
  norm_num

theorem golay23_card : Nat.card (rowCode golay23Gen) = 4096 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_rowCode golay23Gen golay23R golay23_R, Nat.card_zmod]
  norm_num

theorem ham7_words : ∀ v : Fin 4 → ZMod 2, v ᵥ* ham7Gen ≠ 0 → 3 ≤ wt (v ᵥ* ham7Gen) := by decide +kernel

/-- **The Hamming code has distance 3.** -/
theorem ham7_dist : ∀ c ∈ rowCode ham7Gen, c ≠ 0 → 2 * 1 + 1 ≤ wt c := by
  rintro c ⟨v, rfl⟩ hc
  exact ham7_words v hc

theorem vecMul_submatrix_id {k n m : ℕ} (v : Fin k → ZMod 2) (G : Matrix (Fin k) (Fin n) (ZMod 2)) (e : Fin m → Fin n) :
    v ᵥ* G.submatrix id e = (v ᵥ* G) ∘ e := by
  funext j
  simp [vecMul, dotProduct, submatrix_apply]

/-- Deleting the last coordinate lowers the weight by at most one. -/
theorem wt_le_castSucc {N : ℕ} (w : Fin (N + 1) → ZMod 2) : wt w ≤ wt (w ∘ Fin.castSucc) + 1 := by
  rw [wt_eq_sum_val, wt_eq_sum_val, Fin.sum_univ_castSucc]
  have : (w (Fin.last N)).val ≤ 1 := Nat.le_of_lt_succ (ZMod.val_lt _)
  simp only [Function.comp_apply]
  omega

/-- **The Golay code of length 23 has distance 7**, from the tree's minimum weight 8 of `golayGen`. -/
theorem golay23_dist : ∀ c ∈ rowCode golay23Gen, c ≠ 0 → 2 * 3 + 1 ≤ wt c := by
  rintro c ⟨v, rfl⟩ hc
  simp only [Matrix.vecMulLinear_apply, golay23Gen, vecMul_submatrix_id] at hc ⊢
  have hne : v ᵥ* golayGen ≠ 0 := fun h => hc (by rw [h]; rfl)
  have h8 := golay_minWeight (v ᵥ* golayGen) ⟨v, rfl⟩ hne
  have := wt_le_castSucc (v ᵥ* golayGen)
  omega

/-- **The Hamming code is perfect**: every word of length 7 is a Hamming word plus a word of weight at most 1, uniquely. -/
theorem ham7_perfect (w : Fin 7 → ZMod 2) : ∃! c, c ∈ rowCode ham7Gen ∧ wt (w + c) ≤ 1 :=
  perfect_of_card _ ham7_dist (by rw [ham7_card]; decide) w

/-- **The Golay code is perfect**: every word of length 23 is a Golay word plus a word of weight at most 3, uniquely. -/
theorem golay23_perfect (w : Fin 23 → ZMod 2) : ∃! c, c ∈ rowCode golay23Gen ∧ wt (w + c) ≤ 3 :=
  perfect_of_card _ golay23_dist (by rw [golay23_card]; decide) w

theorem ones_ham7 : (fun _ => 1 : Fin 7 → ZMod 2) ∈ rowCode ham7Gen := ⟨![1, 0, 0, 0], by decide +kernel⟩

theorem ones_golay23 : (fun _ => 1 : Fin 23 → ZMod 2) ∈ rowCode golay23Gen := ⟨fun _ => 1, by decide +kernel⟩

/-- A generator whose rows have even weight: the last coordinate of every word is the sum of the others. -/
theorem last_eq_sum {k N : ℕ} (G : Matrix (Fin k) (Fin (N + 1)) (ZMod 2)) (hG : ∀ i, ∑ j, G i j = 0)
    (v : Fin k → ZMod 2) : (v ᵥ* G) (Fin.last N) = ∑ j : Fin N, (v ᵥ* G) j.castSucc := by
  have h : ∑ j, (v ᵥ* G) j = 0 := by
    simp only [vecMul, dotProduct]
    rw [sum_comm]
    simp [← mul_sum, hG]
  rw [Fin.sum_univ_castSucc] at h
  have := congrArg (· + (v ᵥ* G) (Fin.last N)) h
  simp only [zero_add] at this
  rw [← this, add_assoc, z2_add_self, add_zero]

/-- **The Golay code extends to the tree's Golay code**: the deleted coordinate is the parity of the other 23. -/
theorem golay23_extend (v : Fin 12 → ZMod 2) :
    (v ᵥ* golayGen) (Fin.last 23) = ∑ j : Fin 23, (v ᵥ* golay23Gen) j := by
  rw [golay23Gen, vecMul_submatrix_id]
  exact last_eq_sum golayGen (by decide +kernel) v

/-- **The Hamming code extends to the tree's `E₈` code**: the deleted first coordinate is the parity of the other 7. -/
theorem ham7_extend (v : Fin 4 → ZMod 2) : (v ᵥ* hamGen) 0 = ∑ j : Fin 7, (v ᵥ* ham7Gen) j := by
  revert v
  decide +kernel

/-! ## 5. The join -/

/-- **Eight signs.** Every word of 8 signs is, in its flips, a Hamming word plus at most one flip, and the Hamming word is unique. -/
theorem eight_signs (s : Fin 8 → ZMod 2) : ∃! c, c ∈ rowCode ham7Gen ∧ wt (flip s + c) ≤ 1 := ham7_perfect (flip s)

/-- **Twenty-four signs.** Every word of 24 signs is, in its flips, a Golay word plus at most three flips, uniquely. -/
theorem twentyfour_signs (s : Fin 24 → ZMod 2) : ∃! c, c ∈ rowCode golay23Gen ∧ wt (flip s + c) ≤ 3 :=
  golay23_perfect (flip s)

/-- **Re-signing**: a word of 8 signs is a word with at most one flip, the signs of an `m = 1` amplituhedron cell with `k ≤ 1`, times a re-signing
whose flips form a Hamming word. -/
theorem resign_eight (s : Fin 8 → ZMod 2) : ∃ ε s₀, s = s₀ + ε ∧ flip ε ∈ rowCode ham7Gen ∧ wt (flip s₀) ≤ 1 := by
  obtain ⟨c, ⟨hc, hw⟩, -⟩ := eight_signs s
  refine ⟨integ c, s + integ c, ?_, by rwa [flip_integ], by rwa [flip_add, flip_integ]⟩
  rw [add_assoc, vec_add_self, add_zero]

/-- **Re-signing at 24 signs**, by a Golay word, onto a word with at most three flips. -/
theorem resign_twentyfour (s : Fin 24 → ZMod 2) :
    ∃ ε s₀, s = s₀ + ε ∧ flip ε ∈ rowCode golay23Gen ∧ wt (flip s₀) ≤ 3 := by
  obtain ⟨c, ⟨hc, hw⟩, -⟩ := twentyfour_signs s
  refine ⟨integ c, s + integ c, ?_, by rwa [flip_integ], by rwa [flip_add, flip_integ]⟩
  rw [add_assoc, vec_add_self, add_zero]

open RH.PositiveGeometry RH.ArkaniHamedJoin

/-- **The flip word of a point of the `m = 2` amplituhedron has weight `k`**, wherever no bracket of its sequence is zero. -/
theorem amplituhedron_word_two {k K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 2)) (Fin (k + 2)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (K + 2)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ K, bracketTwo (C * Z) (Z 0) (rowN Z (j + 1)) ≠ 0) :
    wt (flip (sgnW (fun j => bracketTwo (C * Z) (Z 0) (rowN Z (j + 1))) K)) = k := by
  rw [← nflips_eq_wt _ _ hnz]
  exact flips_two hk hZ hC hr hnz

/-- **The same at `m = 4`**, for the sequence `⟨Y 0 1 2 j⟩`. -/
theorem amplituhedron_word_four {k K : ℕ} (hk : k ≤ K) {Z : Matrix (Fin (K + 4)) (Fin (k + 4)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (K + 4)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ K, bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3)) ≠ 0) :
    wt (flip (sgnW (fun j => bracketFour (C * Z) (rowN Z 0) (rowN Z 1) (rowN Z 2) (rowN Z (j + 3))) K)) = k := by
  rw [← nflips_eq_wt _ _ hnz]
  exact flips_four hk hZ hC hr hnz

/-- **The amplituhedron reads the Hamming coset leaders.** Nine particles at `m = 2` give 8 brackets `⟨Y 0 j⟩`; for `k ≤ 1` the only Hamming word
within one flip of the point's flip word is `0`. -/
theorem amplituhedron_leader_nine {k : ℕ} (hk1 : k ≤ 1) {Z : Matrix (Fin (7 + 2)) (Fin (k + 2)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (7 + 2)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ 7, bracketTwo (C * Z) (Z 0) (rowN Z (j + 1)) ≠ 0) {c : Fin 7 → ZMod 2} (hc : c ∈ rowCode ham7Gen)
    (hw : wt (flip (sgnW (fun j => bracketTwo (C * Z) (Z 0) (rowN Z (j + 1))) 7) + c) ≤ 1) : c = 0 := by
  have hk := amplituhedron_word_two (by omega) hZ hC hr hnz
  obtain ⟨c₀, -, huniq⟩ := ham7_perfect (flip (sgnW (fun j => bracketTwo (C * Z) (Z 0) (rowN Z (j + 1))) 7))
  have h0 := huniq 0 ⟨(rowCode ham7Gen).zero_mem, by rw [add_zero, hk]; exact hk1⟩
  rw [huniq c ⟨hc, hw⟩, h0]

/-- **The amplituhedron reads the Golay coset leaders.** Twenty-five particles at `m = 2` give 24 brackets; for `k ≤ 3` the only Golay word within three
flips of the point's flip word is `0`. -/
theorem amplituhedron_leader_twentyfive {k : ℕ} (hk3 : k ≤ 3) {Z : Matrix (Fin (23 + 2)) (Fin (k + 2)) ℝ} (hZ : PosData Z)
    {C : Matrix (Fin k) (Fin (23 + 2)) ℝ} (hC : TNN C) (hr : FullRank C)
    (hnz : ∀ j ≤ 23, bracketTwo (C * Z) (Z 0) (rowN Z (j + 1)) ≠ 0) {c : Fin 23 → ZMod 2} (hc : c ∈ rowCode golay23Gen)
    (hw : wt (flip (sgnW (fun j => bracketTwo (C * Z) (Z 0) (rowN Z (j + 1))) 23) + c) ≤ 3) : c = 0 := by
  have hk := amplituhedron_word_two (by omega) hZ hC hr hnz
  obtain ⟨c₀, -, huniq⟩ := golay23_perfect (flip (sgnW (fun j => bracketTwo (C * Z) (Z 0) (rowN Z (j + 1))) 23))
  have h0 := huniq 0 ⟨(rowCode golay23Gen).zero_mem, by rw [add_zero, hk]; exact hk3⟩
  rw [huniq c ⟨hc, hw⟩, h0]

end RH.AmplituhedronCodes

end
