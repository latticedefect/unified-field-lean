import Vendor.Whole.Dec27.Collatz.Words
import Vendor.Whole.Dec14.CodeLadder.CodeLadder

/-!
# The Collatz words are the full binary code, and the adding rule is its weight enumerator

Tom, 2026-12-27: "and we have the codes … for all this which would help.. great you found it words".

**What was there.** The tree's weight enumerator of a binary code with generator matrix `gen`,
`W(x, y) = Σ_v ∏_i (x if (v gen)_i = 0 else y)` (`RH.CodeLadder.wEnum`, `Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean`), the
weight `wt` (`RH.CodeLadder.wt`), and the enumerators of the Hamming and Golay codes it glues `E₈` and the Leech lattice with
(`RH.CodeLadder.ham3_wcount`, `RH.LeechLattice.golayLeech_wcount`); Duursma's zeta of a code and its Riemann hypothesis
(`RH.TurokCmHartnollMp.hamming_rh`, `golay_rh`). From `Words`: Terras's bijection (`terras`) and the adding rule
(`sum_pow_odd`).

* `codeword k n`: the word of the first `k` steps of `n` as a vector of `F₂^k`, `1` at an odd step. **`wt_codeword`**: its
  weight is the number of odd steps. **`codeword_bijective`**: the residues mod `2^k` fill the whole code `F₂^k`, each word
  once (Terras).
* **`wEnum_full`**: the weight enumerator of the full code `F₂^k` (generator the identity) is `(x + y)^k`.
* **`sum_words_wEnum`**: `Σ_{r < 2^k} x^{k − m_k(r)} y^{m_k(r)} = W_{F₂^k}(x, y)`: the Collatz count of residues by their
  odd steps is the weight enumerator of the full code. At `(x, y) = (1/2, 3/2)` it is the sum of the multipliers `3^m/2^k`,
  `2^k` (`multiplier_sum`): they average to one.

**What the codes add, and what not.** The words of the residues are all of `F₂^k`, so the enumerator is that of the
trivial code, with minimum distance 1; Duursma's zeta needs `d = d⊥`, which the full code does not have, so its Riemann
hypothesis says nothing here. What the join gives is the language: the bad residues are the codewords of weight at least
`k log 2/log 3`, and `card_bad_le` is a bound on a tail of the weight distribution of `F₂^k`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset

/-- The letter map `Bool → ZMod 2`, `true ↦ 1`. -/
def boolZ (b : Bool) : ZMod 2 := if b = true then 1 else 0

/-- The word of the first `k` steps of `n` as a vector of `F₂^k`. -/
def codeword (k n : ℕ) : Fin k → ZMod 2 := fun i => boolZ (word k n i)

theorem boolZ_bijective : Function.Bijective boolZ := by
  refine ⟨fun a b h => ?_, fun z => ?_⟩
  · cases a <;> cases b <;> first | rfl | exact absurd h (by simp [boolZ])
  · fin_cases z
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

theorem boolZ_ne_zero (b : Bool) : boolZ b ≠ 0 ↔ b = true := by
  cases b <;> simp [boolZ]

/-- **The weight of the codeword is the number of odd steps.** -/
theorem wt_codeword (k n : ℕ) : RH.CodeLadder.wt (codeword k n) = (oddSteps n k).card := by
  rw [card_oddSteps_eq, RH.CodeLadder.wt]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact boolZ_ne_zero (word k n i)

/-- **The residues mod `2^k` fill the full code `F₂^k`, each word once.** -/
theorem codeword_bijective (k : ℕ) : Function.Bijective (fun r : Fin (2 ^ k) => codeword k r) := by
  have h : (fun r : Fin (2 ^ k) => codeword k r) =
      (Equiv.arrowCongr (Equiv.refl (Fin k)) (Equiv.ofBijective boolZ boolZ_bijective)) ∘
        (fun r : Fin (2 ^ k) => word k r) := by
    funext r; rfl
  rw [h]
  exact (Equiv.bijective _).comp (terras k)

/-- **The weight enumerator of the full code `F₂^k`** is `(x + y)^k`. -/
theorem wEnum_full {R : Type} [CommRing R] (k : ℕ) (x y : R) :
    RH.CodeLadder.wEnum (1 : Matrix (Fin k) (Fin k) (ZMod 2)) x y = (x + y) ^ k := by
  rw [RH.CodeLadder.wEnum]
  simp only [RH.CodeLadder.prod_ite_wt]
  simp only [Matrix.vecMul_one]
  have e : ∀ w : Fin k → Bool, (univ.filter fun i => w i = true).card = RH.CodeLadder.wt (fun i => boolZ (w i)) := by
    intro w
    rw [RH.CodeLadder.wt]
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]; exact (boolZ_ne_zero (w i)).symm
  have hb := (Equiv.arrowCongr (Equiv.refl (Fin k)) (Equiv.ofBijective boolZ boolZ_bijective)).bijective
  have h2 := hb.sum_comp (fun v : Fin k → ZMod 2 => x ^ (k - RH.CodeLadder.wt v) * y ^ RH.CodeLadder.wt v)
  have h3 : ∀ w : Fin k → Bool, x ^ (k - (univ.filter fun i => w i = true).card) * y ^ (univ.filter fun i => w i = true).card
      = x ^ (k - RH.CodeLadder.wt (fun i => boolZ (w i))) * y ^ RH.CodeLadder.wt (fun i => boolZ (w i)) := by
    intro w; rw [e]
  have h4 : ∑ w : Fin k → Bool, x ^ (k - (univ.filter fun i => w i = true).card) * y ^ (univ.filter fun i => w i = true).card
      = (x + y) ^ k := by
    have := Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => if b = true then y else x)
    rw [prod_const, card_univ, Fintype.card_fin, Fintype.sum_bool] at this
    simp only [if_true, Bool.false_eq_true, if_false] at this
    rw [add_comm x y, this]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [prod_ite, prod_const, prod_const, mul_comm]
    congr 2
    have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k))) (fun i => w i = true)
    rw [card_univ, Fintype.card_fin] at hc
    simp only [Bool.not_eq_true] at hc ⊢
    omega
  simp_rw [h3] at h4
  rw [← h4]
  convert h2.symm using 3 <;> rfl

/-- **The Collatz count is the weight enumerator of the full code**: `Σ_{r < 2^k} x^{k − m_k(r)} y^{m_k(r)} = W_{F₂^k}(x, y)`. -/
theorem sum_words_wEnum {R : Type} [CommRing R] (k : ℕ) (x y : R) :
    ∑ r ∈ range (2 ^ k), x ^ (k - (oddSteps r k).card) * y ^ (oddSteps r k).card =
      RH.CodeLadder.wEnum (1 : Matrix (Fin k) (Fin k) (ZMod 2)) x y := by
  rw [RH.CodeLadder.wEnum]
  simp only [RH.CodeLadder.prod_ite_wt]
  simp only [Matrix.vecMul_one]
  rw [← Fin.sum_univ_eq_sum_range (fun r => x ^ (k - (oddSteps r k).card) * y ^ (oddSteps r k).card)]
  simp_rw [← wt_codeword]
  convert (codeword_bijective k).sum_comp (fun v : Fin k → ZMod 2 => x ^ (k - RH.CodeLadder.wt v) * y ^ RH.CodeLadder.wt v)
    using 3

/-- At `(1/2, 3/2)`: the multipliers `3^m/2^k` of the residues mod `2^k` add up to `2^k`. -/
theorem multiplier_sum (k : ℕ) :
    ∑ r ∈ range (2 ^ k), (1 / 2 : ℝ) ^ (k - (oddSteps r k).card) * (3 / 2) ^ (oddSteps r k).card = 2 ^ k := by
  rw [sum_words_wEnum, wEnum_full]
  norm_num

end RH.Collatz
