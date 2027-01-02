import Vendor.Whole.Jan01.TwinSquarefree.Count
import Vendor.Whole.Dec30.FreyChain.Chain

/-!
# The twin Frey chain holds for at least half of the odd numbers

Tom, 2027-01-01: "yes do it we've come a long way here". `Count.lean`'s count of odd `n` with `n(n + 2)` squarefree, joined to the twin
Frey chain (`Dec30/FreyChain`, on the twin Frey curve `E_n : y² = x(x − n)(x + 2)`):

* **`twin_nodes_count`** (no hypothesis): for at least `X/4 − 3/4 − 2√(X + 2)` odd `n ≤ X` the twin parity `μ(n) μ(n + 2)` is the
  product of the local signs of `E_n` at its odd nodes (`RH.FreyChain.twin_parity_nodes`), and is `±1`.
* **`twin_nodes_infinite`**: so for infinitely many odd `n`.
* **`twin_rank_infinite`**: with the chain's classical local root numbers (`TwinFreySign`), for infinitely many `k` the twin parity at
  `n = 2k + 1` is `−(−2/n)` times the parity of the rank of `E_n(ℚ)` (`twin_parity_rank`), and is `±1`.

So the chain's identity is not about a thin set: it holds at at least half of the odd numbers, where the twin parity does not vanish.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinSquarefree

open RH.FreyChain

theorem moebius_pm_one {n : ℕ} (hs : Squarefree (n * (n + 2))) :
    (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) = 1 ∨
      (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) = -1 := by
  have h1 := Squarefree.of_mul_left hs
  have h2 := Squarefree.of_mul_right hs
  rw [ArithmeticFunction.moebius_apply_of_squarefree h1, ArithmeticFunction.moebius_apply_of_squarefree h2, ← pow_add]
  rcases neg_one_pow_eq_or ℤ (ArithmeticFunction.cardFactors n + ArithmeticFunction.cardFactors (n + 2)) with h | h <;>
    simp [h]

/-- **At least `X/4 − 3/4 − 2√(X + 2)` odd `n ≤ X` have twin parity equal to the Frey curve's node signs, and `±1`.** -/
theorem twin_nodes_count (X : ℕ) :
    (X : ℝ) / 4 - 3 / 4 - 2 * Real.sqrt (X + 2) ≤
      ((Finset.range (X + 1)).filter (fun n => Odd n ∧
        (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) = nodeSigns n ∧
        (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) ≠ 0)).card := by
  have hsub : good X ⊆ (Finset.range (X + 1)).filter (fun n => Odd n ∧
        (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) = nodeSigns n ∧
        (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) ≠ 0) := by
    intro n hn
    simp only [good, Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, hn.2.1, twin_parity_nodes hn.2.1 hn.2.2, ?_⟩
    rcases moebius_pm_one hn.2.2 with h | h <;> rw [h] <;> norm_num
  exact (twin_squarefree_count X).trans (by exact_mod_cast Finset.card_le_card hsub)

theorem twin_nodes_infinite : Set.Infinite {n : ℕ | Odd n ∧
    (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) = nodeSigns n ∧
    (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) ≠ 0} := by
  refine twin_squarefree_infinite.mono fun n hn => ⟨hn.1, twin_parity_nodes hn.1 hn.2, ?_⟩
  rcases moebius_pm_one hn.2 with h | h <;> rw [h] <;> norm_num

/-- **On the classical local root numbers, the twin parity is `−(−2/n)` times the parity of the rank of `E_n(ℚ)`, and `±1`, for
infinitely many `n = 2k + 1`.** -/
theorem twin_rank_infinite (h : TwinFreySign) : Set.Infinite {k : ℕ |
    (ArithmeticFunction.moebius (tw k) : ℤ) * ArithmeticFunction.moebius (tw k + 2) =
      -(ZMod.χ₈' (tw k : ZMod 8)) * (-1) ^ Module.finrank ℤ (twinFrey k).toAffine.Point ∧
    (ArithmeticFunction.moebius (tw k) : ℤ) * ArithmeticFunction.moebius (tw k + 2) ≠ 0} := by
  have himg : tw '' {k : ℕ | Squarefree (tw k * (tw k + 2))} = {n : ℕ | Odd n ∧ Squarefree (n * (n + 2))} := by
    ext n; constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, rfl⟩, hk⟩
    · rintro ⟨⟨k, rfl⟩, hs⟩; exact ⟨k, hs, rfl⟩
  have hinf : Set.Infinite {k : ℕ | Squarefree (tw k * (tw k + 2))} :=
    Set.Infinite.of_image tw (himg ▸ twin_squarefree_infinite)
  refine hinf.mono fun k hk => ⟨twin_parity_rank h k hk, ?_⟩
  rcases moebius_pm_one hk with e | e <;> rw [e] <;> norm_num

end RH.TwinSquarefree

#print axioms RH.TwinSquarefree.twin_nodes_count
#print axioms RH.TwinSquarefree.twin_nodes_infinite
#print axioms RH.TwinSquarefree.twin_rank_infinite
