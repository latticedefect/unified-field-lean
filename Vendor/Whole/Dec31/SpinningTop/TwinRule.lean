import Vendor.Whole.Dec31.SpinningTop.RootTwoAdd
import Vendor.Whole.Dec31.SpinningTop.TwinEpochs

/-!
# The twin prime parity input on the epochs, with no table at `2`

Tom, 2026-12-31: "Twin primes" (restate `TwinParityZ` on the epochs with every local sign in Lean).

`TwinEpochs.lean` put the parity input of the twin prime problem, `(1/x) Σ_{m < x} μ(m² − 1) → 0` (`RH.TwinPrime.TwinParityZ`, two-point Chowla), on the epochs `u = n/2` of the closed universe. There the rank sign carried the factor
`−χ₄(n) w₂E(n, 2)`, PARI's table at `2`. At `Q = 2` the epoch is additive at `2` with `v₂(Q) = 1`, and the rule of `RootTwoAdd.lean` gives `w₂ = χ(n)`: **the factor is `−χ₄(n)² = −1`**.

* **`w₂E_at_two`**: for `n` odd, `w₂E(n, 2) = χ₄(n)`.
* **`epochRankSign_eq`**: so `epochRankSign m = −(−1)^rank` of the epoch at `u = (m − 1)/2` when `m` is even, positive and `m² − 1` squarefree, and `0` otherwise.
* **`moebius_eq_rank`**: with `EpochRootSign`, `μ(m² − 1) = −(−1)^rank E_{(m−1)/2}` for those `m`: the Möbius function of `m² − 1` is minus the rank parity of one epoch.
* **`twinParityZ_iff_rank_parity`**: `TwinParityZ` holds exactly when `(1/x) Σ_{m < x, m even, m² − 1 squarefree} (−1)^rank E_{(m−1)/2} → 0`: the epochs at `u = n/2` have even rank as often as odd.
* **`twin_twist_chi`**: with both named statements, the rank parities of the twin Frey curve `y² = x(x − n)(x + 2)` and of the epoch at `n/2` multiply to `χ₈′(n)`: the sign of the twist by `−2`, nothing else.

**What it teaches.** Once the factor at `2` is read off its rule, the sign read off `n mod 32` in `TwinEpochs.lean` is gone. The twin prime parity input is, word for word, that near the bang of the closed universe the epochs `u = n/2` have even and odd rank
equally often.

**Not here.** `TwinParityZ` itself, which stays open; it is two-point Chowla (Tao's 2016 theorem is the logarithmic average). `EpochRootSign` stays named (Deligne's factorisation, Rohrlich's and Rizzo's local values).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open Filter Topology

theorem twoClass_two : twoClass 2 = 4 := by
  have := twoClass_of (v := 1) (n := 1) (by norm_num)
  simpa using this

/-- **At `Q = 2` the table is `χ₄`.** -/
theorem w₂E_at_two {n : ℤ} (hn : Odd n) : w₂E n 2 = chi4 n := by
  obtain ⟨a, ha32, han, ha⟩ := mod32 (P := n)
  have hao : a % 2 = 1 := by obtain ⟨k, hk⟩ := hn; omega
  rw [w₂E_tab, han, show ((2 : ℤ) % 32).toNat = 2 from rfl, twoClass_two]
  have := tabC1 a ha32 1 (by norm_num) hao (by norm_num)
  simp only [Nat.mul_one, Nat.one_mod, Nat.reduceMod, Nat.reduceSub, Nat.reduceDiv, add_zero] at this
  rw [this]
  exact (chi4_eq (z := n) (m := a) (by omega)).symm

theorem chi4_nat {n : ℕ} (hn : Odd n) : (ZMod.χ₄ (n : ZMod 4) : ℤ) = chi4 (n : ℤ) := by
  unfold chi4
  rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hn) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, if_pos (by omega)]
  · rw [ZMod.χ₄_nat_three_mod_four h, if_neg (by omega)]

theorem chi4_sq' {n : ℤ} : chi4 n * chi4 n = 1 := by unfold chi4; split_ifs <;> norm_num

/-- **The epoch's rank sign at `u = n/2` is minus its rank parity.** -/
theorem epochRankSign_eq (m : ℕ) :
    epochRankSign m = if Even m ∧ 0 < m ∧ Squarefree (m ^ 2 - 1) then
      -(-1) ^ Module.finrank ℤ (epochCurve ((((m - 1 : ℕ) : ℤ) : ℚ) / ((2 : ℤ) : ℚ))).toAffine.Point else 0 := by
  unfold epochRankSign
  split_ifs with hc
  · obtain ⟨⟨j, hj⟩, hm, -⟩ := hc
    have hodd : Odd (m - 1) := ⟨j - 1, by omega⟩
    rw [w₂E_at_two (by exact_mod_cast hodd), chi4_nat hodd]
    have := chi4_sq' (n := ((m - 1 : ℕ) : ℤ))
    linear_combination (-(-1 : ℤ) ^ Module.finrank ℤ (epochCurve ((((m - 1 : ℕ) : ℤ) : ℚ) / ((2 : ℤ) : ℚ))).toAffine.Point) * this
  · rfl

/-- **`μ(m² − 1)` is minus the rank parity of the epoch at `u = (m − 1)/2`.** -/
theorem moebius_eq_rank (hE : EpochRootSign) {m : ℕ} (hm : Even m) (hm0 : 0 < m) (hsq : Squarefree (m ^ 2 - 1)) :
    (ArithmeticFunction.moebius (m ^ 2 - 1) : ℤ) = -(-1) ^ Module.finrank ℤ (epochCurve ((((m - 1 : ℕ) : ℤ) : ℚ) / ((2 : ℤ) : ℚ))).toAffine.Point := by
  rw [moebius_eq_epochRankSign hE, epochRankSign_eq, if_pos ⟨hm, hm0, hsq⟩]

/-- **The twin prime parity input is that the epochs at `u = n/2` have even rank as often as odd.** -/
theorem twinParityZ_iff_rank_parity (hE : EpochRootSign) :
    RH.TwinPrime.TwinParityZ ↔ Tendsto (fun x : ℕ => (∑ m ∈ Finset.range x,
      ((if Even m ∧ 0 < m ∧ Squarefree (m ^ 2 - 1) then
        (-1 : ℤ) ^ Module.finrank ℤ (epochCurve ((((m - 1 : ℕ) : ℤ) : ℚ) / ((2 : ℤ) : ℚ))).toAffine.Point else 0 : ℤ) : ℝ)) / x) atTop (𝓝 0) := by
  rw [twinParityZ_iff_epochs hE]
  have e : ∀ m : ℕ, ((epochRankSign m : ℤ) : ℝ) = -(((if Even m ∧ 0 < m ∧ Squarefree (m ^ 2 - 1) then
      (-1 : ℤ) ^ Module.finrank ℤ (epochCurve ((((m - 1 : ℕ) : ℤ) : ℚ) / ((2 : ℤ) : ℚ))).toAffine.Point else 0 : ℤ) : ℝ)) := fun m => by
    rw [epochRankSign_eq]; split_ifs <;> push_cast <;> ring
  simp only [e, Finset.sum_neg_distrib, neg_div]
  constructor
  · intro h; simpa using h.neg
  · intro h; simpa using h.neg

/-- **The twin Frey curve and its twist by `−2` differ in rank parity exactly by `χ₈′(n)`.** -/
theorem twin_twist_chi (hE : EpochRootSign) (hT : RH.FreyChain.TwinFreySign) (k : ℕ)
    (hs : Squarefree (RH.FreyChain.tw k * (RH.FreyChain.tw k + 2))) :
    (-1 : ℤ) ^ Module.finrank ℤ (RH.FreyChain.twinFrey k).toAffine.Point *
        (-1) ^ Module.finrank ℤ (epochCurve (((RH.FreyChain.tw k : ℤ) : ℚ) / ((2 : ℤ) : ℚ))).toAffine.Point =
      ZMod.χ₈' (RH.FreyChain.tw k : ZMod 8) := by
  have hodd : Odd (RH.FreyChain.tw k) := ⟨k, rfl⟩
  rw [twin_twist_parity hE hT k hs, w₂E_at_two (by exact_mod_cast hodd), chi4_nat hodd]
  have := chi4_sq' (n := ((RH.FreyChain.tw k : ℕ) : ℤ))
  linear_combination (ZMod.χ₈' (RH.FreyChain.tw k : ZMod 8) : ℤ) * this

end RH.SpinningTop
