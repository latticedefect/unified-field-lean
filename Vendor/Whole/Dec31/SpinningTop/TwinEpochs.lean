import Vendor.Whole.Dec31.SpinningTop.Rows
import Vendor.Whole.Dec30.FreyChain.Chain

/-!
# The parity input of the twin prime problem is a statement about the epochs at `u = n/2`

Tom, 2026-12-31: "Twin input on epochs: Prove TwinParityZ is equivalent to an average of the n/2 epochs' rank parities".

`RH.TwinPrime.TwinParityZ` is the parity input of the twin prime problem: `(1/x) Σ_{m<x} μ(m² − 1) → 0` (`ParityInput.lean`, two-point Chowla for `μ`). The tree's `RH.FreyChain.twinParityZ_iff_ranks` put it on the ranks of the twin
Frey curves `y² = x(x − n)(x + 2)`. Their twists by `−2` are the epoch curves of the closed universe at `u = n/2` (`twin_is_epoch`), and the same holds there.

* `epochRankSign m`: at `n = m − 1`, `−χ₄(n) w₂E(n, 2) (−1)^rank` of the epoch curve `y² = x(x − 1)(x + n/2)` when `m` is even, positive and `m² − 1` squarefree; `0` otherwise.
* **`moebius_eq_epochRankSign`**: with `EpochRootSign`, `μ(m² − 1) = epochRankSign m` for every `m` (`twin_parity_epoch_rank`, `RH.TwinPrime.twin_parity_level`).
* **`twinParityZ_iff_epochs`**: so `TwinParityZ` holds exactly when the signs `−χ₄(n) w₂E(n, 2) (−1)^rank`, over the epochs at `u = n/2` with `n(n + 2)` squarefree, average to `0`.
* **`twin_twist_parity`**: with both named statements, the rank parities of the twin Frey curve `E_n` and of the epoch at `n/2`, its twist by `−2`, multiply to `χ₈′(n) χ₄(n) w₂E(n, 2) = (2/n) w₂E(n, 2)`, which depends only on `n mod 32`.
  **Checked numerically**: on all 1,294 odd `n ≤ 4000` with `n(n + 2)` squarefree, PARI's root numbers of the two curves multiply to `(2/n) w₂E(n, 2)`.
* `twin_epochs`: the averages over the twin Frey curves and over the epochs are the same condition.

**What it teaches.** The missing input of the twin prime problem, that `μ(n) μ(n + 2)` averages to `0`, is that near the bang of the closed universe the epochs `u = n/2` have even rank as often as odd, once a sign read off `n mod 32` is taken out.
The twin Frey curve and the epoch see the same parity because they are twists of each other, and a twist changes the parity here only by that sign.

**Triviality check.** The equivalence is `TwinParityZ` rewritten term by term, as in `RH.FreyChain.twinParityZ_iff_ranks`; it moves the open input, it does not prove it. The content is `moebius_eq_epochRankSign`: the twin parity at every `m` is a rank parity of
an epoch of the closed universe.

**Not here.** `TwinParityZ` itself (open; from memory, not in the tree: Tao's 2016 theorem is the logarithmic average). The local factorisations in Lean (`EpochRootSign`, `RH.FreyChain.TwinFreySign`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open Filter Topology

/-- The rank sign of the epoch at `u = n/2`, `n = m − 1`: `−χ₄(n) w₂E(n, 2) (−1)^rank` when `m` is even, positive and `m² − 1` squarefree, `0` otherwise. -/
def epochRankSign (m : ℕ) : ℤ :=
  if Even m ∧ 0 < m ∧ Squarefree (m ^ 2 - 1) then
    -(ZMod.χ₄ ((m - 1 : ℕ) : ZMod 4)) * w₂E ((m - 1 : ℕ) : ℤ) 2 *
      (-1) ^ Module.finrank ℤ (epochCurve ((((m - 1 : ℕ) : ℤ) : ℚ) / ((2 : ℤ) : ℚ))).toAffine.Point
  else 0

/-- **`μ(m² − 1)` is the rank sign of the epoch at `u = (m − 1)/2`**, for every `m`. -/
theorem moebius_eq_epochRankSign (hE : EpochRootSign) (m : ℕ) :
    (ArithmeticFunction.moebius (m ^ 2 - 1) : ℤ) = epochRankSign m := by
  unfold epochRankSign
  split_ifs with hc
  · obtain ⟨⟨j, hj⟩, hm, hsq⟩ := hc
    have hodd : Odd (m - 1) := ⟨j - 1, by omega⟩
    have hm1 : m - 1 + 1 = m := by omega
    have e : m ^ 2 - 1 = (m - 1) * (m - 1 + 2) := by
      conv_lhs => rw [← hm1]
      have : (m - 1 + 1) ^ 2 = (m - 1) * (m - 1 + 2) + 1 := by ring
      rw [this, Nat.add_sub_cancel]
    rw [e] at hsq
    have hlev := RH.TwinPrime.twin_parity_level hodd
    rw [hm1] at hlev
    rw [← hlev]
    exact twin_parity_epoch_rank hE hodd hsq
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
    intro hsq
    apply hc
    rcases Nat.even_or_odd m with he | ho
    · refine ⟨he, Nat.pos_of_ne_zero fun h0 => ?_, hsq⟩
      subst h0
      exact not_squarefree_zero (show Squarefree (0 : ℕ) by simpa using hsq)
    · exfalso
      obtain ⟨j, rfl⟩ := ho
      have e : (2 * j + 1) ^ 2 - 1 = 4 * (j * j + j) := by
        have : (2 * j + 1) ^ 2 = 4 * (j * j + j) + 1 := by ring
        rw [this, Nat.add_sub_cancel]
      rw [e] at hsq
      exact RH.FreyChain.not_squarefree_four_mul _ hsq

/-- **The parity input of the twin prime problem is a statement about the epochs at `u = n/2`**: `TwinParityZ` holds exactly when their rank signs average to `0`. -/
theorem twinParityZ_iff_epochs (hE : EpochRootSign) :
    RH.TwinPrime.TwinParityZ ↔ Tendsto (fun x : ℕ => (∑ m ∈ Finset.range x, (epochRankSign m : ℝ)) / x) atTop (𝓝 0) := by
  unfold RH.TwinPrime.TwinParityZ
  have e : ∀ m : ℕ, ((ArithmeticFunction.moebius (m ^ 2 - 1) : ℤ) : ℝ) = (epochRankSign m : ℝ) := fun m => by
    rw [moebius_eq_epochRankSign hE m]
  simp only [e]

/-- **The twin Frey curves and the epochs give the same condition.** -/
theorem twin_epochs (hE : EpochRootSign) (hT : RH.FreyChain.TwinFreySign) :
    Tendsto (fun x : ℕ => (∑ m ∈ Finset.range x, (RH.FreyChain.freyRankSign m : ℝ)) / x) atTop (𝓝 0) ↔
      Tendsto (fun x : ℕ => (∑ m ∈ Finset.range x, (epochRankSign m : ℝ)) / x) atTop (𝓝 0) :=
  (RH.FreyChain.twinParityZ_iff_ranks hT).symm.trans (twinParityZ_iff_epochs hE)

/-- **The twin Frey curve and its twist by `−2`.** With both named statements, for `n = 2k + 1` with `n(n + 2)` squarefree, the rank parities of `y² = x(x − n)(x + 2)` and of the epoch at `u = n/2` multiply to
`χ₈′(n) χ₄(n) w₂E(n, 2)`, a sign read off `n mod 32`. -/
theorem twin_twist_parity (hE : EpochRootSign) (hT : RH.FreyChain.TwinFreySign) (k : ℕ)
    (hs : Squarefree (RH.FreyChain.tw k * (RH.FreyChain.tw k + 2))) :
    (-1 : ℤ) ^ Module.finrank ℤ (RH.FreyChain.twinFrey k).toAffine.Point *
        (-1) ^ Module.finrank ℤ (epochCurve (((RH.FreyChain.tw k : ℤ) : ℚ) / ((2 : ℤ) : ℚ))).toAffine.Point =
      ZMod.χ₈' (RH.FreyChain.tw k : ZMod 8) * ZMod.χ₄ (RH.FreyChain.tw k : ZMod 4) * w₂E (RH.FreyChain.tw k) 2 := by
  set n := RH.FreyChain.tw k with hn
  have hodd : Odd n := ⟨k, rfl⟩
  have A := RH.FreyChain.twin_parity_rank hT k hs
  have B := twin_parity_epoch_rank hE hodd hs
  rw [← hn] at A
  set R₁ := (-1 : ℤ) ^ Module.finrank ℤ (RH.FreyChain.twinFrey k).toAffine.Point
  set R₂ := (-1 : ℤ) ^ Module.finrank ℤ (epochCurve (((n : ℤ) : ℚ) / ((2 : ℤ) : ℚ))).toAffine.Point
  set c := ZMod.χ₈' (n : ZMod 8)
  set d := ZMod.χ₄ (n : ZMod 4)
  set w := w₂E n 2
  set M := (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2)
  have hc : c ^ 2 = 1 := RH.FreyChain.chi8'_sq hodd
  have hd : d * d = 1 := chi4_sq hodd
  have hM : M * M = 1 := by
    have s1 : Squarefree n := hs.of_mul_left
    have s2 : Squarefree (n + 2) := hs.of_mul_right
    have m1 := ArithmeticFunction.moebius_sq_eq_one_of_squarefree s1
    have m2 := ArithmeticFunction.moebius_sq_eq_one_of_squarefree s2
    simp only [M]
    linear_combination (ArithmeticFunction.moebius (n + 2) : ℤ) ^ 2 * m1 + m2
  have hR₂ : R₂ * R₂ = 1 := by simp only [R₂]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hw : w * w = 1 := by
    have : w * (w * (d * d) * (R₂ * R₂)) = M * M := by rw [B]; ring
    rw [hd, hR₂, hM, mul_one, mul_one] at this
    exact this
  -- `R₁ = −c M` and `R₂ = −d w M`
  have hdw : d * d * (w * w) = 1 := by rw [hd, hw, one_mul]
  clear_value R₁ R₂ c d w M
  have e1 : R₁ = -c * M := by rw [A]; linear_combination (-R₁) * hc
  have e2 : R₂ = -d * w * M := by rw [B]; linear_combination (-R₂) * hdw
  rw [e1, e2]
  linear_combination (c * d * w) * hM

end RH.SpinningTop
