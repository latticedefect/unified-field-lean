import Vendor.Whole.Jan01.TwinParity.Defs

/-!
# The twin level at odd and even `m`

For odd `m ≥ 3`, `8 ∣ m² − 1`, so `μ(m² − 1) = 0`; `m = 0, 1` give `μ(0) = 0`. For `m = 2k`, `m² − 1 = (2k − 1)(2k + 1)` with
coprime odd factors, so `μ(m² − 1) = μ(2k − 1) μ(2k + 1)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinParity

open Finset

/-- At an odd `m`, `4 ∣ m² − 1` (for `m = 1` the level is `0`), so the level is not squarefree and `μ(m² − 1) = 0`. -/
theorem moebius_odd_level {m : ℕ} (hm : Odd m) : ArithmeticFunction.moebius (m ^ 2 - 1) = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  obtain ⟨j, rfl⟩ := hm
  have h4 : (2 * j + 1) ^ 2 - 1 = (2 * 2) * (j ^ 2 + j) := by
    rw [show (2 * j + 1) ^ 2 = (2 * 2) * (j ^ 2 + j) + 1 by ring, Nat.add_sub_cancel]
  rw [h4]
  intro hsq
  have := hsq 2 (Dvd.intro _ rfl)
  exact absurd (Nat.isUnit_iff.1 this) (by norm_num)

/-- At an even middle `2k`, `k ≥ 1`: `μ((2k)² − 1) = μ(2k − 1) μ(2k + 1)` (`RH.TwinPrime.twin_parity_level` at `n = 2k − 1`). -/
theorem moebius_even_level {k : ℕ} (hk : 1 ≤ k) :
    ArithmeticFunction.moebius ((2 * k) ^ 2 - 1) =
      ArithmeticFunction.moebius (2 * k - 1) * ArithmeticFunction.moebius (2 * k + 1) := by
  have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  have h := RH.TwinPrime.twin_parity_level hodd
  rw [show 2 * k - 1 + 2 = 2 * k + 1 by omega, show 2 * k - 1 + 1 = 2 * k by omega] at h
  exact h.symm

/-- One more middle: `T (K + 1) = T K + μ(2(K + 1) − 1) μ(2(K + 1) + 1)`. -/
theorem T_succ (K : ℕ) :
    T (K + 1) = T K + (ArithmeticFunction.moebius (2 * (K + 1) - 1) : ℝ) *
      (ArithmeticFunction.moebius (2 * (K + 1) + 1) : ℝ) := by
  unfold T
  rw [Finset.sum_Icc_succ_top (by omega)]

/-- **The sum over the twin levels is the sum over even middles.** -/
theorem sum_twin_level (x : ℕ) :
    ∑ m ∈ range x, (ArithmeticFunction.moebius (m ^ 2 - 1) : ℝ) = T ((x - 1) / 2) := by
  induction x with
  | zero => simp [T]
  | succ x ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
    rcases Nat.even_or_odd x with ⟨k, hk⟩ | hodd
    · rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        simp at hk
        subst hk
        simp
      · have hx : x = 2 * k := by omega
        subst hx
        obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
        rw [show (2 * (K + 1) - 1) / 2 = K by omega, show 2 * (K + 1) / 2 = K + 1 by omega, T_succ,
          moebius_even_level (by omega)]
        push_cast
        ring
    · rw [moebius_odd_level hodd]
      obtain ⟨j, rfl⟩ := hodd
      rw [show (2 * j + 1 - 1) / 2 = (2 * j + 1) / 2 by omega]
      simp

#print axioms moebius_odd_level
#print axioms moebius_even_level
#print axioms T_succ
#print axioms sum_twin_level

end RH.TwinParity
