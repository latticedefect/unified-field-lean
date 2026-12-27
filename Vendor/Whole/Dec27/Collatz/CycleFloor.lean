import Vendor.Whole.Dec27.Collatz.CycleBrandt
import Vendor.Whole.Dec27.Collatz.LogFormAbc

/-!
# The floor of a cycle's gap from integrality, on every floor of the icosian tower

Tom, 2026-12-27: "now get the floor for the gap from the icosians".

**The tree's floor.** On the icosian tower over `ℚ(√5)` (`RH.IcosianTower.towerRung`, the rung `dk λ 2 (2·5ⁿ)` at the inert prime
above 2) the light at 2, `λ = 3` with roots `2` and `1`, is carried to `2^{2·5ⁿ} + 1` (`tower_light`), and the patterns stay inside
`2·2^{5ⁿ}` (`RH.IcosianTower.towerRung_sq_le`); the gap `(2^{5ⁿ} − 1)²` is at least 1 because `2^{5ⁿ}` is an integer at least 2.
What holds it up is integrality.

**The cycle's floor.** The same integrality for a cycle: `2^K − 3^m` is a nonzero integer, so `|2^K − 3^m| ≥ 1`
(`two_pow_ne_three_pow`), and the gap of the cycle, light's class `2^K/3^m` against the circle, is at least `3^{−m}`
(`gap_floor`). In the linear form, `|K log 2 − m log 3| ≥ 1/max(2^K, 3^m)` for all `K, m ≥ 1` (`logForm_floor`, from
`RH.Collatz.gap_le_logForm`). Carried up the tower, floor `n` raises the roots to the degree `d = 2·5ⁿ`: the class becomes
`e^{dΛ}` and its gap is at least `3^{−dm}` (`tower_gap_floor`).

**What this floor is.** Liouville's: a nonzero integer is at least 1. It loses `2^{−K}`, against `e^{−δK}` for every `δ > 0` from the
tree's abc (`RH.Collatz.logForm_abc`), and against a power of `K` for Baker's bound. Integrality in `ℚ(√5)` does not improve it: the
floor of the tower is the same `1` on every floor.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Real RH.IcosianTower

/-! ## 1. The light on the icosian tower -/

/-- **The light at 2 carried up the tower**: `towerRung 3 n = 2^{2·5ⁿ} + 1`, the roots `2` and `1` raised to the degree. -/
theorem tower_light (n : ℕ) : towerRung 3 n = 2 ^ (2 * 5 ^ n) + 1 := by
  unfold towerRung
  have h := pw_eq_dk (2 : ℝ) 1 (2 * 5 ^ n)
  norm_num at h
  rw [← h]
  simp [pw]

/-! ## 2. Integrality -/

/-- **A power of 2 and a power of 3 differ** unless both are 1. -/
theorem two_pow_ne_three_pow {K m : ℕ} (h : 0 < K ∨ 0 < m) : 2 ^ K ≠ 3 ^ m := by
  intro e
  rcases h with hK | hm
  · have h2 : 2 ∣ 3 ^ m := e ▸ dvd_pow_self 2 hK.ne'
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    omega
  · have h3 : 3 ∣ 2 ^ K := e.symm ▸ dvd_pow_self 3 hm.ne'
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    omega

/-- **The floor of the gap**: if `3^m < 2^K`, light's class `2^K/3^m` is at least `1 + 3^{−m}`. -/
theorem gap_floor {K m : ℕ} (hlt : 3 ^ m < 2 ^ K) : (1 : ℝ) / 3 ^ m ≤ exp (logForm K m) - 1 := by
  rw [exp_logForm]
  have h1 : (3 : ℝ) ^ m + 1 ≤ 2 ^ K := by exact_mod_cast hlt
  have h3 : (0 : ℝ) < 3 ^ m := by positivity
  rw [div_le_iff₀ h3, sub_mul, div_mul_cancel₀ _ h3.ne']
  linarith

/-- **The floor of the linear form**: for `K, m ≥ 1`, `|K log 2 − m log 3| ≥ 1/max(2^K, 3^m)`. -/
theorem logForm_floor {K m : ℕ} (hK : 0 < K) :
    1 / max ((2 : ℝ) ^ K) ((3 : ℝ) ^ m) ≤ |logForm K m| := by
  have hne := two_pow_ne_three_pow (K := K) (m := m) (Or.inl hK)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- 2^K < 3^m
    have hmax : max ((2 : ℝ) ^ K) ((3 : ℝ) ^ m) = 3 ^ m := max_eq_right (by exact_mod_cast hlt.le)
    have h1 : (2 : ℝ) ^ K + 1 ≤ 3 ^ m := by exact_mod_cast hlt
    have hg := gap_le_neg_logForm K m
    rw [hmax, div_le_iff₀ (by positivity)]
    have : -logForm K m ≤ |logForm K m| := neg_le_abs _
    nlinarith [pow_pos (show (0 : ℝ) < 3 by norm_num) m]
  · -- 3^m < 2^K
    have hmax : max ((2 : ℝ) ^ K) ((3 : ℝ) ^ m) = 2 ^ K := max_eq_left (by exact_mod_cast hgt.le)
    have h1 : (3 : ℝ) ^ m + 1 ≤ 2 ^ K := by exact_mod_cast hgt
    have hg := gap_le_logForm K m
    rw [hmax, div_le_iff₀ (by positivity)]
    have : logForm K m ≤ |logForm K m| := le_abs_self _
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) K]

/-! ## 3. On every floor of the tower -/

/-- The linear form scales with the degree: `Λ(dK, dm) = d Λ(K, m)`. -/
theorem logForm_mul (d K m : ℕ) : logForm (d * K) (d * m) = d * logForm K m := by
  unfold logForm
  push_cast
  ring

/-- **The floor on floor `n` of the icosian tower.** With `d = 2·5ⁿ`, the cycle's class carried up is `e^{dΛ}`, and if `3^m < 2^K`
its gap is at least `3^{−dm}`. -/
theorem tower_gap_floor {K m : ℕ} (hlt : 3 ^ m < 2 ^ K) (n : ℕ) :
    (1 : ℝ) / 3 ^ (2 * 5 ^ n * m) ≤ exp ((2 * 5 ^ n : ℕ) * logForm K m) - 1 := by
  have hd : 0 < 2 * 5 ^ n := by positivity
  have hlt' : 3 ^ (2 * 5 ^ n * m) < 2 ^ (2 * 5 ^ n * K) := by
    have e1 : (3 : ℕ) ^ (2 * 5 ^ n * m) = (3 ^ m) ^ (2 * 5 ^ n) := by rw [← pow_mul, mul_comm]
    have e2 : (2 : ℕ) ^ (2 * 5 ^ n * K) = (2 ^ K) ^ (2 * 5 ^ n) := by rw [← pow_mul, mul_comm]
    rw [e1, e2]
    exact Nat.pow_lt_pow_left hlt hd.ne'
  have h := gap_floor hlt'
  rw [logForm_mul] at h
  exact h

end RH.Collatz
