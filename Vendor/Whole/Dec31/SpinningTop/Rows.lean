import Vendor.Whole.Dec31.SpinningTop.Epoch

/-!
# The rank parity along a whole row: a product over the bounces, the Chowla pair along an era, and the twin parity at step `2`

Tom, 2026-12-31: "Parity along whole rows: Compose the era rules over a row and study the parity sequence".

A rational epoch `u₀ = P₀/Q₀ > 1` of the closed universe has a finite row (`RH.SpinningTop.row_ends_iff`) that ends at the Schwarzschild epoch `u = 1`, of rank `0`. `bounceZ` is the row on whole numbers, the tree's `bkl`
(`bkl_epoch`), and `rankSign s` is the parity of the rank of the epoch curve `y² = x(x − 1)(x + P/Q)` at `s = (P, Q)`.

* **`row_parity`**: with `EpochRootSign`, the row from `(P₀, Q₀)` reaches `(1, 1)`, and the rank parity of the first epoch is the product over the row's bounces of `bounceFactor`, each read off the three numbers at that bounce
  (`inside_era_parity`, `era_change_parity`). The end at the Schwarzschild epoch fixes the constant.
* **`era_sequence`**: along an era of step `Q`, `n = P − kQ`, the parity is `−w₂E(n, Q) · f(n) · g(n + Q) · C`, with `f(n) = ∏_{p∣n} (−(−1/p))`, `g(m) = (−1)^{#{p ∣ m}}` over odd primes, and `C` fixed for the whole era (`qSign_shift`).
  So the parity sequence of an era is a two-point correlation of the multiplicative functions `f` and `g` at the shift `Q`, along an arithmetic progression, with a weight of period `32` at `2`.
* **`integer_epoch_curve`**, **`integer_parity`**: the integer epochs `u = n` are the Frey curves of `1 + n`, and their parities are `−w₂E(n, 1) f(n) g(n + 1)`: the Chowla pair at the shift `1`.
* **`twin_is_epoch`**, `twinFrey_eq`: the tree's twin Frey curve `y² = x(x − n)(x + 2)` twisted by `−2` is, in units of `2`, the epoch curve at `u = n/2`. **`twin_parity_epoch`**: with no hypothesis, `μ(n) μ(n + 2) = χ₄(n) · epochSign n 2` for odd
  `n` with `n(n + 2)` squarefree. **`twin_parity_epoch_rank`**: with `EpochRootSign`, `μ(n) μ(n + 2) = −χ₄(n) w₂E(n, 2) (−1)^rank`. So the eras of step `2` read the twin parity, the parity input of the twin prime problem
  (`RH.TwinPrime.TwinParityZ`, `RH.FreyChain.twinParityZ_iff_ranks`).

**Computed, not proved** (PARI, 300 random rows, 10,682 epochs): `46%` of the epochs have odd rank; a bounce inside an era changes the parity `46.5%` of the time, a change of era `58.2%`. Along the integer era the mean parity is `0.21, −0.009, −0.011, −0.007`
up to `n = 100, 1000, 5000, 20000`; that it tends to `0` is a two-point Chowla statement for `f(n) g(n + 1)` (from memory, not in the tree: Tao proved the logarithmically averaged two-point case in 2016). The row of `13/8` reads
`+ + + − + +` and its ranks `0, 0, 0, 1, 0, 0`; the Fibonacci epochs `F(k + 1)/F(k)`, each its own era, read `+−+++−+++−+++−++−+−+−++` for `k = 1, …, 23`.

**Not here.** The local factorisation in Lean (`EpochRootSign`); any statement on the averages.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open WeierstrassCurve

/-! ## 1. The two multiplicative functions -/

/-- `f(n) = ∏_{p∣n} (−(−1/p))` over odd primes. -/
def chiSign (n : ℤ) : ℤ := ∏ p ∈ oddPrimes n.natAbs, -jacobiSym (-1) p

/-- `g(n) = (−1)^{#{p ∣ n}}` over odd primes. -/
def omegaSign (n : ℤ) : ℤ := ∏ p ∈ oddPrimes n.natAbs, (-1 : ℤ)

theorem epochSign_eq (P Q : ℤ) : epochSign P Q = chiSign P * omegaSign (P + Q) * ∏ p ∈ oddPrimes Q.natAbs, qSign p P Q := rfl

/-- Along an era the local sign at a prime of `Q` does not change. -/
theorem qSign_shift {p : ℕ} {P Q : ℤ} (k : ℤ) (hd : (p : ℤ) ∣ Q) : qSign p (P - k * Q) Q = qSign p P Q := by
  unfold qSign
  split_ifs
  · rfl
  · congr 1
    refine jacobiSym.mod_left' (Int.ModEq.eq (Int.modEq_iff_dvd.2 ?_))
    rw [show P * qRest p Q - (P - k * Q) * qRest p Q = k * Q * qRest p Q by ring]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd k) _

/-! ## 2. The parity along an era, and the integer epochs -/

/-- **The parity sequence of an era.** Along the era of step `Q` from `P`, at `n = P − kQ > 0`, the rank parity of the epoch curve is `−w₂E(n, Q) · f(n) · g(n + Q) · C`, with `C` the same for the whole era. -/
theorem era_sequence (hE : EpochRootSign) {P Q : ℤ} (hc : IsCoprime P Q) (hQ : 0 < Q) (k : ℤ) (hn : 0 < P - k * Q) :
    (-1 : ℤ) ^ Module.finrank ℤ (epochCurve (((P - k * Q : ℤ) : ℚ) / Q)).toAffine.Point =
      -(w₂E (P - k * Q) Q) * chiSign (P - k * Q) * omegaSign (P - k * Q + Q) * ∏ p ∈ oddPrimes Q.natAbs, qSign p P Q := by
  have hc' : IsCoprime (P - k * Q) Q := by have := hc.add_mul_left_left (-k); rwa [mul_neg, ← sub_eq_add_neg, mul_comm Q k] at this
  rw [epoch_rank_parity hE hc' hQ hn.ne' (by omega), epochSign_eq]
  have e : ∏ p ∈ oddPrimes Q.natAbs, qSign p (P - k * Q) Q = ∏ p ∈ oddPrimes Q.natAbs, qSign p P Q :=
    Finset.prod_congr rfl fun p hp => qSign_shift k (Int.natCast_dvd.2 (mem_oddPrimes.1 hp).2.1)
  rw [e]; ring

/-- **The integer epochs are the Frey curves of `1 + n`.** -/
theorem integer_epoch_curve {K : Type*} [Field K] (n : K) : epochCurve n = freyAB 1 n := by
  ext <;> simp [epochCurve, RH.CMCorners.legendreCurve, freyAB] <;> ring

/-- **The parity of the integer epochs is the Chowla pair at the shift `1`**: `(−1)^rank (y² = x(x − 1)(x + n)) = −w₂E(n, 1) f(n) g(n + 1)`. -/
theorem integer_parity (hE : EpochRootSign) {n : ℤ} (hn : 0 < n) :
    (-1 : ℤ) ^ Module.finrank ℤ (freyAB (1 : ℚ) (n : ℚ)).toAffine.Point = -(w₂E n 1) * chiSign n * omegaSign (n + 1) := by
  have h := epoch_rank_parity hE (isCoprime_one_right) one_pos hn.ne' (by omega)
  rw [show ((n : ℚ) / ((1 : ℤ) : ℚ)) = (n : ℚ) by simp, integer_epoch_curve, epochSign_eq] at h
  rw [h, show oddPrimes (1 : ℤ).natAbs = ∅ by simp [oddPrimes], Finset.prod_empty, mul_one]
  ring

/-- The weight at `2` of the integer era has period `32`. -/
theorem w₂E_period (n : ℤ) : w₂E (n + 32) 1 = w₂E n 1 := by
  have e : (n + 32) % 32 = n % 32 := by omega
  simp [w₂E, e]

/-! ## 3. The twin parity is read along the eras of step `2` -/

/-- **The twin Frey curve twisted by `−2` is the epoch curve at `u = n/2`**, in units of `2`. -/
theorem twin_is_epoch {K : Type*} [Field K] (n : K) (h2 : (2 : K) ≠ 0) :
    (⟨Units.mk0 2 h2, 0, 0, 0⟩ : VariableChange K) • twist (-2) (freyAB n 2) = epochCurve (n / 2) := by
  have e : twist (-2) (freyAB n 2) = freyAB (2 ^ 2) (n * 2) := by
    ext <;> first | rfl | (simp only [twist, freyAB]; ring) | simp [twist, freyAB]
  rw [e]
  exact epoch_model n h2

/-- The tree's twin Frey curve is the Frey curve of `n + 2`. -/
theorem twinFrey_eq (k : ℕ) : RH.FreyChain.twinFrey k = freyAB ((RH.FreyChain.tw k : ℕ) : ℚ) 2 := by
  ext <;> simp [RH.FreyChain.twinFrey, freyAB] <;> ring

theorem oddPrimes_of_odd {m : ℕ} (hm : Odd m) : oddPrimes m = m.primeFactors :=
  Finset.filter_true_of_mem fun p hp h => by
    subst h; exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hp))

theorem omega_moebius {m : ℕ} (hm : Odd m) (hs : Squarefree m) : ∏ p ∈ oddPrimes m, (-1 : ℤ) = ArithmeticFunction.moebius m := by
  rw [oddPrimes_of_odd hm]
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
  rw [ArithmeticFunction.IsMultiplicative.map_prod_of_prime ArithmeticFunction.isMultiplicative_moebius _ fun p hp => Nat.prime_of_mem_primeFactors hp]
  push_cast
  exact Finset.prod_congr rfl fun p hp => by rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]

theorem chi_moebius {m : ℕ} (hm : Odd m) (hs : Squarefree m) :
    ∏ p ∈ oddPrimes m, -jacobiSym (-1) p = ArithmeticFunction.moebius m * ZMod.χ₄ (m : ZMod 4) := by
  have h1 : ∏ p ∈ oddPrimes m, -jacobiSym (-1) p = (∏ p ∈ oddPrimes m, (-1 : ℤ)) * ∏ p ∈ oddPrimes m, ZMod.χ₄ (p : ZMod 4) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hp, -, -, hp2⟩ := mem_oddPrimes.1 hp
    rw [jacobiSym.at_neg_one (hp.odd_of_ne_two hp2)]; ring
  rw [h1, omega_moebius hm hs, oddPrimes_of_odd hm]
  congr 1
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
  rw [Nat.cast_prod, map_prod]

theorem chi4_sq {n : ℕ} (hn : Odd n) : ZMod.χ₄ (n : ZMod 4) * ZMod.χ₄ (n : ZMod 4) = 1 := by
  rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hn) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h]; rfl
  · rw [ZMod.χ₄_nat_three_mod_four h]; rfl

/-- **The twin parity is read by the epoch at `u = n/2`**, with no hypothesis: `μ(n) μ(n + 2) = χ₄(n) · epochSign n 2` for odd `n` with `n(n + 2)` squarefree. -/
theorem twin_parity_epoch {n : ℕ} (hn : Odd n) (hs : Squarefree (n * (n + 2))) :
    (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) = ZMod.χ₄ (n : ZMod 4) * epochSign n 2 := by
  have hn2 : Odd (n + 2) := hn.add_even even_two
  have s1 : Squarefree n := hs.of_mul_left
  have s2 : Squarefree (n + 2) := hs.of_mul_right
  rw [epochSign_eq, show oddPrimes (2 : ℤ).natAbs = ∅ by
      rw [show (2 : ℤ).natAbs = 2 by rfl, oddPrimes, Nat.Prime.primeFactors Nat.prime_two]; rfl, Finset.prod_empty, mul_one]
  have a : chiSign (n : ℤ) = ArithmeticFunction.moebius n * ZMod.χ₄ (n : ZMod 4) := by
    rw [chiSign, Int.natAbs_natCast, chi_moebius hn s1]
  have b : omegaSign ((n : ℤ) + 2) = ArithmeticFunction.moebius (n + 2) := by
    rw [omegaSign, show ((n : ℤ) + 2).natAbs = n + 2 by omega, omega_moebius hn2 s2]
  rw [a, b]
  linear_combination (-(ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2)) * chi4_sq hn

/-- **The twin parity is the rank parity of the epoch at `u = n/2`**, up to `−χ₄(n) w₂E(n, 2)`: with `EpochRootSign`, for odd `n` with `n(n + 2)` squarefree. -/
theorem twin_parity_epoch_rank (hE : EpochRootSign) {n : ℕ} (hn : Odd n) (hs : Squarefree (n * (n + 2))) :
    (ArithmeticFunction.moebius n : ℤ) * ArithmeticFunction.moebius (n + 2) =
      -(ZMod.χ₄ (n : ZMod 4)) * w₂E n 2 * (-1) ^ Module.finrank ℤ (epochCurve (((n : ℤ) : ℚ) / ((2 : ℤ) : ℚ))).toAffine.Point := by
  have hn0 : (n : ℤ) ≠ 0 := by have := hn.pos; omega
  have hc : IsCoprime (n : ℤ) 2 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    obtain ⟨k, rfl⟩ := hn
    push_cast
    rw [Int.gcd_comm, show (2 : ℤ) * k + 1 = 1 + 2 * k by ring, Int.gcd_add_mul_left_right]; rfl
  have h := epoch_rank_parity hE hc two_pos hn0 (by omega)
  have hw : w₂E n 2 * w₂E n 2 = 1 := by
    have h2 : ((-1 : ℤ) ^ Module.finrank ℤ (epochCurve (((n : ℤ) : ℚ) / ((2 : ℤ) : ℚ))).toAffine.Point) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h] at h2
    have hm : w₂E n 2 * (w₂E n 2 * epochSign n 2 ^ 2) = 1 := by linear_combination h2
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hm with e | e <;> rw [e] <;> norm_num
  rw [twin_parity_epoch hn hs]
  rw [h]
  linear_combination (-(ZMod.χ₄ (n : ZMod 4) * epochSign n 2)) * hw

/-! ## 4. The whole row -/

/-- One bounce of the row on whole numbers: `(P, Q) ↦ (P − Q, Q)` inside an era, `(Q, P − Q)` at its end. -/
def bounceZ (s : ℤ × ℤ) : ℤ × ℤ := if 2 * s.2 ≤ s.1 then (s.1 - s.2, s.2) else (s.2, s.1 - s.2)

/-- The parity of the rank of the epoch curve at `s = (P, Q)`. -/
def rankSign (s : ℤ × ℤ) : ℤ := (-1) ^ Module.finrank ℤ (epochCurve ((s.1 : ℚ) / (s.2 : ℚ))).toAffine.Point

/-- The odd part of the change of parity at a bounce inside an era. -/
def insideOdd (P Q : ℤ) : ℤ :=
  (∏ p ∈ oddPrimes P.natAbs, jacobiSym (-1) p) * (∏ p ∈ oddPrimes (P + Q).natAbs, (-1 : ℤ)) * ∏ p ∈ oddPrimes (P - Q).natAbs, -jacobiSym (-1) p

/-- The odd part of the change of parity at the end of an era. -/
def eraOdd (P Q : ℤ) : ℤ :=
  (∏ p ∈ oddPrimes P.natAbs, jacobiSym (-1) p) * (∏ p ∈ oddPrimes (P + Q).natAbs, (-1 : ℤ)) *
    (∏ p ∈ oddPrimes Q.natAbs, -jacobiSym (-1) p * qSign p P Q) * ∏ p ∈ oddPrimes (P - Q).natAbs, qSign p Q (P - Q)

/-- The change of parity at the bounce from `s`, read off the three numbers there. -/
def bounceFactor (s : ℤ × ℤ) : ℤ :=
  if 2 * s.2 ≤ s.1 then w₂E (s.1 - s.2) s.2 * w₂E s.1 s.2 * insideOdd s.1 s.2 else w₂E s.2 (s.1 - s.2) * w₂E s.1 s.2 * eraOdd s.1 s.2

theorem rankSign_sq (s : ℤ × ℤ) : rankSign s * rankSign s = 1 := by
  rw [rankSign, ← pow_add, ← two_mul, pow_mul]; norm_num

theorem rankSign_one : rankSign (1, 1) = 1 := by
  have e : epochCurve (((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ)) = RH.CongruentNumber.cn 1 := by
    rw [show (((1 : ℤ) : ℚ) / ((1 : ℤ) : ℚ)) = 1 by norm_num]; exact RH.PictureJoins.schwarzschild_epoch_eq_cn_one.1
  rw [rankSign, e, RH.CongruentNumber.finrank_cn_one, pow_zero]

/-- **One bounce**: the change of parity at the bounce from `(P, Q)`, `0 < Q < P`, is `bounceFactor`. -/
theorem bounceZ_inside {P Q : ℤ} (h : 2 * Q ≤ P) : bounceZ (P, Q) = (P - Q, Q) := by simp [bounceZ, h]

theorem bounceZ_era {P Q : ℤ} (h : ¬ 2 * Q ≤ P) : bounceZ (P, Q) = (Q, P - Q) := by simp [bounceZ, h]

theorem bounce_step (hE : EpochRootSign) {P Q : ℤ} (hc : IsCoprime P Q) (hQ : 0 < Q) (hPQ : Q < P) :
    rankSign (bounceZ (P, Q)) * rankSign (P, Q) = bounceFactor (P, Q) := by
  by_cases h : 2 * Q ≤ P
  · rw [bounceZ_inside h]
    simp only [bounceFactor]
    rw [if_pos h]
    unfold rankSign
    rw [← pow_add]
    exact inside_era_parity hE hc hQ (by omega) (by omega) (by omega)
  · rw [bounceZ_era h]
    simp only [bounceFactor]
    rw [if_neg h]
    unfold rankSign
    rw [← pow_add]
    exact era_change_parity hE hc hQ hPQ

/-- **The rank parity along a whole row.** With `EpochRootSign`, for coprime `0 < Q ≤ P` the row reaches the Schwarzschild epoch `(1, 1)` after some `N` bounces, and the parity of the rank of the first epoch's curve is
the product of the `N` bounce factors. -/
theorem row_parity (hE : EpochRootSign) : ∀ (m : ℕ) (P Q : ℤ), P + Q ≤ m → IsCoprime P Q → 0 < Q → Q ≤ P →
    ∃ N, bounceZ^[N] (P, Q) = (1, 1) ∧ rankSign (P, Q) = ∏ k ∈ Finset.range N, bounceFactor (bounceZ^[k] (P, Q)) := by
  intro m
  induction m with
  | zero => intro P Q h _ hQ hPQ; omega
  | succ m ih =>
    intro P Q hm hc hQ hPQ
    rcases eq_or_lt_of_le hPQ with e | hlt
    · -- the end: `P = Q = 1`
      subst e
      have h1 : Q = 1 := by
        rcases Int.isUnit_iff.1 (isCoprime_self.1 hc) with h | h <;> omega
      subst h1
      exact ⟨0, rfl, by rw [rankSign_one]; rfl⟩
    · have step := bounce_step hE hc hQ hlt
      have hnext : ∃ P' Q' : ℤ, bounceZ (P, Q) = (P', Q') ∧ P' + Q' ≤ m ∧ IsCoprime P' Q' ∧ 0 < Q' ∧ Q' ≤ P' := by
        unfold bounceZ
        by_cases h : 2 * Q ≤ P
        · refine ⟨P - Q, Q, by simp [h], by omega, ?_, hQ, by omega⟩
          have := hc.add_mul_left_left (-1); rwa [mul_neg_one, ← sub_eq_add_neg] at this
        · refine ⟨Q, P - Q, by simp [h], by omega, ?_, by omega, by omega⟩
          have := hc.symm.add_mul_left_right (-1); rwa [mul_neg_one, ← sub_eq_add_neg] at this
      obtain ⟨P', Q', e, h1, h2, h3, h4⟩ := hnext
      obtain ⟨N, hN, hprod⟩ := ih P' Q' h1 h2 h3 h4
      refine ⟨N + 1, by rw [Function.iterate_succ_apply, e, hN], ?_⟩
      rw [Finset.prod_range_succ', Function.iterate_zero_apply]
      simp only [Function.iterate_succ_apply, e]
      rw [← hprod, ← step, e]
      linear_combination (-rankSign (P, Q)) * rankSign_sq (P', Q')

end RH.SpinningTop
