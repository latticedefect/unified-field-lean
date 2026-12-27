import Vendor.Whole.Dec27.Collatz.CycleLog
import Vendor.Whole.Dec27.Collatz.CycleAbc

/-!
# The linear form `K log 2 − m log 3` from modularity's abc

The tree's effective abc (`RH.AbcEffective.explicit_abc`, the end of the Frey curve and Szpiro) applied to the triple
`min + gap = max` of the two powers `2^K` and `3^m` bounds the gap `|2^K − 3^m|` from below, and the gap bounds the
linear form in two logarithms `Λ = K log 2 − m log 3` from below (`gap_le_logForm`, `gap_le_neg_logForm`):

  `1 ≤ cutoff δ · (6 |Λ|)^{1+δ} · max(2^K, 3^m)^δ`     for all `K, m ≥ 1` and `δ > 0`   (`logForm_abc`).

That is `|K log 2 − m log 3| ≥ (1/6) cutoff(δ)^{−1/(1+δ)} max(2^K, 3^m)^{−δ/(1+δ)}`: effective, with an exponential loss
`e^{−δ' K}` for every `δ' > 0`. A linear form in logarithms of Baker's quality loses only a power of `K`.

The two signs: for `3^m < 2^K` the triple is `3^m + (2^K − 3^m) = 2^K` (`two_pow_le_cutoff_gap`), for `2^K < 3^m` it is
`2^K + (3^m − 2^K) = 3^m` (`three_pow_le_cutoff_gap`); both have radical at most `6 · gap`.
-/

set_option autoImplicit false

namespace RH.Collatz

open Real OAI.NumberTheory.ABC

/-- **Effective abc on `2^K + (3^m − 2^K) = 3^m`.** For `m, K ≥ 1` and `2^K < 3^m`:
`3^m ≤ cutoff δ · (6 (3^m − 2^K))^{1+δ}`. -/
theorem three_pow_le_cutoff_gap (δ : ℝ) (hδ : 0 < δ) {m K : ℕ} (hm : 0 < m) (hK : 0 < K)
    (hlt : 2 ^ K < 3 ^ m) :
    ((3 ^ m : ℕ) : ℝ) ≤
      (OAI.NumberTheory.ABC.Effective.cutoff δ : ℝ) * ((6 * (3 ^ m - 2 ^ K) : ℕ) : ℝ) ^ (1 + δ) := by
  have hd : 0 < 3 ^ m - 2 ^ K := Nat.sub_pos_of_lt hlt
  have hsum : 2 ^ K + (3 ^ m - 2 ^ K) = 3 ^ m := Nat.add_sub_cancel' hlt.le
  have hcop : Nat.Coprime (2 ^ K) (3 ^ m - 2 ^ K) :=
    (Nat.coprime_sub_self_right hlt.le).2 (Nat.Coprime.pow K m (by norm_num))
  have habc := RH.AbcEffective.explicit_abc δ hδ (pow_pos (by norm_num) K) hd hcop hsum
  have hrad : radical (2 ^ K * (3 ^ m - 2 ^ K) * 3 ^ m) ≤ 6 * (3 ^ m - 2 ^ K) := by
    have h := RH.AbcRow.radical_pow_mul_pow_mul_pow (x := 2) (y := 3 ^ m - 2 ^ K) (z := 3) (a := K) (b := 1)
      (c := m) (by norm_num) hd.ne' (by norm_num) hK.ne' one_ne_zero hm.ne'
    rw [pow_one] at h
    rw [h]
    calc radical (2 * (3 ^ m - 2 ^ K) * 3) ≤ 2 * (3 ^ m - 2 ^ K) * 3 := RH.AbcRow.radical_le (by positivity)
      _ = 6 * (3 ^ m - 2 ^ K) := by ring
  refine habc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hrad) (by linarith)

/-- For `3^m ≤ 2^K`: the gap is at most `Λ · 2^K`, from `1 − Λ ≤ e^{−Λ} = 3^m/2^K`. -/
theorem gap_le_logForm (K m : ℕ) : ((2 : ℝ) ^ K - 3 ^ m) ≤ logForm K m * 2 ^ K := by
  have he : exp (-logForm K m) = (3 : ℝ) ^ m / 2 ^ K := by
    rw [exp_neg, exp_logForm, inv_div]
  have h1 : 1 + -logForm K m ≤ exp (-logForm K m) := by linarith [add_one_le_exp (-logForm K m)]
  rw [he, le_div_iff₀ (by positivity)] at h1
  linarith

/-- For `2^K ≤ 3^m`: the gap is at most `−Λ · 3^m`, from `1 + Λ ≤ e^{Λ} = 2^K/3^m`. -/
theorem gap_le_neg_logForm (K m : ℕ) : ((3 : ℝ) ^ m - 2 ^ K) ≤ -logForm K m * 3 ^ m := by
  have h1 : 1 + logForm K m ≤ exp (logForm K m) := by linarith [add_one_le_exp (logForm K m)]
  rw [exp_logForm, le_div_iff₀ (by positivity)] at h1
  linarith

/-- From `P ≤ c (6 g)^{1+δ}` and `g ≤ |Λ| P`: `1 ≤ c (6 |Λ|)^{1+δ} P^δ`. -/
theorem one_le_of_gap {δ c P g L : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (hP : 0 < P) (hg : 0 ≤ g) (hL : 0 ≤ L)
    (habc : P ≤ c * (6 * g) ^ (1 + δ)) (hgL : g ≤ L * P) :
    1 ≤ c * (6 * L) ^ (1 + δ) * P ^ δ := by
  have h1 : (6 * g) ^ (1 + δ) ≤ (6 * L * P) ^ (1 + δ) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith)
  rw [Real.mul_rpow (by positivity) hP.le, Real.rpow_add hP, Real.rpow_one] at h1
  have h2 : P ≤ c * (6 * L) ^ (1 + δ) * P ^ δ * P := by
    calc P ≤ c * (6 * g) ^ (1 + δ) := habc
      _ ≤ c * ((6 * L) ^ (1 + δ) * (P * P ^ δ)) := mul_le_mul_of_nonneg_left h1 hc
      _ = c * (6 * L) ^ (1 + δ) * P ^ δ * P := by ring
  by_contra hcon
  rw [not_le] at hcon
  have := mul_lt_mul_of_pos_right hcon hP
  linarith

/-- **The linear form in `log 2` and `log 3` from modularity's abc.** For all `K, m ≥ 1` and `δ > 0`:
`1 ≤ cutoff δ · (6 |K log 2 − m log 3|)^{1+δ} · max(2^K, 3^m)^δ`. -/
theorem logForm_abc (δ : ℝ) (hδ : 0 < δ) {K m : ℕ} (hK : 0 < K) (hm : 0 < m) :
    1 ≤ (OAI.NumberTheory.ABC.Effective.cutoff δ : ℝ) * (6 * |logForm K m|) ^ (1 + δ) *
      (max ((2 : ℝ) ^ K) ((3 : ℝ) ^ m)) ^ δ := by
  have hc : (0 : ℝ) ≤ (OAI.NumberTheory.ABC.Effective.cutoff δ : ℝ) := Nat.cast_nonneg _
  rcases lt_trichotomy (3 ^ m) (2 ^ K) with hlt | heq | hgt
  · -- 3^m < 2^K: Λ > 0, the triple 3^m + gap = 2^K
    have hpos : 0 < logForm K m := (logForm_pos_iff K m).2 hlt
    have habc := two_pow_le_cutoff_gap δ hδ hm hK hlt
    have hmax : max ((2 : ℝ) ^ K) ((3 : ℝ) ^ m) = (2 : ℝ) ^ K :=
      max_eq_left (by exact_mod_cast hlt.le)
    rw [hmax, abs_of_pos hpos]
    have hg : (((6 * (2 ^ K - 3 ^ m) : ℕ) : ℝ)) = 6 * ((2 : ℝ) ^ K - 3 ^ m) := by
      rw [Nat.cast_mul, Nat.cast_sub hlt.le]; push_cast; ring
    have hgap0 : (0 : ℝ) ≤ (2 : ℝ) ^ K - 3 ^ m := by
      have h : ((3 ^ m : ℕ) : ℝ) < ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at h
      linarith
    have habc' : (2 : ℝ) ^ K ≤
        (OAI.NumberTheory.ABC.Effective.cutoff δ : ℝ) * (6 * ((2 : ℝ) ^ K - 3 ^ m)) ^ (1 + δ) := by
      rw [hg] at habc
      push_cast at habc
      exact habc
    exact one_le_of_gap hδ hc (by positivity) hgap0 hpos.le habc' (gap_le_logForm K m)
  · -- 3^m = 2^K is impossible for m, K ≥ 1
    exfalso
    have h3 : 3 ∣ 2 ^ K := heq ▸ dvd_pow_self 3 hm.ne'
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
    omega
  · -- 2^K < 3^m: Λ < 0, the triple 2^K + gap = 3^m
    have hneg : logForm K m < 0 := by
      rw [← Real.exp_lt_one_iff, exp_logForm, div_lt_one (by positivity)]
      exact_mod_cast hgt
    have habc := three_pow_le_cutoff_gap δ hδ hm hK hgt
    have hmax : max ((2 : ℝ) ^ K) ((3 : ℝ) ^ m) = (3 : ℝ) ^ m :=
      max_eq_right (by exact_mod_cast hgt.le)
    rw [hmax, abs_of_neg hneg]
    have hg : (((6 * (3 ^ m - 2 ^ K) : ℕ) : ℝ)) = 6 * ((3 : ℝ) ^ m - 2 ^ K) := by
      rw [Nat.cast_mul, Nat.cast_sub hgt.le]; push_cast; ring
    have hgap0 : (0 : ℝ) ≤ (3 : ℝ) ^ m - 2 ^ K := by
      have h : ((2 ^ K : ℕ) : ℝ) < ((3 ^ m : ℕ) : ℝ) := by exact_mod_cast hgt
      push_cast at h
      linarith
    have habc' : (3 : ℝ) ^ m ≤
        (OAI.NumberTheory.ABC.Effective.cutoff δ : ℝ) * (6 * ((3 : ℝ) ^ m - 2 ^ K)) ^ (1 + δ) := by
      rw [hg] at habc
      push_cast at habc
      exact habc
    exact one_le_of_gap hδ hc (by positivity) hgap0 (by linarith) habc' (gap_le_neg_logForm K m)

end RH.Collatz
