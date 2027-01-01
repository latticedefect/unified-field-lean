import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.LongWSum

/-!
# Prop. 2, half (b): the long divisors from the `W`-sums

Lichtman, p. 5. For `⌊101n/200⌋ < j ≤ n`, `B ∈ M_{n−j}` and `C ∈ M_j` with `(B, h) = (C, h) = 1`, expand
`Λ(h + CB) = −Σ_{L ∣ N} deg L · μ(L)` (`polyLambda_eq_neg_sum`). A divisor `L` of degree `k ≤ n/2` is `Q = L`; a divisor of
degree `k > n/2` is exchanged with `Q = N/L`, of degree `n − k < n/2` (`sum_dvd_compl`). For each `Q` the sum over `C` is one of
the two `W`-sums of (5) (`abs_sum_Q_le`), so each degree `k` contributes at most `q^{deg Q} · K q^{j − deg Q − c₁n} = K q^{j − c₁n}`.

* **`abs_Y_le`**: for each `k ≤ n`, `|Σ_{C ∈ M_j} Σ_{L ∈ M_k} [(C,h)=1] μ(C) [L ∣ h + CB] μ(L)| ≤ K q^{j − c₁n}`.
* **`expand_X`**, **`abs_X_le`**: `|Σ_{C ∈ M_j, (C,h)=1} μ(C) Λ(h + CB)| ≤ (n+1) n K q^{j − c₁n}`.
* **`abs_longSum_le`**: `|longSum n h| ≤ 2K n⁴ q^{(1−c₁)n}` for `h ≠ 0` of degree `< n`.
* **`longFromWSum : LongFromWSum F`**: half (b) of Prop. 2, with no hypothesis. With half (c), `longDivisors_of`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)
open RH.TwinPrime (polyMoebius)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem abs_polyMoebius_le (f : F[X]) : |(polyMoebius f : ℝ)| ≤ 1 := by
  by_cases hs : Squarefree f
  · rw [RH.TwinPrime.polyMoebius_of_squarefree hs]; push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [RH.TwinPrime.polyMoebius_of_not_squarefree hs]; simp

theorem monic_N {n j : ℕ} {h B D : F[X]} (hdeg : h.natDegree < n) (hj : j ≤ n) (hD : D.Monic)
    (hDd : D.natDegree = j) (hB : B.Monic) (hBd : B.natDegree = n - j) :
    (B * D + h).Monic ∧ (B * D + h).natDegree = n := by
  have hBD : (B * D).Monic := hB.mul hD
  have hBDd : (B * D).natDegree = n := by rw [hB.natDegree_mul hD, hBd, hDd]; omega
  have hlt : h.degree < (B * D).degree := by
    rw [degree_eq_natDegree hBD.ne_zero, hBDd]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
  rw [add_comm]
  exact ⟨hBD.add_of_right hlt, by rw [natDegree_add_eq_right_of_degree_lt hlt, hBDd]⟩

open Classical in
theorem sum_dvd_compl' {N : F[X]} (hN : N.Monic) {n k : ℕ} (hn : N.natDegree = n) (hk : k ≤ n)
    (g : F[X] → ℝ) :
    (∑ e : Fin k → F, if monicOf k e ∣ N then g (monicOf k e) else 0) =
      ∑ e : Fin (n - k) → F, if monicOf (n - k) e ∣ N then g (N /ₘ monicOf (n - k) e) else 0 := by
  subst hn; exact sum_dvd_compl hN hk g

theorem wsum_mono {c₁ K : ℝ} (hW : WSumBound F c₁ K) : WSumBound F c₁ (max K 0) := by
  intro n h hh hd j k hj1 hj2 hk B Q u hB hBd hQ hQk hBQ hQh hBh hu hdiv
  obtain ⟨h1, h2⟩ := hW n h hh hd j k hj1 hj2 hk B Q u hB hBd hQ hQk hBQ hQh hBh hu hdiv
  have hq : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (((j - k : ℕ) : ℝ) - c₁ * n) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq),
    h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)⟩

theorem card_pow_mul_rpow {a b : ℕ} (hab : a ≤ b) (x : ℝ) :
    (Fintype.card F : ℝ) ^ a * (Fintype.card F : ℝ) ^ (((b - a : ℕ) : ℝ) - x) =
      (Fintype.card F : ℝ) ^ ((b : ℝ) - x) := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [← Real.rpow_natCast, ← Real.rpow_add hq, Nat.cast_sub hab]
  congr 1; ring

open Classical in
/-- **One degree of divisors**: for `k ≤ n`, the divisors `L ∈ M_k` of `N = h + CB` contribute at most `K q^{j − c₁n}`. -/
theorem abs_Y_le {c₁ K : ℝ} (hW : WSumBound F c₁ K) (hK : 0 ≤ K) {n : ℕ} {h : F[X]} (hh : h ≠ 0)
    (hdeg : h.natDegree < n) {j : ℕ} (hj1 : 101 * n / 200 < j) (hj2 : j ≤ n)
    {B : F[X]} (hB : B.Monic) (hBd : B.natDegree = n - j) (hBh : IsCoprime B h) {k' : ℕ} (hk' : k' ≤ n) :
    |∑ c : Fin j → F, ∑ e : Fin k' → F,
        (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
        (if monicOf k' e ∣ h + monicOf j c * B then (polyMoebius (monicOf k' e) : ℝ) else 0)| ≤
      K * (Fintype.card F : ℝ) ^ ((j : ℝ) - c₁ * n) := by
  classical
  have hN : ∀ c : Fin j → F, h + monicOf j c * B = B * monicOf j c + h := fun c => by ring
  by_cases hk : 2 * k' ≤ n
  · rw [Finset.sum_comm]
    have e1 : ∀ e : Fin k' → F, (∑ c : Fin j → F,
        (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
        (if monicOf k' e ∣ h + monicOf j c * B then (polyMoebius (monicOf k' e) : ℝ) else 0)) =
        (polyMoebius (monicOf k' e) : ℝ) * ∑ c : Fin j → F,
          (if IsCoprime (monicOf j c) h ∧ monicOf k' e ∣ B * monicOf j c + h then
            (polyMoebius (monicOf j c) : ℝ) else 0) := by
      intro e
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [hN c]
      by_cases h1 : IsCoprime (monicOf j c) h <;> by_cases h2 : monicOf k' e ∣ B * monicOf j c + h <;>
        simp [h1, h2, mul_comm]
    rw [Finset.sum_congr rfl fun e _ => e1 e]
    calc _ ≤ ∑ e : Fin k' → F, |(polyMoebius (monicOf k' e) : ℝ) * ∑ c : Fin j → F,
          (if IsCoprime (monicOf j c) h ∧ monicOf k' e ∣ B * monicOf j c + h then
            (polyMoebius (monicOf j c) : ℝ) else 0)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Fin k' → F, K * (Fintype.card F : ℝ) ^ (((j - k' : ℕ) : ℝ) - c₁ * n) := by
          refine sum_le_sum fun e _ => ?_
          obtain ⟨hLm, hLd⟩ := monicOf_monic_natDegree k' e
          rw [abs_mul]
          calc _ ≤ 1 * |∑ c : Fin j → F,
                (if IsCoprime (monicOf j c) h ∧ monicOf k' e ∣ B * monicOf j c + h then
                  (polyMoebius (monicOf j c) : ℝ) else 0)| :=
                mul_le_mul_of_nonneg_right (abs_polyMoebius_le _) (abs_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact (abs_sum_Q_le hW hK hh hdeg hj1 hj2 hk hB hBd hBh hLm hLd).1
      _ = K * (Fintype.card F : ℝ) ^ ((j : ℝ) - c₁ * n) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            mul_left_comm, card_pow_mul_rpow (a := k') (b := j) (by omega)]
  · have hk2 : 2 * (n - k') ≤ n := by omega
    have e2 : ∀ c : Fin j → F, (∑ e : Fin k' → F,
        (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
        (if monicOf k' e ∣ h + monicOf j c * B then (polyMoebius (monicOf k' e) : ℝ) else 0)) =
        ∑ e : Fin (n - k') → F,
          (if IsCoprime (monicOf j c) h ∧ monicOf (n - k') e ∣ B * monicOf j c + h then
            (polyMoebius (monicOf j c) : ℝ) * polyMoebius ((B * monicOf j c + h) /ₘ monicOf (n - k') e)
            else 0) := by
      intro c
      obtain ⟨hCm, hCd⟩ := monicOf_monic_natDegree j c
      obtain ⟨hNm, hNd⟩ := monic_N hdeg hj2 hCm hCd hB hBd
      have hc := sum_dvd_compl' hNm hNd hk' (fun L => (polyMoebius L : ℝ))
      rw [← mul_sum, hN c, hc, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      by_cases h1 : IsCoprime (monicOf j c) h <;>
        by_cases h2 : monicOf (n - k') e ∣ B * monicOf j c + h <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun c _ => e2 c, Finset.sum_comm]
    calc _ ≤ ∑ e : Fin (n - k') → F, |∑ c : Fin j → F,
          (if IsCoprime (monicOf j c) h ∧ monicOf (n - k') e ∣ B * monicOf j c + h then
            (polyMoebius (monicOf j c) : ℝ) * polyMoebius ((B * monicOf j c + h) /ₘ monicOf (n - k') e)
            else 0)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e : Fin (n - k') → F, K * (Fintype.card F : ℝ) ^ (((j - (n - k') : ℕ) : ℝ) - c₁ * n) := by
          refine sum_le_sum fun e _ => ?_
          obtain ⟨hQm, hQd⟩ := monicOf_monic_natDegree (n - k') e
          exact (abs_sum_Q_le hW hK hh hdeg hj1 hj2 hk2 hB hBd hBh hQm hQd).2
      _ = K * (Fintype.card F : ℝ) ^ ((j : ℝ) - c₁ * n) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
            mul_left_comm, card_pow_mul_rpow (a := n - k') (b := j) (by omega)]

open Classical in
/-- **The expansion of `Λ(h + CB)`** inside the sum over `C`. -/
theorem expand_X {n : ℕ} {h : F[X]} (hdeg : h.natDegree < n) {j : ℕ} (hj2 : j ≤ n) {B : F[X]}
    (hB : B.Monic) (hBd : B.natDegree = n - j) :
    (∑ c : Fin j → F, (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
        (polyLambda (h + monicOf j c * B) : ℝ)) =
      -∑ k' ∈ range (n + 1), (k' : ℝ) * ∑ c : Fin j → F, ∑ e : Fin k' → F,
        (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
        (if monicOf k' e ∣ h + monicOf j c * B then (polyMoebius (monicOf k' e) : ℝ) else 0) := by
  classical
  have hL : ∀ c : Fin j → F, (polyLambda (h + monicOf j c * B) : ℝ) = -∑ k' ∈ range (n + 1), (k' : ℝ) *
      ∑ e : Fin k' → F, (if monicOf k' e ∣ h + monicOf j c * B then (polyMoebius (monicOf k' e) : ℝ) else 0) := by
    intro c
    obtain ⟨hCm, hCd⟩ := monicOf_monic_natDegree j c
    obtain ⟨hNm, hNd⟩ := monic_N hdeg hj2 hCm hCd hB hBd
    have e : h + monicOf j c * B = B * monicOf j c + h := by ring
    rw [e, polyLambda_eq_neg_sum hNm, hNd]
  calc _ = ∑ c : Fin j → F, ∑ k' ∈ range (n + 1), -((k' : ℝ) * ∑ e : Fin k' → F,
        (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
        (if monicOf k' e ∣ h + monicOf j c * B then (polyMoebius (monicOf k' e) : ℝ) else 0)) := by
        refine sum_congr rfl fun c _ => ?_
        rw [hL c, mul_neg, mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun k' _ => ?_
        rw [mul_left_comm, mul_sum]
    _ = _ := by
        rw [Finset.sum_comm, ← sum_neg_distrib]
        refine sum_congr rfl fun k' _ => ?_
        rw [sum_neg_distrib, mul_sum]

open Classical in
/-- **One `B`**: `|Σ_{C ∈ M_j, (C,h)=1} μ(C) Λ(h + CB)| ≤ (n+1) n K q^{j − c₁n}`. -/
theorem abs_X_le {c₁ K : ℝ} (hW : WSumBound F c₁ K) (hK : 0 ≤ K) {n : ℕ} {h : F[X]} (hh : h ≠ 0)
    (hdeg : h.natDegree < n) {j : ℕ} (hj1 : 101 * n / 200 < j) (hj2 : j ≤ n)
    {B : F[X]} (hB : B.Monic) (hBd : B.natDegree = n - j) (hBh : IsCoprime B h) :
    |∑ c : Fin j → F, (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
        (polyLambda (h + monicOf j c * B) : ℝ)| ≤
      ((n : ℝ) + 1) * n * (K * (Fintype.card F : ℝ) ^ ((j : ℝ) - c₁ * n)) := by
  rw [expand_X hdeg hj2 hB hBd, abs_neg]
  calc _ ≤ ∑ k' ∈ range (n + 1), |(k' : ℝ) * ∑ c : Fin j → F, ∑ e : Fin k' → F,
        (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
        (if monicOf k' e ∣ h + monicOf j c * B then (polyMoebius (monicOf k' e) : ℝ) else 0)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k' ∈ range (n + 1), (n : ℝ) * (K * (Fintype.card F : ℝ) ^ ((j : ℝ) - c₁ * n)) := by
        refine sum_le_sum fun k' hk' => ?_
        have hk'n : k' ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk')
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k')]
        exact mul_le_mul (by exact_mod_cast hk'n) (abs_Y_le hW hK hh hdeg hj1 hj2 hB hBd hBh hk'n)
          (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

open Classical in
/-- **The long divisors**: `|longSum n h| ≤ 2K n⁴ q^{(1−c₁)n}`. -/
theorem abs_longSum_le {c₁ K : ℝ} (hW : WSumBound F c₁ K) (hK : 0 ≤ K) {n : ℕ} {h : F[X]} (hh : h ≠ 0)
    (hdeg : h.natDegree < n) :
    |longSum F n h| ≤ 2 * K * (n : ℝ) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - c₁) * n) := by
  classical
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hn : 1 ≤ n := by omega
  have hT0 : 0 ≤ K * (Fintype.card F : ℝ) ^ ((1 - c₁) * n) := mul_nonneg hK (Real.rpow_nonneg hq.le _)
  have hj : ∀ j ∈ Ioc (101 * n / 200) n, |(j : ℝ) * ∑ c : Fin j → F,
      (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
      ∑ b : Fin (n - j) → F, (if IsCoprime (monicOf (n - j) b) h then
        (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ) else 0)| ≤
      (n : ℝ) * (((n : ℝ) + 1) * n * (K * (Fintype.card F : ℝ) ^ ((1 - c₁) * n))) := by
    intro j hjm
    rw [mem_Ioc] at hjm
    have swap : (∑ c : Fin j → F,
        (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
        ∑ b : Fin (n - j) → F, (if IsCoprime (monicOf (n - j) b) h then
          (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ) else 0)) =
        ∑ b : Fin (n - j) → F, if IsCoprime (monicOf (n - j) b) h then
          ∑ c : Fin j → F, (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
            (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ) else 0 := by
      simp_rw [mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : IsCoprime (monicOf (n - j) b) h <;> simp [hb]
    rw [swap, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j)]
    refine mul_le_mul (by exact_mod_cast hjm.2) ?_ (abs_nonneg _) (Nat.cast_nonneg _)
    calc _ ≤ ∑ b : Fin (n - j) → F, |if IsCoprime (monicOf (n - j) b) h then
          ∑ c : Fin j → F, (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
            (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ) else 0| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin (n - j) → F, ((n : ℝ) + 1) * n * (K * (Fintype.card F : ℝ) ^ ((j : ℝ) - c₁ * n)) := by
          refine sum_le_sum fun b _ => ?_
          obtain ⟨hBm, hBd⟩ := monicOf_monic_natDegree (n - j) b
          split_ifs with hb
          · exact abs_X_le hW hK hh hdeg hjm.1 hjm.2 hBm hBd hb
          · rw [abs_zero]; exact mul_nonneg (by positivity) (mul_nonneg hK (Real.rpow_nonneg hq.le _))
      _ = ((n : ℝ) + 1) * n * (K * (Fintype.card F : ℝ) ^ ((1 - c₁) * n)) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          rw [show (Fintype.card F : ℝ) ^ (n - j) * (((n : ℝ) + 1) * n *
              (K * (Fintype.card F : ℝ) ^ ((j : ℝ) - c₁ * n))) = ((n : ℝ) + 1) * n *
              (K * ((Fintype.card F : ℝ) ^ (n - j) * (Fintype.card F : ℝ) ^ ((j : ℝ) - c₁ * n))) by ring]
          rw [← Real.rpow_natCast, ← Real.rpow_add hq, Nat.cast_sub hjm.2,
            show ((n : ℝ) - j) + ((j : ℝ) - c₁ * n) = (1 - c₁) * n by ring]
  unfold longSum
  calc _ ≤ ∑ j ∈ Ioc (101 * n / 200) n, |(j : ℝ) * ∑ c : Fin j → F,
      (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
      ∑ b : Fin (n - j) → F, (if IsCoprime (monicOf (n - j) b) h then
        (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ) else 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Ioc (101 * n / 200) n,
        (n : ℝ) * (((n : ℝ) + 1) * n * (K * (Fintype.card F : ℝ) ^ ((1 - c₁) * n))) := sum_le_sum hj
    _ ≤ (n : ℝ) * ((n : ℝ) * (((n : ℝ) + 1) * n * (K * (Fintype.card F : ℝ) ^ ((1 - c₁) * n)))) := by
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) hT0))
        exact_mod_cast Nat.sub_le n _
    _ ≤ 2 * K * (n : ℝ) ^ 4 * (Fintype.card F : ℝ) ^ ((1 - c₁) * n) := by
        have h1 : ((n : ℝ) + 1) ≤ 2 * n := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        calc (n : ℝ) * ((n : ℝ) * (((n : ℝ) + 1) * n * (K * (Fintype.card F : ℝ) ^ ((1 - c₁) * n)))) =
              (n : ℝ) ^ 3 * ((n : ℝ) + 1) * (K * (Fintype.card F : ℝ) ^ ((1 - c₁) * n)) := by ring
          _ ≤ (n : ℝ) ^ 3 * (2 * n) * (K * (Fintype.card F : ℝ) ^ ((1 - c₁) * n)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hT0
          _ = _ := by ring

/-- **Half (b) of Prop. 2**, with no hypothesis: the long divisors are bounded by the `W`-sums. -/
theorem longFromWSum : LongFromWSum F := by
  intro _ _ c₁ K hc₁ hW _ _
  exact ⟨c₁, hc₁, 2 * max K 0, fun n h hh hdeg =>
    abs_longSum_le (wsum_mono hW) (le_max_right _ _) hh hdeg⟩

/-- **Prop. 2 from half (c) and Lemma 3.** -/
theorem longDivisors_of (hc : WSumFromShortComplete F) (hII : ShortComplete F) : LongDivisors F :=
  longDivisors_of_halves longFromWSum hc hII

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.abs_Y_le
#print axioms RH.TwinEveryDegree.abs_longSum_le
#print axioms RH.TwinEveryDegree.longFromWSum
#print axioms RH.TwinEveryDegree.longDivisors_of
