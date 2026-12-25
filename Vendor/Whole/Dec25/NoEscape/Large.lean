import Vendor.Whole.Dec25.NoEscape.Count

/-!
# The `n` with many divisors from a set of primes

* `sum_many_le`: `∑_{n ≤ X, more than K of the p^k ∣ n (p ∈ P)} |b n|² ≤ ∑_{T ⊆ P, |T| = K + 1} G X (∏_T p^k)`.
* `choose_le`: `C(N, r) ≤ (3N/r)^r`, from Mathlib's `Nat.choose_le_pow_div` and `Real.pow_div_factorial_le_exp`.
* `many_sq_le`, `many_le`: with Soundararajan's Proposition 3.2 (`G_prod_sq_le`, `G_prod_le` of `HeckeSums.lean`), the mass of
  these `n` is at most `C(|P|, K + 1) · c^{K+1} · A(X / Y)` with `Y` the least product of `K + 1` of the `p^k`.

Used by name: `G_prod_le`, `G_prod_sq_le`, `coprime_prod`, `A_mono` (`HeckeSums.lean`); `omegaP`, `omegaSq` (`Count.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.NoEscapeProof

open Finset RH.BilliardBound

variable {b : ℕ → ℂ}

theorem prod_pow_dvd {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) (k n : ℕ) (h : ∀ q ∈ T, q ^ k ∣ n) :
    ∏ q ∈ T, q ^ k ∣ n := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    rw [prod_insert hpT]
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have hc : Nat.Coprime (p ^ k) (∏ q ∈ T, q ^ k) :=
      Nat.Coprime.pow_left k (coprime_prod hT' (hT p (mem_insert_self p T)) hpT k)
    exact hc.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self p T)) (ih hT' fun q hq => h q (mem_insert_of_mem hq))

/-- **Covering by products.** Every `n` with more than `K` of the `p^k ∣ n` (`p ∈ P`) is divisible by a product of `K + 1` of
them. -/
theorem sum_many_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k K : ℕ) (X : ℝ) :
    ∑ n ∈ (box X).filter (fun n => K < (P.filter (fun p => p ^ k ∣ n)).card), ‖b n‖ ^ 2 ≤
      ∑ T ∈ P.powersetCard (K + 1), G b X (∏ p ∈ T, p ^ k) := by
  have hcov : ∀ n ∈ (box X).filter (fun n => K < (P.filter (fun p => p ^ k ∣ n)).card),
      ‖b n‖ ^ 2 ≤ ∑ T ∈ P.powersetCard (K + 1), (if ∏ p ∈ T, p ^ k ∣ n then ‖b n‖ ^ 2 else 0) := by
    intro n hn
    obtain ⟨T, hTs, hTc⟩ := exists_subset_card_eq (s := P.filter (fun p => p ^ k ∣ n)) (n := K + 1)
      (mem_filter.1 hn).2
    have hTP : T ⊆ P := hTs.trans (filter_subset _ _)
    have hdvd : ∏ p ∈ T, p ^ k ∣ n :=
      prod_pow_dvd (fun q hq => hP q (hTP hq)) k n fun q hq => (mem_filter.1 (hTs hq)).2
    have hmem : T ∈ P.powersetCard (K + 1) := mem_powersetCard.2 ⟨hTP, hTc⟩
    have := single_le_sum (f := fun T => if ∏ p ∈ T, p ^ k ∣ n then ‖b n‖ ^ 2 else 0)
      (fun T _ => by split_ifs <;> positivity) hmem
    simp only [if_pos hdvd] at this
    exact this
  refine (sum_le_sum hcov).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun T _ => ?_
  calc ∑ n ∈ (box X).filter (fun n => K < (P.filter (fun p => p ^ k ∣ n)).card),
        (if ∏ p ∈ T, p ^ k ∣ n then ‖b n‖ ^ 2 else 0)
      ≤ ∑ n ∈ box X, (if ∏ p ∈ T, p ^ k ∣ n then ‖b n‖ ^ 2 else 0) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => by split_ifs <;> positivity
    _ = G b X (∏ p ∈ T, p ^ k) := by rw [G, sum_filter]

/-- `C(N, r) ≤ (3N/r)^r` for `r ≥ 1`. -/
theorem choose_le (N r : ℕ) (hr : 1 ≤ r) : ((N.choose r : ℕ) : ℝ) ≤ (3 * N / r) ^ r := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) r N
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h2 := Real.pow_div_factorial_le_exp (x := (r : ℝ)) hr0.le r
  have h3 : Real.exp (r : ℝ) ≤ 3 ^ r := by
    rw [← Real.exp_one_rpow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) r
  have hf : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have h4 : (r : ℝ) ^ r ≤ 3 ^ r * (r.factorial : ℝ) := by
    have := h2.trans h3
    rwa [div_le_iff₀ hf] at this
  calc ((N.choose r : ℕ) : ℝ) ≤ (N : ℝ) ^ r / (r.factorial : ℝ) := by exact_mod_cast h1
    _ ≤ (N : ℝ) ^ r * 3 ^ r / (r : ℝ) ^ r := by
        rw [div_le_div_iff₀ hf (by positivity)]
        have : (0 : ℝ) ≤ (N : ℝ) ^ r := by positivity
        nlinarith
    _ = (3 * N / r) ^ r := by rw [div_pow, mul_pow]; ring

/-- **The `n` divisible by the squares of more than `K` primes of `P`**: if `3 (2 + |b(p²)|²) ≤ c` and `Y ≤ p²` on `P`, then
their mass in `X ≥ 0` is at most `C(|P|, K + 1) c^{K+1} A(X / Y^{K+1})`. -/
theorem many_sq_le (hb : HeckeRec b) (P : Finset ℕ) {c Y : ℝ} (hY : 0 < Y)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 * (2 + ‖b (p ^ 2)‖ ^ 2) ≤ c ∧ Y ≤ ((p ^ 2 : ℕ) : ℝ)) (K : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ∑ n ∈ (box X).filter (fun n => K < omegaSq P n), ‖b n‖ ^ 2 ≤
      ((P.card.choose (K + 1) : ℕ) : ℝ) * (c ^ (K + 1) * A b (X / Y ^ (K + 1))) := by
  have h := sum_many_le (b := b) P (fun p hp => (hP p hp).1) 2 K X
  refine (le_of_eq_of_le rfl h).trans ?_
  rw [← card_powersetCard]
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun T hT => ?_
  obtain ⟨hTP, hTc⟩ := mem_powersetCard.1 hT
  refine (G_prod_sq_le hb T (fun q hq => (hP q (hTP hq)).1) hX).trans ?_
  have hc1 : ∏ q ∈ T, 3 * (2 + ‖b (q ^ 2)‖ ^ 2) ≤ c ^ (K + 1) := by
    rw [← hTc, ← prod_const]
    exact prod_le_prod (fun q _ => by positivity) fun q hq => (hP q (hTP hq)).2.1
  have hA : A b (X / (∏ q ∈ T, q ^ 2 : ℕ)) ≤ A b (X / Y ^ (K + 1)) := by
    refine A_mono (div_le_div_of_nonneg_left hX (by positivity) ?_)
    rw [← hTc]
    push_cast
    rw [← prod_const]
    exact prod_le_prod (fun q _ => hY.le) fun q hq => by exact_mod_cast (hP q (hTP hq)).2.2
  exact mul_le_mul hc1 hA (A_nonneg _) (by
    have h0 : ∀ q ∈ T, 0 ≤ 3 * (2 + ‖b (q ^ 2)‖ ^ 2) := fun q _ => by positivity
    exact (prod_nonneg h0).trans hc1)

/-- **The `n` divisible by more than `K` primes of `P`**: if `2 (1 + |b p|²) ≤ c` and `Y ≤ p` on `P`, then their mass in
`X ≥ 0` is at most `C(|P|, K + 1) c^{K+1} A(X / Y^{K+1})`. -/
theorem many_le (hb : HeckeRec b) (P : Finset ℕ) {c Y : ℝ} (hY : 0 < Y)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 * (1 + ‖b p‖ ^ 2) ≤ c ∧ Y ≤ (p : ℝ)) (K : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ∑ n ∈ (box X).filter (fun n => K < omegaP P n), ‖b n‖ ^ 2 ≤
      ((P.card.choose (K + 1) : ℕ) : ℝ) * (c ^ (K + 1) * A b (X / Y ^ (K + 1))) := by
  have h := sum_many_le (b := b) P (fun p hp => (hP p hp).1) 1 K X
  simp only [pow_one] at h
  refine (le_of_eq_of_le rfl h).trans ?_
  rw [← card_powersetCard, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun T hT => ?_
  obtain ⟨hTP, hTc⟩ := mem_powersetCard.1 hT
  refine (G_prod_le hb T (fun q hq => (hP q (hTP hq)).1) hX).trans ?_
  have hc1 : ∏ q ∈ T, 2 * (1 + ‖b q‖ ^ 2) ≤ c ^ (K + 1) := by
    rw [← hTc, ← prod_const]
    exact prod_le_prod (fun q _ => by positivity) fun q hq => (hP q (hTP hq)).2.1
  have hA : A b (X / (∏ q ∈ T, q : ℕ)) ≤ A b (X / Y ^ (K + 1)) := by
    refine A_mono (div_le_div_of_nonneg_left hX (by positivity) ?_)
    rw [← hTc]
    push_cast
    rw [← prod_const]
    exact prod_le_prod (fun q _ => hY.le) fun q hq => (hP q (hTP hq)).2.2
  exact mul_le_mul hc1 hA (A_nonneg _) (by
    have h0 : ∀ q ∈ T, 0 ≤ 2 * (1 + ‖b q‖ ^ 2) := fun q _ => by positivity
    exact (prod_nonneg h0).trans hc1)

end RH.GravityLaw.NoEscapeProof

#print axioms RH.GravityLaw.NoEscapeProof.sum_many_le
#print axioms RH.GravityLaw.NoEscapeProof.choose_le
#print axioms RH.GravityLaw.NoEscapeProof.many_sq_le
#print axioms RH.GravityLaw.NoEscapeProof.many_le
