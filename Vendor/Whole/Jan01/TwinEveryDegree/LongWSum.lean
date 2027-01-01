import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.LongParam

/-!
# Prop. 2: complementary divisors, and the sums over one `Q` from `WSumBound`

* **`sum_dvd_compl`**: for `N` monic of degree `n` and `k ≤ n`, the divisors `L ∈ M_k` of `N` and the divisors `Q ∈ M_{n−k}` are
  exchanged by `L ↦ N/L`: `Σ_{L ∈ M_k, L ∣ N} g(L) = Σ_{Q ∈ M_{n−k}, Q ∣ N} g(N/Q)`.
* **`coprime_of_dvd`**: if `(B, h) = (C, h) = 1` and `Q ∣ BC + h`, then `(B, Q) = (Q, h) = 1` (the terms with a common factor
  vanish).
* **`abs_sum_Q_le`**: from `WSumBound`, for `Q ∈ M_k`, `2k ≤ n`:
  `|Σ_{C ∈ M_j, (C,h)=1, Q ∣ BC+h} μ(C)| ≤ K q^{j−k−c₁n}` and `|Σ … μ(C) μ((BC + h)/Q)| ≤ K q^{j−k−c₁n}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)
open RH.TwinPrime (polyMoebius)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem divByMonic_facts {N L : F[X]} (hN : N.Monic) (hL : L.Monic) (hdvd : L ∣ N) :
    N = L * (N /ₘ L) ∧ (N /ₘ L).Monic ∧ (N /ₘ L).natDegree = N.natDegree - L.natDegree ∧ N /ₘ L ∣ N ∧
      N /ₘ (N /ₘ L) = L := by
  have hfac : N = L * (N /ₘ L) := by
    have := modByMonic_add_div N L
    rw [(modByMonic_eq_zero_iff_dvd hL).2 hdvd, zero_add] at this
    exact this.symm
  have hM : (N /ₘ L).Monic := hL.of_mul_monic_left (by rw [← hfac]; exact hN)
  refine ⟨hfac, hM, ?_, ⟨L, by rw [mul_comm]; exact hfac⟩, ?_⟩
  · have := congrArg natDegree hfac
    rw [hL.natDegree_mul hM] at this
    omega
  · have h2 : N = (N /ₘ L) * L := by rw [mul_comm]; exact hfac
    calc N /ₘ (N /ₘ L) = ((N /ₘ L) * L) /ₘ (N /ₘ L) := congrArg (· /ₘ (N /ₘ L)) h2
      _ = L := mul_divByMonic_cancel_left _ hM

open Classical in
/-- **Complementary divisors**: `Σ_{L ∈ M_k, L ∣ N} g(L) = Σ_{Q ∈ M_{n−k}, Q ∣ N} g(N/Q)`. -/
theorem sum_dvd_compl {N : F[X]} (hN : N.Monic) {k : ℕ} (hk : k ≤ N.natDegree) (g : F[X] → ℝ) :
    (∑ e : Fin k → F, if monicOf k e ∣ N then g (monicOf k e) else 0) =
      ∑ e : Fin (N.natDegree - k) → F,
        if monicOf (N.natDegree - k) e ∣ N then g (N /ₘ monicOf (N.natDegree - k) e) else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_nbij' (fun e => fun t : Fin (N.natDegree - k) => (N /ₘ monicOf k e).coeff t)
    (fun e => fun t : Fin k => (N /ₘ monicOf (N.natDegree - k) e).coeff t)
  · intro e he
    rw [mem_filter] at he
    obtain ⟨hLm, hLd⟩ := monicOf_monic_natDegree k e
    obtain ⟨-, hM, hMd, hMN, -⟩ := divByMonic_facts hN hLm he.2
    rw [hLd] at hMd
    rw [mem_filter, monicOf_of_coeff hM hMd]
    exact ⟨mem_univ _, hMN⟩
  · intro e he
    rw [mem_filter] at he
    obtain ⟨hQm, hQd⟩ := monicOf_monic_natDegree (N.natDegree - k) e
    obtain ⟨-, hM, hMd, hMN, -⟩ := divByMonic_facts hN hQm he.2
    rw [hQd, show N.natDegree - (N.natDegree - k) = k by omega] at hMd
    rw [mem_filter, monicOf_of_coeff hM hMd]
    exact ⟨mem_univ _, hMN⟩
  · intro e he
    rw [mem_filter] at he
    obtain ⟨hLm, hLd⟩ := monicOf_monic_natDegree k e
    obtain ⟨-, hM, hMd, -, hback⟩ := divByMonic_facts hN hLm he.2
    rw [hLd] at hMd
    show (fun t : Fin k => (N /ₘ monicOf (N.natDegree - k) (fun t : Fin (N.natDegree - k) =>
      (N /ₘ monicOf k e).coeff t)).coeff t) = e
    rw [monicOf_of_coeff hM hMd, hback]
    funext t; exact monicOf_coeff_fin e t
  · intro e he
    rw [mem_filter] at he
    obtain ⟨hQm, hQd⟩ := monicOf_monic_natDegree (N.natDegree - k) e
    obtain ⟨-, hM, hMd, -, hback⟩ := divByMonic_facts hN hQm he.2
    rw [hQd, show N.natDegree - (N.natDegree - k) = k by omega] at hMd
    show (fun t : Fin (N.natDegree - k) => (N /ₘ monicOf k (fun t : Fin k =>
      (N /ₘ monicOf (N.natDegree - k) e).coeff t)).coeff t) = e
    rw [monicOf_of_coeff hM hMd, hback]
    funext t; exact monicOf_coeff_fin e t
  · intro e he
    rw [mem_filter] at he
    obtain ⟨hLm, hLd⟩ := monicOf_monic_natDegree k e
    obtain ⟨-, hM, hMd, -, hback⟩ := divByMonic_facts hN hLm he.2
    rw [hLd] at hMd
    show g (monicOf k e) = g (N /ₘ monicOf (N.natDegree - k) (fun t : Fin (N.natDegree - k) =>
      (N /ₘ monicOf k e).coeff t))
    rw [monicOf_of_coeff hM hMd, hback]

/-- **The terms with a common factor vanish**: `(B, h) = (C, h) = 1`, `Q ∣ BC + h` force `(B, Q) = (Q, h) = 1`. -/
theorem coprime_of_dvd {B C Q h : F[X]} (hB : IsCoprime B h) (hC : IsCoprime C h) (hQ : Q ∣ B * C + h) :
    IsCoprime B Q ∧ IsCoprime Q h := by
  have h1 : IsCoprime (B * C + h) h := by
    have : IsCoprime (B * C + h * 1) h := IsCoprime.add_mul_left_left_iff.2 (hB.mul_left hC)
    simpa using this
  have h2 : IsCoprime (B * C + h) B := by
    have : IsCoprime (B * C + h) B ↔ IsCoprime h B := IsCoprime.mul_add_left_left_iff
    exact this.2 hB.symm
  exact ⟨(h2.of_isCoprime_of_dvd_left hQ).symm, h1.of_isCoprime_of_dvd_left hQ⟩

open Classical in
/-- **The two sums over one `Q`**, from `WSumBound`. -/
theorem abs_sum_Q_le {c₁ K : ℝ} (hW : WSumBound F c₁ K) (hK : 0 ≤ K) {n : ℕ} {h : F[X]} (hh : h ≠ 0)
    (hdeg : h.natDegree < n) {j k : ℕ} (hj1 : 101 * n / 200 < j) (hj2 : j ≤ n) (hk : 2 * k ≤ n)
    {B Q : F[X]} (hB : B.Monic) (hBd : B.natDegree = n - j) (hBh : IsCoprime B h) (hQ : Q.Monic) (hQk : Q.natDegree = k) :
    |∑ c : Fin j → F, (if IsCoprime (monicOf j c) h ∧ Q ∣ B * monicOf j c + h then
        (polyMoebius (monicOf j c) : ℝ) else 0)| ≤ K * (Fintype.card F : ℝ) ^ (((j - k : ℕ) : ℝ) - c₁ * n) ∧
    |∑ c : Fin j → F, (if IsCoprime (monicOf j c) h ∧ Q ∣ B * monicOf j c + h then
        (polyMoebius (monicOf j c) : ℝ) * polyMoebius ((B * monicOf j c + h) /ₘ Q) else 0)| ≤
      K * (Fintype.card F : ℝ) ^ (((j - k : ℕ) : ℝ) - c₁ * n) := by
  classical
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hpos : 0 ≤ K * (Fintype.card F : ℝ) ^ (((j - k : ℕ) : ℝ) - c₁ * n) :=
    mul_nonneg hK (Real.rpow_nonneg hq.le _)
  by_cases hcop : IsCoprime B Q ∧ IsCoprime Q h
  · obtain ⟨u, hu, hdiv⟩ := exists_u (h := h) hQ hcop.1
    rw [hQk] at hu
    have hkj : k ≤ j := by omega
    have hW' := hW n h hh hdeg j k hj1 hj2 hk B Q u hB hBd hQ hQk hcop.1 hcop.2 hBh hu hdiv
    have e1 : ∀ f : F[X] → ℝ, (∑ c : Fin j → F, (if IsCoprime (monicOf j c) h ∧ Q ∣ B * monicOf j c + h then
        f (monicOf j c) else 0)) = ∑ w : Fin (j - k) → F,
          (if IsCoprime (u + Q * monicOf (j - k) w) h then f (u + Q * monicOf (j - k) w) else 0) := by
      intro f
      rw [← sum_dvd_eq_sum_W hkj hQ hQk hcop.1 hu hdiv (fun C => if IsCoprime C h then f C else 0)]
      refine sum_congr rfl fun c _ => ?_
      by_cases h1 : IsCoprime (monicOf j c) h <;> by_cases h2 : Q ∣ B * monicOf j c + h <;> simp [h1, h2]
    refine ⟨?_, ?_⟩
    · rw [e1 fun C => (polyMoebius C : ℝ)]; exact hW'.1
    · rw [e1 fun C => (polyMoebius C : ℝ) * polyMoebius ((B * C + h) /ₘ Q)]
      have e2 : ∀ w : Fin (j - k) → F, (B * (u + Q * monicOf (j - k) w) + h) /ₘ Q =
          (B * u + h) /ₘ Q + B * monicOf (j - k) w := fun w => divByMonic_eq hQ hdiv
      simp_rw [e2]
      exact hW'.2
  · have hzero : ∀ c : Fin j → F, ¬ (IsCoprime (monicOf j c) h ∧ Q ∣ B * monicOf j c + h) :=
      fun c hc => hcop (coprime_of_dvd hBh hc.1 hc.2)
    simp only [hzero, if_false, sum_const_zero, abs_zero]
    exact ⟨hpos, hpos⟩

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.sum_dvd_compl
#print axioms RH.TwinEveryDegree.abs_sum_Q_le
