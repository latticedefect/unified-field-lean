import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.WSumAssembly

/-!
# Section 1: the expansion (1)

Lichtman, p. 1: "For `Λ(F)Λ(F + h) ≠ 0`, we have `(F, h) = 1`. Writing `F = CB` and `j = deg C`, we have
`S_n(h) = −Σ_{j=1}^n j Σ_{C ∈ M_j, (C,h)=1} μ(C) Σ_{B ∈ M_{n−j}, (B,h)=1} Λ(h + CB)`." (1)

* **`sum_affine`**: `Σ_{B ∈ M_{n−j}} f(h + CB) = Σ_{G ∈ M_n, C ∣ G − h} f(G)` for `C ∈ M_j`, `deg h < n`.
* **`isCoprime_of_lambda_pair`**: `Λ(F)Λ(F + h) ≠ 0` forces `(F, h) = 1`.
* **`twinSum_eq`**: `S_n(h) = −Σ_{j ≤ n} j Y_j(h)`, `Y_j = Σ_{C ∈ M_j, (C,h)=1} μ(C) Σ_{B ∈ M_{n−j}, (B,h)=1} Λ(h + CB)` (`ySum`).
* **`twinSum_split`**: `S_n(h) = −Σ_{1 ≤ j ≤ J} j Y_j − longSum n h`, `J = ⌊101n/200⌋`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset UniqueFactorizationMonoid

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)
open RH.TwinPrime (polyMoebius)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem monic_h_add {n j : ℕ} {h C B : F[X]} (hdeg : h.natDegree < n) (hjn : j ≤ n) (hC : C.Monic)
    (hCj : C.natDegree = j) (hB : B.Monic) (hBd : B.natDegree = n - j) :
    (h + C * B).Monic ∧ (h + C * B).natDegree = n := by
  obtain ⟨hm, hd⟩ := monic_N hdeg hjn hC hCj hB hBd
  rw [show h + C * B = B * C + h by ring]
  exact ⟨hm, hd⟩

theorem modByMonic_eq_iff_dvd_sub {C x y : F[X]} (hC : C.Monic) : x %ₘ C = y %ₘ C ↔ C ∣ x - y := by
  constructor
  · intro he
    have e1 := modByMonic_add_div x C
    have e2 := modByMonic_add_div y C
    exact ⟨x /ₘ C - y /ₘ C, by linear_combination e2 - e1 + he⟩
  · exact modByMonic_eq_of_dvd_sub hC

open Classical in
/-- **`B ↦ h + CB`**: `Σ_{B ∈ M_{n−j}} f(h + CB) = Σ_{G ∈ M_n, C ∣ G − h} f(G)`. -/
theorem sum_affine {n j : ℕ} (hjn : j ≤ n) {C h : F[X]} (hC : C.Monic) (hCj : C.natDegree = j)
    (hdeg : h.natDegree < n) (f : F[X] → ℝ) :
    ∑ b : Fin (n - j) → F, f (h + C * monicOf (n - j) b) =
      ∑ c : Fin n → F, if C ∣ monicOf n c - h then f (monicOf n c) else 0 := by
  rw [← Finset.sum_filter]
  symm
  have hsub : ∀ c : Fin n → F, (monicOf n c - h).Monic ∧ (monicOf n c - h).natDegree = n := by
    intro c
    obtain ⟨hFm, hFd⟩ := monicOf_monic_natDegree n c
    have hlt : h.degree < (monicOf n c).degree := by
      rw [degree_eq_natDegree hFm.ne_zero, hFd]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
    exact ⟨hFm.sub_of_left hlt, by rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hFd]; exact hdeg), hFd]⟩
  have hquot : ∀ c : Fin n → F, C ∣ monicOf n c - h →
      monicOf n c - h = C * ((monicOf n c - h) /ₘ C) ∧ ((monicOf n c - h) /ₘ C).Monic ∧
        ((monicOf n c - h) /ₘ C).natDegree = n - j := by
    intro c hd
    obtain ⟨e, hm, hdq, -, -⟩ := divByMonic_facts (hsub c).1 hC hd
    rw [(hsub c).2, hCj] at hdq
    exact ⟨e, hm, hdq⟩
  apply Finset.sum_nbij' (fun c => fun i : Fin (n - j) => ((monicOf n c - h) /ₘ C).coeff i)
    (fun b => fun i : Fin n => (h + C * monicOf (n - j) b).coeff i)
  · intro c _; exact mem_univ _
  · intro b _
    obtain ⟨hBm, hBd⟩ := monicOf_monic_natDegree (n - j) b
    obtain ⟨hm, hd⟩ := monic_h_add hdeg hjn hC hCj hBm hBd
    rw [mem_filter, monicOf_of_coeff hm hd]
    exact ⟨mem_univ _, ⟨monicOf (n - j) b, by ring⟩⟩
  · intro c hc
    have hd := (mem_filter.1 hc).2
    obtain ⟨e, hm, hdq⟩ := hquot c hd
    show (fun i : Fin n => (h + C * monicOf (n - j) (fun i : Fin (n - j) =>
      ((monicOf n c - h) /ₘ C).coeff i)).coeff i) = c
    rw [monicOf_of_coeff hm hdq, show h + C * ((monicOf n c - h) /ₘ C) = monicOf n c by
      rw [← e]; ring]
    funext i; exact monicOf_coeff_fin c i
  · intro b _
    obtain ⟨hBm, hBd⟩ := monicOf_monic_natDegree (n - j) b
    obtain ⟨hm, hd⟩ := monic_h_add hdeg hjn hC hCj hBm hBd
    show (fun i : Fin (n - j) => ((monicOf n (fun i : Fin n => (h + C * monicOf (n - j) b).coeff i) - h) /ₘ
      C).coeff i) = b
    rw [monicOf_of_coeff hm hd, show h + C * monicOf (n - j) b - h = C * monicOf (n - j) b by ring,
      mul_divByMonic_cancel_left _ hC]
    funext i; exact monicOf_coeff_fin b i
  · intro c hc
    have hd := (mem_filter.1 hc).2
    obtain ⟨e, hm, hdq⟩ := hquot c hd
    show f (monicOf n c) = f (h + C * monicOf (n - j) (fun i : Fin (n - j) =>
      ((monicOf n c - h) /ₘ C).coeff i))
    rw [monicOf_of_coeff hm hdq, show h + C * ((monicOf n c - h) /ₘ C) = monicOf n c by rw [← e]; ring]

theorem eq_pow_of_polyLambda_ne_zero {f : F[X]} (hf : f.Monic) (h : polyLambda f ≠ 0) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ ∃ k : ℕ, 1 ≤ k ∧ f = P ^ k := by
  obtain ⟨P, hP, hnorm, k, hk, hfac⟩ := exists_of_polyLambda_ne_zero h
  have hPm : P.Monic := by rw [← hnorm]; exact Polynomial.monic_normalize hP.ne_zero
  refine ⟨P, hPm, hP, k, hk, ?_⟩
  rw [← prod_normalizedFactors_of_monic hf, hfac, Multiset.prod_replicate]

theorem eq_of_dvd_pow {R P : F[X]} (hRm : R.Monic) (hRi : Irreducible R) (hPm : P.Monic) (hPi : Irreducible P)
    {k : ℕ} (hd : R ∣ P ^ k) : R = P :=
  Polynomial.eq_of_monic_of_associated hRm hPm (hRi.associated_of_dvd hPi (hRi.prime.dvd_of_dvd_pow hd))

/-- **A nonzero pair is prime to `h`**: `Λ(F) Λ(F + h) ≠ 0`, `F ∈ M_n`, `0 ≠ h`, `deg h < n` give `(F, h) = 1`. -/
theorem isCoprime_of_lambda_pair {n : ℕ} {f h : F[X]} (hf : f.Monic) (hfd : f.natDegree = n) (hh : h ≠ 0)
    (hdeg : h.natDegree < n) (h1 : polyLambda f ≠ 0) (h2 : polyLambda (f + h) ≠ 0) : IsCoprime f h := by
  have hlt : h.degree < f.degree := by
    rw [degree_eq_natDegree hf.ne_zero, hfd]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hdeg)
  have hgm : (f + h).Monic := hf.add_of_left hlt
  have hgd : (f + h).natDegree = n := by rw [natDegree_add_eq_left_of_degree_lt hlt, hfd]
  obtain ⟨P, hPm, hPi, a, ha, hfa⟩ := eq_pow_of_polyLambda_ne_zero hf h1
  obtain ⟨P', hP'm, hP'i, b, hb, hgb⟩ := eq_pow_of_polyLambda_ne_zero hgm h2
  by_contra hnc
  rw [isCoprime_iff_primes hh] at hnc
  push Not at hnc
  obtain ⟨R, hR, hRf⟩ := hnc
  obtain ⟨hRm, hRi⟩ := monic_irreducible_of_mem_primeDivisors hR
  have hRh : R ∣ h := dvd_of_mem_normalizedFactors (mem_primeDivisors.1 hR)
  have e1 : R = P := eq_of_dvd_pow hRm hRi hPm hPi (hfa ▸ hRf)
  have e2 : R = P' := eq_of_dvd_pow hRm hRi hP'm hP'i (hgb ▸ dvd_add hRf hRh)
  have hP1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos hPi
  have hdeg1 : a * P.natDegree = n := by rw [← hfd, hfa, natDegree_pow]
  have hdeg2 : b * P.natDegree = n := by rw [← hgd, hgb, ← e2, e1, natDegree_pow]
  have hab : a = b := by
    have := hdeg1.trans hdeg2.symm
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  apply hh
  have : f + h = f := by rw [hgb, ← e2, e1, ← hab, ← hfa]
  linear_combination this

open Classical in
/-- `Y_j(h) = Σ_{C ∈ M_j, (C,h)=1} μ(C) Σ_{B ∈ M_{n−j}, (B,h)=1} Λ(h + CB)`. -/
def ySum (n : ℕ) (h : F[X]) (j : ℕ) : ℝ :=
  ∑ c : Fin j → F, (if IsCoprime (monicOf j c) h then (polyMoebius (monicOf j c) : ℝ) else 0) *
    ∑ b : Fin (n - j) → F, (if IsCoprime (monicOf (n - j) b) h then
      (polyLambda (h + monicOf j c * monicOf (n - j) b) : ℝ) else 0)

theorem longSum_eq (n : ℕ) (h : F[X]) : longSum F n h = ∑ j ∈ Ioc (101 * n / 200) n, (j : ℝ) * ySum n h j :=
  rfl

open Classical in
/-- **The expansion (1)**: `S_n(h) = −Σ_{j ≤ n} j Y_j(h)`. -/
theorem twinSum_eq {n : ℕ} {h : F[X]} (hh : h ≠ 0) (hdeg : h.natDegree < n) :
    (twinSum F n h : ℝ) = -∑ j ∈ range (n + 1), (j : ℝ) * ySum n h j := by
  classical
  -- `Λ(F)Λ(F + h) = Λ(F) · [(F, h) = 1] Λ(F + h)`
  have hpair : ∀ c : Fin n → F, (polyLambda (monicOf n c) : ℝ) * polyLambda (monicOf n c + h) =
      (polyLambda (monicOf n c) : ℝ) *
        (if IsCoprime (monicOf n c) h then (polyLambda (monicOf n c + h) : ℝ) else 0) := by
    intro c
    obtain ⟨hFm, hFd⟩ := monicOf_monic_natDegree n c
    split_ifs with hc
    · rfl
    · by_cases h1 : polyLambda (monicOf n c) = 0
      · rw [h1]; simp
      · by_cases h2 : polyLambda (monicOf n c + h) = 0
        · rw [h2]; simp
        · exact absurd (isCoprime_of_lambda_pair hFm hFd hh hdeg h1 h2) hc
  -- the von Mangoldt identity on each `F`
  have hlam : ∀ c : Fin n → F, (polyLambda (monicOf n c) : ℝ) = -∑ j ∈ range (n + 1), (j : ℝ) *
      ∑ e : Fin j → F, (if monicOf j e ∣ monicOf n c then (polyMoebius (monicOf j e) : ℝ) else 0) := by
    intro c
    obtain ⟨hFm, hFd⟩ := monicOf_monic_natDegree n c
    rw [polyLambda_eq_neg_sum hFm, hFd]
  -- the divisors `C ∣ F` as `F = CB`
  have hdiv : ∀ j ∈ range (n + 1), ∀ e : Fin j → F,
      (∑ c : Fin n → F, (if monicOf j e ∣ monicOf n c then (1 : ℝ) else 0) *
        (if IsCoprime (monicOf n c) h then (polyLambda (monicOf n c + h) : ℝ) else 0)) =
      (if IsCoprime (monicOf j e) h then (1 : ℝ) else 0) *
        ∑ b : Fin (n - j) → F, (if IsCoprime (monicOf (n - j) b) h then
          (polyLambda (h + monicOf j e * monicOf (n - j) b) : ℝ) else 0) := by
    intro j hj e
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    obtain ⟨hCm, hCd⟩ := monicOf_monic_natDegree j e
    have := sum_affine hjn hCm hCd (h := 0) (by simp; omega)
      (fun G => if IsCoprime G h then (polyLambda (G + h) : ℝ) else 0)
    simp only [zero_add, sub_zero] at this
    rw [show (∑ c : Fin n → F, (if monicOf j e ∣ monicOf n c then (1 : ℝ) else 0) *
        (if IsCoprime (monicOf n c) h then (polyLambda (monicOf n c + h) : ℝ) else 0)) =
        ∑ c : Fin n → F, (if monicOf j e ∣ monicOf n c then
          (if IsCoprime (monicOf n c) h then (polyLambda (monicOf n c + h) : ℝ) else 0) else 0) from
      Finset.sum_congr rfl fun c _ => by split_ifs <;> simp, ← this, mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show monicOf j e * monicOf (n - j) b + h = h + monicOf j e * monicOf (n - j) b by ring]
    by_cases hC : IsCoprime (monicOf j e) h <;> by_cases hB : IsCoprime (monicOf (n - j) b) h <;>
      simp [hC, hB, IsCoprime.mul_left_iff]
  -- assemble
  unfold twinSum ySum
  push_cast
  rw [Finset.sum_congr rfl fun c _ => hpair c]
  have step1 : ∀ c : Fin n → F, (polyLambda (monicOf n c) : ℝ) *
      (if IsCoprime (monicOf n c) h then (polyLambda (monicOf n c + h) : ℝ) else 0) =
      -∑ j ∈ range (n + 1), ∑ e : Fin j → F, ((j : ℝ) * polyMoebius (monicOf j e)) *
        ((if monicOf j e ∣ monicOf n c then (1 : ℝ) else 0) *
          (if IsCoprime (monicOf n c) h then (polyLambda (monicOf n c + h) : ℝ) else 0)) := by
    intro c
    rw [hlam c, neg_mul, sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sum, sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun c _ => step1 c, sum_neg_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm, mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← mul_sum, hdiv j hj e]
  split_ifs <;> ring

theorem sum_range_split (n J : ℕ) (hJ : J ≤ n) (g : ℕ → ℝ) :
    ∑ j ∈ range (n + 1), g j = g 0 + ∑ j ∈ Icc 1 J, g j + ∑ j ∈ Ioc J n, g j := by
  rw [range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ n + 1),
    ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ J + 1) (by omega : J + 1 ≤ n + 1),
    Finset.Ico_add_one_right_eq_Icc, Finset.Ico_add_one_add_one_eq_Ioc]
  simp only [Nat.Ico_zero_eq_range, range_one, sum_singleton]
  ring

/-- **The split at `J = ⌊101n/200⌋`**: `S_n(h) = −Σ_{1 ≤ j ≤ J} j Y_j − longSum n h`. -/
theorem twinSum_split {n : ℕ} {h : F[X]} (hh : h ≠ 0) (hdeg : h.natDegree < n) :
    (twinSum F n h : ℝ) = -(∑ j ∈ Icc 1 (101 * n / 200), (j : ℝ) * ySum n h j) - longSum F n h := by
  rw [twinSum_eq hh hdeg, sum_range_split n (101 * n / 200) (by omega), longSum_eq]
  simp
  ring

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.sum_affine
#print axioms RH.TwinEveryDegree.isCoprime_of_lambda_pair
#print axioms RH.TwinEveryDegree.twinSum_eq
#print axioms RH.TwinEveryDegree.twinSum_split
