import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.Defs

/-! # The prime polynomial theorem: `Σ_{F monic, deg n} Λ(F) = qⁿ`

For a finite field `F` with `q` elements and `n ≥ 1`, the von Mangoldt function `polyLambda` summed over the monic polynomials
of degree `n` (written `monicOf n c`, `RH.ChowlaAll.monicOf`) is `qⁿ` (`sum_polyLambda_monicOf`), Gauss's count.

The proof: `X^{qⁿ} − X` is separable (`galois_poly_separable`), hence squarefree, so its normalized factors are distinct; an
irreducible `P` divides it exactly when `deg P ∣ n` (`Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`); comparing
degrees in its factorisation, `Σ_{P monic irreducible, deg P ∣ n} deg P = qⁿ` (`sum_natDegree_irreducible_dvd`). On the other
side `Λ(f) ≠ 0` for a monic `f` of degree `n` exactly when `f = Pᵃ`, `a = n / deg P` (`exists_of_polyLambda_ne_zero`), and then
`Λ(f) = deg P` (`polyLambda_pow`); `P ↦ P^{n / deg P}` is the bijection between the two sums.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

section helpers

variable {F}

omit [Fintype F] [DecidableEq F] in
/-- The coefficient of `monicOf n c` at `j < n` is `c j`. -/
theorem monicOf_coeff_fin {n : ℕ} (c : Fin n → F) (j : Fin n) : (monicOf n c).coeff j = c j := by
  rw [monicOf, coeff_add, coeff_X_pow, if_neg (Nat.ne_of_lt j.isLt), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [if_neg]
    exact fun h => hi (Fin.ext h).symm
  · simp

omit [Fintype F] [DecidableEq F] in
/-- `monicOf n c` is monic of degree `n`. -/
theorem monicOf_monic_natDegree (n : ℕ) (c : Fin n → F) :
    (monicOf n c).Monic ∧ (monicOf n c).natDegree = n := by
  have hlt : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).degree < (X ^ n : F[X]).degree := by
    rw [degree_X_pow]; exact degree_sum_fin_lt c
  refine ⟨(monic_X_pow n).add_of_left hlt, ?_⟩
  rw [monicOf, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

omit [Fintype F] [DecidableEq F] in
/-- A monic `f` of degree `n` is `monicOf n` of its lower coefficients. -/
theorem monicOf_of_coeff {n : ℕ} {f : F[X]} (hm : f.Monic) (hd : f.natDegree = n) :
    monicOf n (fun i : Fin n => f.coeff i) = f := by
  subst hd
  rw [monicOf, Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]
  exact hm.as_sum.symm

omit [Fintype F] in
/-- **`Λ` of a prime power**: `Λ(Pᵏ) = deg P` for `P` monic irreducible and `k ≥ 1`. -/
theorem polyLambda_pow {P : F[X]} (hP : Irreducible P) (hm : P.Monic) {k : ℕ} (hk : 1 ≤ k) :
    polyLambda (P ^ k) = P.natDegree := by
  have hnf : UniqueFactorizationMonoid.normalizedFactors (P ^ k) = Multiset.replicate k P := by
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hP, hm.normalize_eq_self,
      Multiset.nsmul_singleton]
  have hk0 : k ≠ 0 := by omega
  unfold polyLambda
  rw [hnf]
  simp [Multiset.toFinset_replicate, hk0]

omit [Fintype F] in
/-- **Where `Λ` does not vanish**: if `Λ(f) ≠ 0`, the normalized factors of `f` are `k ≥ 1` copies of one normalized
irreducible `P`. -/
theorem exists_of_polyLambda_ne_zero {f : F[X]} (h : polyLambda f ≠ 0) :
    ∃ P : F[X], Irreducible P ∧ normalize P = P ∧ ∃ k : ℕ, 1 ≤ k ∧
      UniqueFactorizationMonoid.normalizedFactors f = Multiset.replicate k P := by
  unfold polyLambda at h
  split_ifs at h with hcard
  · obtain ⟨P, hP⟩ := Finset.card_eq_one.1 hcard
    have hiff : ∀ b, b ∈ UniqueFactorizationMonoid.normalizedFactors f ↔ b = P := by
      intro b
      have hb := Finset.ext_iff.1 hP b
      simpa only [Multiset.mem_toFinset, Finset.mem_singleton] using hb
    have hmem : ∀ b ∈ UniqueFactorizationMonoid.normalizedFactors f, b = P := fun b hb => (hiff b).1 hb
    have hPmem : P ∈ UniqueFactorizationMonoid.normalizedFactors f := (hiff P).2 rfl
    refine ⟨P, UniqueFactorizationMonoid.irreducible_of_normalized_factor P hPmem,
      UniqueFactorizationMonoid.normalize_normalized_factor P hPmem, _, ?_,
      Multiset.eq_replicate_card.2 hmem⟩
    exact Multiset.card_pos_iff_exists_mem.2 ⟨P, hPmem⟩
  · exact absurd rfl h

omit [Fintype F] [DecidableEq F] in
/-- For `P` monic irreducible with `deg P ∣ n`, `n ≥ 1`: `P^{n / deg P}` is monic of degree `n`, and `n / deg P ≥ 1`. -/
theorem pow_div_natDegree {P : F[X]} (hP : Irreducible P) (hm : P.Monic) {n : ℕ} (hn : 1 ≤ n)
    (hd : P.natDegree ∣ n) :
    (P ^ (n / P.natDegree)).Monic ∧ (P ^ (n / P.natDegree)).natDegree = n ∧ 1 ≤ n / P.natDegree := by
  refine ⟨hm.pow _, ?_, ?_⟩
  · rw [hm.natDegree_pow, Nat.div_mul_cancel hd]
  · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) hP.natDegree_pos

end helpers

/-- **The monic irreducible factors of `X^{qⁿ} − X`**: its normalized factors are exactly the monic irreducible `P` with
`deg P ∣ n`, each once, and their degrees add up to `qⁿ`. -/
theorem sum_natDegree_irreducible_dvd (n : ℕ) (hn : 1 ≤ n) :
    ∃ S : Finset F[X], (∀ P, P ∈ S ↔ Irreducible P ∧ P.Monic ∧ P.natDegree ∣ n) ∧
      ∑ P ∈ S, P.natDegree = Fintype.card F ^ n := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hn0 : n ≠ 0 := by omega
  obtain ⟨G, hG⟩ : ∃ G : F[X], G = X ^ Fintype.card F ^ n - X := ⟨_, rfl⟩
  have hG0 : G ≠ 0 := hG ▸ FiniteField.X_pow_card_pow_sub_X_ne_zero F hn0 hq
  have hGdeg : G.natDegree = Fintype.card F ^ n := hG ▸ FiniteField.X_pow_card_pow_sub_X_natDegree_eq F hn0 hq
  have hsep : G.Separable := hG ▸ galois_poly_separable (ringChar F) (Fintype.card F ^ n)
    (dvd_pow (ringChar.dvd (FiniteField.cast_card_eq_zero F)) hn0)
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors G).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hG0).1 hsep.squarefree
  have hmemG : ∀ P : F[X], P ∈ UniqueFactorizationMonoid.normalizedFactors G ↔
      Irreducible P ∧ P.Monic ∧ P.natDegree ∣ n := by
    intro P
    rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff' hG0]
    constructor
    · rintro ⟨hP, hnorm, hdvd⟩
      refine ⟨hP, (normalize_eq_self_iff_monic hP.ne_zero).1 hnorm, ?_⟩
      have h := (hP.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).2
      rw [Nat.card_eq_fintype_card, ← hG] at h
      exact h hdvd
    · rintro ⟨hP, hm, hd⟩
      refine ⟨hP, hm.normalize_eq_self, ?_⟩
      have h := (hP.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).1 hd
      rwa [Nat.card_eq_fintype_card, ← hG] at h
  refine ⟨⟨UniqueFactorizationMonoid.normalizedFactors G, hnodup⟩, fun P => hmemG P, ?_⟩
  rw [← hGdeg]
  have h1 : G.natDegree = (UniqueFactorizationMonoid.normalizedFactors G).prod.natDegree :=
    natDegree_eq_of_degree_eq
      (degree_eq_degree_of_associated (UniqueFactorizationMonoid.prod_normalizedFactors hG0)).symm
  rw [h1, natDegree_multiset_prod_of_monic _ (fun P hP => ((hmemG P).1 hP).2.1)]
  rfl

/-- **The prime polynomial theorem** (Gauss): `Σ_{F monic, deg n} Λ(F) = qⁿ` for `n ≥ 1`. -/
theorem sum_polyLambda_monicOf (n : ℕ) (hn : 1 ≤ n) :
    ∑ c : Fin n → F, polyLambda (monicOf n c) = Fintype.card F ^ n := by
  obtain ⟨S, hmemS, hsumS⟩ := sum_natDegree_irreducible_dvd F n hn
  rw [← hsumS]
  symm
  refine Finset.sum_bij_ne_zero (fun P _ _ => fun j : Fin n => (P ^ (n / P.natDegree)).coeff (j : ℕ))
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro P₁ h₁ _ P₂ h₂ _ heq
    obtain ⟨hP₁, hm₁, hd₁⟩ := (hmemS P₁).1 h₁
    obtain ⟨hP₂, hm₂, hd₂⟩ := (hmemS P₂).1 h₂
    obtain ⟨hpm₁, hpd₁, hk₁⟩ := pow_div_natDegree hP₁ hm₁ hn hd₁
    obtain ⟨hpm₂, hpd₂, hk₂⟩ := pow_div_natDegree hP₂ hm₂ hn hd₂
    have hpow := congrArg (monicOf n) heq
    rw [monicOf_of_coeff hpm₁ hpd₁, monicOf_of_coeff hpm₂ hpd₂] at hpow
    have hdvd : P₁ ∣ P₂ ^ (n / P₂.natDegree) := by
      rw [← hpow]; exact dvd_pow_self P₁ (by omega)
    have hdvd' : P₁ ∣ P₂ := hP₁.prime.dvd_of_dvd_pow hdvd
    exact eq_of_monic_of_associated hm₁ hm₂ (hP₁.associated_of_dvd hP₂ hdvd')
  · intro c _ hc
    obtain ⟨P, hP, hnorm, k, hk, hnf⟩ := exists_of_polyLambda_ne_zero hc
    obtain ⟨hfm, hfd⟩ := monicOf_monic_natDegree n c
    have hPm : P.Monic := (normalize_eq_self_iff_monic hP.ne_zero).1 hnorm
    have hfeq : monicOf n c = P ^ k := by
      have h := UniqueFactorizationMonoid.prod_normalizedFactors hfm.ne_zero
      rw [hnf, Multiset.prod_replicate] at h
      exact (eq_of_monic_of_associated (hPm.pow k) hfm h).symm
    have hdeg : k * P.natDegree = n := by rw [← hPm.natDegree_pow, ← hfeq, hfd]
    have hd : P.natDegree ∣ n := ⟨k, by rw [← hdeg, mul_comm]⟩
    have hkd : n / P.natDegree = k := by rw [← hdeg, Nat.mul_div_cancel _ hP.natDegree_pos]
    refine ⟨P, (hmemS P).2 ⟨hP, hPm, hd⟩, hP.natDegree_pos.ne', ?_⟩
    funext j
    rw [hkd, ← hfeq, monicOf_coeff_fin]
  · intro P hPS _
    obtain ⟨hP, hm, hd⟩ := (hmemS P).1 hPS
    obtain ⟨hpm, hpd, hk⟩ := pow_div_natDegree hP hm hn hd
    rw [monicOf_of_coeff hpm hpd, polyLambda_pow hP hm hk]

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.sum_polyLambda_monicOf
