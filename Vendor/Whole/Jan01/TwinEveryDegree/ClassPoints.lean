import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.PrimePoly

/-!
# (I), the elementary step: `S_a(1)` counts the `x ∈ 𝔽_{qⁿ}` whose characteristic polynomial is `≡ a (mod g)`

Tom, 2027-01-01: "do (I) and (II)", "okay last ditch effort to solve".

Lichtman's Prop. 1 (p. 3) reads `S_a(1) = Σ_{F monic, deg n, F ≡ a (g)} Λ(F)` as a twisted point count on the ordered-root cover
`X_a = {(x₁, …, xₙ) : Π (T − xᵢ) ≡ a (mod g)}`: the points fixed by `σ ∘ Fr`, `σ` an `n`-cycle, are `(x, x^q, …, x^{q^{n−1}})` with
`x ∈ 𝔽_{qⁿ}`. Here that count, with no cohomology: for any field `L ⊇ F` of degree `n`,

* **`sum_polyLambda_mul`**: `Σ_{F monic, deg n} Λ(F) w(F) = Σ_{P monic irreducible, deg P ∣ n} deg P · w(P^{n/deg P})` for every weight `w`
  (the prime polynomial theorem `sum_polyLambda_monicOf` with a weight);
* **`card_minpoly_eq`**: exactly `deg P` elements of `L` have minimal polynomial `P`, when `deg P ∣ n`;
* **`progSum_eq_card`**: `S_a(1) = #{x ∈ L : (minpoly x)^{n / deg} ≡ a (mod g)}`; `(minpoly x)^{n/deg}` is the characteristic
  polynomial of `x` over `F`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- **The prime polynomial theorem with a weight.** -/
theorem sum_polyLambda_mul (n : ℕ) (hn : 1 ≤ n) (w : F[X] → ℕ) (S : Finset F[X])
    (hmemS : ∀ P, P ∈ S ↔ Irreducible P ∧ P.Monic ∧ P.natDegree ∣ n) :
    ∑ c : Fin n → F, polyLambda (monicOf n c) * w (monicOf n c) =
      ∑ P ∈ S, P.natDegree * w (P ^ (n / P.natDegree)) := by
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
    have hc' : polyLambda (monicOf n c) ≠ 0 := fun h => hc (by rw [h, zero_mul])
    have hw : w (monicOf n c) ≠ 0 := fun h => hc (by rw [h, mul_zero])
    obtain ⟨P, hP, hnorm, k, hk, hnf⟩ := exists_of_polyLambda_ne_zero hc'
    obtain ⟨hfm, hfd⟩ := monicOf_monic_natDegree n c
    have hPm : P.Monic := (normalize_eq_self_iff_monic hP.ne_zero).1 hnorm
    have hfeq : monicOf n c = P ^ k := by
      have h := UniqueFactorizationMonoid.prod_normalizedFactors hfm.ne_zero
      rw [hnf, Multiset.prod_replicate] at h
      exact (eq_of_monic_of_associated (hPm.pow k) hfm h).symm
    have hdeg : k * P.natDegree = n := by rw [← hPm.natDegree_pow, ← hfeq, hfd]
    have hd : P.natDegree ∣ n := ⟨k, by rw [← hdeg, mul_comm]⟩
    have hkd : n / P.natDegree = k := by rw [← hdeg, Nat.mul_div_cancel _ hP.natDegree_pos]
    refine ⟨P, (hmemS P).2 ⟨hP, hPm, hd⟩, ?_, ?_⟩
    · rw [hkd, ← hfeq]
      exact mul_ne_zero hP.natDegree_pos.ne' hw
    · funext j
      rw [hkd, ← hfeq, monicOf_coeff_fin]
  · intro P hPS _
    obtain ⟨hP, hm, hd⟩ := (hmemS P).1 hPS
    obtain ⟨hpm, hpd, hk⟩ := pow_div_natDegree hP hm hn hd
    rw [monicOf_of_coeff hpm hpd, polyLambda_pow hP hm hk]

/-- **`S_a(1)` as a sum over the primes of degree dividing `n`.** -/
theorem progSum_eq_sum (n : ℕ) (hn : 1 ≤ n) (g a : F[X]) (S : Finset F[X])
    (hmemS : ∀ P, P ∈ S ↔ Irreducible P ∧ P.Monic ∧ P.natDegree ∣ n) :
    progSum F n g a = ∑ P ∈ S, P.natDegree * (if P ^ (n / P.natDegree) %ₘ g = a %ₘ g then 1 else 0) := by
  rw [← sum_polyLambda_mul n hn (fun f => if f %ₘ g = a %ₘ g then 1 else 0) S hmemS, progSum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

variable {L : Type} [Field L] [Fintype L] [DecidableEq L] [Algebra F L]

/-- `X^{|L|} − X` splits in `L`. -/
theorem splits_X_pow_card_sub_X' : (X ^ Fintype.card L - X : L[X]).Splits := by
  have hq : 1 < Fintype.card L := Fintype.one_lt_card
  rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq L hq]
  rfl

/-- **Exactly `deg P` elements of `L` have minimal polynomial `P`**, for `P` monic irreducible with `deg P ∣ [L : F]`. -/
theorem card_minpoly_eq {P : F[X]} (hP : Irreducible P) (hm : P.Monic) (hd : P.natDegree ∣ Module.finrank F L) :
    (Finset.univ.filter fun x : L => minpoly F x = P).card = P.natDegree := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hn0 : Module.finrank F L ≠ 0 := Module.finrank_pos.ne'
  -- `P ∣ X^{qⁿ} − X`, and that polynomial, mapped to `L`, is `X^{|L|} − X`
  have hdvd : P ∣ X ^ Fintype.card F ^ Module.finrank F L - X := by
    have h := (hP.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := Module.finrank F L)).1 hd
    rwa [Nat.card_eq_fintype_card] at h
  have hsplit : (P.map (algebraMap F L)).Splits := by
    have hmap : (X ^ Fintype.card F ^ Module.finrank F L - X : F[X]).map (algebraMap F L) =
        X ^ Fintype.card L - X := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Module.card_eq_pow_finrank (K := F) (V := L)]
    have hne : (X ^ Fintype.card L - X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L Fintype.one_lt_card
    exact Splits.of_dvd splits_X_pow_card_sub_X' hne (hmap ▸ Polynomial.map_dvd _ hdvd)
  have hsep : P.Separable := PerfectField.separable_of_irreducible hP
  rw [← card_rootSet_eq_natDegree hsep hsplit, ← Set.toFinset_card]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, mem_rootSet]
  constructor
  · rintro rfl
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), minpoly.aeval F x⟩
  · rintro ⟨-, hx⟩
    exact (minpoly.eq_of_irreducible_of_monic hP hx hm).symm

/-- **`S_a(1)` counts the elements of `𝔽_{qⁿ}` whose characteristic polynomial is `≡ a (mod g)`.** For `L ⊇ F` of degree `n ≥ 1`:
`Σ_{F monic, deg n, F ≡ a (g)} Λ(F) = #{x ∈ L : (minpoly x)^{n / deg minpoly x} ≡ a (mod g)}`. -/
theorem progSum_eq_card (n : ℕ) (hn : 1 ≤ n) (hL : Module.finrank F L = n) (g a : F[X]) :
    progSum F n g a =
      (Finset.univ.filter fun x : L => (minpoly F x) ^ (n / (minpoly F x).natDegree) %ₘ g = a %ₘ g).card := by
  classical
  obtain ⟨S, hmemS, -⟩ := sum_natDegree_irreducible_dvd F n hn
  rw [progSum_eq_sum n hn g a S hmemS]
  have hmap : ∀ x ∈ (Finset.univ.filter fun x : L => (minpoly F x) ^ (n / (minpoly F x).natDegree) %ₘ g = a %ₘ g),
      minpoly F x ∈ S := by
    intro x _
    have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
    refine (hmemS _).2 ⟨minpoly.irreducible hx, minpoly.monic hx, ?_⟩
    rw [← hL]
    exact minpoly.degree_dvd hx
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun P hP => ?_
  obtain ⟨hPi, hPm, hPd⟩ := (hmemS P).1 hP
  rw [Finset.filter_filter]
  by_cases hc : P ^ (n / P.natDegree) %ₘ g = a %ₘ g
  · rw [if_pos hc, mul_one, ← card_minpoly_eq (L := L) hPi hPm (hL ▸ hPd)]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨by rw [h]; exact hc, h⟩
    · exact fun h => h.2
  · rw [if_neg hc, mul_zero, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨h1, h2⟩
    exact hc (h2 ▸ h1)

end RH.TwinEveryDegree

end

#print axioms RH.TwinEveryDegree.sum_polyLambda_mul
#print axioms RH.TwinEveryDegree.card_minpoly_eq
#print axioms RH.TwinEveryDegree.progSum_eq_card
