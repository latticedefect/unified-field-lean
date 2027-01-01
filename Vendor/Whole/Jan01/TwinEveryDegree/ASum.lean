import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.TotientMul

/-!
# `a_j(h)` as a sum over sets of primes

Lichtman, p. 1: `A_h(z) = Σ_{(C, h) = 1} μ(C)/φ(C) z^{deg C} = Π_{P ∤ h} (1 − z^{deg P}/(|P| − 1))`, "by unique factorization". Here
its coefficients: only squarefree `C` count, `C = Π_{P ∈ T} P` for one set `T` of monic primes, and `μ(C)/φ(C) = Π_{P ∈ T} (−1/(|P| − 1))`.

## Here

* `primesUpTo F N`, the monic irreducible polynomials of degree `≤ N`.
* `normalizedFactors_prod_finset`, `primeDivisors_prod`, `squarefree_prod`, `prod_primeDivisors_of_squarefree`: a squarefree monic
  polynomial is the product of its prime divisors, and a product of distinct monic primes has exactly them as prime divisors.
* **`aSum_eq_sum_subsets`**: for `j ≤ N`,
  `a_j(h) = Σ_{T ⊆ primes of degree ≤ N, Σ_{P ∈ T} deg P = j, P ∤ h for P ∈ T} Π_{P ∈ T} (−1/(q^{deg P} − 1))`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)
open RH.TwinPrime (polyMoebius)

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- The monic irreducible polynomials of degree `≤ N`. -/
def primesUpTo (N : ℕ) : Finset F[X] := (range (N + 1)).biUnion (monicIrrDeg F)

variable {F}

theorem mem_primesUpTo {N : ℕ} {P : F[X]} :
    P ∈ primesUpTo F N ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ N := by
  unfold primesUpTo
  rw [mem_biUnion]
  constructor
  · rintro ⟨d, hd, hP⟩
    rw [mem_monicIrrDeg] at hP
    rw [mem_range] at hd
    exact ⟨hP.1, hP.2.1, by omega⟩
  · rintro ⟨hm, hi, hd⟩
    exact ⟨P.natDegree, mem_range.2 (by omega), mem_monicIrrDeg.2 ⟨hm, hi, rfl⟩⟩

theorem prod_finset_ne_zero {T : Finset F[X]} (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) : (∏ P ∈ T, P) ≠ 0 :=
  (monic_prod_of_monic _ _ fun P hP => (hT P hP).1).ne_zero

theorem normalizedFactors_prod_finset {T : Finset F[X]} (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ T, P) = T.val := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id',
    UniqueFactorizationMonoid.normalizedFactors_prod_eq _ (fun a ha => (hT a ha).2)]
  rw [Multiset.map_congr rfl (fun a ha => (hT a ha).1.normalize_eq_self), Multiset.map_id']

theorem primeDivisors_prod {T : Finset F[X]} (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    primeDivisors (∏ P ∈ T, P) = T := by
  unfold primeDivisors
  rw [normalizedFactors_prod_finset hT, Finset.val_toFinset]

theorem squarefree_prod {T : Finset F[X]} (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) : Squarefree (∏ P ∈ T, P) := by
  rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors (prod_finset_ne_zero hT),
    normalizedFactors_prod_finset hT]
  exact T.nodup

theorem prod_primeDivisors_of_squarefree {C : F[X]} (hm : C.Monic) (hs : Squarefree C) :
    ∏ P ∈ primeDivisors C, P = C := by
  have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hm.ne_zero).1 hs
  have hprod : ∏ P ∈ primeDivisors C, P = (UniqueFactorizationMonoid.normalizedFactors C).prod := by
    unfold primeDivisors
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd, Multiset.map_id']
  rw [hprod]
  refine Polynomial.eq_of_monic_of_associated ?_ hm (UniqueFactorizationMonoid.prod_normalizedFactors hm.ne_zero)
  exact monic_multiset_prod_of_monic _ _ fun P hP =>
    Polynomial.monic_normalize (UniqueFactorizationMonoid.irreducible_of_factor P hP).ne_zero

theorem natDegree_prod_finset {T : Finset F[X]} (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    (∏ P ∈ T, P).natDegree = ∑ P ∈ T, P.natDegree :=
  Polynomial.natDegree_prod_of_monic _ _ fun P hP => (hT P hP).1

theorem polyMoebius_prod {T : Finset F[X]} (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    polyMoebius (∏ P ∈ T, P) = (-1) ^ T.card := by
  rw [RH.TwinPrime.polyMoebius_of_squarefree (squarefree_prod hT), normalizedFactors_prod_finset hT]
  rfl

theorem polyTotient_prod_real {T : Finset F[X]} (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    (polyTotient (∏ P ∈ T, P) : ℝ) = ∏ P ∈ T, ((Fintype.card F : ℝ) ^ P.natDegree - 1) := by
  rw [polyTotient_prod hT, Nat.cast_prod]
  refine prod_congr rfl fun P hP => ?_
  have h1 : 1 ≤ Fintype.card F ^ P.natDegree := Nat.one_le_pow _ _ Fintype.card_pos
  rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]

/-- `μ(C)/φ(C) = Π_{P ∈ T} (−1/(q^{deg P} − 1))` at `C = Π_{P ∈ T} P`. -/
theorem moebius_div_totient_prod {T : Finset F[X]} (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) :
    (polyMoebius (∏ P ∈ T, P) : ℝ) / polyTotient (∏ P ∈ T, P) =
      ∏ P ∈ T, (-1 / ((Fintype.card F : ℝ) ^ P.natDegree - 1)) := by
  rw [polyMoebius_prod hT, polyTotient_prod_real hT, Finset.prod_div_distrib, Finset.prod_const]
  push_cast
  rfl

open Classical in
/-- **`a_j(h)` over sets of primes**: for `j ≤ N`,
`a_j(h) = Σ_{T ⊆ primes of degree ≤ N, Σ_{P ∈ T} deg P = j, P ∤ h on T} Π_{P ∈ T} (−1/(q^{deg P} − 1))`. -/
theorem aSum_eq_sum_subsets {j N : ℕ} (hjN : j ≤ N) (h : F[X]) :
    aSum F j h = ∑ T ∈ (primesUpTo F N).powerset.filter
        (fun T => ∑ P ∈ T, P.natDegree = j ∧ ∀ P ∈ T, ¬ P ∣ h),
      ∏ P ∈ T, (-1 / ((Fintype.card F : ℝ) ^ P.natDegree - 1)) := by
  classical
  unfold aSum
  -- only squarefree `C` prime to `h` count
  have hstep : (∑ c : Fin j → F, if IsCoprime (monicOf j c) h then
      (polyMoebius (monicOf j c) : ℝ) / polyTotient (monicOf j c) else 0) =
      ∑ c ∈ univ.filter (fun c : Fin j → F => Squarefree (monicOf j c) ∧ IsCoprime (monicOf j c) h),
        (polyMoebius (monicOf j c) : ℝ) / polyTotient (monicOf j c) := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : IsCoprime (monicOf j c) h
    · by_cases hs : Squarefree (monicOf j c)
      · rw [if_pos hc, if_pos ⟨hs, hc⟩]
      · rw [if_pos hc, if_neg (fun h' => hs h'.1), RH.TwinPrime.polyMoebius_of_not_squarefree hs]; simp
    · rw [if_neg hc, if_neg (fun h' => hc h'.2)]
  refine hstep.trans ?_
  apply Finset.sum_nbij' (fun c => primeDivisors (monicOf j c))
    (fun T => fun k : Fin j => (∏ P ∈ T, P).coeff k)
  · -- into the subsets
    intro c hc
    rw [mem_filter] at hc
    obtain ⟨-, hs, hcop⟩ := hc
    obtain ⟨hmon, hdeg⟩ := monicOf_monic_natDegree j c
    have hprod := prod_primeDivisors_of_squarefree hmon hs
    have hT : ∀ P ∈ primeDivisors (monicOf j c), P.Monic ∧ Irreducible P :=
      fun P hP => monic_irreducible_of_mem_primeDivisors hP
    rw [mem_filter, mem_powerset]
    refine ⟨fun P hP => ?_, ?_, fun P hP hPh => ?_⟩
    · obtain ⟨hPm, hPi⟩ := hT P hP
      refine mem_primesUpTo.2 ⟨hPm, hPi, ?_⟩
      have hdvd : P ∣ monicOf j c := by
        rw [← hprod]; exact Finset.dvd_prod_of_mem _ hP
      have := Polynomial.natDegree_le_of_dvd hdvd hmon.ne_zero
      omega
    · rw [← natDegree_prod_finset hT, hprod, hdeg]
    · have hdvd : P ∣ monicOf j c := by
        rw [← hprod]; exact Finset.dvd_prod_of_mem _ hP
      have hPc : IsCoprime P h := hcop.of_isCoprime_of_dvd_left hdvd
      exact (hT P hP).2.not_isUnit (hPc.isUnit_of_dvd' (dvd_refl P) hPh)
  · -- back to the coefficients
    intro T hT
    rw [mem_filter, mem_powerset] at hT
    obtain ⟨hsub, hsum, hndvd⟩ := hT
    have hT' : ∀ P ∈ T, P.Monic ∧ Irreducible P := fun P hP =>
      ⟨(mem_primesUpTo.1 (hsub hP)).1, (mem_primesUpTo.1 (hsub hP)).2.1⟩
    have hmon : (∏ P ∈ T, P).Monic := monic_prod_of_monic _ _ fun P hP => (hT' P hP).1
    have hdeg : (∏ P ∈ T, P).natDegree = j := by rw [natDegree_prod_finset hT', hsum]
    rw [mem_filter, monicOf_of_coeff hmon hdeg]
    refine ⟨mem_univ _, squarefree_prod hT', IsCoprime.prod_left fun P hP => ?_⟩
    exact (Irreducible.coprime_iff_not_dvd (hT' P hP).2).2 (hndvd P hP)
  · -- left inverse
    intro c hc
    rw [mem_filter] at hc
    obtain ⟨hmon, -⟩ := monicOf_monic_natDegree j c
    rw [prod_primeDivisors_of_squarefree hmon hc.2.1]
    funext k
    exact monicOf_coeff_fin c k
  · -- right inverse
    intro T hT
    rw [mem_filter, mem_powerset] at hT
    obtain ⟨hsub, hsum, -⟩ := hT
    have hT' : ∀ P ∈ T, P.Monic ∧ Irreducible P := fun P hP =>
      ⟨(mem_primesUpTo.1 (hsub hP)).1, (mem_primesUpTo.1 (hsub hP)).2.1⟩
    have hmon : (∏ P ∈ T, P).Monic := monic_prod_of_monic _ _ fun P hP => (hT' P hP).1
    have hdeg : (∏ P ∈ T, P).natDegree = j := by rw [natDegree_prod_finset hT', hsum]
    show primeDivisors (monicOf j fun k : Fin j => (∏ P ∈ T, P).coeff k) = T
    rw [monicOf_of_coeff hmon hdeg, primeDivisors_prod hT']
  · -- the values
    intro c hc
    rw [mem_filter] at hc
    obtain ⟨hmon, -⟩ := monicOf_monic_natDegree j c
    have hT : ∀ P ∈ primeDivisors (monicOf j c), P.Monic ∧ Irreducible P :=
      fun P hP => monic_irreducible_of_mem_primeDivisors hP
    rw [← moebius_div_totient_prod hT, prod_primeDivisors_of_squarefree hmon hc.2.1]

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.aSum_eq_sum_subsets
