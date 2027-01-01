import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.ShortAvg

/-!
# The von Mangoldt identity over `F[X]`: `Λ(N) = −Σ_{C ∣ N monic} μ(C) deg C`

Lichtman, p. 1: "`Λ(F) = −Σ_{C | F} μ(C) deg C`". Only squarefree `C` count, and they are the products of the subsets `T` of the prime
divisors of `N`; `Σ_{T ⊆ S} (−1)^{|T|} Σ_{P ∈ T} deg P = −[|S| = 1] Σ_{P ∈ S} deg P` (**`sum_powerset_signed`**).

* **`polyLambda_eq_signed`**: `Λ(N) = −Σ_{T ⊆ primeDivisors N} (−1)^{|T|} Σ_{P ∈ T} deg P` for `N ≠ 0`.
* **`sum_moebius_dvd_eq`**: `Σ_{C ∈ M_j, C ∣ N} μ(C) = Σ_{T ⊆ primeDivisors N, Σ deg = j} (−1)^{|T|}`.
* **`polyLambda_eq_neg_sum`**: for `N` monic of degree `n`, `Λ(N) = −Σ_{j ≤ n} j Σ_{C ∈ M_j, C ∣ N} μ(C)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)
open RH.TwinPrime (polyMoebius)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `Σ_{T ⊆ S} (−1)^{|T|} Σ_{P ∈ T} d_P = −[|S| = 1] Σ_{P ∈ S} d_P`. -/
theorem sum_powerset_signed {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : ι → ℝ) :
    ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * ∑ P ∈ T, d P = -(if S.card = 1 then ∑ P ∈ S, d P else 0) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_powerset_insert ha]
    have hins : ∀ T ∈ S.powerset, (-1 : ℝ) ^ (insert a T).card * ∑ P ∈ insert a T, d P =
        -((-1 : ℝ) ^ T.card * d a) - (-1 : ℝ) ^ T.card * ∑ P ∈ T, d P := by
      intro T hT
      have haT : a ∉ T := fun h => ha (mem_powerset.1 hT h)
      rw [card_insert_of_notMem haT, sum_insert haT, pow_succ]; ring
    rw [sum_congr rfl hins, sum_sub_distrib, sum_neg_distrib, ← sum_mul]
    have hpow : ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card = if S = ∅ then 1 else 0 := by
      have := Finset.sum_powerset_neg_one_pow_card (x := S)
      exact_mod_cast this
    rw [hpow]
    by_cases hS : S = ∅
    · subst hS; simp
    · have hc : (insert a S).card ≠ 1 := by
        rw [card_insert_of_notMem ha]
        have := Finset.nonempty_iff_ne_empty.2 hS
        have := this.card_pos
        omega
      rw [if_neg hS, if_neg hc]; ring

/-- **`Λ(N) = −Σ_{T ⊆ primeDivisors N} (−1)^{|T|} Σ_{P ∈ T} deg P`.** -/
theorem polyLambda_eq_signed (N : F[X]) :
    (polyLambda N : ℝ) = -∑ T ∈ (primeDivisors N).powerset, (-1 : ℝ) ^ T.card * ∑ P ∈ T, (P.natDegree : ℝ) := by
  rw [sum_powerset_signed, neg_neg]
  have hset : (haveI := Classical.decEq F[X]; (UniqueFactorizationMonoid.normalizedFactors N).toFinset) =
      primeDivisors N := by
    ext P; simp only [Multiset.mem_toFinset, mem_primeDivisors]
  unfold polyLambda
  rw [hset]
  split_ifs <;> push_cast <;> rfl

open Classical in
/-- **`Σ_{C ∈ M_j, C ∣ N} μ(C) = Σ_{T ⊆ primeDivisors N, Σ deg = j} (−1)^{|T|}`** for `N ≠ 0`. -/
theorem sum_moebius_dvd_eq {N : F[X]} (hN : N ≠ 0) (j : ℕ) :
    ∑ c : Fin j → F, (if monicOf j c ∣ N then (polyMoebius (monicOf j c) : ℝ) else 0) =
      ∑ T ∈ (primeDivisors N).powerset.filter (fun T => ∑ P ∈ T, P.natDegree = j), (-1 : ℝ) ^ T.card := by
  classical
  have hstep : (∑ c : Fin j → F, if monicOf j c ∣ N then (polyMoebius (monicOf j c) : ℝ) else 0) =
      ∑ c ∈ univ.filter (fun c : Fin j → F => Squarefree (monicOf j c) ∧ monicOf j c ∣ N),
        (polyMoebius (monicOf j c) : ℝ) := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : monicOf j c ∣ N
    · by_cases hs : Squarefree (monicOf j c)
      · rw [if_pos hc, if_pos ⟨hs, hc⟩]
      · rw [if_pos hc, if_neg (fun h' => hs h'.1), RH.TwinPrime.polyMoebius_of_not_squarefree hs]; simp
    · rw [if_neg hc, if_neg (fun h' => hc h'.2)]
  refine hstep.trans ?_
  apply Finset.sum_nbij' (fun c => primeDivisors (monicOf j c)) (fun T => fun k : Fin j => (∏ P ∈ T, P).coeff k)
  · intro c hc
    rw [mem_filter] at hc
    obtain ⟨-, hs, hdvd⟩ := hc
    obtain ⟨hmon, hdeg⟩ := monicOf_monic_natDegree j c
    have hprod := prod_primeDivisors_of_squarefree hmon hs
    have hT : ∀ P ∈ primeDivisors (monicOf j c), P.Monic ∧ Irreducible P :=
      fun P hP => monic_irreducible_of_mem_primeDivisors hP
    rw [mem_filter, mem_powerset]
    refine ⟨fun P hP => ?_, ?_⟩
    · have hPC : P ∣ monicOf j c := by rw [← hprod]; exact Finset.dvd_prod_of_mem _ hP
      exact mem_primeDivisors_of_dvd hN (hT P hP).1 (hT P hP).2 (hPC.trans hdvd)
    · rw [← natDegree_prod_finset hT, hprod, hdeg]
  · intro T hT
    rw [mem_filter, mem_powerset] at hT
    obtain ⟨hsub, hsum⟩ := hT
    have hT' : ∀ P ∈ T, P.Monic ∧ Irreducible P := fun P hP => monic_irreducible_of_mem_primeDivisors (hsub hP)
    have hmon : (∏ P ∈ T, P).Monic := monic_prod_of_monic _ _ fun P hP => (hT' P hP).1
    have hdeg : (∏ P ∈ T, P).natDegree = j := by rw [natDegree_prod_finset hT', hsum]
    rw [mem_filter, monicOf_of_coeff hmon hdeg]
    refine ⟨mem_univ _, squarefree_prod hT', ?_⟩
    refine Finset.prod_dvd_of_coprime (fun P hP Q hQ hPQ => ?_) (fun P hP => ?_)
    · exact isCoprime_of_monic_irreducible (hT' P hP) (hT' Q hQ) hPQ
    · have hPN := hsub hP
      rw [mem_primeDivisors] at hPN
      exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPN
  · intro c hc
    rw [mem_filter] at hc
    obtain ⟨hmon, -⟩ := monicOf_monic_natDegree j c
    show (fun k : Fin j => (∏ P ∈ primeDivisors (monicOf j c), P).coeff k) = c
    rw [prod_primeDivisors_of_squarefree hmon hc.2.1]
    funext k
    exact monicOf_coeff_fin c k
  · intro T hT
    rw [mem_filter, mem_powerset] at hT
    obtain ⟨hsub, hsum⟩ := hT
    have hT' : ∀ P ∈ T, P.Monic ∧ Irreducible P := fun P hP => monic_irreducible_of_mem_primeDivisors (hsub hP)
    have hmon : (∏ P ∈ T, P).Monic := monic_prod_of_monic _ _ fun P hP => (hT' P hP).1
    have hdeg : (∏ P ∈ T, P).natDegree = j := by rw [natDegree_prod_finset hT', hsum]
    show primeDivisors (monicOf j fun k : Fin j => (∏ P ∈ T, P).coeff k) = T
    rw [monicOf_of_coeff hmon hdeg, primeDivisors_prod hT']
  · intro c hc
    rw [mem_filter] at hc
    obtain ⟨hmon, -⟩ := monicOf_monic_natDegree j c
    have hT : ∀ P ∈ primeDivisors (monicOf j c), P.Monic ∧ Irreducible P :=
      fun P hP => monic_irreducible_of_mem_primeDivisors hP
    have := polyMoebius_prod hT
    rw [prod_primeDivisors_of_squarefree hmon hc.2.1] at this
    rw [this]; push_cast; rfl

open Classical in
/-- **The von Mangoldt identity**: for `N` monic of degree `n`, `Λ(N) = −Σ_{j ≤ n} j Σ_{C ∈ M_j, C ∣ N} μ(C)`. -/
theorem polyLambda_eq_neg_sum {N : F[X]} (hN : N.Monic) :
    (polyLambda N : ℝ) = -∑ j ∈ range (N.natDegree + 1), (j : ℝ) *
      ∑ c : Fin j → F, (if monicOf j c ∣ N then (polyMoebius (monicOf j c) : ℝ) else 0) := by
  classical
  rw [polyLambda_eq_signed N]
  congr 1
  simp_rw [sum_moebius_dvd_eq hN.ne_zero, mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (primeDivisors N).powerset) (t := range (N.natDegree + 1))
    (g := fun T => ∑ P ∈ T, P.natDegree)]
  · refine sum_congr rfl fun j _ => ?_
    refine sum_congr rfl fun T hT => ?_
    rw [mem_filter] at hT
    rw [← hT.2]; push_cast; rw [Finset.sum_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _
  · intro T hT
    rw [mem_powerset] at hT
    rw [mem_range]
    have := (sum_le_sum_of_subset hT : ∑ P ∈ T, P.natDegree ≤ ∑ P ∈ primeDivisors N, P.natDegree)
    have := sum_natDegree_primeDivisors_le hN.ne_zero
    omega

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.polyLambda_eq_signed
#print axioms RH.TwinEveryDegree.polyLambda_eq_neg_sum
