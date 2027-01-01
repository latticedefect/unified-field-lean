import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.ASum

/-!
# Unique factorisation as a count: exponent vectors of total degree `i` number `q^i`

The identity behind Lichtman's `Π_P (1 − z^{deg P}/|P|)⁻¹ = Σ_{F monic} (z/q)^{deg F} = 1/(1 − z)` (p. 2): a monic polynomial of
degree `i ≤ N` is `Π_{deg P ≤ N} P^{m_P}` for exactly one exponent vector `m` with `Σ m_P deg P = i`.

## Here

* `PrimesUpTo F N`, the primes of degree `≤ N` as a type; `expMultiset m = Σ_P m_P • {P}`, with its counts, degree and
  factorisation.
* `expVecs N i`: the exponent vectors with entries `≤ N` and `Σ m_P deg P = i`.
* **`card_expVecs`**: `#expVecs N i = q^i` for `i ≤ N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- The primes of degree `≤ N`, as a type. -/
abbrev PrimesUpTo (N : ℕ) : Type := {P : F[X] // P ∈ primesUpTo F N}

variable {F}

/-- `Σ_P m_P • {P}`: the multiset of primes with multiplicities `m`. -/
def expMultiset {N : ℕ} (m : PrimesUpTo F N → ℕ) : Multiset F[X] := ∑ P : PrimesUpTo F N, m P • {P.1}

theorem count_expMultiset {N : ℕ} (m : PrimesUpTo F N → ℕ) (Q : F[X]) :
    (expMultiset m).count Q = ∑ P : PrimesUpTo F N, if Q = P.1 then m P else 0 := by
  unfold expMultiset
  rw [Multiset.count_sum']
  refine sum_congr rfl fun P _ => ?_
  rw [Multiset.count_nsmul, Multiset.count_singleton]
  split_ifs <;> simp

theorem count_expMultiset_self {N : ℕ} (m : PrimesUpTo F N → ℕ) (Q : PrimesUpTo F N) :
    (expMultiset m).count Q.1 = m Q := by
  rw [count_expMultiset]
  rw [Finset.sum_eq_single Q]
  · rw [if_pos rfl]
  · intro P _ hP
    rw [if_neg (fun e => hP (Subtype.ext e.symm))]
  · intro h; exact absurd (mem_univ Q) h

theorem mem_expMultiset {N : ℕ} {m : PrimesUpTo F N → ℕ} {Q : F[X]} (hQ : Q ∈ expMultiset m) :
    Q ∈ primesUpTo F N := by
  by_contra hne
  have h0 : (expMultiset m).count Q = 0 := by
    rw [count_expMultiset]
    refine sum_eq_zero fun P _ => ?_
    rw [if_neg (fun (e : Q = P.1) => hne (e ▸ P.2))]
  exact (Multiset.count_eq_zero.1 h0) hQ

theorem monic_expMultiset_prod {N : ℕ} (m : PrimesUpTo F N → ℕ) : (expMultiset m).prod.Monic := by
  have := monic_multiset_prod_of_monic (expMultiset m) id fun P hP => (mem_primesUpTo.1 (mem_expMultiset hP)).1
  simpa using this

theorem natDegree_expMultiset_prod {N : ℕ} (m : PrimesUpTo F N → ℕ) :
    (expMultiset m).prod.natDegree = ∑ P : PrimesUpTo F N, m P * P.1.natDegree := by
  have h1 := Polynomial.natDegree_multiset_prod_of_monic (expMultiset m)
    fun P hP => (mem_primesUpTo.1 (mem_expMultiset hP)).1
  have hadd : ∀ (s : Finset (PrimesUpTo F N)) (g : PrimesUpTo F N → Multiset F[X]),
      (Multiset.map natDegree (∑ P ∈ s, g P)).sum = ∑ P ∈ s, (Multiset.map natDegree (g P)).sum := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]
  rw [h1, expMultiset, hadd]
  refine sum_congr rfl fun P _ => ?_
  rw [Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton, smul_eq_mul]

theorem normalizedFactors_expMultiset_prod {N : ℕ} (m : PrimesUpTo F N → ℕ) :
    UniqueFactorizationMonoid.normalizedFactors (expMultiset m).prod = expMultiset m := by
  rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq _ fun P hP => (mem_primesUpTo.1 (mem_expMultiset hP)).2.1]
  rw [Multiset.map_congr rfl fun P hP => (mem_primesUpTo.1 (mem_expMultiset hP)).1.normalize_eq_self, Multiset.map_id']

/-- The factorisation of a monic `f` of degree `≤ N` over the primes of degree `≤ N`. -/
theorem expMultiset_count_normalizedFactors {N : ℕ} {f : F[X]} (hf : f.Monic) (hdeg : f.natDegree ≤ N) :
    expMultiset (fun P : PrimesUpTo F N => (UniqueFactorizationMonoid.normalizedFactors f).count P.1) =
      UniqueFactorizationMonoid.normalizedFactors f := by
  ext Q
  rw [count_expMultiset]
  by_cases hQ : Q ∈ primesUpTo F N
  · rw [Finset.sum_eq_single ⟨Q, hQ⟩]
    · rw [if_pos rfl]
    · intro P _ hP
      rw [if_neg (fun e => hP (Subtype.ext e.symm))]
    · intro h; exact absurd (mem_univ _) h
  · rw [sum_eq_zero fun P _ => if_neg (fun (e : Q = P.1) => hQ (e ▸ P.2))]
    symm
    rw [Multiset.count_eq_zero]
    intro hmem
    apply hQ
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hmem
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor Q hmem
    have hmon : Q.Monic := by rw [← hnorm]; exact Polynomial.monic_normalize hirr.ne_zero
    have hdvd : Q ∣ f := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
    have := Polynomial.natDegree_le_of_dvd hdvd hf.ne_zero
    exact mem_primesUpTo.2 ⟨hmon, hirr, by omega⟩

theorem prod_normalizedFactors_of_monic {f : F[X]} (hf : f.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors f).prod = f := by
  refine Polynomial.eq_of_monic_of_associated ?_ hf (UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero)
  exact monic_multiset_prod_of_monic _ _ fun P hP =>
    Polynomial.monic_normalize (UniqueFactorizationMonoid.irreducible_of_factor P hP).ne_zero

variable (F) in
/-- The exponent vectors with entries `≤ N` and total degree `Σ m_P deg P = i`. -/
def expVecs (N i : ℕ) : Finset (PrimesUpTo F N → ℕ) :=
  (Fintype.piFinset fun _ => range (N + 1)).filter fun m => ∑ P : PrimesUpTo F N, m P * P.1.natDegree = i

/-- **Unique factorisation as a count**: for `i ≤ N` there are `q^i` exponent vectors of total degree `i`. -/
theorem card_expVecs {N i : ℕ} (hi : i ≤ N) : (expVecs F N i).card = Fintype.card F ^ i := by
  classical
  rw [show Fintype.card F ^ i = (univ : Finset (Fin i → F)).card by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]]
  apply Finset.card_nbij' (fun m => fun k : Fin i => (expMultiset m).prod.coeff k)
    (fun c => fun P : PrimesUpTo F N => (UniqueFactorizationMonoid.normalizedFactors (monicOf i c)).count P.1)
  · intro m _; exact Finset.mem_coe.2 (mem_univ _)
  · intro c _
    obtain ⟨hmon, hdeg⟩ := monicOf_monic_natDegree i c
    have hfac := expMultiset_count_normalizedFactors hmon (hdeg.le.trans hi)
    simp only [Finset.mem_coe, expVecs, mem_filter, Fintype.mem_piFinset]
    refine ⟨fun P => ?_, ?_⟩
    · rw [mem_range]
      have hle : (UniqueFactorizationMonoid.normalizedFactors (monicOf i c)).count P.1 * P.1.natDegree ≤ i := by
        calc (UniqueFactorizationMonoid.normalizedFactors (monicOf i c)).count P.1 * P.1.natDegree
            ≤ ∑ Q : PrimesUpTo F N, (UniqueFactorizationMonoid.normalizedFactors (monicOf i c)).count Q.1 *
                Q.1.natDegree :=
              Finset.single_le_sum (f := fun Q : PrimesUpTo F N =>
                (UniqueFactorizationMonoid.normalizedFactors (monicOf i c)).count Q.1 * Q.1.natDegree)
                (fun _ _ => Nat.zero_le _) (mem_univ P)
          _ = (expMultiset fun Q : PrimesUpTo F N =>
                (UniqueFactorizationMonoid.normalizedFactors (monicOf i c)).count Q.1).prod.natDegree :=
              (natDegree_expMultiset_prod _).symm
          _ = i := by rw [hfac, prod_normalizedFactors_of_monic hmon, hdeg]
      have hd := natDegree_pos_of_monic_irreducible (mem_primesUpTo.1 P.2).1 (mem_primesUpTo.1 P.2).2.1
      have : (UniqueFactorizationMonoid.normalizedFactors (monicOf i c)).count P.1 ≤ i :=
        le_trans (Nat.le_mul_of_pos_right _ hd) hle
      omega
    · rw [← natDegree_expMultiset_prod, hfac, prod_normalizedFactors_of_monic hmon, hdeg]
  · intro m hm
    rw [Finset.mem_coe, expVecs, mem_filter] at hm
    have hmon := monic_expMultiset_prod m
    have hdeg : (expMultiset m).prod.natDegree = i := by rw [natDegree_expMultiset_prod, hm.2]
    funext P
    show (UniqueFactorizationMonoid.normalizedFactors
      (monicOf i fun k : Fin i => (expMultiset m).prod.coeff k)).count P.1 = m P
    rw [monicOf_of_coeff hmon hdeg, normalizedFactors_expMultiset_prod, count_expMultiset_self]
  · intro c _
    obtain ⟨hmon, hdeg⟩ := monicOf_monic_natDegree i c
    have hfac := expMultiset_count_normalizedFactors hmon (hdeg.le.trans hi)
    funext k
    show (expMultiset fun P : PrimesUpTo F N =>
      (UniqueFactorizationMonoid.normalizedFactors (monicOf i c)).count P.1).prod.coeff k = c k
    rw [hfac, prod_normalizedFactors_of_monic hmon]
    exact monicOf_coeff_fin c k

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.card_expVecs
