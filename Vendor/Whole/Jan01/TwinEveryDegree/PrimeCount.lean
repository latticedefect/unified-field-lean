import Mathlib
import Vendor.Whole.Jan01.TwinEveryDegree.PrimePoly

/-!
# Counting the primes of `𝔽_q[t]`: `d π(d) ≤ q^d`, and few prime factors

The counting that Lichtman's main term uses (p. 2: "for `deg R ≤ 2n` and `R ≠ 0`, at most `Σ_{a ≤ K} q^a` primes of degree
`≤ K` divide `R`, and at most `2n/(K + 1)` others do. Hence `ω(R) = o(n)`").

## Used by name

* `sum_natDegree_irreducible_dvd` (`PrimePoly.lean`): `Σ_{P monic irreducible, deg P ∣ n} deg P = qⁿ`.
* `monicOf_monic_natDegree`, `monicOf_of_coeff` (`PrimePoly.lean`).

## Here

* `monicIrrDeg F d`, the monic irreducible polynomials of degree `d`; **`card_monicIrrDeg_mul_le`**: `d π(d) ≤ q^d`.
* `primeDivisors h`, the monic irreducible factors of `h`, each once; **`sum_natDegree_primeDivisors_le`**: their degrees add up to
  at most `deg h`; **`card_primeDivisors_le`**: `ω(h) ≤ Σ_{1 ≤ d ≤ K} π(d) + deg h/(K + 1)` for every `K`;
  **`card_primeDivisors_le_pow`**: `ω(h) ≤ q^{K+1} + deg h/(K + 1)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinEveryDegree

open RH.ChowlaAll (monicOf)

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- The monic irreducible polynomials of degree `d`. -/
def monicIrrDeg (d : ℕ) : Finset F[X] :=
  haveI := Classical.decPred (fun P : F[X] => Irreducible P)
  (univ.image (monicOf d)).filter fun P => Irreducible P

/-- The monic irreducible factors of `h`, each once. -/
def primeDivisors {F : Type} [Field F] [DecidableEq F] (h : F[X]) : Finset F[X] :=
  (UniqueFactorizationMonoid.normalizedFactors h).toFinset

variable {F}

theorem mem_monicIrrDeg {d : ℕ} {P : F[X]} :
    P ∈ monicIrrDeg F d ↔ P.Monic ∧ Irreducible P ∧ P.natDegree = d := by
  classical
  unfold monicIrrDeg
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨c, -, rfl⟩, hirr⟩
    exact ⟨(monicOf_monic_natDegree d c).1, hirr, (monicOf_monic_natDegree d c).2⟩
  · rintro ⟨hm, hirr, hd⟩
    exact ⟨⟨fun i => P.coeff i, mem_univ _, monicOf_of_coeff hm hd⟩, hirr⟩

/-- **`d π(d) ≤ q^d`.** -/
theorem card_monicIrrDeg_mul_le {d : ℕ} (hd : 1 ≤ d) : d * (monicIrrDeg F d).card ≤ Fintype.card F ^ d := by
  obtain ⟨S, hS, hsum⟩ := sum_natDegree_irreducible_dvd F d hd
  have hsub : monicIrrDeg F d ⊆ S := by
    intro P hP
    rw [mem_monicIrrDeg] at hP
    exact (hS P).2 ⟨hP.2.1, hP.1, by rw [hP.2.2]⟩
  calc d * (monicIrrDeg F d).card = ∑ P ∈ monicIrrDeg F d, P.natDegree := by
        rw [sum_congr rfl fun P hP => (mem_monicIrrDeg.1 hP).2.2, sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ P ∈ S, P.natDegree := sum_le_sum_of_subset hsub
    _ = _ := hsum

theorem card_monicIrrDeg_le {d : ℕ} (hd : 1 ≤ d) : (monicIrrDeg F d).card ≤ Fintype.card F ^ d :=
  le_trans (Nat.le_mul_of_pos_left _ hd) (card_monicIrrDeg_mul_le hd)

theorem mem_primeDivisors {h P : F[X]} : P ∈ primeDivisors h ↔ P ∈ UniqueFactorizationMonoid.normalizedFactors h :=
  Multiset.mem_toFinset

theorem monic_irreducible_of_mem_primeDivisors {h P : F[X]} (hP : P ∈ primeDivisors h) : P.Monic ∧ Irreducible P := by
  rw [mem_primeDivisors] at hP
  have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP
  have hn := UniqueFactorizationMonoid.normalize_normalized_factor P hP
  refine ⟨?_, hirr⟩
  rw [← hn]
  exact Polynomial.monic_normalize hirr.ne_zero

theorem natDegree_pos_of_monic_irreducible {P : F[X]} (hm : P.Monic) (hirr : Irreducible P) : 1 ≤ P.natDegree := by
  refine Nat.one_le_iff_ne_zero.2 fun h0 => hirr.not_isUnit ?_
  rw [Polynomial.eq_one_of_monic_natDegree_zero hm h0]
  exact isUnit_one

theorem prod_primeDivisors_dvd {h : F[X]} (hh : h ≠ 0) : (∏ P ∈ primeDivisors h, P) ∣ h := by
  have h1 : (∏ P ∈ primeDivisors h, P) = ((UniqueFactorizationMonoid.normalizedFactors h).dedup).prod := by
    rw [primeDivisors, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.map_id']
  rw [h1]
  exact (Multiset.prod_dvd_prod_of_le (Multiset.dedup_le _)).trans
    (UniqueFactorizationMonoid.prod_normalizedFactors hh).dvd

/-- **The prime factors of `h` have degrees adding up to at most `deg h`.** -/
theorem sum_natDegree_primeDivisors_le {h : F[X]} (hh : h ≠ 0) :
    ∑ P ∈ primeDivisors h, P.natDegree ≤ h.natDegree := by
  have hmon : ∀ P ∈ primeDivisors h, P.Monic := fun P hP => (monic_irreducible_of_mem_primeDivisors hP).1
  rw [← Polynomial.natDegree_prod_of_monic _ _ hmon]
  exact Polynomial.natDegree_le_of_dvd (prod_primeDivisors_dvd hh) hh

/-- **`ω(h) ≤ Σ_{1 ≤ d ≤ K} π(d) + deg h/(K + 1)`.** -/
theorem card_primeDivisors_le {h : F[X]} (hh : h ≠ 0) (K : ℕ) :
    (primeDivisors h).card ≤ ∑ d ∈ Icc 1 K, (monicIrrDeg F d).card + h.natDegree / (K + 1) := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := primeDivisors h) (fun P : F[X] => P.natDegree ≤ K)
  rw [← hsplit]
  apply add_le_add
  · calc ((primeDivisors h).filter fun P => P.natDegree ≤ K).card
          ≤ ((Icc 1 K).biUnion fun d => monicIrrDeg F d).card := by
            apply card_le_card
            intro P hP
            rw [mem_filter] at hP
            obtain ⟨hm, hirr⟩ := monic_irreducible_of_mem_primeDivisors hP.1
            rw [mem_biUnion]
            exact ⟨P.natDegree, mem_Icc.2 ⟨natDegree_pos_of_monic_irreducible hm hirr, hP.2⟩,
              mem_monicIrrDeg.2 ⟨hm, hirr, rfl⟩⟩
      _ ≤ _ := card_biUnion_le
  · have hb : ((primeDivisors h).filter fun P => ¬ P.natDegree ≤ K).card * (K + 1) ≤ h.natDegree := by
      calc ((primeDivisors h).filter fun P => ¬ P.natDegree ≤ K).card * (K + 1)
          = ∑ P ∈ (primeDivisors h).filter (fun P => ¬ P.natDegree ≤ K), (K + 1) := by
            rw [sum_const, smul_eq_mul]
        _ ≤ ∑ P ∈ (primeDivisors h).filter (fun P => ¬ P.natDegree ≤ K), P.natDegree :=
            sum_le_sum fun P hP => by rw [mem_filter] at hP; omega
        _ ≤ ∑ P ∈ primeDivisors h, P.natDegree := sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ h.natDegree := sum_natDegree_primeDivisors_le hh
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos K)).2 hb

/-- `Σ_{d < m} q^d < q^m` for `q ≥ 2`. -/
theorem geom_sum_lt_pow {q : ℕ} (hq : 2 ≤ q) (m : ℕ) : ∑ d ∈ range m, q ^ d < q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    calc ∑ d ∈ range m, q ^ d + q ^ m < q ^ m + q ^ m := by omega
      _ = q ^ m * 2 := by ring
      _ ≤ q ^ m * q := Nat.mul_le_mul_left _ hq

/-- **`ω(h) ≤ q^{K+1} + deg h/(K + 1)`.** -/
theorem card_primeDivisors_le_pow {h : F[X]} (hh : h ≠ 0) (K : ℕ) :
    (primeDivisors h).card ≤ Fintype.card F ^ (K + 1) + h.natDegree / (K + 1) := by
  refine (card_primeDivisors_le hh K).trans (Nat.add_le_add_right ?_ _)
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  calc ∑ d ∈ Icc 1 K, (monicIrrDeg F d).card ≤ ∑ d ∈ Icc 1 K, Fintype.card F ^ d :=
        sum_le_sum fun d hd => card_monicIrrDeg_le (mem_Icc.1 hd).1
    _ ≤ ∑ d ∈ range (K + 1), Fintype.card F ^ d := sum_le_sum_of_subset fun d hd => by
        rw [mem_Icc] at hd; rw [mem_range]; omega
    _ ≤ Fintype.card F ^ (K + 1) := (geom_sum_lt_pow hq (K + 1)).le

end RH.TwinEveryDegree

#print axioms RH.TwinEveryDegree.card_monicIrrDeg_mul_le
#print axioms RH.TwinEveryDegree.card_primeDivisors_le_pow
