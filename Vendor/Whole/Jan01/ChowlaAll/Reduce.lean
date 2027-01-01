import Vendor.Whole.Jan01.ChowlaAll.Defs

/-!
# Part A: from Möbius to one character sum per line

Every monic polynomial of degree `n` is `monicOf n c` once; splitting off the constant term, it is `f_a + t` once. With
Pellet's formula (`RH.TwinPrime.pellet`) on `f` and on `f + h`, both of degree `n`, the signs `(−1)ⁿ` cancel and
`μ(f) μ(f + h) = χ(disc f · disc(f + h))`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ChowlaAll

open Polynomial

variable {F : Type*} [Field F]

theorem coeff_lowSum {n : ℕ} (c : Fin n → F) (k : ℕ) :
    (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).coeff k = if h : k < n then c ⟨k, h⟩ else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hi
      rw [if_neg]
      intro hk; apply hi; ext; simp [hk]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    omega

theorem coeff_monicOf {n : ℕ} (c : Fin n → F) (k : ℕ) :
    (monicOf n c).coeff k = if h : k < n then c ⟨k, h⟩ else if k = n then 1 else 0 := by
  rw [monicOf, coeff_add, coeff_lowSum, coeff_X_pow]
  split_ifs <;> first | omega | simp

theorem monicOf_monic (n : ℕ) (c : Fin n → F) : (monicOf n c).Monic ∧ (monicOf n c).natDegree = n := by
  have hlt : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).degree < (X ^ n : F[X]).degree := by
    rw [degree_X_pow]; exact degree_sum_fin_lt c
  refine ⟨(monic_X_pow n).add_of_left hlt, ?_⟩
  rw [monicOf, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

theorem monicOf_injective (n : ℕ) : Function.Injective (monicOf (F := F) n) := by
  intro c d hcd
  funext i
  have := congrArg (fun f : F[X] => f.coeff i) hcd
  simpa [coeff_monicOf, i.isLt] using this

theorem monicOf_range (n : ℕ) (f : F[X]) : (∃ c, monicOf n c = f) ↔ f.Monic ∧ f.natDegree = n := by
  constructor
  · rintro ⟨c, rfl⟩
    exact monicOf_monic n c
  · rintro ⟨hm, hd⟩
    refine ⟨fun i => f.coeff i, ?_⟩
    ext k
    rw [coeff_monicOf]
    split_ifs with h1 h2
    · rfl
    · subst h2; rw [← hd]; exact hm.leadingCoeff.symm
    · rw [coeff_eq_zero_of_natDegree_lt]; omega

theorem monicOf_cons_eq (m : ℕ) (t : F) (a : Fin m → F) :
    monicOf (m + 1) (Fin.cons t a : Fin (m + 1) → F) = fam (m + 1) a + C t := by
  rw [monicOf, fam, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  rw [add_comm (C t), ← add_assoc]
  rfl

theorem fam_add_C_monic {n : ℕ} (hn : 1 ≤ n) (a : Fin (n - 1) → F) (t : F) :
    (fam n a + C t).Monic ∧ (fam n a + C t).natDegree = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← monicOf_cons_eq]
  exact monicOf_monic _ _

variable [Fintype F] [DecidableEq F]

theorem sum_monicOf_eq {n : ℕ} (hn : 1 ≤ n) (φ : F[X] → ℤ) :
    ∑ c : Fin n → F, φ (monicOf n c) = ∑ a : Fin (n - 1) → F, ∑ t : F, φ (fam n a + C t) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => F)).sum_comp]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => by
    show φ (monicOf (m + 1) (Fin.cons t a)) = _
    rw [monicOf_cons_eq]

/-- **Pellet on both polynomials.** -/
theorem twin_sum_eq (hF : ringChar F ≠ 2) {n : ℕ} (hn : 1 ≤ n) {h : F[X]} (hd : h.natDegree < n) :
    ∑ c : Fin n → F, RH.TwinPrime.polyMoebius (monicOf n c) * RH.TwinPrime.polyMoebius (monicOf n c + h) =
      ∑ a : Fin (n - 1) → F, ∑ t : F,
        quadraticChar F (discr (fam n a + C t) * discr (fam n a + h + C t)) := by
  rw [sum_monicOf_eq hn (fun f => RH.TwinPrime.polyMoebius f * RH.TwinPrime.polyMoebius (f + h))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨hm, hdeg⟩ := fam_add_C_monic hn a t
  have hlt : h.degree < (fam n a + C t).degree := by
    rw [degree_eq_natDegree hm.ne_zero, hdeg]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast hd)
  have hm' : (fam n a + C t + h).Monic := hm.add_of_left hlt
  have hdeg' : (fam n a + C t + h).natDegree = n := by
    rw [natDegree_add_eq_left_of_degree_lt hlt, hdeg]
  show RH.TwinPrime.polyMoebius (fam n a + C t) * RH.TwinPrime.polyMoebius (fam n a + C t + h) = _
  rw [RH.TwinPrime.pellet hF hm, RH.TwinPrime.pellet hF hm', hdeg, hdeg', map_mul,
    add_right_comm (fam n a) (C t) h]
  have : ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  linear_combination (quadraticChar F (fam n a + C t).discr * quadraticChar F (fam n a + h + C t).discr) * this

#print axioms monicOf_injective
#print axioms monicOf_range
#print axioms sum_monicOf_eq
#print axioms twin_sum_eq

end RH.ChowlaAll
