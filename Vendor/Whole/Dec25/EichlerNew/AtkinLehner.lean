import Vendor.Whole.Dec25.EichlerLink.Link
import Vendor.Whole.Dec25.EichlerLink.Check

/-!
# The open half of Eichler's link, N1: the Atkin–Lehner sign from the Hurwitz quaternions of norm 4

**What is new here.** The Hurwitz quaternions of norm `4` are exactly `2u` with `u` one of the 24 units
(`S_four_eq`: there are 24 of each, `DLadderFour.card_S_two_pow`), so `B n 4 = 2ⁿ B n 1` (`B_four`), so
`T n 4 = 2ⁿ T n 1 = 2ⁿ P n`. With the Hecke relation at 2 (`T n 2 · T n 2 = T n 4`, Part C's `eigenval_two_pow`), every
joint eigenvector has `λ(2)² = 2ⁿ λ(1)` (`eigenval_two_sq`), so on the unit-invariant ones `λ(2)² = 2ⁿ = 2^{k−2}`
(`k = n + 2`): the size a newform of level 2 has at 2.

* `eichler_link_idx`: Part C's `eichler_link_all` with the index of each form exposed: an injective `e` onto the
  unit-invariant joint eigenvectors, with `a_{g_i}(m) = λ_{e i}(m)` for every `m`.
* **`eichler_link_atkinLehner`**: every `g_i` of the link has `a(2)² = 2ⁿ`, and `a(2) = −w · 2^{n/2}` with `w = ±1`.
  `w` is called the Atkin–Lehner sign by the classical relation `a_p = −w_p p^{k/2−1}` for a newform of level `p`;
  that relation (the slash action of `W₂` on these forms) is not proved here: what is proved is `w² = 1`.
* `eichler_link_six_sign`: at `n = 6`, `a(2) = −8` gives `w = +1` (LMFDB `2.8.a.a`, Fricke sign `+1`).

**Used by name.** `Vendor/Nov02/DLadderFour.lean`: `S`, `mem_S`, `nrm_mul`, `nrm_natCast`, `card_S_one`,
`card_S_two_pow`, `natCast_ne_zero'`. Part A (`EichlerHurwitz/HurwitzRep.lean`, `Hecke.lean`): `B`, `B_def`, `ρ_mul`,
`ρ_natCast`, `T`, `TU`. Part C (`EichlerLink/Eigenbasis.lean`, `Eigenform.lean`, `Link.lean`, `Check.lean`): `Idx`,
`eigenval`, `evec`, `TU_mulVec_evec`, `eigenval_eq_of`, `eigenval_two_pow`, `card_invariant`,
`heckeTr_eq_sum_invariant`, `exists_eigenform`, `IsNormalizedEigenformWt`, `eichler_link_six`.

The instances: the imports bring grh-compact's `Classical.decEq` instance; it is erased here and the computable
equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.EichlerNew

open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four Matrix Finset CongruenceSubgroup UpperHalfPlane
  ModularFormClass

/-! ## The Hurwitz quaternions of norm 4 -/

/-- **The Hurwitz quaternions of norm `4` are `2u`, `u` a unit**: `2 · S(1) ⊆ S(4)` and both have 24 elements. -/
theorem S_four_eq : S 4 = (S 1).image (fun u : ℌ => ((2 : ℕ) : ℌ) * u) := by
  have hinj : Function.Injective (fun u : ℌ => ((2 : ℕ) : ℌ) * u) :=
    fun u w h => mul_left_cancel₀ (natCast_ne_zero' Nat.prime_two) h
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_S] at hu ⊢
    rw [nrm_mul, nrm_natCast, hu]
  · rw [Finset.card_image_of_injective _ hinj, card_S_one, show (4 : ℕ) = 2 ^ 2 by norm_num, card_S_two_pow]

/-- **`B n 4 = 2ⁿ B n 1`.** -/
theorem B_four (n : ℕ) : B n 4 = ((2 : ℂ) ^ n) • B n 1 := by
  rw [B_def, B_def, S_four_eq, Finset.sum_image (fun u _ w _ h => mul_left_cancel₀ (natCast_ne_zero' Nat.prime_two) h),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ρ_mul, ρ_natCast, smul_mul_assoc, Matrix.one_mul]
  norm_num

theorem T_four (n : ℕ) : T n 4 = ((2 : ℂ) ^ n) • T n 1 := by
  rw [T, T, B_four, smul_comm]

theorem TU_four (n : ℕ) : TU n 4 = ((2 : ℂ) ^ n) • TU n 1 := by
  rw [TU, TU, T_four, Matrix.mul_smul, Matrix.smul_mul]

/-- **`λ(4) = 2ⁿ λ(1)`** on every joint eigenvector. -/
theorem eigenval_four (n : ℕ) (a : Idx n) : eigenval n a 4 = 2 ^ n * eigenval n a 1 := by
  apply eigenval_eq_of
  rw [TU_four, Matrix.smul_mulVec, TU_mulVec_evec, smul_smul]

/-- **`λ(2)² = 2ⁿ λ(1)`** on every joint eigenvector. -/
theorem eigenval_two_sq (n : ℕ) (a : Idx n) : eigenval n a 2 ^ 2 = 2 ^ n * eigenval n a 1 := by
  have h := eigenval_two_pow n a 1
  rw [show (2 : ℕ) ^ (1 + 1) = 4 by norm_num, pow_one, eigenval_four] at h
  rw [sq, h]

/-- **On the unit-invariant joint eigenvectors, `λ(2)² = 2ⁿ`.** -/
theorem eigenval_two_sq_of_inv (n : ℕ) (a : Idx n) (h1 : eigenval n a 1 = 1) : eigenval n a 2 ^ 2 = 2 ^ n := by
  rw [eigenval_two_sq, h1, mul_one]

/-- `x² = 2ⁿ` with `n` even: `x = ε 2^{n/2}`, `ε = ±1`. -/
theorem eq_sign_of_sq {n : ℕ} (hn : Even n) {x : ℂ} (h : x ^ 2 = 2 ^ n) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ x = ε * 2 ^ (n / 2) := by
  obtain ⟨r, rfl⟩ := hn
  have hr : (r + r) / 2 = r := by omega
  rw [hr]
  have h2 : x ^ 2 = ((2 : ℂ) ^ r) ^ 2 := by rw [h, ← pow_mul, mul_two]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
  · exact ⟨1, Or.inl rfl, by rw [h3, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [h3, neg_one_mul]⟩

/-- A unit-invariant joint eigenvector exists only for even `n` (`invDim n = 0` for odd `n`). -/
theorem even_of_inv (n : ℕ) (a : Idx n) (h1 : eigenval n a 1 = 1) : Even n := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have h0 : invDim n = 0 := (invDim_eq_zero_iff n).mpr (Or.inl hodd)
  have hc := card_invariant n
  rw [h0, Finset.card_eq_zero] at hc
  have : a ∈ (univ.filter fun a : Idx n => eigenval n a 1 = 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1⟩
  rw [hc] at this
  exact Finset.notMem_empty a this

/-! ## The link with the index of each form -/

/-- **Eichler's link with the index exposed.** For `n ≥ 1`: an injective `e : Fin (invDim n) → Idx n` onto the
unit-invariant joint eigenvectors, and forms `g_i` with `a_{g_i}(m) = λ_{e i}(m)` for every `m`, which are normalized
Hecke eigenforms of weight `n + 2` and level 2, eigenvectors of every `CuspForm.heckeTLin` at odd primes, with
`heckeTr n m = 24 ∑_i a_{g_i}(m)`. -/
theorem eichler_link_idx (n : ℕ) (hn : 1 ≤ n) :
    ∃ (e : Fin (invDim n) → Idx n) (g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2)),
      Function.Injective e ∧ (∀ i, eigenval n (e i) 1 = 1) ∧
      (∀ a, eigenval n a 1 = 1 → ∃ i, e i = a) ∧
      (∀ i m, (qExpansion 1 (g i)).coeff m = eigenval n (e i) m) ∧
      (∀ i, IsNormalizedEigenformWt ((n : ℤ) + 2) 2 (g i)) ∧
      (∀ i (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ 2),
        CuspForm.heckeTLin ((n : ℤ) + 2) hp hpN (g i) = qCoeff (g i) p • g i) ∧
      ∀ m : ℕ, (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m := by
  have hJ : Fintype.card {a : Idx n // eigenval n a 1 = 1} = invDim n := by
    rw [Fintype.card_subtype]
    convert card_invariant n
  let e : {a : Idx n // eigenval n a 1 = 1} ≃ Fin (invDim n) := Fintype.equivFinOfCardEq hJ
  have hex := fun a : {a : Idx n // eigenval n a 1 = 1} => exists_eigenform n hn a.1 a.2
  choose G hG1 hG2 hG3 using hex
  refine ⟨fun i => (e.symm i).1, fun i => G (e.symm i), ?_, fun i => (e.symm i).2, ?_, fun i m => hG1 _ m,
    fun i => hG2 _, fun i p hp hpN => hG3 _ p hp hpN, fun m => ?_⟩
  · intro i j h
    exact e.symm.injective (Subtype.ext h)
  · intro a ha
    exact ⟨e ⟨a, ha⟩, by simp⟩
  · rw [heckeTr_eq_sum_invariant]
    congr 1
    simp only [hG1]
    rw [Equiv.sum_comp e.symm (fun a => eigenval n a.1 m)]
    exact Finset.sum_subtype _ (fun a => by simp) _

/-- **The Atkin–Lehner size at 2.** For `n ≥ 1`, the `invDim n` normalized Hecke eigenforms `g_i` of weight `n + 2` on
`Γ₀(2)` of Eichler's link (with `heckeTr n m = 24 ∑_i a_{g_i}(m)`) all have `a_{g_i}(2)² = 2ⁿ = 2^{k−2}`, and
`a_{g_i}(2) = −w_i 2^{n/2}` with `w_i = ±1`. -/
theorem eichler_link_atkinLehner (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt ((n : ℤ) + 2) 2 (g i)) ∧
      (∀ i (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ 2),
        CuspForm.heckeTLin ((n : ℤ) + 2) hp hpN (g i) = qCoeff (g i) p • g i) ∧
      (∀ m : ℕ, (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m) ∧
      (∀ i, (qExpansion 1 (g i)).coeff 2 ^ 2 = 2 ^ n) ∧
      ∀ i, ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ (qExpansion 1 (g i)).coeff 2 = -w * 2 ^ (n / 2) := by
  obtain ⟨e, g, -, he1, -, hc, h1, h2, h3⟩ := eichler_link_idx n hn
  have hsq : ∀ i, (qExpansion 1 (g i)).coeff 2 ^ 2 = 2 ^ n := fun i => by
    rw [hc, eigenval_two_sq_of_inv n _ (he1 i)]
  refine ⟨g, h1, h2, h3, hsq, fun i => ?_⟩
  obtain ⟨ε, hε, hx⟩ := eq_sign_of_sq (even_of_inv n (e i) (he1 i)) (hsq i)
  refine ⟨-ε, ?_, by rw [hx, neg_neg]⟩
  rcases hε with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg 1)

/-- **At `n = 6`**: the one form has `a(2) = −8 = −w · 2³` with `w = +1` (LMFDB `2.8.a.a`: Fricke sign `+1`), and
`a(2)² = 64 = 2⁶`. -/
theorem eichler_link_six_sign :
    ∃ g : CuspForm (Gamma0 2) (((6 : ℕ) : ℤ) + 2), IsNormalizedEigenformWt (((6 : ℕ) : ℤ) + 2) 2 g ∧
      (qExpansion 1 g).coeff 2 = -8 ∧ (qExpansion 1 g).coeff 2 ^ 2 = 2 ^ 6 ∧
      (qExpansion 1 g).coeff 2 = -(1 : ℂ) * 2 ^ (6 / 2) := by
  obtain ⟨-, -, -, g, hg, h2, -⟩ := eichler_link_six
  refine ⟨g, hg, h2, by rw [h2]; norm_num, by rw [h2]; norm_num⟩

end RH.EichlerNew

#print axioms RH.EichlerNew.S_four_eq
#print axioms RH.EichlerNew.B_four
#print axioms RH.EichlerNew.eigenval_two_sq
#print axioms RH.EichlerNew.eigenval_two_sq_of_inv
#print axioms RH.EichlerNew.eichler_link_idx
#print axioms RH.EichlerNew.eichler_link_atkinLehner
#print axioms RH.EichlerNew.eichler_link_six_sign
