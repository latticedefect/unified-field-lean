import Vendor.Whole.Dec25.EichlerLink.Eigenform

/-!
# Eichler's link at level 2, C4: the Hurwitz sums are 24 times the sums of the Hecke eigenvalues

**The link.** For every `n ≥ 1` there are `invDim n` normalized Hecke eigenforms `g_i` of weight `n + 2` on `Γ₀(2)`
such that for every `m ≥ 1`
`heckeTr n m = ∑_{N x = m} tr Sym^n(x) = 24 · ∑_i a_{g_i}(m)`,
the sum over the Hurwitz quaternions of norm `m` of the character of the `n`-th symmetric power (`eichler_link`). The
`g_i` are moreover eigenvectors of the Fermat tree's Hecke operators `CuspForm.heckeTLin` at every odd prime
(`eichler_link_all`, which holds for every `m`, `m = 0` included). At a prime `p`: `eichler_link_prime`. When the units
fix no form (`n` odd or `n ∈ {2, 4, 10}`) there is no eigenform and every `heckeTr n m` is `0` (`eichler_link_empty`);
when they fix exactly one (`invDim n = 1`: `n = 6, 8, 14, …`) the single eigenform has `a(m) = heckeTr n m / 24`
(`eichler_link_one`).

**Route.** `heckeTr n m = tr B n m = 24 tr TU n m = 24 ∑_a λ_a(m)` over the joint eigenbasis, and only the `invDim n`
invariant eigenvectors contribute (`heckeTr_eq_sum_invariant`, `card_invariant`); each of those is the form of
`exists_eigenform`.

**Used by name.** `Eigenbasis.lean`: `Idx`, `eigenval`, `card_invariant`, `heckeTr_eq_sum_invariant`;
`Eigenform.lean`: `IsNormalizedEigenformWt`, `exists_eigenform`; Part A: `invDim`, `heckeTr`, `invDim_eq_zero_iff`,
`heckeTr_eq_zero`; Mathlib's `Fintype.equivFinOfCardEq`, `Finset.sum_subtype`.

The instances: Part A's import brings grh-compact's `Classical.decEq` instance; it is erased here and the computable
equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.EichlerLink

open RH.EichlerHurwitz Finset CongruenceSubgroup UpperHalfPlane ModularFormClass

/-- **Eichler's link, with the Hecke operators, for every `m`.** For `n ≥ 1`: `invDim n` normalized Hecke eigenforms
`g_i` of weight `n + 2` and level `2`, each an eigenvector of `CuspForm.heckeTLin` at every odd prime with eigenvalue
its `p`-th coefficient, with `heckeTr n m = 24 ∑_i a_{g_i}(m)` for every `m`. -/
theorem eichler_link_all (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
      (∀ i (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ 2),
        CuspForm.heckeTLin ((n : ℤ) + 2) hp hpN (g i) = qCoeff (g i) p • g i) ∧
      ∀ m : ℕ, (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m := by
  have hJ : Fintype.card {a : Idx n // eigenval n a 1 = 1} = invDim n := by
    rw [Fintype.card_subtype]
    convert card_invariant n
  let e : {a : Idx n // eigenval n a 1 = 1} ≃ Fin (invDim n) := Fintype.equivFinOfCardEq hJ
  have hex := fun a : {a : Idx n // eigenval n a 1 = 1} => exists_eigenform n hn a.1 a.2
  choose G hG1 hG2 hG3 using hex
  refine ⟨fun i => G (e.symm i), fun i => hG2 _, fun i p hp hpN => hG3 _ p hp hpN, fun m => ?_⟩
  rw [heckeTr_eq_sum_invariant]
  congr 1
  simp only [hG1]
  rw [Equiv.sum_comp e.symm (fun a => eigenval n a.1 m)]
  exact Finset.sum_subtype _ (fun a => by simp) _

/-- **Eichler's link** (the theorem asked for). For every `n ≥ 1` there are `invDim n` normalized Hecke eigenforms
`g_i` of weight `n + 2` on `Γ₀(2)` such that, for every `m ≥ 1`, the sum over the Hurwitz quaternions of norm `m` of the
character of `Sym^n` is `24` times the sum of their `m`-th coefficients:
`heckeTr n m = 24 · ∑_i a_{g_i}(m)`. -/
theorem eichler_link (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
      ∀ m, 1 ≤ m → (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m := by
  obtain ⟨g, h1, -, h3⟩ := eichler_link_all n hn
  exact ⟨g, h1, fun m _ => h3 m⟩

/-- **Eichler's link at a prime**: `heckeTr n p = 24 ∑_i a_{g_i}(p)`, `p` prime. -/
theorem eichler_link_prime (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2),
      (∀ i, IsNormalizedEigenformWt (n + 2) 2 (g i)) ∧
      ∀ p : ℕ, p.Prime → (heckeTr n p : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff p := by
  obtain ⟨g, h1, h3⟩ := eichler_link n hn
  exact ⟨g, h1, fun p hp => h3 p hp.one_lt.le⟩

/-- **The empty case**: when `n` is odd or `n ∈ {2, 4, 10}` there are no invariant forms (`invDim n = 0`, so the sum of
`eichler_link` is empty) and `heckeTr n m = 0` for every `m` (Part A's `invDim_eq_zero_iff`, `heckeTr_eq_zero`). -/
theorem eichler_link_empty {n : ℕ} (h : Odd n ∨ n = 2 ∨ n = 4 ∨ n = 10) :
    invDim n = 0 ∧ ∀ m, heckeTr n m = 0 :=
  ⟨(invDim_eq_zero_iff n).mpr h, heckeTr_eq_zero h⟩

/-- **One invariant form** (`invDim n = 1`, e.g. `n = 6, 8, 14`): a single normalized Hecke eigenform `g` of weight
`n + 2` and level `2`, with `a_g(m) = heckeTr n m / 24` for every `m`. -/
theorem eichler_link_one {n : ℕ} (hn : 1 ≤ n) (h : invDim n = 1) :
    ∃ g : CuspForm (Gamma0 2) ((n : ℤ) + 2), IsNormalizedEigenformWt (n + 2) 2 g ∧
      ∀ m : ℕ, (heckeTr n m : ℂ) = 24 * (qExpansion 1 g).coeff m := by
  obtain ⟨g, h1, -, h3⟩ := eichler_link_all n hn
  have i0 : Fin (invDim n) := ⟨0, by rw [h]; exact Nat.one_pos⟩
  have : Subsingleton (Fin (invDim n)) := by rw [h]; infer_instance
  refine ⟨g i0, h1 i0, fun m => ?_⟩
  rw [h3 m, Fintype.sum_subsingleton _ i0]

end RH.EichlerLink

#print axioms RH.EichlerLink.eichler_link_all
#print axioms RH.EichlerLink.eichler_link
#print axioms RH.EichlerLink.eichler_link_prime
#print axioms RH.EichlerLink.eichler_link_empty
#print axioms RH.EichlerLink.eichler_link_one
