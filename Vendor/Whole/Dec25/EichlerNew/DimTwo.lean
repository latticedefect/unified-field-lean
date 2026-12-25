import Vendor.Whole.Dec25.EichlerNew.LowerBound
import Vendor.Whole.Dec25.EichlerNew.Conditional

/-!
# The open half of Eichler's link, N9: `dim S_k(Γ₀(2)) = ⌊k/4⌋ − 1` for every even `k`, and the dimension clause closed

**What is new here.**
* **`dimGammaZeroTwo`**: `∀ k : ℕ, Even k → DimGammaZeroTwo k`, i.e. `Module.finrank ℂ (CuspForm (Gamma0 2) k) = k/4 − 1`
  for **every even `k ≥ 0`** (for `k = 0, 2, 4, 6` both sides are `0`). Upper bound: the sharp Sturm bound
  (`SharpSturm.lean`, `finrank_le_quarter_sub_one`); lower bound: the forms `D · A^{t−2j} · B^j` (`LowerBound.lean`,
  `finrank_ge`). Odd `k` is not covered (the statement `k/4 − 1` is false there for `k ≥ 9`: `−1 ∈ Γ₀(2)` kills every
  form of odd weight).
* **`finrank_eq_new_add_old`**: for every even `n ≥ 2`, with no hypothesis,
  `dim S_{n+2}(Γ₀(2)) = invDim n + 2 · dim S_{n+2}(SL₂(ℤ))`.
* **`eichler_jacquet_langlands_two'`**: `eichler_jacquet_langlands_two` with the dimension clause unconditional (still
  conditional on `MultOne n` and `EichlerBasisAt2 n` for the rest).

**Used by name.** `SharpSturm.lean`: `finrank_le_quarter_sub_one`; `LowerBound.lean`: `finrank_ge`; `Dimensions.lean`:
`DimGammaZeroTwo`, `new_dim_of_dim`; `Conditional.lean`: `MultOne`, `EichlerBasisAt2`, `eichler_jacquet_langlands_two`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.EichlerNew

open RH.EichlerHurwitz RH.EichlerLink Finset CongruenceSubgroup UpperHalfPlane ModularFormClass
open scoped MatrixGroups

/-- **`dim S_k(Γ₀(2)) = ⌊k/4⌋ − 1` for every even `k`.** -/
theorem dimGammaZeroTwo : ∀ k : ℕ, Even k → DimGammaZeroTwo k := by
  intro k hk
  unfold DimGammaZeroTwo
  refine le_antisymm (finrank_le_quarter_sub_one k) ?_
  rcases Nat.lt_or_ge k 8 with h8 | h8
  · have : k / 4 - 1 = 0 := by omega
    rw [this]
    exact Nat.zero_le _
  · obtain ⟨r, rfl⟩ := hk
    obtain ⟨t, ht⟩ : ∃ t, r + r = 8 + 2 * t := ⟨r - 4, by omega⟩
    have h := finrank_ge t
    rw [← ht] at h
    have e : (r + r) / 4 - 1 = t / 2 + 1 := by omega
    rw [e]
    exact h

/-- **The dimension of the new space, unconditionally**: for every even `n ≥ 2`,
`dim S_{n+2}(Γ₀(2)) = invDim n + 2 · dim S_{n+2}(SL₂(ℤ))`. -/
theorem finrank_eq_new_add_old (n : ℕ) (he : Even n) (h2 : 2 ≤ n) :
    Module.finrank ℂ (CuspForm (Gamma0 2) ((n : ℤ) + 2)) =
      invDim n + 2 * Module.finrank ℂ (CuspForm 𝒮ℒ ((n + 2 : ℕ) : ℤ)) :=
  new_dim_of_dim n he h2 (dimGammaZeroTwo (n + 2) (he.add even_two))

/-- The instances `k = 8, 12, 14, 24, 26`: dimensions `1, 2, 2, 5, 5`. -/
theorem finrank_checks :
    Module.finrank ℂ (CuspForm (Gamma0 2) ((8 : ℕ) : ℤ)) = 1 ∧
      Module.finrank ℂ (CuspForm (Gamma0 2) ((12 : ℕ) : ℤ)) = 2 ∧
      Module.finrank ℂ (CuspForm (Gamma0 2) ((14 : ℕ) : ℤ)) = 2 ∧
      Module.finrank ℂ (CuspForm (Gamma0 2) ((24 : ℕ) : ℤ)) = 5 ∧
      Module.finrank ℂ (CuspForm (Gamma0 2) ((26 : ℕ) : ℤ)) = 5 :=
  ⟨dimGammaZeroTwo 8 ⟨4, rfl⟩, dimGammaZeroTwo 12 ⟨6, rfl⟩, dimGammaZeroTwo 14 ⟨7, rfl⟩,
    dimGammaZeroTwo 24 ⟨12, rfl⟩, dimGammaZeroTwo 26 ⟨13, rfl⟩⟩

/-- **Jacquet–Langlands at the Hurwitz order, with the dimension clause unconditional.** Conditional on `MultOne n` and
`EichlerBasisAt2 n`: the normalized eigenforms of weight `n + 2` on `Γ₀(2)` with `a(2)² = 2ⁿ` form a finite set `F`,
the image of an injective, linearly independent family of `invDim n` forms, with `heckeTr n m = 24 ∑_{f ∈ F} a_f(m)`;
and (for even `n ≥ 2`, no further hypothesis) `dim S_{n+2}(Γ₀(2)) = #F + 2 dim S_{n+2}(SL₂(ℤ))`. -/
theorem eichler_jacquet_langlands_two' (n : ℕ) (hn : 1 ≤ n) (hM : MultOne n) (hB : EichlerBasisAt2 n) :
    ∃ (F : Finset (CuspForm (Gamma0 2) ((n : ℤ) + 2))) (g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2)),
      (∀ f, f ∈ F ↔ IsNormalizedEigenformWt ((n : ℤ) + 2) 2 f ∧ (qExpansion 1 f).coeff 2 ^ 2 = 2 ^ n) ∧
      F = univ.image g ∧ LinearIndependent ℂ g ∧ F.card = invDim n ∧
      (∀ m : ℕ, (heckeTr n m : ℂ) = 24 * ∑ f ∈ F, (qExpansion 1 f).coeff m) ∧
      (Even n → 2 ≤ n →
        Module.finrank ℂ (CuspForm (Gamma0 2) ((n : ℤ) + 2)) =
          F.card + 2 * Module.finrank ℂ (CuspForm 𝒮ℒ ((n + 2 : ℕ) : ℤ))) := by
  obtain ⟨F, g, h1, h2, h3, h4, h5, h6⟩ := eichler_jacquet_langlands_two n hn hM hB
  exact ⟨F, g, h1, h2, h3, h4, h5, fun he h2' => h6 he h2' (dimGammaZeroTwo (n + 2) (he.add even_two))⟩

end RH.EichlerNew

#print axioms RH.EichlerNew.dimGammaZeroTwo
#print axioms RH.EichlerNew.finrank_eq_new_add_old
#print axioms RH.EichlerNew.finrank_checks
#print axioms RH.EichlerNew.eichler_jacquet_langlands_two'
