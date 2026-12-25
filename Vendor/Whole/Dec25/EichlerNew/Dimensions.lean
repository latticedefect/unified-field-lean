import Vendor.Whole.Dec25.EichlerNew.Independent
import Vendor.Whole.Dec14.ZetaLadder.ZetaLadder

/-!
# The open half of Eichler's link, N4: `invDim n` is the dimension of the new space of weight `n + 2` and level 2

**What is new here.**
* `d₁ k = ⌊k/12⌋ − [k ≡ 2 mod 12]`, the dimension of `S_k(SL₂(ℤ))` for even `k` (`finrank_cuspForm_levelOne`, from
  the tree's `RH.ZetaLadder.rank_cuspForm`, on Mathlib's `ModularForm.dimension_level_one`).
* **`invDim_add_two_d₁`**, for **every** even `n ≥ 2`, pure arithmetic (cases mod 12):
  `invDim n + 2 d₁(n+2) = ⌊(n+2)/4⌋ − 1`.
  The right side is `dim S_{n+2}(Γ₀(2))`, the left is (invariants of the 24 units) + 2·(level 1): Eichler's count
  "new = Hurwitz invariants, old = two copies of level 1" as an identity of numbers, now for all `n`, not only `n < 400`.
  The instance `n = 0` is excluded: `invDim 0 = 1` (the trivial representation, the Eisenstein series), `S₂(Γ₀(2)) = 0`.
* **`finrank_le_new_add_old_add_one`**: unconditionally, `dim S_{n+2}(Γ₀(2)) ≤ invDim n + 2 dim S_{n+2}(SL₂(ℤ)) + 1`
  (the Sturm bound of `Independent.lean`, one above the truth).
* `DimGammaZeroTwo k`: the named statement `dim S_k(Γ₀(2)) = ⌊k/4⌋ − 1`. It is **not proved** here: the tree's Sturm
  bound gives `≤ ⌊k/4⌋` (`finrank_le_sturm`), and the lower bound would need the old forms `f(τ)`, `f(2τ)` (the Fermat
  tree's `CuspForm.exists_degeneracy_Gamma0` builds `f(2τ)` on `Γ₀(2)` from `f` on `Γ₀(1)`, but the transport
  `S_k(SL₂(ℤ)) ≅ S_k(Γ₀(1))` and the independence of old and new are not written) plus the new forms (`N3`, which needs
  multiplicity one). The weight-2 case is in the tree (`RH.FreyStitch.cuspForm_Gamma0_two_eq_zero`).
* **`new_dim_of_dim`**: conditional on `DimGammaZeroTwo (n+2)`, `dim S_{n+2}(Γ₀(2)) − 2 dim S_{n+2}(SL₂(ℤ)) = invDim n`.

**Used by name.** `RH.ZetaLadder.rank_cuspForm` (`Vendor/Whole/Dec14/ZetaLadder/ZetaLadder.lean:451`); Part A's `invDim`
(`EichlerHurwitz/UnitInvariants.lean`); `finrank_le_quarter` (`Independent.lean`).
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.EichlerNew

open RH.EichlerHurwitz CongruenceSubgroup
open scoped MatrixGroups

/-- `d₁ k = ⌊k/12⌋ − [k ≡ 2 mod 12]`: `dim S_k(SL₂(ℤ))` for even `k`. -/
def d₁ (k : ℕ) : ℕ := k / 12 - if k % 12 = 2 then 1 else 0

/-- **`dim S_k(SL₂(ℤ)) = d₁ k`** for even `k` (the tree's `RH.ZetaLadder.rank_cuspForm`). -/
theorem finrank_cuspForm_levelOne {k : ℕ} (he : Even k) : Module.finrank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = d₁ k :=
  Module.finrank_eq_of_rank_eq (RH.ZetaLadder.rank_cuspForm he)

/-- **Eichler's count as an identity of numbers, for every even `n ≥ 2`**:
`invDim n + 2 d₁(n+2) = ⌊(n+2)/4⌋ − 1`. -/
theorem invDim_add_two_d₁ (n : ℕ) (he : Even n) (h2 : 2 ≤ n) : invDim n + 2 * d₁ (n + 2) = (n + 2) / 4 - 1 := by
  obtain ⟨r, rfl⟩ := he
  unfold invDim d₁
  split_ifs <;> omega

/-- `n = 0` is the exception: `invDim 0 = 1` (the trivial representation), while `⌊2/4⌋ − 1 = 0`. -/
theorem invDim_zero_exception : invDim 0 = 1 ∧ invDim 0 + 2 * d₁ 2 ≠ (0 + 2) / 4 - 1 := by
  unfold invDim d₁
  decide

/-- The instances `n = 6, 10, 12, 22, 24`: `invDim = 1, 0, 2, 1, 3`, `d₁ = 0, 1, 0, 2, 1`, `⌊k/4⌋ − 1 = 1, 2, 2, 5, 5`. -/
theorem invDim_d₁_checks :
    (invDim 6, d₁ 8) = (1, 0) ∧ (invDim 10, d₁ 12) = (0, 1) ∧ (invDim 12, d₁ 14) = (2, 0) ∧
      (invDim 22, d₁ 24) = (1, 2) ∧ (invDim 24, d₁ 26) = (3, 1) := by
  unfold invDim d₁
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **Unconditional upper bound**: `dim S_{n+2}(Γ₀(2)) ≤ invDim n + 2 dim S_{n+2}(SL₂(ℤ)) + 1`, even `n ≥ 2`. -/
theorem finrank_le_new_add_old_add_one (n : ℕ) (he : Even n) (h2 : 2 ≤ n) :
    Module.finrank ℂ (CuspForm (Gamma0 2) ((n : ℤ) + 2)) ≤
      invDim n + 2 * Module.finrank ℂ (CuspForm 𝒮ℒ ((n + 2 : ℕ) : ℤ)) + 1 := by
  have h := finrank_le_quarter n
  have hk : Even (n + 2) := he.add even_two
  rw [finrank_cuspForm_levelOne hk]
  have := invDim_add_two_d₁ n he h2
  have h4 : 1 ≤ (n + 2) / 4 := by omega
  omega

/-- **The dimension of `S_k(Γ₀(2))`**, `⌊k/4⌋ − 1`: a named statement, not proved here. -/
def DimGammaZeroTwo (k : ℕ) : Prop := Module.finrank ℂ (CuspForm (Gamma0 2) (k : ℤ)) = k / 4 - 1

/-- **Conditional on `DimGammaZeroTwo (n+2)`**: `dim S_{n+2}(Γ₀(2)) = invDim n + 2 dim S_{n+2}(SL₂(ℤ))`, i.e. the
dimension of the new space is the number of vectors fixed by the 24 Hurwitz units. -/
theorem new_dim_of_dim (n : ℕ) (he : Even n) (h2 : 2 ≤ n) (hD : DimGammaZeroTwo (n + 2)) :
    Module.finrank ℂ (CuspForm (Gamma0 2) ((n : ℤ) + 2)) =
      invDim n + 2 * Module.finrank ℂ (CuspForm 𝒮ℒ ((n + 2 : ℕ) : ℤ)) := by
  have hk : Even (n + 2) := he.add even_two
  unfold DimGammaZeroTwo at hD
  have e : ((n : ℤ) + 2) = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [e, hD, finrank_cuspForm_levelOne hk, invDim_add_two_d₁ n he h2]

end RH.EichlerNew

#print axioms RH.EichlerNew.finrank_cuspForm_levelOne
#print axioms RH.EichlerNew.invDim_add_two_d₁
#print axioms RH.EichlerNew.invDim_zero_exception
#print axioms RH.EichlerNew.invDim_d₁_checks
#print axioms RH.EichlerNew.finrank_le_new_add_old_add_one
#print axioms RH.EichlerNew.new_dim_of_dim
