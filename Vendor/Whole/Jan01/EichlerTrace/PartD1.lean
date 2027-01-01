import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerLocal

/-!
# Part D1: optimal embeddings at a split place form one orbit

The tree proves the transitivity of `F[H]^×` on the optimal embeddings at a split place
(`RH.OggTheorem.exists_eq_smul_add_smul_mul_mul`), given a test vector `w` with `det [w | M w]` a unit (`HasUnitColPair`),
and supplies such a `w` when the discriminant is a unit (`hasUnitColPair_of_disc`) and in two cases at `2`. What is left
for orders of any conductor is the general supply: **`O[M]` optimal (`M` not congruent to a scalar mod `𝔪`) gives a test
vector.** Proof: if `c = M₁₀`, `−M₀₁` and `M₁₀ + M₁₁ − M₀₀ − M₀₁` all lie in `𝔪`, then `e₁`, `e₂`, `e₁ + e₂` are
eigenvectors of `M mod 𝔪`; three distinct lines of eigenvectors in dimension two make `M mod 𝔪` scalar (`hasUnitColPair_of`).

New: ~80 lines. With it, `exists_eq_smul_add_smul_mul_mul` and `mem_of_smul_add_smul_mem` give, at every `ℓ ≠ p`, one
`ℚ_ℓ(α)^×`-orbit of local optimal embeddings of `O_f ⊗ ℤ_ℓ` in `M₂(ℤ_ℓ)` up to `GL₂(ℤ_ℓ)` (the local embedding number
`m_ℓ = 1`).
-/

set_option autoImplicit false

namespace RH.OggTheorem

variable {F : Type*} [Field F] (O : ValuationSubring F)

/-- **Part D1.** An integral `M` that is not a scalar mod the maximal ideal has a unit test vector. -/
theorem hasUnitColPair_of_not_scalar (M : Matrix (Fin 2) (Fin 2) F) (hM : ∀ i j, M i j ∈ O)
    (hns : ¬ ∃ c ∈ O, ∀ i j, O.valuation ((M - c • (1 : Matrix (Fin 2) (Fin 2) F)) i j) < 1) :
    HasUnitColPair O M := by
  apply hasUnitColPair_of
  by_contra hcon
  push Not at hcon
  obtain ⟨hc, hb, hs⟩ := hcon
  have hc' := valuation_lt_one_of_mem O (hM 1 0) hc
  have hb' := valuation_lt_one_of_mem O (hM 0 1) hb
  have hs' := valuation_lt_one_of_mem O
    (sub_mem (sub_mem (add_mem (hM 1 0) (hM 1 1)) (hM 0 0)) (hM 0 1)) hs
  have hda : O.valuation (M 1 1 - M 0 0) < 1 := by
    have : M 1 1 - M 0 0 = (M 1 0 + M 1 1 - M 0 0 - M 0 1) - M 1 0 + M 0 1 := by ring
    rw [this]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hb')
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs' hc')
  refine hns ⟨M 0 0, hM 0 0, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [Matrix.sub_apply, Matrix.smul_apply]
  · exact hb'
  · exact hc'
  · exact hda

/-- **Part D1, optimality.** `O[M]` is optimal in `M₂(O)` (no `(M − c)/π` integral) exactly when `M` is not a scalar
mod `𝔪`; stated in the form used: if `(s • 1 + t • M)` integral forces `s, t ∈ O`, then `M` is not a scalar mod `𝔪`
(for `O` a discrete valuation ring: take `t = π⁻¹`). -/
theorem not_scalar_of_optimal (M : Matrix (Fin 2) (Fin 2) F) (hM : ∀ i j, M i j ∈ O)
    (π : F) (hπ : O.valuation π < 1) (hπ0 : π ≠ 0)
    (hπgen : ∀ x ∈ O, O.valuation x < 1 → ∃ y ∈ O, x = π * y)
    (hopt : ∀ s t : F, (∀ i j, (s • (1 : Matrix (Fin 2) (Fin 2) F) + t • M) i j ∈ O) → s ∈ O ∧ t ∈ O) :
    ¬ ∃ c ∈ O, ∀ i j, O.valuation ((M - c • (1 : Matrix (Fin 2) (Fin 2) F)) i j) < 1 := by
  rintro ⟨c, hc, hsc⟩
  have hint : ∀ i j, ((-(π⁻¹ * c)) • (1 : Matrix (Fin 2) (Fin 2) F) + π⁻¹ • M) i j ∈ O := by
    intro i j
    have hx : (M - c • (1 : Matrix (Fin 2) (Fin 2) F)) i j ∈ O :=
      sub_mem (hM i j) (by
        rw [Matrix.smul_apply, smul_eq_mul]
        exact mul_mem hc (by rw [Matrix.one_apply]; split_ifs <;> simp))
    obtain ⟨y, hy, hxy⟩ := hπgen _ hx (hsc i j)
    have heq : ((-(π⁻¹ * c)) • (1 : Matrix (Fin 2) (Fin 2) F) + π⁻¹ • M) i j
        = π⁻¹ * (M - c • (1 : Matrix (Fin 2) (Fin 2) F)) i j := by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [heq, hxy, ← mul_assoc, inv_mul_cancel₀ hπ0, one_mul]
    exact hy
  have ht := (hopt _ _ hint).2
  have hle := (O.valuation_le_one_iff _).2 ht
  rw [map_inv₀] at hle
  have hpos : 0 < O.valuation π := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hπ0
  have := one_le_inv_iff₀.mpr ⟨hpos, hπ.le⟩
  have h1 : (O.valuation π)⁻¹ = 1 := le_antisymm hle this
  rw [inv_eq_one] at h1
  exact absurd h1 (ne_of_lt hπ)

end RH.OggTheorem
