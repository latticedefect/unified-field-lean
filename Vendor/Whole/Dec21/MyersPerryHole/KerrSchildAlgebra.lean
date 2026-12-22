import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# The quadratic term of the Ricci tensor of a Kerr–Schild metric, as finite sums

With `⟨u, v⟩ = Σ ε u v`, a null vector `k` and an array `B` (`B α μ = ∂_α k_μ`) with `Σ_ρ ε_ρ k_ρ B_{ρλ} = 0` (geodesic) and
`Σ_ρ ε_ρ k_ρ B_{λρ} = 0` (null everywhere), the product of two Christoffel symbols of `η + H k k` contracts to
`½ (δ² − H² (|B|² − tr B²)) k_μ k_ν`, `δ = ⟨k, a⟩`, `a = ∂H` (`quadratic_term`).

On the proof path: the term `Γ^ρ_{νλ} Γ^λ_{ρμ}` in `RH.MPHole.ricci_kerrSchild`.
-/

set_option autoImplicit false

namespace RH.MPHole

variable {ι : Type*} [Fintype ι]

/-- A double sum of a product is the product of the sums. -/
theorem dsum_mul (u v : ι → ℝ) : ∑ ρ, ∑ l, u ρ * v l = (∑ ρ, u ρ) * ∑ l, v l :=
  (Finset.sum_mul_sum Finset.univ Finset.univ u v).symm

/-- The contraction of `k_ρ p_λ + q_ρ k_λ + c W_{ρλ}` with `k_λ p'_ρ + q'_λ k_ρ + c' W_{λρ}`, for `W` antisymmetric and killed
by `k`. -/
theorem contraction (ε k p q p' q' : ι → ℝ) (c c' : ℝ) (W : ι → ι → ℝ)
    (hk : ∑ ρ, ε ρ * k ρ * k ρ = 0) (hW : ∀ ρ l, W ρ l = -W l ρ) (hkW : ∀ l, ∑ ρ, ε ρ * k ρ * W ρ l = 0) :
    ∑ ρ, ∑ l, ε ρ * ε l * ((k ρ * p l + q ρ * k l + c * W ρ l) * (k l * p' ρ + q' l * k ρ + c' * W l ρ))
      = (∑ ρ, ε ρ * k ρ * p' ρ) * (∑ l, ε l * k l * p l) + (∑ ρ, ε ρ * k ρ * q ρ) * (∑ l, ε l * k l * q' l)
        - c * c' * ∑ ρ, ∑ l, ε ρ * ε l * W ρ l ^ 2 := by
  have hkW' : ∀ ρ, ∑ l, ε l * k l * W ρ l = 0 := fun ρ => by
    have := hkW ρ
    calc ∑ l, ε l * k l * W ρ l = -∑ l, ε l * k l * W l ρ := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ => by rw [hW ρ l]; ring
      _ = 0 := by rw [this, neg_zero]
  have e1 : ∑ ρ, ∑ l, (ε ρ * k ρ * p' ρ) * (ε l * k l * p l) = _ := dsum_mul _ _
  have e2 : ∑ ρ, ∑ l, (ε ρ * k ρ * k ρ) * (ε l * p l * q' l) = _ := dsum_mul _ _
  have e3 : ∑ ρ, ∑ l, (c' * ε l * p l) * (ε ρ * k ρ * W l ρ) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.mul_sum, hkW' l, mul_zero]
  have e4 : ∑ ρ, ∑ l, (ε ρ * q ρ * p' ρ) * (ε l * k l * k l) = _ := dsum_mul _ _
  have e5 : ∑ ρ, ∑ l, (ε ρ * k ρ * q ρ) * (ε l * k l * q' l) = _ := dsum_mul _ _
  have e6 : ∑ ρ, ∑ l, (c' * ε ρ * q ρ) * (ε l * k l * W l ρ) = 0 := by
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [← Finset.mul_sum, hkW ρ, mul_zero]
  have e7 : ∑ ρ, ∑ l, (c * ε ρ * p' ρ) * (ε l * k l * W ρ l) = 0 := by
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [← Finset.mul_sum, hkW' ρ, mul_zero]
  have e8 : ∑ ρ, ∑ l, (c * ε l * q' l) * (ε ρ * k ρ * W ρ l) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.mul_sum, hkW l, mul_zero]
  rw [hk, zero_mul] at e2
  rw [hk, mul_zero] at e4
  have split : ∑ ρ, ∑ l, ε ρ * ε l * ((k ρ * p l + q ρ * k l + c * W ρ l) * (k l * p' ρ + q' l * k ρ + c' * W l ρ))
      = (∑ ρ, ∑ l, (ε ρ * k ρ * p' ρ) * (ε l * k l * p l)) + (∑ ρ, ∑ l, (ε ρ * k ρ * k ρ) * (ε l * p l * q' l))
        + (∑ ρ, ∑ l, (c' * ε l * p l) * (ε ρ * k ρ * W l ρ)) + (∑ ρ, ∑ l, (ε ρ * q ρ * p' ρ) * (ε l * k l * k l))
        + (∑ ρ, ∑ l, (ε ρ * k ρ * q ρ) * (ε l * k l * q' l)) + (∑ ρ, ∑ l, (c' * ε ρ * q ρ) * (ε l * k l * W l ρ))
        + (∑ ρ, ∑ l, (c * ε ρ * p' ρ) * (ε l * k l * W ρ l)) + (∑ ρ, ∑ l, (c * ε l * q' l) * (ε ρ * k ρ * W ρ l))
        - c * c' * ∑ ρ, ∑ l, ε ρ * ε l * W ρ l ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hW l ρ]
    ring
  rw [split, e1, e2, e3, e4, e5, e6, e7, e8]
  ring

/-- **The quadratic term of the Ricci tensor.** `T a B k H δ ν ρ l` is twice the Christoffel symbol with its first index
lowered, `∂_ν h_{ρl} + ∂_l h_{ρν} − ∂_ρ h_{νl} + H δ k_ρ k_ν k_l` for `h = H k k`. -/
theorem quadratic_term (ε k a : ι → ℝ) (B : ι → ι → ℝ) (H : ℝ) (hk : ∑ ρ, ε ρ * k ρ * k ρ = 0)
    (hgeo : ∀ l, ∑ ρ, ε ρ * k ρ * B ρ l = 0) (hnull : ∀ l, ∑ ρ, ε ρ * k ρ * B l ρ = 0) (μ ν : ι) :
    ∑ ρ, ∑ l, ε ρ * ε l *
        ((k ρ * (a ν * k l + H * (B ν l + B l ν) + k ν * a l + H * (∑ α, ε α * k α * a α) * k ν * k l)
            + (H * (B ν ρ - B ρ ν) - a ρ * k ν) * k l + H * k ν * (B l ρ - B ρ l)) *
          (k l * (a μ * k ρ + H * (B μ ρ + B ρ μ) + k μ * a ρ + H * (∑ α, ε α * k α * a α) * k μ * k ρ)
            + (H * (B μ l - B l μ) - a l * k μ) * k ρ + H * k μ * (B ρ l - B l ρ)))
      = 2 * ((∑ α, ε α * k α * a α) ^ 2
          - H ^ 2 * ((∑ ρ, ∑ l, ε ρ * ε l * B ρ l ^ 2) - ∑ ρ, ∑ l, ε ρ * ε l * (B ρ l * B l ρ))) * (k μ * k ν) := by
  set δ := ∑ α, ε α * k α * a α with hδ
  have hp : ∀ ν, ∑ l, ε l * k l * (a ν * k l + H * (B ν l + B l ν) + k ν * a l + H * δ * k ν * k l) = δ * k ν := by
    intro ν
    have : ∑ l, ε l * k l * (a ν * k l + H * (B ν l + B l ν) + k ν * a l + H * δ * k ν * k l)
        = (a ν + H * δ * k ν) * (∑ l, ε l * k l * k l) + H * (∑ l, ε l * k l * B ν l) + H * (∑ l, ε l * k l * B l ν)
          + k ν * ∑ l, ε l * k l * a l := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [this, hk, hgeo, hnull, ← hδ]; ring
  have hq : ∀ ν, ∑ ρ, ε ρ * k ρ * (H * (B ν ρ - B ρ ν) - a ρ * k ν) = -(δ * k ν) := by
    intro ν
    have : ∑ ρ, ε ρ * k ρ * (H * (B ν ρ - B ρ ν) - a ρ * k ν)
        = H * (∑ l, ε l * k l * B ν l) - H * (∑ l, ε l * k l * B l ν) - k ν * ∑ l, ε l * k l * a l := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [this, hgeo, hnull, ← hδ]; ring
  have hW : ∀ l, ∑ ρ, ε ρ * k ρ * (B l ρ - B ρ l) = 0 := by
    intro l
    have : ∑ ρ, ε ρ * k ρ * (B l ρ - B ρ l) = (∑ ρ, ε ρ * k ρ * B l ρ) - ∑ ρ, ε ρ * k ρ * B ρ l := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [this, hgeo, hnull, sub_zero]
  have hsq : ∑ ρ, ∑ l, ε ρ * ε l * (B l ρ - B ρ l) ^ 2
      = 2 * ((∑ ρ, ∑ l, ε ρ * ε l * B ρ l ^ 2) - ∑ ρ, ∑ l, ε ρ * ε l * (B ρ l * B l ρ)) := by
    have h1 : ∑ ρ, ∑ l, ε ρ * ε l * B l ρ ^ 2 = ∑ ρ, ∑ l, ε ρ * ε l * B ρ l ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun l _ => by ring
    have h2 : ∑ ρ, ∑ l, ε ρ * ε l * (B l ρ - B ρ l) ^ 2
        = (∑ ρ, ∑ l, ε ρ * ε l * B l ρ ^ 2) + (∑ ρ, ∑ l, ε ρ * ε l * B ρ l ^ 2)
          - 2 * ∑ ρ, ∑ l, ε ρ * ε l * (B ρ l * B l ρ) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h2, h1]; ring
  rw [contraction ε k _ _ _ _ (H * k ν) (H * k μ) (fun ρ l => B l ρ - B ρ l) hk (fun ρ l => by ring) hW, hp, hp, hq, hq, hsq]
  ring

end RH.MPHole
