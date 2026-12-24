import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextSplit

/-! The two prediction costs for one signed sum in the periodic Wilson law. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 YMCentre.StrongCoupling YMIRBasin.ConcreteLink
open YMCentre.Compactified (halfReTr)

namespace R35.Next

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

/-- Each summand has a fixed direction and amplitude across both link updates.
The predictor cannot observe either link. The square retains all signed cross terms. -/
theorem total_signed {ι : Type*} (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (ρ : Fin 4) (i : Fin 3) (s : Finset ι) (w : ι → ℝ) (F : ι → Ω → ℝ) {P : Ω → ℝ}
    (hf : ∀ j ∈ s, Continuous (F j)) (hp : Continuous P)
    (hF : ∀ j ∈ s, ∀ U : Ω, ∃ (a : ℝ) (V : SUN 2), ∀ h g : SUN 2,
      F j (updateLink (updateLink U x (otherDir ρ i) h) x ρ g) = a * halfReTr (g * V))
    (hP : ∀ (U : Ω) (g : SUN 2), P (updateLink U x ρ g) = P U)
    (hQ : ∀ (U : Ω) (h : SUN 2), P (updateLink U x (otherDir ρ i) h) = P U) :
    let S := fun U => ∑ j ∈ s, w j * F j U
    (3 / ((1 + 6*|β|) * (3 + 2*(6*|β|))) +
      9 * β^2 * Real.exp (-12 * |β|) / (4 * (factor β)^2)) * E β (fun U => S U ^ 2) ≤
      E β (fun U => (S U - P U)^2) := by
  intro S
  have hc : Continuous S :=
    continuous_finsetSum _ fun j hj => continuous_const.mul (hf j hj)
  have hfirst : ∀ j ∈ s, ∀ U : Ω, ∃ (a : ℝ) (V : SUN 2), ∀ g : SUN 2,
      F j (updateLink U x ρ g) = a * halfReTr (g * V) := by
    intro j hj U
    obtain ⟨a, V, h⟩ := hF j hj U
    refine ⟨a, V, ?_⟩
    have hu : updateLink U x (otherDir ρ i) (U x (otherDir ρ i)) = U := by
      simp [updateLink, linkUpdate]
    have he := h (U x (otherDir ρ i))
    rwa [hu] at he
  have h1 := R35.Loss.wilson_signed_loss hL β x ρ s w F hf
    (project_continuous hL β x ρ hc) hfirst (project_update β x ρ S)
  have h2 := wilson_projected_signed hL β x ρ i s w F hf hp hF hQ
  rw [project_split hL β x ρ hc hp hP, add_mul]
  refine add_le_add ?_ ?_
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (E β _)]
    exact h1
  · have hd : 0 < 4 * (factor β)^2 := by unfold factor; positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hd, mul_comm (E β _)]
    exact h2

end R35.Next
