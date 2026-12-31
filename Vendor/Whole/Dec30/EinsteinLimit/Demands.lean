import Vendor.Whole.Dec30.EinsteinLimit.Target
import Vendor.Whole.Dec30.EinsteinLimit.RateLimit

/-!
# What is proved of `RootIIJoint`

**`rootIIJoint_rate`**: demand (1), the number of points is at least a power of `1/ħ`, with the power `1/49`; and demand (2) without the bound of the energy: on that number of points the lattices follow every Gowdy solution of Einstein's vacuum
equations in the table.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace

/-- Observables that separate the points of the table, and an evolution of the lattice at every `ħ > 0` and every number of points. -/
theorem exists_obs_flows (T : WaveSystem ℕ) {L : ℝ} (hL : 0 < L) : ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)),
    Separating f ∧ ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n) := by
  classical
  obtain ⟨f, hf⟩ := exists_separating
  have key : ∀ ħ n, ∃ V, 0 < ħ → IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V := fun ħ n => by
    by_cases hħ : 0 < ħ
    · obtain ⟨V, hV⟩ := exists_gowdyFlow T (Z := fun _ _ => 1) (ħ := ħ) n (by simpa using hħ) hL
      exact ⟨V, fun _ => hV⟩
    · exact ⟨fun _ _ => 1, fun h => absurd h hħ⟩
  choose V hV using key
  exact ⟨f, V, hf, fun ħ hħ n => hV ħ n hħ⟩

/-- **Demand (1), and demand (2) without the bound of the energy.** -/
theorem rootIIJoint_rate (T : WaveSystem ℕ) {L : ℝ} (hL : 0 < L) : ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ),
    Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ (∃ α : ℝ, 0 < α ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ (-α) ≤ N ħ) ∧
      ClassicalLimit L f fun ħ => latGowdy T L ħ (N ħ) f (V ħ (N ħ)) := by
  obtain ⟨f, V, hf, hV⟩ := exists_obs_flows T hL
  exact ⟨f, V, ptsN, hf, hV, ⟨1 / 49, by norm_num, .of_forall ptsN_ge⟩, einstein_limit_rate hL T f V hV⟩

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.rootIIJoint_rate
