import Vendor.Whole.Dec30.EinsteinLimit.Target
import Vendor.Whole.Dec30.EinsteinLimit.RateLimit

/-!
# What is proved of `RootIIJoint`

* **`everySolution_rate`**: demand (2) on `⌈ħ^(−1/49)⌉` points: every Gowdy solution of Einstein's vacuum equations in the table is followed by unit states of bounded energy, for every wave system, all observables and all evolutions.
* **`rootIIJoint_rate`**: demands (1) and (2) of `RootIIJoint`, with no hypothesis: `N ħ ≥ ħ^(−1/49)`, and every solution followed.

Its third demand, `OnlySolutions`, that what states of bounded energy follow solves the field equations for `P` and `P'`, is `onlySolutions_rate` in `Only.lean`, and the three together are `rootIIJoint`.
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

/-- **Every Gowdy solution of Einstein's vacuum equations in the table is followed by unit states of bounded energy**, on `⌈ħ^(−1/49)⌉` points: the second demand of `RootIIJoint`. -/
theorem everySolution_rate {κ : Type*} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) : EverySolution T L f V ptsN := by
  intro P P' lam T0 τ₀ τ₁ hP hP' hl pP pP' _ hvac h0 ⟨g, hg⟩
  by_cases hle : τ₀ ≤ τ₁
  swap
  · exact ⟨fun ħ => vac T (ptsN ħ + 1) (eps_nonneg (gRen (fun _ _ => 1) ħ) (ptsN ħ) 0), fun ħ _ => norm_vac T _ _, ⟨0, .of_forall fun ħ τ hτ => absurd (hτ.1.trans hτ.2) hle⟩,
      fun τ hτ => absurd (hτ.1.trans hτ.2) hle⟩
  have hW : IsWave L T0 fun r => ((g • gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ) := isWave_smul g (isWave_of_vacuum hP hP' hl pP pP' hvac)
  obtain ⟨E, hE⟩ := ptsN_choice_energy hL hW h0 hle fun t ht θ => coe_mem_tileC.2 (hg t ht θ)
  obtain ⟨x, h1, h2, h3⟩ := states_of_metric hL tendsto_ptsN T f V hV hW h0 (fun ħ x => ∀ τ ∈ Icc τ₀ τ₁, EnergyLe T L ħ (ptsN ħ) τ E (V ħ (ptsN ħ) τ 0 x)) fun η hη => by
    filter_upwards [self_mem_nhdsWithin, hE η hη] with ħ hħ hF
    exact hF T (V ħ (ptsN ħ)) (hV ħ hħ (ptsN ħ))
  exact ⟨x, fun ħ _ => h1 ħ, ⟨E, h2⟩, h3⟩

/-- **Demands (1) and (2), with observables and an evolution that exist.** -/
theorem rootIIJoint_rate (T : WaveSystem ℕ) {L : ℝ} (hL : 0 < L) : ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ),
    Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ (∃ α : ℝ, 0 < α ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ (-α) ≤ N ħ) ∧ EverySolution T L f V N := by
  obtain ⟨f, V, hf, hV⟩ := exists_obs_flows T hL
  exact ⟨f, V, ptsN, hf, hV, ⟨1 / 49, by norm_num, .of_forall ptsN_ge⟩, everySolution_rate T hL f V hV⟩

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.everySolution_rate
#print axioms RH.GravityLaw.EinsteinLimit.rootIIJoint_rate
