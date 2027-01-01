import Vendor.Whole.Dec31.RipplesLight.Classical
import Vendor.Whole.Dec30.EinsteinLimit.Only

/-!
# Root II with light: what the quantum circle follows is exactly Einstein's equations with light as the source

`rootIIJoint` follows the vacuum metrics, and knows of what it follows only the equations for `P` and `P'`; `rootIIVacuum` gets all of Einstein's equations from two conditions on the states. Here there is no condition.

**`rootII_light`**: as `ħ → 0`, states of bounded energy follow every Gowdy metric that solves Einstein's equations with streams of light round the circle, and whatever such states follow is such a metric. The light takes up the momentum that the metric
lacks (`light_momentum`); with none to take up the metric is a vacuum metric.

Not proved: that the energy of this light is the energy of the ripples of the states. The light here is the least one that the momentum asks for (`light_least`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.RipplesLight

open Set Filter MeasureTheory UpperHalfPlane RH.GravityLaw RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.EinsteinLimit
open RH.GravityLaw.Gowdy (late)
open scoped Topology InnerProductSpace

section
variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ)

/-- Every solution with light is followed. -/
def EveryLight : Prop := ∀ (P P' : Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ), (∀ r ∈ late T0, ContDiffAt ℝ 3 P r) → (∀ r ∈ late T0, ContDiffAt ℝ 3 P' r) →
  (∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, T0 < t → P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
  SolvesWithLight L P P' (late T0) → T0 < τ₀ → InTable P P' τ₀ τ₁ → ∃ x, Follows T L f V N x P P' τ₀ τ₁

/-- What is followed is a solution with light. -/
def OnlyLight : Prop := ∀ (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) (x : ∀ ħ, HN (N ħ + 1)),
  (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) → (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r) →
  (∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
  InTable P P' τ₀ τ₁ → Follows T L f V N x P P' τ₀ τ₁ → SolvesWithLight L P P' {r | r 0 ∈ Ioo τ₀ τ₁}
end

theorem everyLight {κ : Type*} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) : EveryLight T L f V ptsN := by
  intro P P' T0 τ₀ τ₁ hP hP' pP pP' hlight h0 ⟨g, hg⟩
  by_cases hle : τ₀ ≤ τ₁
  swap
  · exact ⟨fun ħ => vac T (ptsN ħ + 1) (eps_nonneg (gRen (fun _ _ => 1) ħ) (ptsN ħ) 0), fun ħ _ => norm_vac T _ _, ⟨0, .of_forall fun ħ τ hτ => absurd (hτ.1.trans hτ.2) hle⟩,
      fun τ hτ => absurd (hτ.1.trans hτ.2) hle⟩
  have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have hF := hlight.field (Gowdy.isOpen_late T0) (fun r hr => (hP r hr).of_le h23) fun r hr => (hP' r hr).of_le h23
  have hW : IsWave L T0 fun r => ((g • gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ) := isWave_smul g (isWave_of_field hP hP' pP pP' hF)
  obtain ⟨E, hE⟩ := ptsN_choice_energy hL hW h0 hle fun t ht θ => coe_mem_tileC.2 (hg t ht θ)
  obtain ⟨x, h1, h2, h3⟩ := states_of_metric hL tendsto_ptsN T f V hV hW h0 (fun ħ x => ∀ τ ∈ Icc τ₀ τ₁, EnergyLe T L ħ (ptsN ħ) τ E (V ħ (ptsN ħ) τ 0 x)) fun η hη => by
    filter_upwards [self_mem_nhdsWithin, hE η hη] with ħ hħ hF
    exact hF T (V ħ (ptsN ħ)) (hV ħ hħ (ptsN ħ))
  exact ⟨x, fun ħ _ => h1 ħ, ⟨E, h2⟩, h3⟩

theorem onlyLight {κ : Type*} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) : OnlyLight T L obsO V ptsN := by
  intro P P' τ₀ τ₁ x hP hP' pP pP' hin hx
  have hF := onlySolutions_rate T hL V hV P P' τ₀ τ₁ x hP hP' pP pP' hin hx
  rcases (Ioo τ₀ τ₁).eq_empty_or_nonempty with h | ⟨t₁, ht₁⟩
  · have no : ∀ r : Coord 2, r 0 ∉ Ioo τ₀ τ₁ := fun r => by rw [h]; exact Set.notMem_empty _
    exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun r hr => absurd hr (no r), fun _ _ _ => ⟨rfl, rfl, rfl⟩, fun p hp => absurd hp (no (Gowdy.base p))⟩
  · obtain ⟨lam, c, d, hc, hd, -, -, h1, h2, h3⟩ := light_of_field hL hP hP' pP pP' hF ht₁
    exact ⟨lam, fun _ => c, fun _ => d, fun r hr => ⟨h1 r hr, contDiffAt_const, contDiffAt_const, hc, hd⟩, fun t x ht => ⟨h2 t x ht, rfl, rfl⟩, h3⟩

/-- **Root II with light.** For every wave system and every length of the circle, on `⌈ħ^(−1/49)⌉ + 1` tables: as `ħ → 0` states of bounded energy follow every Gowdy metric in the table that solves Einstein's equations with streams of light round the circle,
and what such states follow in the table is such a metric. No hypothesis. -/
theorem rootII_light (T : WaveSystem ℕ) {L : ℝ} (hL : 0 < L) : ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ),
    Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ (∃ α : ℝ, 0 < α ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ (-α) ≤ N ħ) ∧ EveryLight T L f V N ∧ OnlyLight T L f V N := by
  obtain ⟨-, V, -, hV⟩ := exists_obs_flows T hL
  exact ⟨obsO, V, ptsN, obsO_separating, hV, ⟨1 / 49, by norm_num, .of_forall ptsN_ge⟩, everyLight T hL obsO V hV, onlyLight T hL V hV⟩

end RH.RipplesLight

#print axioms RH.RipplesLight.everyLight
#print axioms RH.RipplesLight.onlyLight
#print axioms RH.RipplesLight.rootII_light
