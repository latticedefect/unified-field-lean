import Vendor.Whole.Dec30.EinsteinLimit.Flux
import Vendor.Whole.Dec25.RootIILimit.TimesEnergy

/-!
# Root II, with the two limits taken together: the target

Adopted by Tom on 30 December 2026 ("Adopt it"). `Root.RootII` and `RootIILimit.RootIIRen` take the points to infinity at a fixed `ħ`; they stay in the tree as earlier forms. Here `ħ → 0` and the number of points grows with it.

**`RootIIJoint`**: for every wave system and every length `L` there are observables that separate the points of the table, and a number of points `N ħ`, such that the lattice with Planck's constant `ħ` on `N ħ + 1` tables, not renormalised,
satisfies

1. *enough points*: `N ħ ≥ ħ^(−α)` for some `α > 0`, for small `ħ`;
2. `EverySolution`: every periodic Gowdy metric that solves Einstein's vacuum equations is followed by unit states of bounded energy, in every smeared field at every time of an interval in which its points stay in one open copy of the table;
3. `OnlySolutions`: if unit states of bounded energy follow a periodic metric of class `C²` inside the table, then `P` and `P'` solve Einstein's field equations for `P` and `P'`. The equations for `λ`, with the momentum constraint, are not asked.

**It is a theorem since 31 December 2026: `rootIIJoint`** (`Only.lean`), with no hypothesis: (1) with `α = 1/49`, (2) `everySolution_rate`, (3) `onlySolutions_rate`. With the evolution frozen (2) and (3) fail (`not_everySolution_frozen`, `frozen_onlySolutions_fails`).

**Why `ħ` runs to `0` with the points** (Tom, 30 December: "e=hv and I wouldn't call it light down there its flip bits", "h / pi is the flip", "its the minimum quantum of action"). At a fixed `ħ`, with the points taken to infinity, only
flip bits are left. For light the hand is `−ħ` or `+ħ` with nothing between, so the flip `h/π = 2ħ` is the smallest change of action it can make. That is his picture. In the Lean: light has exactly two hands, of helicity `±1`
(`Linearised.exists_helicity_basis`, classical); the limit proved at one coupling is a single real field, the wave that is the same at every table (`FreeString.continuumCore`, `light_on_tables`), which has no hands, so the flip is not in it.
`E = hν` is why no light cone is asked here: the commutator of two fields is `ħ` times the classical signal between them, so in this limit all fields commute, and the cone shows only at the order `ħ`.

The bound of the energy is in (3) for a reason, on paper: states of unlimited energy can carry fast spinning ripples whose angular momentum pushes the path off a solution. That a metric with the field equations is a vacuum metric needs in
addition that the total momentum round the circle is zero (`Root.total_flux_zero`, `Flux.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open RH.GravityLaw.Gowdy (late FieldEquations)

open scoped Topology InnerProductSpace

section
variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ)

/-- At the time `τ` the state `y` of the lattice has at most the energy `E` above the lowest one, in the units of the classical lattice. -/
def EnergyLe (ħ : ℝ) (n : ℕ) (τ E : ℝ) (y : HN (n + 1)) : Prop := ∃ q : QN (n + 1), embN (n + 1) q = y ∧
  ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n τ * enN T n (eps (gRen (fun _ _ => 1) ħ) n τ) q ≤ E

/-- **States follow a metric**: unit states of bounded energy in which, as `ħ → 0`, every smeared field at every time of `[τ₀, τ₁]` has the value it has on the points `(P', e^{−P})`. -/
structure Follows (x : ∀ ħ, HN (N ħ + 1)) (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) : Prop where
  unit : ∀ ħ, 0 < ħ → ‖x ħ‖ = 1
  energy : ∃ E : ℝ, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc τ₀ τ₁, EnergyLe T L ħ (N ħ) τ E (V ħ (N ħ) τ 0 (x ħ))
  fields : ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪x ħ, (latGowdy T L ħ (N ħ) f (V ħ (N ħ))).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0)
    (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (Gowdy.pt τ θ)) : ℝ) : ℂ) * Complex.I)))

/-- The points of the metric lie in one open copy of the table during `[τ₀, τ₁]`. -/
def InTable (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) : Prop := ∃ g : W, ∀ τ ∈ Icc τ₀ τ₁, ∀ θ, g • gowdyPt P P' (Gowdy.pt τ θ) ∈ tile

/-- **Every solution is followed.** -/
def EverySolution : Prop := ∀ (P P' lam : Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ),
  (∀ r ∈ late T0, ContDiffAt ℝ 3 P r) → (∀ r ∈ late T0, ContDiffAt ℝ 3 P' r) → (∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) →
  (∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, T0 < t → P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
  (∀ t x, T0 < t → lam (Gowdy.pt t (x + L)) = lam (Gowdy.pt t x)) →
  IsVacuum (Gowdy.gowdy P P' lam) (Gowdy.base ⁻¹' late T0) → T0 < τ₀ → InTable P P' τ₀ τ₁ → ∃ x, Follows T L f V N x P P' τ₀ τ₁

/-- **What states of bounded energy follow solves Einstein's field equations for `P` and `P'`.** Nothing is said of `λ`: such a metric need not be a vacuum metric (`followed_not_vacuum`). -/
def OnlySolutions : Prop := ∀ (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) (x : ∀ ħ, HN (N ħ + 1)),
  (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P r) → (∀ r : Coord 2, r 0 ∈ Ioo τ₀ τ₁ → ContDiffAt ℝ 2 P' r) →
  (∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
  InTable P P' τ₀ τ₁ → Follows T L f V N x P P' τ₀ τ₁ → FieldEquations P P' {r | r 0 ∈ Ioo τ₀ τ₁}

end

/-- **Root II, with the two limits taken together.** -/
def RootIIJoint : Prop := ∀ (T : WaveSystem ℕ) (L : ℝ), 0 < L → ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ),
  Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧
  (∃ α : ℝ, 0 < α ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ (-α) ≤ N ħ) ∧ EverySolution T L f V N ∧ OnlySolutions T L f V N

/-- The first direction is at least the clause of the tree. -/
theorem EverySolution.classicalLimit {κ : Type*} {T : WaveSystem κ} {L : ℝ} {f : ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {N : ℝ → ℕ}
    (H : EverySolution T L f V N) : ClassicalLimit L f fun ħ => latGowdy T L ħ (N ħ) f (V ħ (N ħ)) := fun P P' lam T0 τ₀ τ₁ a b c d e g h i j => by
  obtain ⟨x, hx⟩ := H P P' lam T0 τ₀ τ₁ a b c d e g h i j
  exact ⟨x, hx.unit, hx.fields⟩

/-- So a frozen evolution fails it. -/
theorem not_everySolution_frozen {κ : Type*} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L) {f : ℕ → Obs} (hf : Separating f) (N : ℝ → ℕ) : ¬ EverySolution T L f (fun _ _ _ _ => 1) N :=
  fun H => frozen_fails T hL hf N H.classicalLimit

/-- **What `einstein_limit` gives of it**: the statement without the rate, without the bound of the energy, and without the second direction. -/
theorem rootIIJoint_without_rate (T : WaveSystem ℕ) {L : ℝ} (hL : 0 < L) : ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ),
    Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ Tendsto N (𝓝[>] 0) atTop ∧
      ClassicalLimit L f fun ħ => latGowdy T L ħ (N ħ) f (V ħ (N ħ)) := by
  classical
  obtain ⟨f, hf⟩ := exists_separating
  have key : ∀ ħ n, ∃ V, 0 < ħ → IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V := fun ħ n => by
    by_cases hħ : 0 < ħ
    · obtain ⟨V, hV⟩ := exists_gowdyFlow T (Z := fun _ _ => 1) (ħ := ħ) n (by simpa using hħ) hL
      exact ⟨V, fun _ => hV⟩
    · exact ⟨fun _ _ => 1, fun h => absurd h hħ⟩
  choose V hV using key
  obtain ⟨N, hN, h⟩ := einstein_limit.{0} hL
  exact ⟨f, V, N, hf, fun ħ hħ n => hV ħ n hħ, hN, h T f V fun ħ hħ n => hV ħ n hħ⟩

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.not_everySolution_frozen
#print axioms RH.GravityLaw.EinsteinLimit.rootIIJoint_without_rate
