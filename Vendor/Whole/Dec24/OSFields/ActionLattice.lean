import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements

/-!
# The action-density realisation satisfies the lattice fields of `EuclideanOSPackage`

* `withinStencil_self`, `withinStencil_shift`: `y` and `y + e_μ` lie in the radius-one stencil around `y`.
* `localWilsonDensity_local`: `localWilsonDensity N L U y` depends only on the links `U z μ` with `z` in the radius-one
  stencil around `y`.
* `localWilsonDensity_lattice_fields`: the same four for `localWilsonDensity` itself.
* `actionObs_lattice_fields`: the realisation `U ↦ z (localWilsonDensity N L U y - c)` is continuous, gauge invariant,
  translation covariant, and local at radius one: the four lattice fields `latObs_continuous`,
  `latObs_gauge_invariant`, `latObs_trans_covariant`, `latObs_local` of `EuclideanOSPackage` at `actionObs`.
* `package_actionObs_local_one`: in every package, `latObs k actionObs` is local at radius one, whatever
  `stencilRadius k actionObs` is.
* `stencil_one_phys_zero`: radius one in lattice units goes to `0` in physical units when `a_k → 0`.

Why it is here: these discharge, for the distinguished observable `actionObs`, the lattice part of
`EuclideanOSPackage`; what that structure still asks of `actionObs` is its continuum part.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OSFields

open Filter Topology StatementsV3

/-- `y` lies in every stencil around itself. -/
theorem withinStencil_self {L : ℕ} (R : ℕ) (y : LatticeSite L) : WithinLatticeStencil R y y :=
  ⟨0, fun μ => by simp, by funext μ; simp⟩

/-- `y + e_μ` lies in the radius-one stencil around `y`. -/
theorem withinStencil_shift {L : ℕ} (y : LatticeSite L) (μ : Fin 4) :
    WithinLatticeStencil 1 y (latticeShift y μ) := by
  refine ⟨Pi.single μ 1, fun ν => ?_, ?_⟩
  · by_cases h : ν = μ
    · subst h; simp
    · simp [h]
  · funext ν
    simp only [latticeShift, Pi.add_apply]
    by_cases h : ν = μ
    · subst h; simp
    · simp [h]

/-- The plaquette holonomy at `y` reads only links in the radius-one stencil around `y`. -/
theorem plaquetteHolonomy_local {N L : ℕ} (U U' : LatticeConfig N L) (y : LatticeSite L)
    (h : ∀ (z : LatticeSite L) (μ : Fin 4), WithinLatticeStencil 1 y z → U z μ = U' z μ) (μ ν : Fin 4) :
    plaquetteHolonomy U y μ ν = plaquetteHolonomy U' y μ ν := by
  unfold plaquetteHolonomy
  rw [h y μ (withinStencil_self 1 y), h y ν (withinStencil_self 1 y),
    h (latticeShift y μ) ν (withinStencil_shift y μ), h (latticeShift y ν) μ (withinStencil_shift y ν)]

/-- **Locality of the action density at radius one.** -/
theorem localWilsonDensity_local (N L : ℕ) (U U' : LatticeConfig N L) (y : LatticeSite L)
    (h : ∀ (z : LatticeSite L) (μ : Fin 4), WithinLatticeStencil 1 y z → U z μ = U' z μ) :
    localWilsonDensity N L U y = localWilsonDensity N L U' y := by
  unfold localWilsonDensity
  simp only [plaquetteHolonomy_local U U' y h]

/-- `localWilsonDensity` itself (`z = 1`, `c = 0`) is continuous, gauge invariant, translation covariant, and local at
radius one. -/
theorem localWilsonDensity_lattice_fields (N L : ℕ) :
    (∀ y, Continuous fun U : LatticeConfig N L => localWilsonDensity N L U y) ∧
    (∀ y (g : LatticeSite L → SUN N) U, localWilsonDensity N L (gaugeTransform g U) y = localWilsonDensity N L U y) ∧
    (∀ y z U, localWilsonDensity N L U (y + z) = localWilsonDensity N L (configShift z U) y) ∧
    (∀ y U U', (∀ z μ, WithinLatticeStencil 1 y z → U z μ = U' z μ) →
      localWilsonDensity N L U y = localWilsonDensity N L U' y) :=
  ⟨localWilsonDensity_continuous N L, fun y g U => localWilsonDensity_gaugeTransform N L g U y,
    fun y z U => localWilsonDensity_configShift N L U y z, fun y U U' h => localWilsonDensity_local N L U U' y h⟩

/-- The realisation `U ↦ z (localWilsonDensity N L U y - c)` satisfies the four lattice fields of
`EuclideanOSPackage`: continuity, gauge invariance, translation covariance, locality at radius one. -/
theorem actionObs_lattice_fields (N L : ℕ) (z c : ℝ) :
    (∀ y, Continuous fun U : LatticeConfig N L => z * (localWilsonDensity N L U y - c)) ∧
    (∀ y (g : LatticeSite L → SUN N) U,
      z * (localWilsonDensity N L (gaugeTransform g U) y - c) = z * (localWilsonDensity N L U y - c)) ∧
    (∀ y w U, z * (localWilsonDensity N L U (y + w) - c) =
      z * (localWilsonDensity N L (configShift w U) y - c)) ∧
    (∀ y U U', (∀ w μ, WithinLatticeStencil 1 y w → U w μ = U' w μ) →
      z * (localWilsonDensity N L U y - c) = z * (localWilsonDensity N L U' y - c)) :=
  ⟨fun y => continuous_const.mul ((localWilsonDensity_continuous N L y).sub continuous_const),
    fun y g U => by rw [localWilsonDensity_gaugeTransform],
    fun y w U => by rw [localWilsonDensity_configShift],
    fun y U U' h => by rw [localWilsonDensity_local N L U U' y h]⟩

/-- In every `EuclideanOSPackage`, `latObs k actionObs` is local at radius one, whatever `stencilRadius k actionObs`
is. -/
theorem package_actionObs_local_one {N : ℕ} (P : EuclideanOSPackage N) (k : ℕ)
    (y : LatticeSite (P.L_k k)) (U U' : LatticeConfig N (P.L_k k))
    (h : ∀ (w : LatticeSite (P.L_k k)) (μ : Fin 4), WithinLatticeStencil 1 y w → U w μ = U' w μ) :
    P.latObs k P.actionObs y U = P.latObs k P.actionObs y U' := by
  rw [P.actionObs_latObs, P.actionObs_latObs, localWilsonDensity_local N (P.L_k k) U U' y h]

/-- Radius one in lattice units goes to `0` in physical units when the spacing does: `stencil_phys_zero` at
`actionObs` with `stencilRadius = 1`. -/
theorem stencil_one_phys_zero (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => ((1 : ℕ) : ℝ) * a k) atTop (𝓝 0) := by
  simpa using ha

end RH.OSFields
