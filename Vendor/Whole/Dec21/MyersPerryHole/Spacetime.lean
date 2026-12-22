import Vendor.Whole.Dec21.MyersPerryHole.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Metrics on open sets of `ℝ^ι`: curvature, signature, causal curves, black holes

A spacetime here is an open set `U` of `ℝ^ι` with a matrix-valued function `g`, the metric in the coordinates of `ℝ^ι`.

* `christoffel g ρ μ ν`, `riemann g ρ σ μ ν`, `ricci g σ ν`: the Christoffel symbols, the Riemann tensor and the Ricci
  tensor `R_{σν} = Σ_ρ R^ρ_{σρν}`, by their coordinate formulas.
* `IsLorentzian M`: `M = Eᵀ diag(−1, 1, …, 1) E` with `E` invertible.
* `FutureCurve g U γ v T`: `γ : [0, T] → U` is `C¹` with velocity `v`, causal (`g(v, v) ≤ 0`) and future-directed (the time
  coordinate increases).
* `Reaches g U p q`: a future-directed causal curve goes from `p` to `q`.
* `blackHoleRegion g U`: the points of `U` whose causal future stays within a bounded spatial distance.
* `IsVacuumBlackHole g U`: the metric is smooth, Lorentzian, Ricci-flat and asymptotically flat, its time coordinate is a
  time function, and both the black-hole region and its complement are non-empty.

On the proof path: the vocabulary of `RH.MPHole.cell_isVacuumBlackHole`, the spacetime whose horizon function is
`RH.RungHoles.mp8`.
-/

set_option autoImplicit false

namespace RH.MPHole

open Matrix

/-! ## 1. Curvature -/

section Curvature

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Christoffel symbols `Γ^ρ_{μν} = ½ Σ_σ g^{ρσ} (∂_μ g_{σν} + ∂_ν g_{σμ} − ∂_σ g_{μν})`. -/
noncomputable def christoffel (g : (ι → ℝ) → Matrix ι ι ℝ) (ρ μ ν : ι) (x : ι → ℝ) : ℝ :=
  1 / 2 * ∑ σ, (g x)⁻¹ ρ σ *
    (pd μ (fun y => g y σ ν) x + pd ν (fun y => g y σ μ) x - pd σ (fun y => g y μ ν) x)

/-- The Riemann tensor
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} − ∂_ν Γ^ρ_{μσ} + Σ_λ (Γ^ρ_{μλ} Γ^λ_{νσ} − Γ^ρ_{νλ} Γ^λ_{μσ})`. -/
noncomputable def riemann (g : (ι → ℝ) → Matrix ι ι ℝ) (ρ σ μ ν : ι) (x : ι → ℝ) : ℝ :=
  pd μ (christoffel g ρ ν σ) x - pd ν (christoffel g ρ μ σ) x +
    ∑ l, (christoffel g ρ μ l x * christoffel g l ν σ x - christoffel g ρ ν l x * christoffel g l μ σ x)

/-- The Ricci tensor `R_{σν} = Σ_ρ R^ρ_{σρν}`. -/
noncomputable def ricci (g : (ι → ℝ) → Matrix ι ι ℝ) (σ ν : ι) (x : ι → ℝ) : ℝ :=
  ∑ ρ, riemann g ρ σ ρ ν x

end Curvature

/-! ## 2. Signature, causal curves, black holes -/

section Causal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The index type of `(t, z, w)`: `inl 0` is the time coordinate `t`, `inl 1` is `z`, and `inr i` are the `w_i`. -/
abbrev Ix (n : Type*) := Fin 2 ⊕ n

/-- The signs of Minkowski's metric: `−1` for `t`, `1` for the others. -/
def sgn : Ix n → ℝ
  | Sum.inl 0 => -1
  | _ => 1

/-- Minkowski's metric `diag(−1, 1, …, 1)`. -/
def minkowski : Matrix (Ix n) (Ix n) ℝ := Matrix.diagonal sgn

/-- A matrix is Lorentzian if a change of basis takes it to `diag(−1, 1, …, 1)`. -/
def IsLorentzian (M : Matrix (Ix n) (Ix n) ℝ) : Prop :=
  ∃ E : Matrix (Ix n) (Ix n) ℝ, IsUnit E.det ∧ M = Eᵀ * minkowski * E

/-- `g(v, v) = Σ g_{μν} v^μ v^ν`. -/
def quad (M : Matrix (Ix n) (Ix n) ℝ) (v : Ix n → ℝ) : ℝ := ∑ μ, ∑ ν, M μ ν * v μ * v ν

/-- The square of the distance from the axis of time: `z² + Σ w_i²`. -/
def spaceSq (x : Ix n → ℝ) : ℝ := x (Sum.inl 1) ^ 2 + ∑ i, x (Sum.inr i) ^ 2

/-- A `C¹` curve `γ : [0, T] → U` with velocity `v`, causal and future-directed for the metric `g`. -/
structure FutureCurve (g : (Ix n → ℝ) → Matrix (Ix n) (Ix n) ℝ) (U : Set (Ix n → ℝ))
    (γ v : ℝ → Ix n → ℝ) (T : ℝ) : Prop where
  mem : ∀ s ∈ Set.Icc 0 T, γ s ∈ U
  deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt γ (v s) (Set.Icc 0 T) s
  cont : ContinuousOn v (Set.Icc 0 T)
  causal : ∀ s ∈ Set.Icc 0 T, quad (g (γ s)) (v s) ≤ 0
  future : ∀ s ∈ Set.Icc 0 T, 0 < v s (Sum.inl 0)

/-- A future-directed causal curve in `U` goes from `p` to `q`. -/
def Reaches (g : (Ix n → ℝ) → Matrix (Ix n) (Ix n) ℝ) (U : Set (Ix n → ℝ)) (p q : Ix n → ℝ) : Prop :=
  ∃ (γ v : ℝ → Ix n → ℝ) (T : ℝ), 0 ≤ T ∧ FutureCurve g U γ v T ∧ γ 0 = p ∧ γ T = q

/-- **The black-hole region**: the points whose causal future stays within a bounded distance of the axis of time, so no
future-directed causal curve from them goes arbitrarily far away. -/
def blackHoleRegion (g : (Ix n → ℝ) → Matrix (Ix n) (Ix n) ℝ) (U : Set (Ix n → ℝ)) : Set (Ix n → ℝ) :=
  {p | p ∈ U ∧ ∃ R : ℝ, ∀ q, Reaches g U p q → spaceSq q ≤ R}

/-- **A vacuum black hole**: a smooth Lorentzian metric on an open set that contains everything far from the axis of time,
Ricci-flat, tending to Minkowski's metric far away, whose causal vectors all move in time, with a non-empty black-hole
region and a non-empty exterior. -/
structure IsVacuumBlackHole (g : (Ix n → ℝ) → Matrix (Ix n) (Ix n) ℝ) (U : Set (Ix n → ℝ)) : Prop where
  isOpen : IsOpen U
  far_mem : ∃ R : ℝ, ∀ x, R < spaceSq x → x ∈ U
  smooth : ∀ μ ν, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U
  lorentzian : ∀ x ∈ U, IsLorentzian (g x)
  time : ∀ x ∈ U, ∀ v, v ≠ 0 → quad (g x) v ≤ 0 → v (Sum.inl 0) ≠ 0
  vacuum : ∀ x ∈ U, ∀ μ ν, ricci g μ ν x = 0
  flat_far : ∀ δ > 0, ∃ R : ℝ, ∀ x, R < spaceSq x → ∀ μ ν, |g x μ ν - minkowski μ ν| ≤ δ
  region_nonempty : (blackHoleRegion g U).Nonempty
  exterior_nonempty : (U \ blackHoleRegion g U).Nonempty

end Causal

end RH.MPHole
