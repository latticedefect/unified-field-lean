import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Continuum
import Vendor.Whole.Dec24.GravityLaw.Gowdy.Solution
import Vendor.Whole.Dec24.GravityLaw.Gowdy.WaveMap
import Vendor.Whole.Dec24.GravityLaw.TwoDim.Geodesic

/-!
# The quantised Gowdy wave map: definitions

The Gowdy field equations are the wave map from `−e^(−2τ) dτ² + dθ² + e^(−2τ) dχ²` into the half-plane
(`RH.GravityLaw.Gowdy.isWaveMap_halfPlane_iff`), with the Hamiltonian `½ ∫ (|π|² + e^(−2τ) |∂_θ z|²) dθ` at the time `τ`. With Planck's
constant `ħ` and `n + 1` points on the circle it is, divided by `ħ`,

`(ħ(n+1)/2L) (∑_i −y_i²Δ_i + (e^(−2τ)/ħ²) ∑_i d(z_i, z_{i+1})²)`,

that is `e^(−τ)` times the lattice Hamiltonian of `RH.GravityLaw.ManyPoints.Lattice` at the coupling `g² = ħ e^τ` (`gowdy_rate`,
`gowdy_eps`).

* `IsLatticeFlow`: the unitary operators `V τ σ` of the lattice theory solve the Schrödinger equation of a Hamiltonian that depends on
  the time through the couplings `g n τ`, `c n τ`.
* `gRen`, `Renormalised`: the couplings are `g² = ħ Z e^τ` and the lapse `e^(−τ)`, with the time dependence of the wave map; the
  renormalisation `Z ħ n` of the coupling and the insertions `A ħ n v` may depend on the number of points, and tend to `1` and to the
  observables `f v` as `ħ → 0`, uniformly in the number of points.
* `GowdyField`: a Hilbert space with a vector, a unitary propagator `U τ σ` and, at every time `τ`, the unitary exponentials
  `W τ v h = e^{iΦ_v(τ, h)}` of the fields smeared along the circle, in the Heisenberg picture. `GowdyField.IsLimit`: its correlations
  and the matrix elements of its propagator are limits of those of the lattice theories.
* `GowdyField.Clauses`: density of the states, continuity, the propagator and the Heisenberg relation `W(τ) = U(0,τ) W(0) U(τ,0)`,
  rotations, the light cones of the Gowdy metric, and the decoupling of the points at late times.
* `ClassicalLimit`: for every Gowdy metric that solves Einstein's vacuum equations, `P`, `Q`, `λ` periodic on the circle, and every
  interval of times, there are states in which, as `ħ → 0`, every smeared field at every time of the interval has the value of the
  solution, folded into the table.

On the proof path: the vocabulary of `RH.GravityLaw.Root.RootII`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints

open RH.GravityLaw.Gowdy (IsGowdySolution pt late)

open scoped Topology InnerProductSpace

/-! ## 1. The lattice evolution -/

section lattice

variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) (g c : ℕ → ℝ → ℝ) (n : ℕ)

/-- The coupling of neighbouring points at the time `τ`: that of the lattice theory with coupling `g n τ`. -/
def eps (τ : ℝ) : ℝ := epsL (fun m => g m τ) n

theorem eps_nonneg (τ : ℝ) : 0 ≤ eps g n τ := epsL_nonneg _ n

/-- The rate of the evolution at the time `τ`: `c n τ` times that of the lattice theory with coupling `g n τ`. -/
def rate (τ : ℝ) : ℝ := c n τ * scaleL L (fun m => g m τ) n

/-- **A unitary evolution of `n + 1` points on the circle.** `V τ σ` carries states at the time `σ` to states at the time `τ`, and
`i d/dt ⟪u, V t σ x⟫ = ⟪H(t) u, V t σ x⟫` for every `u` of the core and every state `x`, with `H(t) = rate · (ham − λ_0)`, `ham` the
Hamiltonian of `n + 1` coupled points at the coupling `eps g n t` and `λ_0` its lowest eigenvalue. -/
structure IsLatticeFlow (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) : Prop where
  refl : ∀ τ, V τ τ = 1
  comp : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ
  continuous : ∀ σ x, Continuous fun τ => V τ σ x
  schrodinger : ∀ (σ : ℝ) (x : HN (n + 1)) (F : Core (n + 1)) (τ : ℝ),
    ∃ h : cv none F ∈ (ham T (n + 1) (eps_nonneg g n τ)).domain,
      HasDerivAt (fun t => ⟪cv none F, V t σ x⟫_ℂ) (-Complex.I * ((rate L g c n τ : ℝ) *
        (⟪ham T (n + 1) (eps_nonneg g n τ) ⟨cv none F, h⟩, V τ σ x⟫_ℂ -
          (lamN T (n + 1) 0 (eps g n τ) : ℝ) * ⟪cv none F, V τ σ x⟫_ℂ))) τ

/-- An insertion: the exponential of the field number `v`, at the time `τ`, smeared with `h`. -/
abbrev Insertion (L : ℝ) : Type := ℝ × ℕ × Test L

/-- The exponential of a field at the time `τ`, in the Heisenberg picture with reference time `0`: evolve from `0` to `τ`, multiply by
`e^{iΦ_v(h)}`, evolve back. -/
def latField (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (a : Insertion L) (x : HN (n + 1)) : HN (n + 1) :=
  V 0 a.1 (phaseOp (smear L (A a.1) n a.2.1 a.2.2) (V a.1 0 x))

/-- A product of insertions applied to the state of lowest energy at the time `0`. -/
def latState (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) : List (Insertion L) → HN (n + 1)
  | [] => vac T (n + 1) (eps_nonneg g n 0)
  | a :: w => latField L n A V a (latState A V w)

end lattice

/-- **The coupling of the Gowdy wave map with a renormalisation** `Z ħ n`: `g² = ħ Z e^τ`. The time dependence `e^τ` is that of the
source metric of the wave map (`gowdy_eps`); `Z = 1` is the classical coupling. -/
def gRen (Z : ℝ → ℕ → ℝ) (ħ : ℝ) (n : ℕ) (τ : ℝ) : ℝ := √(ħ * Z ħ n) * Real.exp (τ / 2)

/-- **The renormalisation vanishes in the classical limit, uniformly in the number of points.** The factors `Z ħ n` of the
coupling are positive and tend to `1`, and the insertions `A ħ n v` tend to the observables `f v`, both uniformly in `n` (and in
`v` and the point) as `ħ → 0`. -/
structure Renormalised (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (f : ℕ → Obs) : Prop where
  Z_pos : ∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n
  Z_classical : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ħ, 0 < ħ → ħ < δ → ∀ n, |Z ħ n - 1| < ε
  A_classical : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ħ, 0 < ħ → ħ < δ → ∀ n v (z : ℍ), |(A ħ n v).1 z - (f v).1 z| < ε

/-! ## 2. The field on the circle -/

/-- **A quantum field on the circle of length `L` in the Heisenberg picture**: the data. -/
structure GowdyField (L : ℝ) where
  /-- the space of states -/
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  /-- the reference state -/
  vacuum : H
  /-- the exponential `e^{iΦ_v(τ, h)}` of the field number `v` at the time `τ`, smeared with `h` -/
  W : ℝ → ℕ → Test L → H ≃ₗᵢ[ℂ] H
  /-- the evolution `U τ σ`, which carries states at the time `σ` to states at the time `τ` -/
  U : ℝ → ℝ → H ≃ₗᵢ[ℂ] H
  /-- the rotations of the circle -/
  R : ℝ → H ≃ₗᵢ[ℂ] H

attribute [instance] GowdyField.normed GowdyField.inner GowdyField.complete

namespace GowdyField

variable {L : ℝ} (Q : GowdyField L)

/-- A product of insertions applied to the reference state. -/
def state : List (Insertion L) → Q.H
  | [] => Q.vacuum
  | a :: w => Q.W a.1 a.2.1 a.2.2 (state w)

/-- **The field and its evolution are limits of the lattice theories**: along the lattices `r 0, r 1, …` the correlations of all
products of insertions, at all times, converge to those of `Q`, and so do the matrix elements of the lattice evolutions between
these states. -/
structure IsLimit {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs)
    (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (r : ℕ → ℕ) : Prop where
  fields : ∀ w w' : List (Insertion L), Tendsto (fun n => ⟪latState T L g (r n) A (V (r n)) w,
    latState T L g (r n) A (V (r n)) w'⟫_ℂ) atTop (𝓝 ⟪Q.state w, Q.state w'⟫_ℂ)
  evolution : ∀ (w w' : List (Insertion L)) (τ σ : ℝ), Tendsto (fun n => ⟪latState T L g (r n) A (V (r n)) w,
    V (r n) τ σ (latState T L g (r n) A (V (r n)) w')⟫_ℂ) atTop (𝓝 ⟪Q.state w, Q.U τ σ (Q.state w')⟫_ℂ)

/-- The coordinate length `|e^(−τ) − e^(−σ)|` that a null curve of the Gowdy metric travels along the circle between the times `σ`
and `τ`. -/
def cone (τ σ : ℝ) : ℝ := |Real.exp (-τ) - Real.exp (-σ)|

/-- **The clauses of the field.**
* `cyclic`: the products of insertions applied to the reference state span a dense subspace;
* `time_continuous`, `field_continuous`: the exponentials are strongly continuous in the time, and in the test function at `0`;
* `evolution_*`: the evolution is a strongly continuous unitary propagator, `U τ τ = 1`, `U τ σ U σ ρ = U τ ρ`;
* `heisenberg`: it carries the fields at the time `0` to those at the time `τ`, `W(τ) = U(0, τ) W(0) U(τ, 0)`;
* `rotation_*`: the circle acts by a continuous unitary group that fixes the reference state and moves the test functions;
* `causal`: two exponentials commute when their supports are farther apart than the light cones of the Gowdy metric reach;
* `signal`: no smaller cone will do;
* `decoupling`: two fields whose supports are at a positive distance commute at all times after some time: the points of the circle
  decouple at the singularity `τ → ∞`. -/
structure Clauses : Prop where
  cyclic : Dense (Submodule.span ℂ (range Q.state) : Set Q.H)
  time_continuous : ∀ v h x, Continuous fun τ => Q.W τ v h x
  field_continuous : ∀ (τ : ℝ) (v : ℕ) (x : Q.H) (η : ℝ), 0 < η → ∃ (r : ℕ) (δ : ℝ), 0 < δ ∧
    ∀ h : Test L, Test.Small r δ h → ‖Q.W τ v h x - x‖ ≤ η
  evolution_refl : ∀ τ, Q.U τ τ = 1
  evolution_comp : ∀ ρ σ τ, Q.U τ σ * Q.U σ ρ = Q.U τ ρ
  evolution_continuous : ∀ σ x, Continuous fun τ => Q.U τ σ x
  heisenberg : ∀ τ v h, Q.W τ v h = Q.U 0 τ * Q.W 0 v h * Q.U τ 0
  rotation_group : ∀ a b, Q.R (a + b) = Q.R a * Q.R b
  rotation_continuous : ∀ x, Continuous fun a => Q.R a x
  rotation_vacuum : ∀ a, Q.R a Q.vacuum = Q.vacuum
  rotation_field : ∀ a τ v h, Q.R a * Q.W τ v h = Q.W τ v (Test.shift a h) * Q.R a
  causal : ∀ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (cone τ σ) → Commute (Q.W τ v h) (Q.W σ u k)
  signal : ∀ q : ℝ, 0 < q → q < 1 → ∃ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (q * cone τ σ) ∧
    ¬ Commute (Q.W τ v h) (Q.W σ u k)
  decoupling : ∀ (v u : ℕ) (h k : Test L) (d : ℝ), 0 < d → Apart h k d →
    ∃ T0 : ℝ, ∀ τ σ, T0 ≤ τ → T0 ≤ σ → Commute (Q.W τ v h) (Q.W σ u k)

end GowdyField

/-! ## 3. The classical limit -/

/-- The point `(Q, e^(−P))` of the half-plane that a Gowdy space-time has at `(τ, θ)`. -/
def gowdyPt (P Q : Coord 2 → ℝ) (r : Coord 2) : ℍ := ⟨⟨Q r, Real.exp (-P r)⟩, Real.exp_pos _⟩

/-- It is the wave map of `RH.GravityLaw.Gowdy`. -/
theorem toCoord_gowdyPt (P Q : Coord 2 → ℝ) (p : Coord 3) :
    RH.GravityLaw.TwoDim.toCoord (gowdyPt P Q (Gowdy.base3 p)) = Gowdy.hpMap P Q p := rfl

/-- The observables `f v` distinguish the points of the table. -/
def Separating (f : ℕ → Obs) : Prop := ∀ z ∈ tile, ∀ w ∈ tile, z ≠ w → ∃ v, (f v).1 z ≠ (f v).1 w

/-- **The classical limit is Einstein's equations for the Gowdy metric.** `Q ħ` is a family of quantum fields and `f v` the observable
of a point of the half-plane that the field number `v` stands for. For every Gowdy metric `gowdy P P' λ` that solves the vacuum equations
on `{τ > T0}`, with `P`, `P'` of class `C³` and `λ` of class `C²` there, all three `L`-periodic in `θ`, and every interval of times
`[τ₀, τ₁]` after `T0`, there are unit vectors `x ħ` such that for every time in `[τ₀, τ₁]`, every field and every test function the
expectation of `e^{iΦ_v(τ, h)}` in `x ħ` tends, as `ħ → 0`, to `e^{i ∫ h(θ) f_v(z(τ, θ)) dθ}`, `z = (P', e^(−P))`. The point `z` is anywhere in
the half-plane; as `f v` is invariant under the reflections in the walls, `f_v(z)` is its value at the point of the table that `z` folds
to, so solutions that meet the walls are included. As `h` may be multiplied by any real number, this says that the law of `Φ_v(τ, h)` in
the state `x ħ` tends to the point mass at the value of the solution. -/
def ClassicalLimit (L : ℝ) (f : ℕ → Obs) (Q : ℝ → GowdyField L) : Prop :=
  ∀ (P P' lam : Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ),
    (∀ r ∈ late T0, ContDiffAt ℝ 3 P r) → (∀ r ∈ late T0, ContDiffAt ℝ 3 P' r) → (∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) →
    (∀ t x, T0 < t → P (pt t (x + L)) = P (pt t x)) → (∀ t x, T0 < t → P' (pt t (x + L)) = P' (pt t x)) →
    (∀ t x, T0 < t → lam (pt t (x + L)) = lam (pt t x)) →
    IsVacuum (Gowdy.gowdy P P' lam) (Gowdy.base ⁻¹' late T0) → T0 < τ₀ →
    ∃ x : ∀ ħ, (Q ħ).H, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L),
      Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0)
        (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I)))

end RH.GravityLaw.Root
