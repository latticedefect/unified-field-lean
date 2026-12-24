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
* `GowdyField`: for every time `τ` a Hilbert space `H τ` of states with the unitary exponentials `φ τ v h = e^{iΦ_v(h)}` of the fields smeared
  along the circle, and unitary operators `U τ σ : H σ → H τ`, the evolution. `W τ v h = U 0 τ φ τ v h U τ 0` is the field in the Heisenberg
  picture. `GowdyField.IsLimit`: its correlations are limits of those of the lattice theories, in which `V` stands for `U`.
* `GowdyField.Clauses`: density of the states, continuity, the propagator, the time slice property, rotations, the light cones of the
  Gowdy metric, and the decoupling of the arcs of the circle at late times.
* `ClassicalLimit`: for every Gowdy metric that solves Einstein's vacuum equations, `P`, `Q`, `λ` periodic on the circle, and every
  interval of times during which its points stay in one copy of the table, there are states in which, as `ħ → 0`, every smeared field at
  every time of the interval has the value of the solution.

**Why one space for each time.** The coupling `g² = ħ e^τ` runs with the time. In the free analogue, `φ'' = e^(−2τ) φ_θθ`, the overlap of the
lattice vacuum with its evolution to a time `τ > 0` tends to `0` as the number of points grows, so the matrix elements of `V τ 0` between
states of the time `0` have no unitary limit on a fixed space. The matrix elements between a state at the time `σ` and a state at the time
`τ` that both arise from the same reference state do have a limit, and they are what `U τ σ` is.

**Why one copy of the table.** The lattice keeps every point in the table and couples neighbours by their distance there. For a solution
with a wall between two neighbouring points of the circle the folded solution has a kink, and this coupling pulls it straight: the
classical motion of the lattice is then not the folded solution.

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
`i d/dt ⟪f, V t σ x⟫ = ⟪H(t) f, V t σ x⟫` for every state `x` and every `f` in the domain of the uncoupled Hamiltonian, which is contained in
the domain at every coupling; `H(t) = rate · (ham − λ_0)`, `ham` the Hamiltonian of `n + 1` coupled points at the coupling `eps g n t` and
`λ_0` its lowest eigenvalue. -/
structure IsLatticeFlow (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) : Prop where
  refl : ∀ τ, V τ τ = 1
  comp : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ
  continuous : ∀ σ x, Continuous fun τ => V τ σ x
  schrodinger : ∀ (σ : ℝ) (x : HN (n + 1)) (f : (ham T (n + 1) le_rfl).domain) (τ : ℝ),
    ∃ h : (f : HN (n + 1)) ∈ (ham T (n + 1) (eps_nonneg g n τ)).domain,
      HasDerivAt (fun t => ⟪(f : HN (n + 1)), V t σ x⟫_ℂ) (-Complex.I * ((rate L g c n τ : ℝ) *
        (⟪ham T (n + 1) (eps_nonneg g n τ) ⟨f, h⟩, V τ σ x⟫_ℂ -
          (lamN T (n + 1) 0 (eps g n τ) : ℝ) * ⟪(f : HN (n + 1)), V τ σ x⟫_ℂ))) τ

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

/-- **There is no renormalisation in the classical limit, uniformly in the number of points.** The factors `Z ħ n` of the
coupling are positive and tend to `1`, and the insertions `A ħ n v` tend to the observables `f v`, both uniformly in `n` (and in
`v` and the point) as `ħ → 0`. -/
structure Renormalised (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (f : ℕ → Obs) : Prop where
  Z_pos : ∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n
  Z_classical : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ħ, 0 < ħ → ħ < δ → ∀ n, |Z ħ n - 1| < ε
  A_classical : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ħ, 0 < ħ → ħ < δ → ∀ n v (z : ℍ), |(A ħ n v).1 z - (f v).1 z| < ε

/-! ## 2. The field on the circle -/

/-- The points where `k` does not vanish are within `d` of points where `h` does not vanish, along the circle. -/
def Within {L : ℝ} (h k : Test L) (d : ℝ) : Prop := ∀ y, k.1 y ≠ 0 → ∃ x, h.1 x ≠ 0 ∧ circDist L x y ≤ d

/-- **A quantum field on the circle of length `L` with a time-dependent Hamiltonian**: the data. -/
structure GowdyField (L : ℝ) where
  /-- the space of states at the time `τ` -/
  H : ℝ → Type
  [normed : ∀ τ, NormedAddCommGroup (H τ)]
  [inner : ∀ τ, InnerProductSpace ℂ (H τ)]
  [complete : ∀ τ, CompleteSpace (H τ)]
  /-- the reference state, at the time `0` -/
  vacuum : H 0
  /-- the exponential `e^{iΦ_v(h)}` of the field number `v`, smeared with `h`, on the states at the time `τ` -/
  φ : ∀ τ : ℝ, ℕ → Test L → H τ ≃ₗᵢ[ℂ] H τ
  /-- the evolution `U τ σ`, which carries states at the time `σ` to states at the time `τ` -/
  U : ∀ τ σ : ℝ, H σ ≃ₗᵢ[ℂ] H τ
  /-- the rotations of the circle, on the states at the time `0` -/
  R : ℝ → H 0 ≃ₗᵢ[ℂ] H 0

attribute [instance] GowdyField.normed GowdyField.inner GowdyField.complete

namespace GowdyField

variable {L : ℝ} (Q : GowdyField L)

/-- **The field in the Heisenberg picture**: evolve from `0` to `τ`, multiply by `e^{iΦ_v(h)}`, evolve back. -/
def W (τ : ℝ) (v : ℕ) (h : Test L) : Q.H 0 ≃ₗᵢ[ℂ] Q.H 0 := ((Q.U τ 0).trans (Q.φ τ v h)).trans (Q.U 0 τ)

theorem W_apply (τ : ℝ) (v : ℕ) (h : Test L) (x : Q.H 0) : Q.W τ v h x = Q.U 0 τ (Q.φ τ v h (Q.U τ 0 x)) := rfl

/-- A product of insertions applied to the reference state. -/
def state : List (Insertion L) → Q.H 0
  | [] => Q.vacuum
  | a :: w => Q.W a.1 a.2.1 a.2.2 (state w)

/-- **The field and its evolution are limits of the lattice theories**: along the lattices `r 0, r 1, …` the correlations of all products
of insertions, at all times, converge to those of `Q`. An insertion at the time `τ` is `V 0 τ e^{iΦ} V τ 0` on the lattice and
`U 0 τ φ U τ 0` in the limit, so between insertions at two times stands the evolution from one to the other. -/
def IsLimit {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs)
    (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (r : ℕ → ℕ) : Prop :=
  ∀ w w' : List (Insertion L), Tendsto (fun n => ⟪latState T L g (r n) A (V (r n)) w,
    latState T L g (r n) A (V (r n)) w'⟫_ℂ) atTop (𝓝 ⟪Q.state w, Q.state w'⟫_ℂ)

/-- The coordinate length `|e^(−τ) − e^(−σ)|` that a null curve of the Gowdy metric travels along the circle between the times `σ`
and `τ`. -/
def cone (τ σ : ℝ) : ℝ := |Real.exp (-τ) - Real.exp (-σ)|

/-- **The clauses of the field.**
* `cyclic`: the products of insertions applied to the reference state span a dense subspace;
* `evolution_refl`, `evolution_comp`: the evolution is a unitary propagator, `U τ τ = 1`, `U τ σ U σ ρ = U τ ρ`;
* `time_continuous`, `field_continuous`: the exponentials are strongly continuous in the time, and in the test function at `0`;
* `time_slice`: the insertions at times in any interval around any time `σ`, however short, already create a dense set of states: the
  state of the field near one time determines it at all times;
* `rotation_*`: the circle acts by a continuous unitary group that fixes the reference state and moves the test functions;
* `causal`: two exponentials commute when their supports are farther apart than the light cones of the Gowdy metric reach;
* `signal`: no smaller cone will do;
* `decoupling`: at the singularity `τ → ∞` every arc of the circle evolves by itself. For every `d > 0` there is a time `T0` after which the
  field `W τ v h` is determined, for every `σ ≥ T0`, by the fields at times as near to `σ` as one likes whose supports are within `d` of that of
  `h`: a bounded operator that commutes with all of these commutes with `W τ v h`. -/
structure Clauses : Prop where
  cyclic : Dense (Submodule.span ℂ (range Q.state) : Set (Q.H 0))
  evolution_refl : ∀ τ x, Q.U τ τ x = x
  evolution_comp : ∀ ρ σ τ x, Q.U τ σ (Q.U σ ρ x) = Q.U τ ρ x
  time_continuous : ∀ v h x, Continuous fun τ => Q.W τ v h x
  field_continuous : ∀ (τ : ℝ) (v : ℕ) (x : Q.H 0) (η : ℝ), 0 < η → ∃ (r : ℕ) (δ : ℝ), 0 < δ ∧
    ∀ h : Test L, Test.Small r δ h → ‖Q.W τ v h x - x‖ ≤ η
  time_slice : ∀ (σ δ : ℝ), 0 < δ →
    Dense (Submodule.span ℂ (Q.state '' {w | ∀ a ∈ w, |a.1 - σ| < δ}) : Set (Q.H 0))
  rotation_group : ∀ a b, Q.R (a + b) = Q.R a * Q.R b
  rotation_continuous : ∀ x, Continuous fun a => Q.R a x
  rotation_vacuum : ∀ a, Q.R a Q.vacuum = Q.vacuum
  rotation_field : ∀ a τ v h, Q.R a * Q.W τ v h = Q.W τ v (Test.shift a h) * Q.R a
  causal : ∀ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (cone τ σ) → Commute (Q.W τ v h) (Q.W σ u k)
  signal : ∀ q : ℝ, 0 < q → q < 1 → ∃ (v u : ℕ) (h k : Test L) (τ σ : ℝ), Apart h k (q * cone τ σ) ∧
    ¬ Commute (Q.W τ v h) (Q.W σ u k)
  decoupling : ∀ d : ℝ, 0 < d → ∃ T0 : ℝ, ∀ τ σ, T0 ≤ τ → T0 ≤ σ → ∀ (v : ℕ) (h : Test L) (δ : ℝ), 0 < δ →
    ∀ S : Q.H 0 →L[ℂ] Q.H 0, (∀ (ρ : ℝ) (u : ℕ) (k : Test L), |ρ - σ| < δ → Within h k d → ∀ x, S (Q.W ρ u k x) = Q.W ρ u k (S x)) →
      ∀ x, S (Q.W τ v h x) = Q.W τ v h (S x)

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
`[τ₀, τ₁]` after `T0` during which all the points `z = (P', e^(−P))` lie in one copy `g⁻¹(tile)` of the table, there are unit vectors `x ħ`
such that for every time in `[τ₀, τ₁]`, every field and every test function the expectation of `e^{iΦ_v(τ, h)}` in `x ħ` tends, as `ħ → 0`,
to `e^{i ∫ h(θ) f_v(z(τ, θ)) dθ}`. As `h` may be multiplied by any real number, this says that the law of `Φ_v(τ, h)` in the state `x ħ`
tends to the point mass at the value of the solution. -/
def ClassicalLimit (L : ℝ) (f : ℕ → Obs) (Q : ℝ → GowdyField L) : Prop :=
  ∀ (P P' lam : Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ),
    (∀ r ∈ late T0, ContDiffAt ℝ 3 P r) → (∀ r ∈ late T0, ContDiffAt ℝ 3 P' r) → (∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) →
    (∀ t x, T0 < t → P (pt t (x + L)) = P (pt t x)) → (∀ t x, T0 < t → P' (pt t (x + L)) = P' (pt t x)) →
    (∀ t x, T0 < t → lam (pt t (x + L)) = lam (pt t x)) →
    IsVacuum (Gowdy.gowdy P P' lam) (Gowdy.base ⁻¹' late T0) → T0 < τ₀ →
    (∃ g : W, ∀ τ ∈ Icc τ₀ τ₁, ∀ θ, g • gowdyPt P P' (pt τ θ) ∈ tile) →
    ∃ x : ∀ ħ, (Q ħ).H 0, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L),
      Tendsto (fun ħ => ⟪x ħ, (Q ħ).W τ v h (x ħ)⟫_ℂ) (𝓝[>] 0)
        (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (pt τ θ)) : ℝ) : ℂ) * Complex.I)))

end RH.GravityLaw.Root
