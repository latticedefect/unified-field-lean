import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Compactness
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Continuum
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.FreeEvolution
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.FreeSpeed
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.HeckeZero
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Obstruction
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Shift

/-!
# The quantum theory of `N` points of space

* `many_points`: with no hypothesis, there is a Hilbert basis of Hecke waves on the table such that for every number `N`
  of points on a circle and every coupling `ε ≥ 0` the Hamiltonian
  `∑_i −y_i²Δ_i + ε ∑_i d(z_i, z_{i+1})²` with the Dirichlet condition on the walls is self-adjoint, commutes with the
  translation of the circle, and has a Hilbert basis of eigenvectors with eigenvalues increasing to infinity and at least
  `4π² N`; at `ε = 0` the eigenvalues are the sums `∑_i s_{J i}(1 − s_{J i})`; and
  `λ_n(0) ≤ λ_n(ε) ≤ (1 + ε/π²) λ_n(0)`, so that `λ_n(e^{−2τ}) → λ_n(0)` as `τ → ∞`.
* `many_points_vacuum`: the lowest eigenvalue is simple at every number of points and every coupling, and its eigenstate can be
  taken positive almost everywhere.
* `many_points_symmetry`: on the state space of `N` points the diagonal action of the reflection group `W` commutes with the
  Hamiltonian at every coupling; the Hecke operators at each point commute with it at zero coupling and, for `N ≥ 2`, at no
  positive one; the diagonal Hecke operators, for `N ≥ 2`, commute with it at no coupling, zero included; for any prime.
* `many_points_limits`: for every choice of couplings and insertions the correlations of the lattice theories have the properties
  `KernelAxioms` at every number of points, and there are limits, along the lattices with `(n + 1)!` points, that have them and are
  invariant under the rotations by rational parts of the circle.

On the proof path: the step from one point of space, Hartnoll–Yang's table, to many, and the decoupling of the points at
the singularity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open Filter Topology Real MeasureTheory

/-- **The quantum theory of `N` coupled points of space.** -/
theorem many_points : ∃ T : WaveSystem ℕ, ∀ (N : ℕ) [NeZero N],
    (∀ (ε : ℝ) (hε : 0 ≤ ε), IsSelfAdjoint (ham T N hε) ∧
      (∀ x : (ham T N hε).domain, ∃ h : RN (finRotate N) (x : HN N) ∈ (ham T N hε).domain,
        ham T N hε ⟨RN (finRotate N) x, h⟩ = RN (finRotate N) (ham T N hε x)) ∧
      (∃ e : HilbertBasis ℕ ℂ (HN N),
        (∀ n, ∃ h : e n ∈ (ham T N hε).domain, ham T N hε ⟨e n, h⟩ = (lamN T N n ε : ℂ) • e n) ∧
        Monotone (fun n => lamN T N n ε) ∧ Tendsto (fun n => lamN T N n ε) atTop atTop) ∧
      ∀ n, 4 * π ^ 2 * N ≤ lamN T N n ε ∧ lamN T N n 0 ≤ lamN T N n ε ∧
        lamN T N n ε ≤ (1 + ε / π ^ 2) * lamN T N n 0) ∧
    (∃ g : ℕ ≃ (Fin N → ℕ), ∀ n, ((lamN T N n 0 : ℝ) : ℂ) = ∑ i, T.s (g n i) * (1 - T.s (g n i))) ∧
    ∀ n, ContinuousOn (lamN T N n) (Set.Ici 0) ∧
      Tendsto (fun τ : ℝ => lamN T N n (Real.exp (-2 * τ))) atTop (𝓝 (lamN T N n 0)) := by
  obtain ⟨T⟩ := exists_waveSystem
  refine ⟨T, fun N _ => ⟨fun ε hε => ⟨ham_isSelfAdjoint T N hε, ham_translation T hε, exists_ham_eigenbasis T N hε,
    fun n => ⟨lamN_lower_bound T N hε n, ?_, ?_⟩⟩, ?_, fun n => ⟨lamN_continuousOn T N n, (lamN_decoupling T N n).2⟩⟩⟩
  · exact (lamN_bounds T N le_rfl hε n).1
  · have h := (lamN_bounds T N le_rfl hε n).2
    rwa [sub_zero, one_div_mul_eq_div] at h
  · obtain ⟨g, hg⟩ := lamN_zero T N
    exact ⟨g, fun n => by rw [hg, T.evN_eq]⟩

/-- **The vacuum of `N` coupled points of space is unique**, at every coupling, and is positive almost everywhere. -/
theorem many_points_vacuum {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) :
    lamN T N 0 ε < lamN T N 1 ε ∧ ∃ w : HN N,
      (∃ h : w ∈ (ham T N hε).domain, ham T N hε ⟨w, h⟩ = (lamN T N 0 ε : ℂ) • w) ∧ ‖w‖ = 1 ∧
      (∀ᵐ z ∂muN N, w z = ((‖w z‖ : ℝ) : ℂ) ∧ w z ≠ 0) ∧
      ∀ x : HN N, (∃ h : x ∈ (ham T N hε).domain, ham T N hε ⟨x, h⟩ = (lamN T N 0 ε : ℂ) • x) → ∃ c : ℂ, x = c • w := by
  obtain ⟨w, h1, h2, h3, h4, h5⟩ := ground_unique (N := N) T hε
  exact ⟨lamN_gap T hε, w, (isGround_iff_ham T N hε w).1 h1, h2, h3.and h4,
    fun x hx => h5 x ((isGround_iff_ham T N hε x).2 hx)⟩

/-- **The symmetries of `N` coupled points of space, on the state space.** -/
theorem many_points_symmetry {κ : Type*} (T : WaveSystem κ) (N : ℕ) :
    (∀ (ε : ℝ) (hε : 0 ≤ ε) (g : RH.BilliardBound.W), ∃ S : HN N →L[ℂ] HN N,
      (∀ F : HN N, (S F : (Fin N → UpperHalfPlane) → ℂ) =ᵐ[muN N] fun z => extN F fun k => g • z k) ∧
        Commutes T N hε S) ∧
    (∀ (p : ℕ) [Fact p.Prime] (i : Fin N), Commutes T N le_rfl (heckeOne p i)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (ε : ℝ) (hε : 0 < ε), 2 ≤ N → ∀ i : Fin N, ¬ Commutes T N hε.le (heckeOne p i)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (ε : ℝ) (hε : 0 ≤ ε), 2 ≤ N → ¬ Commutes T N hε (heckeAll (N := N) p) :=
  ⟨fun _ hε g => diagW_commutes T N hε g, fun p _ i => heckeOne_commutes_zero T N p i,
    fun p _ _ hε hN i => heckeOne_not_commutes p T hN hε i, fun p _ _ hε hN => heckeAll_never_commutes T p hN hε⟩

/-- **What the theory of `N` points gives for the continuum**, on every circle and for every choice of couplings and insertions. -/
theorem many_points_limits {κ : Type*} (T : WaveSystem κ) (L : ℝ) (g : ℕ → ℝ) (A : ℕ → ℕ → Obs) :
    (∀ n, KernelAxioms L (latK T L g A n)) ∧
    ∃ (p : ℕ → ℕ) (𝓕 : Filter ℕ) (K : List (Letter L) → List (Letter L) → ℂ), StrictMono p ∧ 𝓕.NeBot ∧ 𝓕 ≤ atTop ∧
      (∀ w w', Tendsto (fun n => latK T L g A (p n) w w') 𝓕 (𝓝 (K w w'))) ∧ KernelAxioms L K ∧
      ∀ (q : ℚ) (w w' : List (Letter L)), K (w.map (Letter.shift (q * L))) (w'.map (Letter.shift (q * L))) = K w w' :=
  ⟨latK_axioms T L g A, exists_limit_translation T g A⟩

end RH.GravityLaw.ManyPoints
