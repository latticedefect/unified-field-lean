import Vendor.Whole.Dec30.EinsteinLimit.Demands
import Vendor.Whole.Dec25.RootIILimit.ConeEnergy

/-!
# The third demand of `RootIIJoint`: definitions

The proof goes through the two conserved currents of the lattice, of the motions `z ↦ z + s` and `z ↦ e^s z` of the half plane, all points moved together. They are linear in the velocities, so they pass to a limit in which only the positions converge.

* `cur α β w v`: the product of the velocity `v` with the field `α + β w` of such a motion, in the metric of the half plane.
* `Path`: a map of class `C²` into the open table, of period `L`. `WeakLaw`: the two conservation laws, tested.
* `CutF`, `vf`: the field cut off inside the table. The walls of the table break the symmetry, and the cut-off pays for them.
* `divX`, `xF`: the first-order operator of the field on `N` points, made antisymmetric with half the divergence.
* `hamF`: the Hamiltonian on a function of the core. `Slow`: a curve of finite sums of waves that solves the Schrödinger equation of the lattice up to `η`, is near a given evolution, and on which the Hamiltonian is bounded.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate Manifold

/-! ## 1. The currents -/

/-- The product of `v` with the field `α + β w`, in the metric of the half plane at `w`. -/
def cur (α β : ℝ) (w v : ℂ) : ℝ := (conj ((α : ℂ) + β * w) * v).re / w.im ^ 2

/-- A map of class `C²` on the times `[σ, τ]`, of period `L`, into the open table. -/
structure Path (L σ τ : ℝ) (w : ℝ × ℝ → ℂ) : Prop where
  smooth : ∀ r : ℝ × ℝ, r.1 ∈ Icc σ τ → ContDiffAt ℝ 2 w r
  periodic : ∀ t ∈ Icc σ τ, ∀ θ, w (t, θ + L) = w (t, θ)
  inside : ∀ t ∈ Icc σ τ, ∀ θ, w (t, θ) ∈ tileC

/-- **The two conservation laws**, tested with a function of the time and a function on the circle. -/
def WeakLaw (L σ τ : ℝ) (w : ℝ × ℝ → ℂ) : Prop := ∀ (α β : ℝ) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo σ τ → ∀ h : Test L,
  ∫ t in σ..τ, deriv φ t * ∫ θ in (0 : ℝ)..L, h.1 θ * cur α β (w (t, θ)) (dt w (t, θ)) =
    ∫ t in σ..τ, φ t * Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, (Test.D h).1 θ * cur α β (w (t, θ)) (dθ w (t, θ))

/-! ## 2. The field cut off inside the table -/

/-- A cut-off inside the open table, equal to `1` on the open set `U`. -/
structure CutF (χ : ℂ → ℝ) (U : Set ℂ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  inside : tsupport χ ⊆ tileC
  nonneg : ∀ z, 0 ≤ χ z
  le_one : ∀ z, χ z ≤ 1
  isOpen : IsOpen U
  one : ∀ z ∈ U, χ z = 1

theorem exists_cutF {K : Set ℂ} (hK : IsCompact K) (hin : K ⊆ tileC) : ∃ χ U, CutF χ U ∧ K ⊆ U := by
  obtain ⟨K', hK', h1, h2⟩ := exists_compact_between hK isOpen_tileC hin
  obtain ⟨K'', hK'', h3, h4⟩ := exists_compact_between hK' isOpen_tileC h2
  obtain ⟨f, hf1, hr, hz, ho⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℂ) (s := (interior K'')ᶜ) (t := K') isOpen_interior.isClosed_compl hK'.isClosed (disjoint_compl_left_iff_subset.2 h3)
  have hs : Function.support f ⊆ K'' := fun z hzf => by
    by_contra h
    exact hzf ((hz z).1 fun h' => h (interior_subset h'))
  have hts : tsupport f ⊆ K'' := closure_minimal hs hK''.isClosed
  exact ⟨f, interior K', ⟨hf1.contDiff, HasCompactSupport.of_support_subset_isCompact hK'' hs, hts.trans h4, fun z => (hr ⟨z, rfl⟩).1, fun z => (hr ⟨z, rfl⟩).2, isOpen_interior,
    fun z hzU => (ho z).1 (interior_subset hzU)⟩, h1⟩

/-- The field `α + β z`, cut off. -/
def vf (χ : ℂ → ℝ) (α β : ℝ) (z : ℂ) : ℂ := χ z • ((α : ℂ) + β * z)

/-! ## 3. The first-order operator -/

variable {N : ℕ}

/-- The divergence of a field, in the metric of the half plane. -/
def divX (X : ℂ → ℂ) (z : ℂ) : ℝ := (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im - 2 * (X z).im / z.im

/-- The derivative of `F` along the field `X` at every point, with the weights `h j`, and half the divergence. -/
def xF (X : ℂ → ℂ) (h : Fin N → ℝ) (F : (Fin N → ℂ) → ℂ) (ζ : Fin N → ℂ) : ℂ :=
  fderiv ℝ F ζ (fun j => h j • X (ζ j)) + ((1 / 2 * ∑ j, h j * divX X (ζ j) : ℝ) : ℂ) * F ζ

/-- The gradient squared of the point `j`, in the metric of the half plane. -/
def grad2 (F : Core N) (j : Fin N) (z : Fin N → ℍ) : ℝ := ‖comp F.1 (some (j, true)) z‖ ^ 2 + ‖comp F.1 (some (j, false)) z‖ ^ 2

/-- **The Hamiltonian on a function of the core**, at the coupling `ε`. -/
def hamF (ε : ℝ) (F : Core N) : HN N := ∑ i, lv i F + (ε : ℂ) • ∑ j, RootIILimit.bv F j

/-! ## 4. The slow part of an evolution -/

/-- **A slow curve near the evolution of `y`**: finite sums of waves `F t` with derivative `F' t` that solve the Schrödinger equation of the lattice up to `η`, stay within `√(k/μ) + η` of `V t σ y`, have the energy at most `E + η`, and on which the
Hamiltonian, in the units of the classical lattice, has norm at most `√(k μ) + s + η`. -/
structure Slow {κ : Type*} (T : WaveSystem κ) (L ħ : ℝ) (n : ℕ) (σ τ : ℝ) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (y : HN (n + 1)) (k μ s η E : ℝ) (F F' : ℝ → Core (n + 1)) : Prop where
  waves : ∃ (M : ℕ) (J : ℕ → Fin (n + 1) → κ) (c c' : ℕ → ℝ → ℂ), (∀ t, F t = ∑ k ∈ Finset.range M, c k t • T.waveC (J k)) ∧ (∀ t, F' t = ∑ k ∈ Finset.range M, c' k t • T.waveC (J k)) ∧
    ∀ k, (∀ t ∈ Icc σ τ, HasDerivWithinAt (c k) (c' k t) (Icc σ τ) t) ∧ ContinuousOn (c' k) (Icc σ τ)
  eqn : ∀ t ∈ Icc σ τ, ‖cv none (F' t) + (Complex.I * (rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t : ℂ)) • (hamF (eps (gRen (fun _ _ => 1) ħ) n t) (F t) - (lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n t) : ℂ) • cv none (F t))‖ ≤ η
  near : ∀ t ∈ Icc σ τ, ‖cv none (F t) - V t σ y‖ ≤ √(k / μ) + η
  unit : ∀ t ∈ Icc σ τ, ‖cv none (F t)‖ ≤ 1
  energy : ∀ t ∈ Icc σ τ, ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t * energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n t) (toQ (F t)) ≤ E + η
  slow : ∀ t ∈ Icc σ τ, ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t * ‖hamF (eps (gRen (fun _ _ => 1) ħ) n t) (F t)‖ ≤ √(k * μ) + s + η

end RH.GravityLaw.EinsteinLimit
