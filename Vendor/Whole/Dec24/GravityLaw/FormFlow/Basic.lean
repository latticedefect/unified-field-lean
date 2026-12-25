import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Perturbation
import Vendor.Whole.Dec24.GravityLaw.Root.SkewOde

/-!
# A form that depends on the time, without a basis of eigenvectors: the definitions

`Root/Galerkin.lean` and `Root/Propagator.lean` build the evolution of a Hamiltonian `r(t) (h(t) − l(t))` from a Hilbert basis of eigenvectors of the form at
coupling `0` (`Sys`, `Sys.exists_flow`). The lattice whose points are in the half-plane (`UnfoldedLattice.lean`) has no such basis: at coupling `0` it has no
lowest state (`no_ground_state`). Here are the same data without the basis.

* `FSys Q H`: a form domain `j : Q → H`, a bounded symmetric operator `B` on `Q`, a coupling `ε(t)` of class `C¹`, a rate `r(t)` and a shift `l(t)`,
  both continuous, and a continuous `μ(t) > 0` with `μ(t) ‖u‖² ≤ ⟪u, (1 + ε(t) B) u⟫`. The form at the time `t` is `⟪u, M(t) v⟫`, `M(t) = 1 + ε(t) B`; the
  Hamiltonian is `r(t) (h(t) − l(t))`, `h(t)` the operator of the form `⟪u, M(t) u⟫ − ‖j u‖²`. The coupling may be negative: only `μ > 0` is asked.
  `Sys` of the tree is the case `B ≥ 0`, `ε ≥ 0`, `μ = 1`, with the basis left out.
* `dense_adjoint`: the adjoint of the embedding of a form domain has dense range.
* `FSys.IsSol q`: `q : ℝ → Q` is a solution in the energy class of `i d/dt = r(t) (h(t) + 1)`: bounded in `Q` on bounded intervals, continuous in `H`, and
  `d/dt ⟪j φ, j q(t)⟫ = −i r(t) ⟪φ, M(t) q(t)⟫` for every `φ` of `Q`.
* `FSys.Unique`: a solution in the energy class that vanishes at one time vanishes at all times. `FSys.Exists`: through every vector of `Q` at every time
  there is one, and its norm in `H` is never more than at that time.
* `FSys.HasFlow`: the conclusion of `Sys.exists_flow`, word for word: unitary operators `V τ σ` with `V τ τ = 1`, `V τ σ V σ ρ = V τ ρ`, continuous in `τ`,
  and `d/dt ⟪j φ, V t σ x⟫ = −i r(t) ⟪g₀ + ε(t) g₁ − (1 + l(t)) j φ, V t σ x⟫` for every `φ` whose forms `⟪·, φ⟫` and `⟪·, B φ⟫` are given by vectors
  `g₀`, `g₁` of `H`.

On the proof path: the statements that `FormFlow/Unique.lean`, `FormFlow/Galerkin.lean` and `FormFlow/Flow.lean` prove and join.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.FormFlow

open Set Filter RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace

/-- The data of a Hamiltonian that depends on the time through a coupling, a rate and a shift, with no basis of eigenvectors asked. -/
structure FSys (Q H : Type*) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  j : FormEmb Q H
  B : Q →L[ℂ] Q
  symB : ∀ u v, ⟪B u, v⟫_ℂ = ⟪u, B v⟫_ℂ
  ε : ℝ → ℝ
  ε' : ℝ → ℝ
  μ : ℝ → ℝ
  r : ℝ → ℝ
  l : ℝ → ℝ
  dε : ∀ t, HasDerivAt ε (ε' t) t
  cε' : Continuous ε'
  cμ : Continuous μ
  pμ : ∀ t, 0 < μ t
  coer : ∀ t u, μ t * ‖u‖ ^ 2 ≤ (⟪u, pert B (ε t) u⟫_ℂ).re
  cr : Continuous r
  cl : Continuous l

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint of the embedding of a form domain has dense range, because the embedding is injective. -/
theorem dense_adjoint (j : FormEmb Q H) : DenseRange (ContinuousLinearMap.adjoint j.emb) := by
  have h1 : (LinearMap.range (ContinuousLinearMap.adjoint j.emb : H →ₗ[ℂ] Q))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    refine j.inj ?_
    rw [map_zero]
    refine ext_inner_left ℂ fun y => ?_
    rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal _ _).1 hx _ ⟨y, rfl⟩
  have h2 := Submodule.dense_iff_topologicalClosure_eq_top.2 (Submodule.topologicalClosure_eq_top_iff.2 h1)
  exact h2

namespace FSys

variable (Y : FSys Q H)

theorem cε : Continuous Y.ε := continuous_iff_continuousAt.2 fun t => (Y.dε t).continuousAt

/-- The operator `1 + ε(t) B` of the form at the time `t`. -/
abbrev M (t : ℝ) : Q →L[ℂ] Q := pert Y.B (Y.ε t)

theorem cM : Continuous Y.M := (continuous_pert Y.B).comp Y.cε

theorem inner_M (t : ℝ) (u v : Q) : ⟪u, Y.M t v⟫_ℂ = ⟪u, v⟫_ℂ + Y.ε t * ⟪u, Y.B v⟫_ℂ := inner_pert _ _ _ _

theorem M_apply (t : ℝ) (u : Q) : Y.M t u = u + (Y.ε t : ℂ) • Y.B u := rfl

/-- The form is Hermitian. -/
theorem M_symm (t : ℝ) (u v : Q) : ⟪Y.M t u, v⟫_ℂ = ⟪u, Y.M t v⟫_ℂ := by
  rw [M_apply, inner_add_left, inner_smul_left, Complex.conj_ofReal, Y.symB, inner_M]

theorem im_form (t : ℝ) (u : Q) : (⟪u, Y.M t u⟫_ℂ).im = 0 := by
  have h := Y.M_symm t u u
  rw [← inner_conj_symm] at h
  exact Complex.conj_eq_iff_im.1 h

/-- The form bounds the norm of `Q` from above. -/
theorem coer' (t : ℝ) (u : Q) : Y.μ t * ‖u‖ ^ 2 ≤ (⟪u, Y.M t u⟫_ℂ).re := Y.coer t u

/-- The operator of the form is differentiable in the time, with derivative `ε'(t) B`. -/
theorem hasDerivAt_M (t : ℝ) : HasDerivAt Y.M ((Y.ε' t : ℂ) • Y.B) t := by
  have h : HasDerivAt (fun t => (1 : Q →L[ℂ] Q) + ((Y.ε t : ℝ) : ℂ) • Y.B) ((Y.ε' t : ℂ) • Y.B) t :=
    (((Y.dε t).ofReal_comp).smul_const Y.B).const_add 1
  exact h

/-- The vector `h(t) f − l(t) f` for `f = j φ`, `g₀ = (h(0-coupling) + 1) f` and `g₁ = B f` given by vectors of `H`: as `Sys.gv` of the tree. -/
def gv (f g₀ g₁ : H) (t : ℝ) : H := g₀ + (Y.ε t : ℂ) • g₁ - ((1 + Y.l t : ℝ) : ℂ) • f

theorem c_gv (f g₀ g₁ : H) : Continuous (Y.gv f g₀ g₁) :=
  (continuous_const.add ((Complex.continuous_ofReal.comp Y.cε).smul continuous_const)).sub
    ((Complex.continuous_ofReal.comp (continuous_const.add Y.cl)).smul continuous_const)

/-- The form at the time `t` against a vector whose forms are given by vectors of `H`. -/
theorem form_dom {φ : Q} {g₀ g₁ : H} (h₀ : ∀ v, ⟪v, φ⟫_ℂ = ⟪Y.j.emb v, g₀⟫_ℂ) (h₁ : ∀ v, ⟪v, Y.B φ⟫_ℂ = ⟪Y.j.emb v, g₁⟫_ℂ) (t : ℝ) (v : Q) :
    ⟪φ, Y.M t v⟫_ℂ = ⟪g₀ + (Y.ε t : ℂ) • g₁, Y.j.emb v⟫_ℂ := by
  rw [← Y.M_symm, ← inner_conj_symm, inner_M, h₀, h₁, ← inner_conj_symm (_ + _), inner_add_right, inner_smul_right]

/-- **A solution in the energy class** of `i d/dt = r(t) (h(t) + 1)`, `h(t) + 1` the operator of the form `⟪u, M(t) v⟫`: bounded in the form domain on
bounded intervals of time, continuous in `H`, and the equation holds against every vector of the form domain. -/
structure IsSol (q : ℝ → Q) : Prop where
  bdd : ∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ‖q t‖ ≤ C
  cont : Continuous fun t => Y.j.emb (q t)
  weak : ∀ (φ : Q) (t : ℝ),
    HasDerivAt (fun τ => ⟪Y.j.emb φ, Y.j.emb (q τ)⟫_ℂ) (-Complex.I * (Y.r t : ℂ) * ⟪φ, Y.M t (q t)⟫_ℂ) t

variable {Y}

theorem isSol_zero : Y.IsSol fun _ => 0 where
  bdd _ := ⟨0, fun _ _ => by simp⟩
  cont := by simp only [map_zero]; exact continuous_const
  weak φ t := by
    simp only [map_zero, inner_zero_right, mul_zero]
    exact hasDerivAt_const t 0

theorem IsSol.add {p q : ℝ → Q} (hp : Y.IsSol p) (hq : Y.IsSol q) : Y.IsSol fun t => p t + q t where
  bdd T := by
    obtain ⟨C, hC⟩ := hp.bdd T
    obtain ⟨D, hD⟩ := hq.bdd T
    exact ⟨C + D, fun t ht => (norm_add_le _ _).trans (add_le_add (hC t ht) (hD t ht))⟩
  cont := by simp only [map_add]; exact hp.cont.add hq.cont
  weak φ t := by
    simp only [map_add, inner_add_right, mul_add]
    exact (hp.weak φ t).add (hq.weak φ t)

theorem IsSol.smul {q : ℝ → Q} (hq : Y.IsSol q) (c : ℂ) : Y.IsSol fun t => c • q t where
  bdd T := by
    obtain ⟨C, hC⟩ := hq.bdd T
    exact ⟨‖c‖ * C, fun t ht => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)⟩
  cont := by simp only [map_smul]; exact hq.cont.const_smul c
  weak φ t := by
    simp only [map_smul, inner_smul_right]
    exact ((hq.weak φ t).const_mul c).congr_deriv (by ring)

theorem IsSol.neg {q : ℝ → Q} (hq : Y.IsSol q) : Y.IsSol fun t => -q t := by
  have h := hq.smul (-1)
  simpa using h

theorem IsSol.sub {p q : ℝ → Q} (hp : Y.IsSol p) (hq : Y.IsSol q) : Y.IsSol fun t => p t - q t := by
  have h := hp.add hq.neg
  simpa [sub_eq_add_neg] using h

variable (Y)

/-- **Uniqueness in the energy class**: a solution that vanishes at one time vanishes at all times. -/
def Unique : Prop := ∀ q : ℝ → Q, Y.IsSol q → ∀ s : ℝ, q s = 0 → ∀ t, q t = 0

/-- **Existence in the energy class**: through every vector of the form domain at every time there is a solution, and its norm in `H` is never more
than at that time. -/
def Exists : Prop := ∀ (s : ℝ) (q₀ : Q), ∃ q : ℝ → Q, Y.IsSol q ∧ q s = q₀ ∧ ∀ t, ‖Y.j.emb (q t)‖ ≤ ‖Y.j.emb q₀‖

/-- **The unitary evolution exists**: the conclusion of `RH.GravityLaw.Root.Sys.exists_flow`, for data without a basis of eigenvectors. -/
def HasFlow : Prop := ∃ V : ℝ → ℝ → H ≃ₗᵢ[ℂ] H, (∀ τ, V τ τ = 1) ∧ (∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ) ∧
    (∀ σ x, Continuous fun τ => V τ σ x) ∧
    ∀ (φ : Q) (g₀ g₁ : H), (∀ v, ⟪v, φ⟫_ℂ = ⟪Y.j.emb v, g₀⟫_ℂ) → (∀ v, ⟪v, Y.B φ⟫_ℂ = ⟪Y.j.emb v, g₁⟫_ℂ) → ∀ (σ : ℝ) (x : H) (τ : ℝ),
      HasDerivAt (fun t => ⟪Y.j.emb φ, V t σ x⟫_ℂ) (-Complex.I * (Y.r τ : ℂ) * ⟪Y.gv (Y.j.emb φ) g₀ g₁ τ, V τ σ x⟫_ℂ) τ

end FSys

end RH.GravityLaw.FormFlow
