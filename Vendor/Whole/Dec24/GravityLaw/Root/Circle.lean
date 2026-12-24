import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Compactness

/-!
# The Hilbert space and the unitary evolution behind a kernel of correlations

`RH.GravityLaw.ManyPoints.ContinuumExistence` speaks of a kernel `K` of correlations on words. Here is the theory it stands for:

* `CircleTheory L`: a Hilbert space with a vacuum, a Euclidean evolution, operators `U(τ)` in real time and unitary exponentials of
  the fields smeared along a circle of length `L`.
* `CircleTheory.Reconstructs K`: the correlations of the words are `K`; `U` is a strongly continuous one-parameter unitary group that
  fixes the vacuum; and `U(τ)` is the Euclidean evolution at the imaginary time `iτ`, by a holomorphic function of the complex time.
* `lat_reconstructs`: the lattice theory with any number of points is such a theory, on `L²(tileᴺ)`.
* `CircleTheory.realTime`: the real-time correlations of `K`, in the sense of `RealTime`, are the matrix elements of `U`.

On the proof path: the clauses "Hilbert space" and "unitary evolution" of the statement `RH.GravityLaw.Root.RootII`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints

open scoped Topology ComplexConjugate InnerProductSpace NNReal

/-- **A quantum theory on the circle of length `L`**: the data. -/
structure CircleTheory (L : ℝ) where
  /-- the space of states -/
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  /-- the vacuum -/
  vacuum : H
  /-- the Euclidean evolution `e^{−tH}` -/
  heat : ℝ≥0 → H →L[ℂ] H
  /-- the evolution in real time `e^{−iτH}` -/
  U : ℝ → H ≃ₗᵢ[ℂ] H
  /-- the exponential `e^{iΦ_v(h)}` of the field number `v` smeared with `h` -/
  weyl : ℕ → Test L → H ≃ₗᵢ[ℂ] H

attribute [instance] CircleTheory.normed CircleTheory.inner CircleTheory.complete

namespace CircleTheory

variable {L : ℝ} (M : CircleTheory L)

/-- A word applied to the vacuum. -/
def state : List (Letter L) → M.H
  | [] => M.vacuum
  | Letter.evolve t :: w => M.heat t (state w)
  | Letter.weyl v h :: w => M.weyl v h (state w)

/-- The words applied to the vacuum span a dense subspace. -/
def Cyclic : Prop := Dense (Submodule.span ℂ (range M.state) : Set M.H)

/-- **`M` is a Hilbert space with a unitary evolution for the kernel `K`.** -/
structure Reconstructs (K : List (Letter L) → List (Letter L) → ℂ) : Prop where
  represents : ∀ w w', ⟪M.state w, M.state w'⟫_ℂ = K w w'
  group : ∀ σ τ, M.U (σ + τ) = M.U σ * M.U τ
  continuous : ∀ x, Continuous fun τ => M.U τ x
  vacuum_fixed : ∀ τ, M.U τ M.vacuum = M.vacuum
  real_time : ∀ x y, ∃ Φ : ℂ → ℂ, DiffContOnCl ℂ Φ {ζ : ℂ | 0 < ζ.re} ∧
    (∀ t : ℝ≥0, Φ ((t : ℝ) : ℂ) = ⟪x, M.heat t y⟫_ℂ) ∧ ∀ τ : ℝ, Φ (τ * Complex.I) = ⟪x, M.U τ y⟫_ℂ

variable {M}

/-- **The correlations of `K` in real time are the matrix elements of the unitary evolution.** -/
theorem Reconstructs.realTime {K : List (Letter L) → List (Letter L) → ℂ} (h : M.Reconstructs K) {w w' : List (Letter L)}
    {Φ : ℂ → ℂ} (hΦ : RealTime K w w' Φ) (τ : ℝ) : Φ (τ * Complex.I) = ⟪M.state w, M.U τ (M.state w')⟫_ℂ := by
  obtain ⟨Ψ, h1, h2, h3⟩ := h.real_time (M.state w) (M.state w')
  have hΨ : RealTime K w w' Ψ := ⟨h1, fun t => (h2 t).trans (h.represents w (Letter.evolve t :: w'))⟩
  rw [hΦ.unique hΨ, h3]

end CircleTheory

/-! ## The lattice theories -/

/-- Multiplication by `e^{i s(z)}` as a unitary operator. -/
def phaseU {N : ℕ} (s : C(Fin N → ℍ, ℝ)) : HN N ≃ₗᵢ[ℂ] HN N where
  toFun := phaseOp s
  invFun := phaseOp (-s)
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv F := by rw [phaseOp_add, neg_add_cancel, phaseOp_zero]
  right_inv F := by rw [phaseOp_add, add_neg_cancel, phaseOp_zero]
  norm_map' F := by
    refine le_antisymm (norm_phaseOp_le s F) ?_
    have h := norm_phaseOp_le (-s) (phaseOp s F)
    rwa [phaseOp_add, neg_add_cancel, phaseOp_zero] at h

theorem phaseU_apply {N : ℕ} (s : C(Fin N → ℍ, ℝ)) (F : HN N) : phaseU s F = phaseOp s F := rfl

section lattice

variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) (g : ℕ → ℝ) (A : ℕ → ℕ → Obs) (n : ℕ)

/-- The energies above the vacuum of the lattice theory. -/
def gapE (k : ℕ) : ℝ := scaleL L g n * (lamN T (n + 1) k (epsL g n) - lamN T (n + 1) 0 (epsL g n))

theorem gapE_nonneg (k : ℕ) : 0 ≤ gapE T L g n k :=
  mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (lamN_mono T (n + 1) (epsL_nonneg g n) (Nat.zero_le k)))

/-- The lattice theory with `n + 1` points as a `CircleTheory`. -/
@[reducible] def latTheory : CircleTheory L where
  H := HN (n + 1)
  vacuum := vac T (n + 1) (epsL_nonneg g n)
  heat := heat T (n + 1) (epsL_nonneg g n) (scaleL L g n)
  U := Evolution.flow (eigB T (n + 1) (epsL_nonneg g n)) (gapE T L g n)
  weyl v h := phaseU (smear L A n v h)

theorem latTheory_state (w : List (Letter L)) : (latTheory T L g A n).state w = word T L g A n w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | evolve t => exact congrArg (heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t) ih
    | weyl v h => exact congrArg (phaseOp (smear L A n v h)) ih

/-- The matrix elements of `e^{−ζH}` for a Hamiltonian with a Hilbert basis of eigenvectors and energies `≥ 0`, as a function of the
complex time `ζ`. -/
theorem exists_continuation (x y : HN (n + 1)) : ∃ Φ : ℂ → ℂ, DiffContOnCl ℂ Φ {ζ : ℂ | 0 < ζ.re} ∧
    (∀ t : ℝ≥0, Φ ((t : ℝ) : ℂ) = ⟪x, heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t y⟫_ℂ) ∧
    ∀ τ : ℝ, Φ (τ * Complex.I) = ⟪x, Evolution.flow (eigB T (n + 1) (epsL_nonneg g n)) (gapE T L g n) τ y⟫_ℂ := by
  set b := eigB T (n + 1) (epsL_nonneg g n) with hb
  let X := b.repr x
  let Y := b.repr y
  have hs : Summable fun k => ‖conj (X k) * Y k‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      ((Evolution.memL2_iff.1 (lp.memℓp X)).add (Evolution.memL2_iff.1 (lp.memℓp Y)))
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖X k‖ - ‖Y k‖), sq_nonneg ‖X k‖, sq_nonneg ‖Y k‖]
  refine ⟨_, diffContOnCl_tsum_exp hs (gapE_nonneg T L g n), fun t => ?_, fun τ => ?_⟩
  · rw [← b.repr.inner_map_map x, lp.inner_eq_tsum]
    refine tsum_congr fun k => ?_
    rw [RCLike.inner_apply, heat, ← hb, Evolution.repr_diag, decay]
    simp only [X, Y, gapE]
    push_cast
    rw [mul_assoc ((t : ℝ) : ℂ)]
    ring
  · rw [← b.repr.inner_map_map x, lp.inner_eq_tsum]
    refine tsum_congr fun k => ?_
    rw [RCLike.inner_apply, Evolution.repr_flow, Evolution.phase]
    simp only [X, Y]
    rw [show -((τ : ℂ) * Complex.I * (gapE T L g n k : ℂ)) = -Complex.I * (gapE T L g n k : ℂ) * τ by ring]
    ring

/-- **At every number of points the correlations are those of a unitary evolution on `L²(tileᴺ)`.** -/
theorem lat_reconstructs : (latTheory T L g A n).Reconstructs (latK T L g A n) where
  represents w w' := by rw [latTheory_state, latTheory_state]; rfl
  group := Evolution.flow_add _ _
  continuous := Evolution.continuous_flow _ _
  vacuum_fixed τ := by
    have h := Evolution.flow_basis (eigB T (n + 1) (epsL_nonneg g n)) (gapE T L g n) τ 0
    have h0 : Evolution.phase (gapE T L g n) τ 0 = 1 := by simp [Evolution.phase, gapE]
    rw [h0, one_smul] at h
    exact h
  real_time x y := exists_continuation T L g n x y

end lattice

end RH.GravityLaw.Root
