import Vendor.Whole.Dec30.WaveSystem.TrackJ1.Compact
import Vendor.Whole.Dec24.GravityLaw.WaveBasis.Joint

/-!
# Wave system, Track J1, module 6: the cusp forms split into finite-dimensional eigenspaces

The consequence of module 5 through the compact self-adjoint spectral theorem: the even cuspidal subspace is the closed span of
the eigenspaces of `KopE²`, each finite-dimensional off the eigenvalue `0`, and every eigenvector with a nonzero eigenvalue is
(the class of) a smooth even automorphic function. These are the standing waves of the full Lax–Phillips system: the part of
`L²_even` that the wave group of `TrackF2`/`TrackG2` (built on the continuous part `Hc`) never sees.

**Hits used by name** (found-table in module 1, `Decay.lean`).
* Module 5: **`PopC_compact`**, **`QE_compact`**, **`QE_symm`**, `QE_eq`. Module 3: `KopC`, `KopC_apply`, `KopE_mem_cusp`,
  `instCompleteCusp`.
* `Vendor/Whole/Dec24/GravityLaw/WaveBasis/Joint.lean`: **`exists_eigen_in`** (a compact symmetric operator, nonzero on a closed
  invariant subspace, has an eigenvector there with a nonzero eigenvalue), used by name with `P = QE`, `N = cusp`.
* Mathlib: **`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`** (the spectral theorem for compact
  self-adjoint operators), **`ContinuousLinearMap.finite_dimensional_eigenspace`**, `Submodule.finiteDimensional_of_le`.
* `TrackC2/EvenExt.lean`: `psiE_smooth`, `psiE_even`, `KopE_ae`, `KopE_symm`.

## Here

* `PopC = KopC ∘ KopC : cusp →L cusp`, `PopC_symm`.
* **`cusp_eigenspaces_dense`**: `(⨆ μ, eigenspace PopC μ)ᗮ = ⊥` in `cusp`.
* **`finiteDimensional_eigenspace_PopC`**, **`finiteDimensional_eigenspace_KopC`**: for `μ ≠ 0` the eigenspaces of `KopE²` and
  of `KopE` on the cusp forms are finite-dimensional.
* **`exists_cusp_eigen`**: if `KopE` is not zero on some cusp form, `KopE²` has an eigenvector in `cusp` with a nonzero
  eigenvalue (from `exists_eigen_in`).
* **`smooth_of_eigen`**: an eigenvector `KopE²x = μx`, `μ ≠ 0`, is a.e. on the tile the smooth even automorphic function
  `μ⁻¹ psiE (KopE x)`.

## What is not here

* Nonzero even cusp forms: `cusp ≠ ⊥` needs a Weyl law or a trace formula; nothing here asserts it.
* The Laplace equation for the eigenvectors (the odd sector's `Lop`, `Kop_Lop`, `eigen_of_vector`, `exists_eigenfunction` in
  `BilliardBound/Existence.lean`, which need an even `op2` on `cusp`), Hecke operators on the even sector, hence the identification
  with the tree's `EvenWave` (`LimitsAreArea/Weyl.lean`), an even `IsWaveBasis`, and the even Laplacian through `diagOp`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ1

open MeasureTheory Set Filter
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile upper)
open RH.WaveSystem.TrackC2 (EvenF psiE KopE)

/-- `KopE²` on the cusp forms. -/
def PopC : RH.WaveSystem.cusp →L[ℂ] RH.WaveSystem.cusp := KopC ∘L KopC

theorem PopC_apply (v : RH.WaveSystem.cusp) : (PopC v : H) = KopE (KopE v) := rfl

theorem PopC_symm : PopC.IsSymmetric := fun x y => by
  show inner ℂ (KopE (KopE (x : H))) (y : H) = inner ℂ (x : H) (KopE (KopE (y : H)))
  rw [RH.WaveSystem.TrackC2.KopE_symm, RH.WaveSystem.TrackC2.KopE_symm]

/-- **The spectral theorem on the cusp forms**: the eigenspaces of `KopE²` span a dense subspace of `cusp`. -/
theorem cusp_eigenspaces_dense :
    (⨆ μ, Module.End.eigenspace (PopC : Module.End ℂ RH.WaveSystem.cusp) μ)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot PopC_compact PopC_symm

/-- **Finite multiplicity**: for `μ ≠ 0` the eigenspace of `KopE²` on the cusp forms is finite-dimensional. -/
theorem finiteDimensional_eigenspace_PopC {μ : ℂ} (hμ : μ ≠ 0) :
    FiniteDimensional ℂ (Module.End.eigenspace PopC.toLinearMap μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace PopC_compact μ hμ

theorem eigenspace_KopC_le (c : ℂ) :
    Module.End.eigenspace KopC.toLinearMap c ≤ Module.End.eigenspace PopC.toLinearMap (c * c) := by
  intro v hv
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have hv' : KopC v = c • v := hv
  show KopC (KopC v) = (c * c) • v
  rw [hv', map_smul, hv', smul_smul]

/-- **Finite multiplicity for `KopE` itself**: for `c ≠ 0` the eigenspace of `KopE` on the cusp forms is finite-dimensional. -/
theorem finiteDimensional_eigenspace_KopC {c : ℂ} (hc : c ≠ 0) :
    FiniteDimensional ℂ (Module.End.eigenspace KopC.toLinearMap c) := by
  have := finiteDimensional_eigenspace_PopC (mul_ne_zero hc hc)
  exact Submodule.finiteDimensional_of_le (eigenspace_KopC_le c)

/-- **An eigenvector exists** as soon as `KopE` is not zero on some cusp form (`exists_eigen_in`, by name). -/
theorem exists_cusp_eigen {f : H} (hf : f ∈ RH.WaveSystem.cusp) (hK : KopE f ≠ 0) :
    ∃ (μ : ℂ) (x : H), μ ≠ 0 ∧ x ∈ RH.WaveSystem.cusp ∧ x ≠ 0 ∧ KopE (KopE x) = μ • x := by
  have hQf : QE f ≠ 0 := by
    intro h
    apply hK
    rw [QE_eq, Submodule.starProjection_eq_self_iff.2 hf] at h
    have h1 : inner ℂ (KopE f) (KopE f) = 0 := by
      rw [RH.WaveSystem.TrackC2.KopE_symm, h, inner_zero_right]
    exact inner_self_eq_zero.1 h1
  have hN : IsClosed ((RH.WaveSystem.cusp : Submodule ℂ H) : Set H) := Submodule.isClosed_orthogonal _
  have hPN : ∀ v ∈ RH.WaveSystem.cusp, QE v ∈ RH.WaveSystem.cusp := fun v _ => by
    rw [QE_apply]; exact Submodule.starProjection_apply_mem _ _
  obtain ⟨μ, x, hμ, hx, hx0, he⟩ :=
    RH.GravityLaw.WaveBasis.exists_eigen_in (P := QE) (N := RH.WaveSystem.cusp) QE_compact QE_symm hN hPN hf hQf
  refine ⟨μ, x, hμ, hx, hx0, ?_⟩
  rwa [QE_eq, Submodule.starProjection_eq_self_iff.2 hx] at he

/-- **Eigenvectors are smooth even automorphic functions**: if `KopE²x = μx` with `μ ≠ 0`, then on the tile `x` is a.e. the
smooth even function `μ⁻¹ psiE (KopE x)`. -/
theorem smooth_of_eigen {μ : ℂ} (hμ : μ ≠ 0) {x : H} (he : KopE (KopE x) = μ • x) :
    (∀ n : ℕ, ContDiffOn ℝ n (fun z => μ⁻¹ * psiE (KopE x) z) upper) ∧
      EvenF (fun z : ℍ => μ⁻¹ * psiE (KopE x) z) ∧
      (x : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => μ⁻¹ * psiE (KopE x) z := by
  refine ⟨fun n => contDiffOn_const.mul (RH.WaveSystem.TrackC2.psiE_smooth (KopE x) n), fun g z => ?_, ?_⟩
  · show μ⁻¹ * psiE (KopE x) ↑(g • z) = μ⁻¹ * psiE (KopE x) ↑z
    rw [show psiE (KopE x) ↑(g • z) = psiE (KopE x) ↑z from RH.WaveSystem.TrackC2.psiE_even (KopE x) g z]
  · have hx : x = μ⁻¹ • KopE (KopE x) := by rw [he, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    have h1 : (x : ℍ → ℂ) = ⇑(μ⁻¹ • KopE (KopE x)) := congrArg (fun y : H => (y : ℍ → ℂ)) hx
    rw [h1]
    filter_upwards [Lp.coeFn_smul μ⁻¹ (KopE (KopE x)), RH.WaveSystem.TrackC2.KopE_ae (KopE x)] with z h2 h3
    rw [h2, Pi.smul_apply, h3, smul_eq_mul]

end RH.WaveSystem.TrackJ1
