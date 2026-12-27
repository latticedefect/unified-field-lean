import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Burnside: an irreducible representation spans all matrices

Tom, 2026-12-27: "Port 191 modules at 0364b3e0, compile Pole.goal, write the GL_n join to GeneralGLn".

`RH.GeneralGLn.glue_unique` (`Vendor/Whole/Dec18/TurokCmHartnollMp/GeneralGLn.lean`) and the tree's
`RH.GluedGenus.isTraceNondeg_of_span_top_vendored` (`Vendor/Dec12/Intertwiner.lean`) take irreducibility "in Burnside's form":
the image of `ρ` spans all matrices. OpenAI's pole theorem gives irreducibility as `Representation.IsIrreducible` over `ℂ`
(`BSDSpec.Trace.Rho.Irred`). This file joins the two forms. Searched first: nothing in the tree or the ports proves the passage
(`rg -i 'burnside|span_range_eq_top|toModuleEnd_moduleEnd_surjective'` over `Vendor`, `Theorems`, `Definitions`, `Ports`); the
density argument is the one of OpenAI's `Nesbitt.lean` (their Brauer–Nesbitt), here for one simple module.

* `exists_smul_eq`: **Burnside for algebras.** Over an algebraically closed field `k`, every `k`-linear endomorphism of a
  finite-dimensional simple `A`-module is the action of an element of `A`. Schur (Mathlib's
  `IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed`) makes `End_A M` the scalars, so every `k`-linear map commutes with
  it, and Jacobson density (`Module.Finite.toModuleEnd_moduleEnd_surjective`) realizes it in `A`.
* `span_range_eq_top`: **Burnside.** The image of an irreducible finite-dimensional representation of a group over an
  algebraically closed field spans all endomorphisms (`A = k[G]`, `M = ρ.asModule`).
* `span_eq_top_of_map`: a set of matrices over `K` spans all of `Matrix n n K` once its image under a field embedding `ι : K → L`
  spans all of `Matrix n n L` (a functional vanishing on the set has coefficients killed by `ι`).
* `span_range_eq_top_of_map`: for `ρ : G →* GL n K` and `ι : K →+* ℂ`, if `ι ∘ ρ` is irreducible over `ℂ`, the matrices `ρ(g)`
  span `Matrix n n K`: the hypothesis `hirr` of `glue_unique`, over `K = ℚ̄_ℓ`.
-/

set_option autoImplicit false

noncomputable section

open Module

namespace RH.GLnPolarized

/-! ## 1. Burnside for a simple module -/

section Algebra

variable (k : Type*) {A M : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [IsSimpleModule A M] [FiniteDimensional k M]

/-- **Burnside for algebras**: over an algebraically closed field, every `k`-linear endomorphism of a finite-dimensional simple
module is the action of an element of the algebra. -/
theorem exists_smul_eq (f : M →ₗ[k] M) : ∃ a : A, ∀ x : M, a • x = f x := by
  have hb := IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := A) (V := M) k
  have := Module.Finite.of_restrictScalars_finite k (End A M) M
  let F : End (End A M) M :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun φ x => by
        obtain ⟨c, rfl⟩ := hb.2 φ
        simp only [RingHom.id_apply, Module.End.smul_def, Module.algebraMap_end_apply, map_smul] }
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := M) F
  exact ⟨a, fun x => DFunLike.congr_fun ha x⟩

end Algebra

/-! ## 2. Burnside for a group representation -/

section Group

variable {k G V : Type*} [Field k] [IsAlgClosed k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- **Burnside's theorem**: the image of an irreducible finite-dimensional representation over an algebraically closed field
spans all endomorphisms. -/
theorem span_range_eq_top (ρ : Representation k G V) [ρ.IsIrreducible] :
    Submodule.span k (Set.range ρ) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun f => ?_
  obtain ⟨a, ha⟩ := exists_smul_eq k (A := MonoidAlgebra k G) (M := ρ.asModule)
    (ρ.asModuleEquiv.symm.toLinearMap ∘ₗ f ∘ₗ ρ.asModuleEquiv.toLinearMap)
  have hf : f = ρ.asAlgebraHom a := by
    refine LinearMap.ext fun v => ?_
    have e := congrArg ρ.asModuleEquiv (ha (ρ.asModuleEquiv.symm v))
    simpa using e.symm
  rw [hf]
  clear ha hf
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
  | single g r =>
    rw [Representation.asAlgebraHom_single]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨g, rfl⟩)

end Group

/-! ## 3. Descent of spanning along a field embedding -/

section Descent

variable {n : Type*} [Fintype n] [DecidableEq n] {K L : Type*} [Field K] [Field L]

/-- A set of matrices over `K` spans `Matrix n n K` if its image under a field embedding `ι` spans `Matrix n n L`. -/
theorem span_eq_top_of_map (ι : K →+* L) (S : Set (Matrix n n K))
    (h : Submodule.span L ((fun M : Matrix n n K => M.map ι) '' S) = ⊤) : Submodule.span K S = ⊤ := by
  by_contra hS
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hS)
  set c : n → n → K := fun i j => φ (Matrix.single i j 1) with hc
  have hφM : ∀ M : Matrix n n K, φ M = ∑ i, ∑ j, M i j * c i j := by
    intro M
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum, hc]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : K) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  let ψ : Matrix n n L →ₗ[L] L :=
    { toFun := fun N => ∑ i, ∑ j, N i j * ι (c i j)
      map_add' := fun N N' => by
        simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r N => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hψS : Submodule.span L ((fun M : Matrix n n K => M.map ι) '' S) ≤ LinearMap.ker ψ := by
    rw [Submodule.span_le]
    rintro _ ⟨M, hM, rfl⟩
    have h0 : φ M = 0 := hφ (Submodule.subset_span hM)
    change ∑ i, ∑ j, ι (M i j) * ι (c i j) = 0
    simp only [← map_mul, ← map_sum, ← hφM, h0, map_zero]
  rw [h] at hψS
  have hc0 : ∀ i j, c i j = 0 := by
    intro i j
    have h1 : ψ (Matrix.single i j 1) = 0 := hψS Submodule.mem_top
    have h2 : ψ (Matrix.single i j 1) = ι (c i j) := by
      change ∑ i', ∑ j', Matrix.single i j (1 : L) i' j' * ι (c i' j') = ι (c i j)
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    exact ι.injective (by rw [← h2, h1, map_zero])
  apply hφ0
  refine LinearMap.ext fun M => ?_
  rw [hφM, LinearMap.zero_apply]
  simp [hc0]

variable {G : Type*} [Group G]

/-- **The hypothesis of `glue_unique` from irreducibility over `ℂ`**: if `σ = ι ∘ ρ` is irreducible as a complex representation,
the matrices `ρ(g)` span `Matrix n n K`. -/
theorem span_range_eq_top_of_map (ι : K →+* ℂ) (ρ : G →* Matrix.GeneralLinearGroup n K)
    (σ : G →* Matrix.GeneralLinearGroup n ℂ) (hσ : ∀ g, (σ g : Matrix n n ℂ) = (ρ g : Matrix n n K).map ι)
    [Representation.IsIrreducible (k := ℂ) (V := n → ℂ)
      ((Matrix.toLinAlgEquiv' (n := n) (R := ℂ)).toMonoidHom.comp ((Units.coeHom _).comp σ))] :
    Submodule.span K (Set.range fun g => (ρ g : Matrix n n K)) = ⊤ := by
  apply span_eq_top_of_map ι
  have hB := span_range_eq_top ((Matrix.toLinAlgEquiv' (n := n) (R := ℂ)).toMonoidHom.comp ((Units.coeHom _).comp σ))
  have hmap := congrArg (Submodule.map (Matrix.toLin' (R := ℂ) (n := n) (m := n)).symm.toLinearMap) hB
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.mpr
    (Matrix.toLin' (R := ℂ) (n := n) (m := n)).symm.surjective] at hmap
  rw [← hmap, ← Set.range_comp]
  congr 1
  ext M
  simp only [Set.mem_range, Set.mem_image, Function.comp_apply, MonoidHom.coe_comp, Units.coeHom_apply]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, by simp [hσ]; exact LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, by simp [hσ]; exact (LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _).symm⟩

end Descent

end RH.GLnPolarized
