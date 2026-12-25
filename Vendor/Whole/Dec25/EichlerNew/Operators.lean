import Vendor.Whole.Dec25.EichlerNew.Independent
import Vendor.FLT.Theorems.Thm_UpperHalfPlane_qCoeff_heckeU

/-!
# The open half of Eichler's link, N5: `U₂` on the forms of the link, and `U₂² = 2^{k−2}` on their span

**What is new here.**
* `heckeULin_eq_smul`: the form of a joint eigenvector is an eigenvector of the Fermat tree's `U₂`
  (`CuspForm.heckeULin` at level 2), eigenvalue `λ(2)`: `U₂ g = Σ a(2m) qᵐ` and `λ(2m) = λ(2) λ(m)`
  (`eigenval_two_mul`).
* `mapsTo_span`, `trace_restrict_span`: a linear map with an independent family of eigenvectors maps their span into
  itself, and the trace on the span is the sum of the eigenvalues (in `Module.Basis.span`).
* **`eichler_link_ops`**: the forms `g_i` of the link, eigenvectors of `T_p` (odd `p`) and of `U₂`; their span is stable
  under all of them; and **on the span, `U₂ ∘ U₂ = 2ⁿ`** (`n = k − 2`), as an operator identity. On the old space of a
  level-1 eigenform `f` the matrix of `U₂` is `[[a_f(2), 1], [−2^{k−1}, 0]]` (`NotOld.lean`), whose square is never
  `2^{k−2}` (its determinant is `2^{k−1}`, and `det(U₂²) = 2^{2(k−1)} ≠ 2^{2(k−2)}`): `U₂² = 2^{k−2}` is the operator
  form of "new at 2". This part needs no hypothesis.

**Used by name.** The Fermat tree: `CuspForm.heckeULin`, `CuspForm.coe_heckeULin_apply`
(`Vendor/FLT/Definitions/Def_ModularForm_HeckeOperatorForms.lean`), `ModularForm.coeffHeckeU_apply`
(`Def_ModularForm_HeckeOperator.lean`), `UpperHalfPlane.qCoeff_heckeU` (`Vendor/FLT/Theorems/
Thm_UpperHalfPlane_qCoeff_heckeU.lean`). `AtkinLehner.lean`: `eichler_link_idx`, `eigenval_two_sq_of_inv`.
`Independent.lean`: `eq_of_coeff`, `coeffLin`, `eigenval_two_mul`. Mathlib: `Module.Basis.span`, `LinearMap.trace_eq_matrix_trace`,
`LinearMap.restrict`.

The instances: the imports bring grh-compact's `Classical.decEq` instance; it is erased here and the computable
equality of `Fin n` put back, as Part A does.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.EichlerNew

open RH.EichlerHurwitz RH.EichlerLink Finset CongruenceSubgroup UpperHalfPlane ModularFormClass
open scoped MatrixGroups

/-! ## `U₂` on the form of a joint eigenvector -/

/-- **`U₂ g = λ(2) g`** for the form `g` of the `a`-th joint eigenvector. -/
theorem heckeULin_eq_smul (n : ℕ) (a : Idx n) (g : CuspForm (Gamma0 2) ((n : ℤ) + 2))
    (hg : ∀ m : ℕ, (qExpansion 1 g).coeff m = eigenval n a m) :
    CuspForm.heckeULin ((n : ℤ) + 2) (N := 2) (p := 2) dvd_rfl g = eigenval n a 2 • g := by
  have hΓ := RH.EichlerTheta.one_mem_strictPeriods_Gamma0_two
  apply eq_of_coeff
  intro m
  rw [← coeffLin_apply _ (eigenval n a 2 • g), map_smul, Pi.smul_apply, coeffLin_apply, hg, smul_eq_mul]
  have h := UpperHalfPlane.qCoeff_heckeU (SlashInvariantFormClass.periodic_comp_ofComplex g hΓ)
    (ModularFormClass.holo g) (ModularFormClass.bdd_at_infty g) ((n : ℤ) + 2) (p := 2) two_ne_zero m
  rw [CuspForm.coe_heckeULin_apply]
  change qCoeff _ m = _
  rw [h, ModularForm.coeffHeckeU_apply]
  simp only [qCoeff, hg]
  rw [mul_comm m 2, eigenval_two_mul, mul_comm]

/-! ## Spans of eigenvectors -/

/-- A linear map maps the span of a family of its eigenvectors into itself. -/
theorem mapsTo_span {ι V : Type*} [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] V) (v : ι → V) (c : ι → ℂ)
    (he : ∀ i, f (v i) = c i • v i) :
    ∀ x ∈ Submodule.span ℂ (Set.range v), f x ∈ Submodule.span ℂ (Set.range v) := by
  intro x hx
  have hle : Submodule.span ℂ (Set.range v) ≤ (Submodule.span ℂ (Set.range v)).comap f := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact hle hx

/-- **The trace on the span of independent eigenvectors is the sum of the eigenvalues.** -/
theorem trace_restrict_span {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] V) (v : ι → V) (hli : LinearIndependent ℂ v) (c : ι → ℂ) (he : ∀ i, f (v i) = c i • v i) :
    LinearMap.trace ℂ _ (f.restrict (mapsTo_span f v c he)) = ∑ i, c i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.span hli), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hb : f.restrict (mapsTo_span f v c he) (Module.Basis.span hli i) = c i • Module.Basis.span hli i := by
    apply Subtype.ext
    show f (Module.Basis.span hli i : V) = c i • (Module.Basis.span hli i : V)
    rw [Module.Basis.span_apply, he]
  rw [hb, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-! ## The link with its operators -/

/-- `U₂` at level 2 and weight `n + 2`. -/
abbrev U₂ (n : ℕ) : CuspForm (Gamma0 2) ((n : ℤ) + 2) →ₗ[ℂ] CuspForm (Gamma0 2) ((n : ℤ) + 2) :=
  CuspForm.heckeULin ((n : ℤ) + 2) (N := 2) (p := 2) dvd_rfl

/-- **Eichler's link with the operators.** For `n ≥ 1`: the `invDim n` forms `g_i` (indexed injectively by the
unit-invariant joint eigenvectors, `a_{g_i}(m) = λ_{e i}(m)`), with `heckeTr n m = 24 ∑ a_{g_i}(m)`; each is an
eigenvector of `T_p` (`p` odd) with eigenvalue `a(p)` and of `U₂` with eigenvalue `a(2)`; their span is stable under
`U₂`, and **on their span `U₂ (U₂ w) = 2ⁿ w`**. -/
theorem eichler_link_ops (n : ℕ) (hn : 1 ≤ n) :
    ∃ (e : Fin (invDim n) → Idx n) (g : Fin (invDim n) → CuspForm (Gamma0 2) ((n : ℤ) + 2)),
      Function.Injective e ∧ (∀ i, eigenval n (e i) 1 = 1) ∧ (∀ a, eigenval n a 1 = 1 → ∃ i, e i = a) ∧
      (∀ i m, (qExpansion 1 (g i)).coeff m = eigenval n (e i) m) ∧
      (∀ i, IsNormalizedEigenformWt ((n : ℤ) + 2) 2 (g i)) ∧
      (∀ m : ℕ, (heckeTr n m : ℂ) = 24 * ∑ i, (qExpansion 1 (g i)).coeff m) ∧
      (∀ i (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ 2),
        CuspForm.heckeTLin ((n : ℤ) + 2) hp hpN (g i) = qCoeff (g i) p • g i) ∧
      (∀ i, U₂ n (g i) = (qExpansion 1 (g i)).coeff 2 • g i) ∧
      (∀ w ∈ Submodule.span ℂ (Set.range g), U₂ n w ∈ Submodule.span ℂ (Set.range g)) ∧
      ∀ w ∈ Submodule.span ℂ (Set.range g), U₂ n (U₂ n w) = (2 : ℂ) ^ n • w := by
  obtain ⟨e, g, he, he1, hes, hc, h1, h2, h3⟩ := eichler_link_idx n hn
  have hU : ∀ i, U₂ n (g i) = (qExpansion 1 (g i)).coeff 2 • g i := fun i => by
    rw [hc i 2]; exact heckeULin_eq_smul n (e i) (g i) (hc i)
  refine ⟨e, g, he, he1, hes, hc, h1, h3, h2, hU, mapsTo_span (U₂ n) g _ hU, ?_⟩
  let L : CuspForm (Gamma0 2) ((n : ℤ) + 2) →ₗ[ℂ] CuspForm (Gamma0 2) ((n : ℤ) + 2) :=
    (U₂ n).comp (U₂ n) - ((2 : ℂ) ^ n) • LinearMap.id
  have hle : Submodule.span ℂ (Set.range g) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, L]
    rw [LinearMap.sub_apply, LinearMap.comp_apply, hU, map_smul, hU, smul_smul, LinearMap.smul_apply,
      LinearMap.id_apply, ← sq, hc i 2, eigenval_two_sq_of_inv n (e i) (he1 i), sub_self]
  intro w hw
  have := hle hw
  rw [LinearMap.mem_ker] at this
  simp only [L] at this
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at this
  exact this

end RH.EichlerNew

#print axioms RH.EichlerNew.heckeULin_eq_smul
#print axioms RH.EichlerNew.mapsTo_span
#print axioms RH.EichlerNew.trace_restrict_span
#print axioms RH.EichlerNew.eichler_link_ops
