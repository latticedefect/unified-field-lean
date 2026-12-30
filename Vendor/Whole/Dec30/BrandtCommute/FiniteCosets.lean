import Vendor.Whole.Dec30.BrandtCommute.Commute
import Vendor.FLT.P2M.Sol.S_CerednikDrinfeld_natCard_subideal_primeHeckeSet_eq_natCard_subgroup_dualPair_of_kernelIdealSet
import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerCount
set_option synthInstance.maxHeartbeats 400000
attribute [-instance] IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion
attribute [-simp] Submodule.finiteAdeleEvalAt_tmul

/-!
# The `ℓ`-Hecke set of an order meets finitely many cosets of its stabilizer

Tom, 2026-12-30: "Prove finite cosets".

The one condition `brandt_comm_primes` carried. For an order `Λ` of a quaternion algebra over `ℚ` and every `ℓ > 0`, the set of
cosets `h U` (`U` the stabilizer of the adelic box `Λ̂`) with `h` in the `ℓ`-Hecke set is finite.

**The argument.** A coset `h U` is determined by the lattice `Λ ∩ hΛ̂ = Submodule.ofFiniteIdele Λ h`: two idèles give the same
lattice exactly when `g⁻¹ g' ∈ U` (`Submodule.ofFiniteIdele_eq_ofFiniteIdele_iff`, in the tree). For `h` in the `ℓ`-Hecke set
that lattice lies between `ℓ L` and `L`, `L = Submodule.ofFiniteIdele Λ 1` (`ofFiniteIdele_mul_le_of_mem_primeHeckeSet`,
`zsmul_mem_ofFiniteIdele_mul_of_mem_primeHeckeSet`, in the FLT solution `S_CerednikDrinfeld_natCard_subideal_…`), and `L` is
finitely generated (`RH.OggTheorem.fg_ofFiniteIdele`). The lattices between `ℓ L` and `L` are the subgroups of `L/ℓL`, a finitely
generated group killed by `ℓ`, so finite (`Module.finite_of_fg_torsion`): **`finite_between`**. Hence **`finiteCosets`**.

**Triviality check.** The counting is the textbook one (`ℓ + 1` cosets when `ℓ` is unramified); the proof here only bounds
the number by the subgroups of `L/ℓL`, which is all `brandt_comm_primes` needs.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField

namespace RH.BrandtCommute

variable {a b : ℚ}

/-- **The `ℓ`-Hecke set of `Λ` meets finitely many cosets of the stabilizer.** -/
def FiniteCosets (Λ : Submodule ℤ ℍ[ℚ, a, b]) (ℓ : ℕ) : Prop :=
  {c : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer Λ | ∃ h ∈ QuaternionAlgebra.primeHeckeSet Λ ℓ,
    (h : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer Λ) = c}.Finite

/-- **Finitely many lattices between `ℓ L` and `L`**, for `L` finitely generated and `ℓ > 0`. -/
theorem finite_between {D : Type*} [AddCommGroup D] (L : Submodule ℤ D) (hL : L.FG) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    {M : Submodule ℤ D | M ≤ L ∧ ∀ z ∈ L, (ℓ : ℤ) • z ∈ M}.Finite := by
  let K : Submodule ℤ L := LinearMap.range ((ℓ : ℤ) • LinearMap.id : L →ₗ[ℤ] L)
  have : Module.Finite ℤ L := Module.Finite.iff_fg.2 hL
  have hQ : Finite (L ⧸ K) := by
    refine Module.finite_of_fg_torsion (L ⧸ K) fun x => ?_
    refine ⟨⟨(ℓ : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hℓ.ne')⟩, ?_⟩
    induction x using Submodule.Quotient.induction_on with
    | _ y =>
      show (ℓ : ℤ) • K.mkQ y = 0
      rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨y, rfl⟩
  have : Finite (Submodule ℤ (L ⧸ K)) :=
    Finite.of_injective (fun p : Submodule ℤ (L ⧸ K) => (p : Set (L ⧸ K))) SetLike.coe_injective
  let f : Submodule ℤ D → Submodule ℤ (L ⧸ K) := fun M => (M.comap L.subtype).map K.mkQ
  have hK : ∀ M : Submodule ℤ D, (∀ z ∈ L, (ℓ : ℤ) • z ∈ M) → K ≤ M.comap L.subtype := by
    rintro M hM _ ⟨y, rfl⟩
    exact hM y y.2
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) fun M₁ h₁ M₂ h₂ he => ?_
  have e1 : M₁.comap L.subtype = M₂.comap L.subtype := by
    have := congrArg (Submodule.comap K.mkQ) he
    simp only [f, Submodule.comap_map_mkQ] at this
    rwa [sup_eq_right.2 (hK M₁ h₁.2), sup_eq_right.2 (hK M₂ h₂.2)] at this
  have e2 := congrArg (Submodule.map L.subtype) e1
  rwa [Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_eq_right.2 h₁.1, inf_eq_right.2 h₂.1] at e2

/-- **The `ℓ`-Hecke set meets finitely many cosets**, for every order and every `ℓ > 0`. -/
theorem finiteCosets {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : QuaternionAlgebra.IsOrder Λ) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    FiniteCosets Λ ℓ := by
  let F : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer Λ → Submodule ℤ ℍ[ℚ, a, b] :=
    Quotient.lift (Submodule.ofFiniteIdele Λ) fun g g' hgg' =>
      (Submodule.ofFiniteIdele_eq_ofFiniteIdele_iff Λ hΛ.fg hΛ.spanTop g g').2 (QuotientGroup.leftRel_apply.1 hgg')
  have hF : Function.Injective F := by
    intro c c'
    induction c using QuotientGroup.induction_on
    induction c' using QuotientGroup.induction_on
    intro h
    exact QuotientGroup.eq.2 ((Submodule.ofFiniteIdele_eq_ofFiniteIdele_iff Λ hΛ.fg hΛ.spanTop _ _).1 h)
  set L := Submodule.ofFiniteIdele Λ 1
  have himg : F '' {c | ∃ h ∈ QuaternionAlgebra.primeHeckeSet Λ ℓ,
      (h : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer Λ) = c} ⊆
      {M : Submodule ℤ ℍ[ℚ, a, b] | M ≤ L ∧ ∀ z ∈ L, (ℓ : ℤ) • z ∈ M} := by
    rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    show Submodule.ofFiniteIdele Λ h ≤ L ∧ ∀ z ∈ L, (ℓ : ℤ) • z ∈ Submodule.ofFiniteIdele Λ h
    have e : Submodule.ofFiniteIdele Λ h = Submodule.ofFiniteIdele Λ (1 * h) := by rw [one_mul]
    rw [e]
    exact ⟨P2MW.S_CerednikDrinfeld_natCard_subideal_primeHeckeSet_eq_natCard_subgroup_dualPair_of_kernelIdealSet.CerednikDrinfeld.E7b.ofFiniteIdele_mul_le_of_mem_primeHeckeSet hΛ 1 hh,
      fun z hz => P2MW.S_CerednikDrinfeld_natCard_subideal_primeHeckeSet_eq_natCard_subgroup_dualPair_of_kernelIdealSet.CerednikDrinfeld.E7b.zsmul_mem_ofFiniteIdele_mul_of_mem_primeHeckeSet hΛ 1 hh hz⟩
  exact Set.Finite.of_finite_image ((finite_between L (RH.OggTheorem.fg_ofFiniteIdele hΛ 1) hℓ).subset himg) hF.injOn

end RH.BrandtCommute
