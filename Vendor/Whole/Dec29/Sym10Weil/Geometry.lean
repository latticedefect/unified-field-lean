import Vendor.Whole.Dec29.WeilFamily.Monodromy
import Vendor.Whole.Dec29.TauWeilII.TauTrace
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LowerShriekAffineLine.QuasiFiniteLowerShriek
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtf
import StacksFrontier.AlgebraicGeometry.Topologies.Etale.SliceEquivalence.Sheaves
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicUpperVanishing

/-!
# The surface `U = {4A³ + 27B² ≠ 0}` for the trace formula and Weil II: compactification, dimension, instances

Tom, 2026-12-29: "Go after Sym¹⁰".

The port's trace formula (`RH.TauWeilII.pointSum_eq_alternating`) and Weil II (`LAdicSheaf.weightBound`) ask, for
`X = UObj k`, `f = UToSpec k`, `B = siteU k`, for a compactification of `f`, the dimension bound behind
`Hⁱ_c = 0` for `i > 2 dim U`, and a list of instances. Here:

* **`compactU k`**: `U = D(Δ) ⊂ 𝔸²_k ≅ D₊(Z) ⊂ ℙ²_k`, an open immersion over `Spec k` into the proper `ℙ²_k`
  (`UToAffine`: Mathlib's `IsOpenImmersion.of_isLocalization`; `affineToProj`: Mathlib's `AffineSpace.SpecIso` and the
  port's `projectiveSpaceOver.affineChart`; properness: the port's `isProper_projectiveSpaceOver`; the triangle
  `UToProj_over`; the port's `CompactificationOf.ofFactorizationGeneral`);
* **`topologicalKrullDim_UBase_le`**: `dim U ≤ 2` (`U` embeds openly in `𝔸²_k`, `dim k[A, B] = 2`);
* `QuasiCompact (UToSpec k)`, `IsSeparated (UToSpec k)` (affine morphisms); with the tree's `IsNoetherian`,
  `ConnectedSpace`, `LocallyOfFiniteType` (`Monodromy.lean`) these are all the scheme instances;
* `isRightAdjoint_levels`, `hasWeakSheafify_over_levels`, `hasWeakSheafify_levels`: the three instance families of the
  port's `ℓ`-adic cohomology on any big étale site `B` (the port's `SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring`,
  `SmallEtale.hasWeakSheafify_over_moduleCat_ring`, `hasWeakSheafify_smallEtale_of_over`);
* **`pointSum_eq_alternating_U`**: the trace formula on `U` itself, every instance and the compactification supplied;
* **`isZero_h_c_U_of_four_lt`**, `isZero_h_c_U_of_neg`: `Hⁱ_c(U_k̄, F ⊗ ℚ_ℓ) = 0` for `i > 4` and `i < 0`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.Frobenius RH.WeilFamily

universe u

namespace RH.Sym10Weil

/-! ## The compactification `U ⊂ 𝔸² ⊂ ℙ²` -/

section Compactification

variable (k : Type) [Field k]

/-- `U = D(4A³ + 27B²) ⊂ 𝔸²_k = Spec k[A, B]`. -/
def UToAffine : UBase k ⟶ Spec (.of (MvPolynomial (Fin 2) k)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 2) k) (Coord k)))

instance : IsOpenImmersion (UToAffine k) := IsOpenImmersion.of_isLocalization (disc k)

/-- `𝔸²_k = Spec k[A, B] ≅ D₊(Z) ⊂ ℙ²_k`: Mathlib's `AffineSpace.SpecIso` and the port's third standard chart. -/
def affineToProj : Spec (.of (MvPolynomial (Fin 2) k)) ⟶ projectiveSpaceOver 2 (Spec (.of k)) :=
  (AffineSpace.SpecIso (Fin 2) (.of k)).inv ≫
    projectiveSpaceOver.affineChart 2 2 (finSuccAboveEquiv 2) (Spec (.of k))

instance : IsOpenImmersion (affineToProj k) := by
  unfold affineToProj
  infer_instance

/-- `U ⊂ ℙ²_k`. -/
def UToProj : UBase k ⟶ projectiveSpaceOver 2 (Spec (.of k)) := UToAffine k ≫ affineToProj k

instance : IsOpenImmersion (UToProj k) := by
  unfold UToProj
  infer_instance

/-- `U ⊂ ℙ²_k` lies over `Spec k`. -/
theorem UToProj_over : UToProj k ≫ (projectiveSpaceOver 2 (Spec (.of k)) ↘ Spec (.of k)) = UToSpec k := by
  rw [UToProj, affineToProj, Category.assoc, Category.assoc, projectiveSpaceOver.affineChart_over,
    AffineSpace.SpecIso_inv_over, UToAffine, UToSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2

/-- **The compactification of `U`**: the open immersion `U ⊂ ℙ²_k` over `Spec k`, `ℙ²_k` proper over `Spec k`. -/
def compactU : CompactificationOf (Over.mk (UToSpec k)) :=
  haveI := isProper_projectiveSpaceOver 2 (Spec (.of k))
  CompactificationOf.ofFactorizationGeneral (UToSpec k) (UToProj k)
    (projectiveSpaceOver 2 (Spec (.of k)) ↘ Spec (.of k)) (UToProj_over k)

/-- The ambient scheme of `compactU k` is `ℙ²_k`, its open immersion `U ⊂ ℙ²_k`. -/
theorem compactU_immersion : (compactU k).immersion = UToProj k := rfl

/-! ## `dim U ≤ 2` -/

/-- **`dim U ≤ 2`**: `U` is open in `𝔸²_k` and `dim k[A, B] = 2`. -/
theorem topologicalKrullDim_UBase_le : topologicalKrullDim (UBase k) ≤ ((2 : ℕ) : WithBot ℕ∞) := by
  refine (UToAffine k).isOpenEmbedding.isInducing.topologicalKrullDim_le.trans (le_of_eq ?_)
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin 2) k)) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  simp

/-! ## The scheme instances -/

instance quasiCompact_UToSpec : QuasiCompact (UToSpec k) := inferInstance

instance isSeparated_UToSpec : IsSeparated (UToSpec k) := inferInstance

end Compactification

/-! ## The instance families of the port's `ℓ`-adic cohomology, on any big étale site -/

section Instances

variable (B : BigEtaleSite.{u}) (ℓ : ℕ)

theorem isRightAdjoint_levels (n : ℕ) (S T : B.Scheme) (g : T ⟶ S) :
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint :=
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring.{u, 0} B (ZMod (ℓ ^ (n + 1))) S T g

theorem hasWeakSheafify_over_levels (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property) :
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V) (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) :=
  SmallEtale.hasWeakSheafify_over_moduleCat_ring.{u, 0} B (ZMod (ℓ ^ (n + 1))) T V

theorem hasWeakSheafify_levels (n : ℕ) (T : B.Scheme) :
    HasWeakSheafify (SmallEtale.topology B T.1 T.property) (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1)))) :=
  haveI := hasWeakSheafify_over_levels B ℓ n T (SmallEtale.final B T.1 T.property)
  hasWeakSheafify_smallEtale_of_over B T.1 T.property (SmallEtale.final B T.1 T.property) _

end Instances

attribute [local instance] isRightAdjoint_levels hasWeakSheafify_over_levels hasWeakSheafify_levels
  HasDerivedCategory.standard

/-! ## The trace formula and the vanishing of `Hⁱ_c` on `U` -/

section OnU

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

/-- `#𝔽_p = p¹`. -/
theorem card_zmod_pow_one : Fintype.card (ZMod p) = p ^ 1 := (ZMod.card p).trans (pow_one p).symm

/-- **The trace formula on `U`** (Tag 03V2 over every `𝔽_{p^N}`, `RH.TauWeilII.pointSum_eq_alternating` at `X = UObj`,
`f = UToSpec`, `B = siteU`, `j = compactU`): for every continuous `ρ : π₁(U, x̄) →* GL_r(ℚ_ℓ)`, `ℓ ≠ p`, and `N ≥ 1`,
`pointSum ρ N = Σᵢ (−1)ⁱ Tr((π_U^*)^N | Hⁱ_c(U_{𝔽̄_p}, ℱ_ρ ⊗ ℚ_ℓ))`. -/
theorem pointSum_eq_alternating_U (hℓ : ℓ ≠ p) (kbar : Type) [Field kbar] [Algebra (ZMod p) kbar]
    [IsAlgClosure (ZMod p) kbar] (x : GeometricPoint (UBase (ZMod p))) {r : ℕ}
    (ρ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin r) ℚ_[ℓ]) (hρ : Continuous ρ) (N : ℕ) (hN : N ≠ 0) :
    RH.TauWeilII.pointSum ℓ (UToSpec (ZMod p)) x ρ N =
      ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _
        ((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius (siteU (ZMod p)) (UObj (ZMod p)) ℓ
          (UToSpec (ZMod p)) (compactU (ZMod p)) kbar p 1 (card_zmod_pow_one p)
          (LAdicSheaf.representationSheaf (siteU (ZMod p)) (UObj (ZMod p)) x ρ hρ) i).hom ^ N) :=
  RH.TauWeilII.pointSum_eq_alternating (siteU (ZMod p)) ℓ kbar p 1 (card_zmod_pow_one p) hℓ (UObj (ZMod p))
    (UToSpec (ZMod p)) (compactU (ZMod p)) x ρ hρ N hN

/-- **`Hⁱ_c(U_k̄, F ⊗ ℚ_ℓ) = 0` for `i > 4`** (`dim U ≤ 2`, the port's
`LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_two_mul_lt`). -/
theorem isZero_h_c_U_of_four_lt (kbar : Type) [Field kbar] [IsAlgClosed kbar] [Algebra (ZMod p) kbar]
    (F : SmallEtale.LAdicSheaf (siteU (ZMod p)) (UObj (ZMod p)) ℓ) (i : ℤ) (hi : 4 < i) :
    IsZero (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (siteU (ZMod p)) (UObj (ZMod p)) ℓ
      (UToSpec (ZMod p)) (compactU (ZMod p)) kbar F i) :=
  LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_two_mul_lt (siteU (ZMod p)) (UObj (ZMod p)) ℓ
    (UToSpec (ZMod p)) (compactU (ZMod p)) kbar F 2 (topologicalKrullDim_UBase_le (ZMod p)) i (by push_cast; omega)

/-- **`Hⁱ_c(U_k̄, F ⊗ ℚ_ℓ) = 0` for `i < 0`** (the port's
`LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_neg`). -/
theorem isZero_h_c_U_of_neg (kbar : Type) [Field kbar] [IsAlgClosed kbar] [Algebra (ZMod p) kbar]
    (F : SmallEtale.LAdicSheaf (siteU (ZMod p)) (UObj (ZMod p)) ℓ) (i : ℤ) (hi : i < 0) :
    IsZero (LAdicSheaf.rationalGeometricCompactlySupportedCohomology (siteU (ZMod p)) (UObj (ZMod p)) ℓ
      (UToSpec (ZMod p)) (compactU (ZMod p)) kbar F i) :=
  LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_neg (siteU (ZMod p)) (UObj (ZMod p)) ℓ
    (UToSpec (ZMod p)) (compactU (ZMod p)) kbar F i hi

end OnU

end RH.Sym10Weil
