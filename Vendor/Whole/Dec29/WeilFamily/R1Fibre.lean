import Vendor.Whole.Dec29.WeilFamily.UniversalIrred
import Vendor.Whole.Dec29.WeilFamily.R1Tower
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.CurvePicardBaseCase
import StacksFrontier.AlgebraicGeometry.Picard.CurvePicardTorsionFree
import StacksFrontier.AlgebraicGeometry.Curves.ZetaFunction.FrobeniusKernelCount
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

/-!
# `H¹` of a geometric fibre of the universal curve is `(ℤ/N)^{2g}`

Tom, 2026-12-29: "build the universal curve for tau too".

For a geometric point `x̄ : Spec Ω → U` of the base of the universal curve `E → U` (`Ω` algebraically closed), the
geometric fibre `E_x̄ = E ×_U Spec Ω`:

* **`isCurve_geomFibre`**: `E_x̄ → Spec Ω` is a smooth projective curve (port's `IsCurve`, `IsProjectiveVariety`) when
  `2 ≠ 0` in `k`: proper and smooth of relative dimension one by base change (`isProper_toU`,
  `smoothOfRelativeDimension_toU`), irreducible (`geometricallyIrreducible_toU`, Mathlib's `geometrically`), reduced
  (smooth over a field, the port's `isReduced_of_smooth`), of dimension one (the port's
  `topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field`), projective (the port's
  `isProjectiveMorphism_of_isProper_of_isCurve`).

For a smooth proper curve `X → Spec K` over an algebraically closed field:

* `exists_jacobian_dim_eq_genus`: the Jacobian of the port (`Stacks.PicardFunctor.jacobianGrp`) is an abelian variety
  with `J(K) ≃+ Pic⁰(X)` and `dim J = genus`, the dimension half of the port's `exists_jacobianFrobenius_data`
  without the Frobenius;
* **`nonempty_picardTorsion_addEquiv`**: `Pic(X)[N] ≃+ (ℤ/N)^{2g}` for `N` invertible in `K` (the port's
  `nonempty_torsionBy_addEquiv_of_isUnit` on `J`, and `Pic[N] = Pic⁰[N]`). This is the port's
  `exists_torsionBy_addEquiv_pi_zmod` with the rank `r = 2g` named;
* **`nonempty_H1_addEquiv_of_isCurve`**: `H¹(X, ℤ/N) ≃+ (ℤ/N)^{2g}` for a smooth projective curve: `ℤ/N ≅ μ_N` (the port's
  `nonempty_rootsOfUnity_iso_constant`), Kummer (the port's `h1RootsOfUnityAddEquivPicardTorsion_of_isCurve`), then the
  above;
* **`nonempty_H1_geomFibre_addEquiv`**: for the geometric fibre of `E → U`, `H¹(E_x̄, ℤ/N) ≃+ (ℤ/N)^{2g(E_x̄)}`.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped CategoryTheory.MonObj

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

/-! ## The Jacobian of a smooth proper curve, with its dimension -/

section Jacobian

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} (g : X ⟶ Spec (.of K))
  [IsCurve K g] [Smooth g] [IsProper g]

/-- **The Jacobian has dimension the genus.** The port's Jacobian `Pic⁰_{X/K}` of a smooth proper curve over an
algebraically closed field is an abelian variety with `J(K) ≃+ Pic⁰(X)` (`jacobianPointsAddEquiv`) and, being smooth of
relative dimension `genus` (`smoothOfRelativeDimension_picardSchemeDegreeComponent`), of dimension the genus. This is the
dimension half of the port's `Stacks.Zeta.exists_jacobianFrobenius_data`, without the Frobenius. -/
theorem exists_jacobian_dim_eq_genus (hdim : topologicalKrullDim X ≤ 1) :
    ∃ (A : Over (Spec (.of K))) (_ : GrpObj A) (_ : IsAbelianVariety K A)
      (_ : Additive (𝟙_ (Over (Spec (.of K))) ⟶ A) ≃+ picardDegreeZero K g hdim),
      Stacks.Groupoids.abelianVarietyDimension A = genus g := by
  let S₀ : Set Scheme.{u} := {X, Spec (.of K)}
  have : Small.{u} S₀ := by dsimp [S₀]; infer_instance
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing S₀
  have hX : B.Contains X := hB X (by simp [S₀])
  have hk : B.Contains (Spec (.of K)) := hB _ (by simp [S₀])
  let f : B.obj hX ⟶ B.obj hk := ObjectProperty.homMk g
  have : IsCurve K (B.inclusion.map f) := ‹IsCurve K g›
  have : Smooth (B.inclusion.map f) := ‹Smooth g›
  have : IsProper (B.inclusion.map f) := ‹IsProper g›
  have : IrreducibleSpace X := inferInstance
  have : GeometricallyIrreducible (B.inclusion.map f) :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed K X g
  have hproj : IsProjective (B.inclusion.map f) :=
    (isProjectiveVariety_iff_isProjective K g).1
      ((isProjectiveVariety_iff_isProjectiveMorphism K g).2
        (isProjectiveMorphism_of_isProper_of_isCurve K g))
  have : IsProjectiveVariety K (B.inclusion.map f) :=
    (isProjectiveVariety_iff_isProjective K g).2 hproj
  have : Nonempty X := inferInstance
  obtain ⟨σ, hσ⟩ := Stacks.RigidifiedPicard.exists_section_of_smooth_of_isSepClosed K g
  have := Stacks.RigidifiedPicard.isRepresentable_picardFunctor_of_isSepClosed K B hX hk f
    (isProjectiveMorphism_of_isProper_of_isCurve K g)
  have := Stacks.PicardFunctor.isAbelianVariety_jacobian B hX hk f σ hσ
  set A := (Stacks.PicardFunctor.jacobianGrp B hX hk f σ hσ).X
  have : SmoothOfRelativeDimension (genus (B.inclusion.map f)) A.hom :=
    Stacks.PicardFunctor.smoothOfRelativeDimension_picardSchemeDegreeComponent B hX hk f σ hσ 0
  have : Nonempty A.left := ⟨(η[A]).left (IsLocalRing.closedPoint K)⟩
  have hdimA : Stacks.Groupoids.abelianVarietyDimension A = genus g := by
    have h1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field
      (genus (B.inclusion.map f)) A.hom
    have h2 := Stacks.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension A
    rw [h1] at h2
    exact_mod_cast h2.symm
  exact ⟨A, inferInstance, inferInstance, Stacks.PicardFunctor.jacobianPointsAddEquiv B hX hk f σ hσ hdim, hdimA⟩

/-- **`Pic(X)[N] ≃+ (ℤ/N)^{2g}`** for a smooth proper curve over an algebraically closed field and `N` invertible in
the field: `Pic(X)[N] = Pic⁰(X)[N] = J(K)[N]` (the port's `mem_picardDegreeZero_of_nsmul_eq_zero`,
`jacobianPointsAddEquiv`) and `J(K)[N] ≃+ (ℤ/N)^{2 dim J}` (the port's `nonempty_torsionBy_addEquiv_of_isUnit`), with
`dim J = genus` (`exists_jacobian_dim_eq_genus`). -/
theorem nonempty_picardTorsion_addEquiv (N : ℕ) (hN : IsUnit (N : K)) :
    Nonempty (AddSubgroup.torsionBy (Stacks.Picard.ofScheme X) (N : ℤ) ≃+ (Fin (2 * genus g) → ZMod N)) := by
  have hdim : topologicalKrullDim X ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (k := K) (f := g)).le
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  obtain ⟨J, _, _, E, hJ⟩ := exists_jacobian_dim_eq_genus g hdim
  obtain ⟨eJ⟩ := Stacks.Groupoids.nonempty_torsionBy_addEquiv_of_isUnit K J N hN
  rw [hJ] at eJ
  let M := Stacks.GluePicard.picardModelAddEquiv X.toRingedSpace
  have hdeg : ∀ y : AddSubgroup.torsionBy (Stacks.Picard.ofScheme X) (N : ℤ),
      M y.1 ∈ picardDegreeZero K g hdim := fun y =>
    mem_picardDegreeZero_of_nsmul_eq_zero K g hdim hN0 _ (by
      rw [← map_nsmul, ← natCast_zsmul, (Submodule.mem_torsionBy_iff _ _).1 y.2, map_zero])
  let F : AddSubgroup.torsionBy (Stacks.Picard.ofScheme X) (N : ℤ) ≃+
      AddSubgroup.torsionBy (Additive (𝟙_ (Over (Spec (.of K))) ⟶ J)) N :=
    { toFun := fun y => ⟨E.symm ⟨M y.1, hdeg y⟩, by
        show _ ∈ Submodule.torsionBy ℤ _ _
        rw [Submodule.mem_torsionBy_iff, ← map_zsmul, AddEquiv.map_eq_zero_iff]
        apply Subtype.ext
        show (N : ℤ) • M y.1 = 0
        rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 y.2, map_zero]⟩
      invFun := fun z => ⟨M.symm (E z.1).1, by
        show _ ∈ Submodule.torsionBy ℤ _ _
        rw [Submodule.mem_torsionBy_iff, ← map_zsmul, AddEquiv.map_eq_zero_iff]
        show ((N : ℤ) • E z.1).1 = 0
        rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 z.2, map_zero]
        rfl⟩
      left_inv := fun y => by
        apply Subtype.ext
        show M.symm (E (E.symm _)).1 = y.1
        rw [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
      right_inv := fun z => by
        apply Subtype.ext
        show E.symm ⟨M (M.symm (E z.1).1), _⟩ = z.1
        simp only [AddEquiv.apply_symm_apply, Subtype.coe_eta, AddEquiv.symm_apply_apply]
      map_add' := fun y z => by
        apply Subtype.ext
        show E.symm ⟨M (y.1 + z.1), _⟩ = E.symm ⟨M y.1, _⟩ + E.symm ⟨M z.1, _⟩
        rw [← map_add]
        congr 1
        exact Subtype.ext (map_add M y.1 z.1) }
  exact ⟨F.trans eJ⟩

end Jacobian

/-! ## `H¹(X, ℤ/N)` of a smooth projective curve -/

section H1

/-- The additive bijection of cohomology groups induced by an isomorphism of sheaves. -/
def sheafHAddEquivOfIso {X : Scheme.{u}} [HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})]
    {A B : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (e : A ≅ B) (q : ℕ) :
    Sheaf.H.{u + 1} A q ≃+ Sheaf.H.{u + 1} B q where
  toFun := Sheaf.H.map e.hom q
  invFun := Sheaf.H.map e.inv q
  left_inv := fun y => by rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]
  right_inv := fun y => by rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]
  map_add' := map_add (Sheaf.H.map e.hom q)

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} (g : X ⟶ Spec (.of K))
  [IsCurve K g] [Smooth g] [IsProjectiveVariety K g]

/-- **`H¹(X, ℤ/N) ≃+ (ℤ/N)^{2g}`** for a smooth projective curve over an algebraically closed field and `N` invertible:
`ℤ/N ≅ μ_N` (the port's `nonempty_rootsOfUnity_iso_constant`), `H¹(X, μ_N) ≃+ Pic(X)[N]` (the port's Kummer
`h1RootsOfUnityAddEquivPicardTorsion_of_isCurve`), and `nonempty_picardTorsion_addEquiv`. -/
theorem nonempty_H1_addEquiv_of_isCurve (N : ℕ) (hN : IsUnit (N : K)) :
    letI := Stacks.EtaleCohomology.hasExt_sheaf_smallEtale_succ X
    Nonempty (Sheaf.H.{u + 1} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod N)))) 1 ≃+ (Fin (2 * genus g) → ZMod N)) := by
  letI := Stacks.EtaleCohomology.hasExt_sheaf_smallEtale_succ X
  have hN0 : (N : K) ≠ 0 := hN.ne_zero
  have hN0' : N ≠ 0 := by
    rintro rfl
    simp at hN0
  obtain ⟨e⟩ := Stacks.Kummer.nonempty_rootsOfUnity_iso_constant g hN0' hN0
  have : IsProper g := inferInstance
  obtain ⟨eP⟩ := nonempty_picardTorsion_addEquiv g N hN
  exact ⟨(sheafHAddEquivOfIso e 1).trans
    ((Stacks.Kummer.h1RootsOfUnityAddEquivPicardTorsion_of_isCurve.{u + 1, 0, u} X N hN0'
      (Stacks.Kummer.isUnit_natCast_globalSections X N g hN) g hN).trans eP)⟩

end H1

/-! ## The geometric fibres of `E → U` -/

section Fibre

variable (k : Type u) [Field k] (x : GeometricPoint (UBase k))

/-- The geometric fibre `E_x̄ = E ×_U Spec Ω` of the universal curve at a geometric point `x̄` of `U`. -/
abbrev geomFibre : Scheme.{u} := pullback (toU k) x.hom

/-- Its structure morphism to `Spec Ω`. -/
abbrev geomFibreMap : geomFibre k x ⟶ Spec (.of x.residueField) := pullback.snd (toU k) x.hom

instance isProper_geomFibreMap : IsProper (geomFibreMap k x) := by
  have := isProper_toU k
  infer_instance

/-- `E_x̄` is irreducible: `E → U` is geometrically irreducible (`geometricallyIrreducible_toU`). -/
instance irreducibleSpace_geomFibre : IrreducibleSpace (geomFibre k x) :=
  (geometricallyIrreducible_toU k).geometrically_irreducibleSpace x.hom (pullback.fst _ _) (pullback.snd _ _)
    (IsPullback.of_hasPullback _ _)

/-- **The geometric fibre of the universal curve is a smooth projective curve over `Ω`** when `2 ≠ 0` in `k`. -/
theorem isCurve_geomFibre (h2 : (2 : k) ≠ 0) :
    IsCurve x.residueField (geomFibreMap k x) ∧ Smooth (geomFibreMap k x) ∧
      IsProjectiveVariety x.residueField (geomFibreMap k x) := by
  have h1 := smoothOfRelativeDimension_toU k h2
  have : SmoothOfRelativeDimension 1 (geomFibreMap k x) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (IsPullback.of_hasPullback (toU k) x.hom) h1
  have h1' := (smooth_isProper_toU k h2).1
  have : Smooth (geomFibreMap k x) :=
    smooth_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback (toU k) x.hom) h1'
  have : IsReduced (geomFibre k x) := isReduced_of_smooth (geomFibreMap k x)
  have : IsIntegral (geomFibre k x) := isIntegral_of_irreducibleSpace_of_isReduced _
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 (geomFibreMap k x)
  have : IsCurve x.residueField (geomFibreMap k x) :=
    { topologicalKrullDim_eq_one := by exact_mod_cast hd }
  exact ⟨this, inferInstance, { isProjective := isProjectiveMorphism_of_isProper_of_isCurve _ _ }⟩

/-- **`H¹(E_x̄, ℤ/N) ≃+ (ℤ/N)^{2g}`** for the geometric fibre of the universal curve, `g` its genus, `N` invertible in
`k`, `2 ≠ 0` in `k`. -/
theorem nonempty_H1_geomFibre_addEquiv (h2 : (2 : k) ≠ 0) (N : ℕ) (hN : (N : k) ≠ 0) :
    letI := Stacks.EtaleCohomology.hasExt_sheaf_smallEtale_succ (geomFibre k x)
    Nonempty (Sheaf.H.{u + 1} ((constantSheaf (geomFibre k x).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod N)))) 1 ≃+ (Fin (2 * genus (geomFibreMap k x)) → ZMod N)) := by
  obtain ⟨_, _, _⟩ := isCurve_geomFibre k x h2
  have hΩ : IsUnit ((N : x.residueField)) := by
    have h1 := Stacks.EtaleCohomology.isUnit_natCast_of_hom x.hom (isUnit_ell_U k N hN)
    rw [Stacks.EtaleCohomology.natCast_ΓSpec] at h1
    have h2 := h1.map (Scheme.ΓSpecIso (CommRingCat.of x.residueField)).hom.hom
    rwa [← CategoryTheory.comp_apply, Iso.inv_hom_id, CategoryTheory.id_apply] at h2
  exact nonempty_H1_addEquiv_of_isCurve (geomFibreMap k x) N hΩ

end Fibre

end RH.WeilFamily
