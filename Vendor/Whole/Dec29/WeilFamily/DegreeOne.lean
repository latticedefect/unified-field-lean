import Vendor.Whole.Dec29.WeilFamily.DimensionShift
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.RestrictionEndomorphism
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.RestrictionLongExactSequence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.BaseChangeComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.CurveStatementsFiniteDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricPointStalkMap
import StacksFrontier.Topology.Sheaves.Cohomology.CechDerived.DerivedDeltaFunctor

/-!
# Proper base change with a geometric-point endomorphism: degree one from degree zero

Tom, 2026-12-29: "build the universal curve for tau too".

Let `f : X ⟶ Y` be a morphism of schemes, `s̄` a geometric point of `Y`, `a : s̄ → s̄` an endomorphism of
it (for `s̄` over a closed point with finite residue field: the geometric Frobenius), `g : Z ⟶ X` a scheme over
`X` (the geometric fibre `X_s̄ = X ×_Y Spec Ω`, or any scheme identified with it over `X`, such as
`E_y ×_{κ(y)} Spec κ(y)^alg`), and `Φ : Z ⟶ Z` with `Φ ≫ g = g` (for the Frobenius: `id × Spec(a)`). The map
`a` acts on every stalk at `s̄` (`stalkEndo`, Tag 04FN on Mathlib's site) and `Φ` acts on `Hⁿ(Z, g⁻¹F)`
(`fibreEndo`: restriction along `Φ`, then `Φ⁻¹(g⁻¹F) ≅ g⁻¹F`; the port's `etaleCohomologyEndo`). Nothing here
uses that `Z` is the fibre: that enters only through the degree-zero input.

* **`DegreeZeroComparison`** (named, the degree-zero input): a map `(f_* G)_s̄ → H⁰(Z, g⁻¹G)`, natural in the
  abelian sheaf `G`, bijective (Tag 0A3T for proper `f` and `Z` the fibre) and carrying `a` to `Φ` (Tag 03ST in
  degree zero).
* **`fibreEndo_comp_extClass`**: `Φ` commutes with the connecting maps of the fibre (the port's
  `etaleCohomologyRestrictionMap_comp_extClass` and Mathlib's `extClass_naturality`).
* **`exists_stalk_r1_injective`**: from the degree-zero input, a one-to-one additive map
  `(R¹f_* F)_s̄ → H¹(X_s̄, F|)` carrying `a` to `Φ`, for every abelian sheaf `F`: embed `F` into an injective
  `I` with quotient `Q`; `(R¹f_* F)_s̄` is the cokernel of `(f_* I)_s̄ → (f_* Q)_s̄` (the port's δ-functor
  `rightDerivedDeltaFunctor`, `R¹f_* I = 0`, stalks exact), and `δ : H⁰(Q|) → H¹(F|)` has kernel the image of
  `H⁰(I|)` (Mathlib's covariant `Ext` sequence); `DimensionShift.lean` does the rest.
* **`exists_stalk_r1_addEquiv`**: when both sides are finite of the same order, an additive bijection
  `(R¹f_* F)_s̄ ≃+ H¹(X_s̄, F|)` carrying `a` to `Φ`.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace RH.WeilFamily

attribute [local instance] hasExt_sheaf_smallEtale_succ

section DegreeOne

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeometricPoint Y) (a : GeometricPoint.Hom s s)
  {Z : Scheme.{u}} (g : Z ⟶ X) (Φ : Z ⟶ Z) (hΦ : Φ ≫ g = g)

/-- The stalk functor at the geometric point `s̄`, on abelian sheaves of Mathlib's small étale site. -/
abbrev stalkAt : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
  (Scheme.pointSmallEtale s.hom).sheafFiber

/-- **The action of an endomorphism `a` of `s̄` on stalks at `s̄`** (Tag 04FN, on Mathlib's site). -/
def stalkEndo : stalkAt s ⟶ stalkAt s :=
  GrothendieckTopology.Point.Hom.sheafFiber (smallEtalePointHom Y a)

/-- The restriction `G|_{X_s̄} = g'⁻¹ G` of an abelian sheaf to the geometric fibre. -/
abbrev fibreSheaf (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (etaleAbelianInverseImage.{u, 0} g).obj G

/-- `Φ⁻¹ ∘ g'⁻¹ ≅ g'⁻¹`, from `Φ ≫ g' = g'`. -/
def fibreEps : etaleAbelianInverseImage.{u, 0} g ⋙ etaleAbelianInverseImage.{u, 0} Φ ≅
    etaleAbelianInverseImage.{u, 0} g :=
  (etaleAbelianInverseImageCompIso'.{u, 0} Φ g g hΦ.symm).symm

/-- **The action of `Φ` on `Hⁿ(X_s̄, G|)`**: restriction along `Φ`, then `Φ⁻¹(G|) ≅ G|` (the port's
`etaleCohomologyEndo`). -/
def fibreEndo (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Sheaf.H.{u + 1} (fibreSheaf g G) n →+ Sheaf.H.{u + 1} (fibreSheaf g G) n :=
  etaleCohomologyEndo.{u, 0, u + 1} Φ (fibreSheaf g G) ((fibreEps g Φ hΦ).hom.app G) n

/-- **The degree-zero comparison with the endomorphisms** (named input): a map `(f_* G)_s̄ → H⁰(X_s̄, G|)`,
natural in `G`, bijective, carrying the action of `a` to that of `Φ`. For `f` proper the bijectivity is
Tag 0A3T (the port's `properGeometricFibreComparison`, `isIso_smallEtaleSetBaseChange_of_isProper`) and the
equivariance is Tag 03ST in degree zero (the port proves it over a field,
`Stacks.Frobenius.fibreComparison_galoisStalkAction`). -/
structure DegreeZeroComparison where
  /-- The comparison maps. -/
  c : ∀ G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1},
    (stalkAt s).obj ((etaleAbelianDirectImage.{u, 0} f).obj G) →+ Sheaf.H.{u + 1} (fibreSheaf g G) 0
  /-- They are natural in the sheaf. -/
  natural : ∀ {G G' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : G ⟶ G') x,
    c G' (((stalkAt s).map ((etaleAbelianDirectImage.{u, 0} f).map φ)).hom x) =
      (c G x).comp (Ext.mk₀ ((etaleAbelianInverseImage.{u, 0} g).map φ)) (add_zero 0)
  /-- They are bijective. -/
  bijective : ∀ G, Function.Bijective (c G)
  /-- They carry `a` to `Φ`. -/
  equivariant : ∀ G x,
    c G (((stalkEndo s a).app ((etaleAbelianDirectImage.{u, 0} f).obj G)).hom x) =
      fibreEndo g Φ hΦ G 0 (c G x)

/-- **`Φ` commutes with the connecting maps of the fibre**: for a short exact sequence `0 → F₁ → F₂ → F₃ → 0`
on `X`, the action of `Φ` on `H^q(X_s̄, F₃|)` and `H^{q+1}(X_s̄, F₁|)` commutes with `δ` (composition with the
extension class of the restricted sequence). -/
theorem fibreEndo_comp_extClass {S : ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})}
    (hS : S.ShortExact) (q r : ℕ) (hqr : q + 1 = r) (x : Sheaf.H.{u + 1} (fibreSheaf g S.X₃) q) :
    fibreEndo g Φ hΦ S.X₁ r
        (x.comp (hS.map_of_exact (etaleAbelianInverseImage.{u, 0} g)).extClass hqr) =
      (fibreEndo g Φ hΦ S.X₃ q x).comp
        (hS.map_of_exact (etaleAbelianInverseImage.{u, 0} g)).extClass hqr := by
  set L := etaleAbelianInverseImage.{u, 0} g
  set hS' := hS.map_of_exact L
  set ε := fibreEps g Φ hΦ
  -- the morphism of short exact sequences `Φ⁻¹(S|) ⟶ S|` given by `ε`
  let φ : (S.map L).map (etaleAbelianInverseImage.{u, 0} Φ) ⟶ S.map L :=
    { τ₁ := ε.hom.app S.X₁
      τ₂ := ε.hom.app S.X₂
      τ₃ := ε.hom.app S.X₃
      comm₁₂ := (ε.hom.naturality S.f).symm
      comm₂₃ := (ε.hom.naturality S.g).symm }
  have hnat := (hS'.map_of_exact (etaleAbelianInverseImage.{u, 0} Φ)).extClass_naturality hS' φ
  have h1 := etaleCohomologyRestrictionMap_comp_extClass.{u, 0, u + 1} Φ hS' q r hqr x
  change Sheaf.H.map (ε.hom.app S.X₁) r
      (etaleCohomologyRestrictionMap.{u, 0, u + 1} Φ (S.map L).X₁ r (x.comp hS'.extClass hqr)) =
    (Sheaf.H.map (ε.hom.app S.X₃) q
      (etaleCohomologyRestrictionMap.{u, 0, u + 1} Φ (S.map L).X₃ q x)).comp hS'.extClass hqr
  rw [h1, Sheaf.H.map_apply, Sheaf.H.map_apply]
  rw [Ext.comp_assoc _ _ _ hqr (add_zero 1) (by omega),
    Ext.comp_assoc _ _ _ (add_zero q) (zero_add 1) hqr]
  exact congrArg (fun z => Ext.comp _ z hqr) hnat

/-- **Degree one from degree zero.** Given the degree-zero comparison, for every abelian sheaf `F` on `X`
there is a one-to-one additive map `(R¹f_* F)_s̄ → H¹(X_s̄, F|)` carrying the action of `a` to that of `Φ`. -/
theorem exists_stalk_r1_injective (c0 : DegreeZeroComparison f s a g Φ hΦ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    ∃ c : (stalkAt s).obj (((etaleAbelianDirectImage.{u, 0} f).rightDerived 1).obj F) →+
        Sheaf.H.{u + 1} (fibreSheaf g F) 1,
      Function.Injective c ∧
        ∀ x, c (((stalkEndo s a).app _).hom x) = fibreEndo g Φ hΦ F 1 (c x) := by
  set St := stalkAt s
  set fs := etaleAbelianDirectImage.{u, 0} f
  set L := etaleAbelianInverseImage.{u, 0} g
  set e := fs.rightDerivedZeroIsoSelf
  -- `0 → F → I → Q → 0` with `I` injective
  let ι : F ⟶ Injective.under F := Injective.ι F
  let S := ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)
  have hS : S.ShortExact := { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel ι) }
  set D := Stacks.Cohomology.CechDelta.rightDerivedDeltaFunctor fs
  let δ0 : (fs.rightDerived 0).obj S.X₃ ⟶ (fs.rightDerived 1).obj S.X₁ := D.δ hS 0
  -- the stalk side: `(f_* I)_s̄ → (f_* Q)_s̄ → (R¹f_* F)_s̄ → 0`
  have hR1I : IsZero ((fs.rightDerived 1).obj S.X₂) :=
    fs.isZero_rightDerived_obj_injective_succ 0 (Injective.under F)
  have hepi : Epi δ0 := (D.exact_δ₂ hS 0).epi_f (hR1I.eq_of_tgt _ _)
  have hex : (ShortComplex.mk ((fs.rightDerived 0).map S.g) δ0 (D.map_g_δ hS 0)).Exact := D.exact_δ₁ hS 0
  have hex' := hex.map St
  rw [ShortComplex.ab_exact_iff] at hex'
  let α := (St.map (fs.map S.g)).hom
  let d := (St.map (e.inv.app S.X₃ ≫ δ0)).hom
  have hd : Function.Surjective d := by
    have : Epi (St.map (e.inv.app S.X₃ ≫ δ0)) := inferInstance
    exact (AddCommGrpCat.epi_iff_surjective _).1 this
  have hdα : ∀ x, d (α x) = 0 := fun x => by
    have h0 : fs.map S.g ≫ e.inv.app S.X₃ ≫ δ0 = 0 := by
      rw [← Category.assoc, e.inv.naturality S.g, Category.assoc]
      erw [D.map_g_δ hS 0, comp_zero]
    show (St.map (fs.map S.g) ≫ St.map (e.inv.app S.X₃ ≫ δ0)).hom x = 0
    rw [← St.map_comp, h0, St.map_zero]
    rfl
  have hker : ∀ x, d x = 0 → ∃ y, α y = x := fun x hx => by
    obtain ⟨y, hy⟩ := hex' ((St.map (e.inv.app S.X₃)).hom x) (by
      change (St.map (e.inv.app S.X₃) ≫ St.map δ0).hom x = 0
      rw [← St.map_comp]
      exact hx)
    refine ⟨(St.map (e.hom.app S.X₂)).hom y, ?_⟩
    change (St.map (e.hom.app S.X₂) ≫ St.map (fs.map S.g)).hom y = x
    rw [← St.map_comp, ← e.hom.naturality S.g, St.map_comp]
    have hy' : (St.map ((fs.rightDerived 0).map S.g)).hom y = (St.map (e.inv.app S.X₃)).hom x := hy
    change (St.map (e.hom.app S.X₃)).hom ((St.map ((fs.rightDerived 0).map S.g)).hom y) = x
    rw [hy']
    change (St.map (e.inv.app S.X₃) ≫ St.map (e.hom.app S.X₃)).hom x = x
    rw [← St.map_comp, e.inv_hom_id_app, St.map_id]
    rfl
  -- the fibre side: `H⁰(I|) → H⁰(Q|) → H¹(F|)`
  have hS' := hS.map_of_exact L
  let α' : Sheaf.H.{u + 1} (fibreSheaf g S.X₂) 0 →+ Sheaf.H.{u + 1} (fibreSheaf g S.X₃) 0 :=
    Sheaf.H.map (L.map S.g) 0
  let δ' : Sheaf.H.{u + 1} (fibreSheaf g S.X₃) 0 →+ Sheaf.H.{u + 1} (fibreSheaf g S.X₁) 1 :=
    { toFun := fun x => x.comp hS'.extClass (zero_add 1)
      map_zero' := by simp only [Ext.zero_comp]
      map_add' := fun x y => Ext.add_comp _ _ _ _ }
  have hδα : ∀ x, δ' (α' x) = 0 := fun x => by
    change (x.comp (Ext.mk₀ (L.map S.g)) (add_zero 0)).comp hS'.extClass (zero_add 1) = 0
    rw [Ext.comp_assoc _ _ _ (add_zero 0) (zero_add 1) (zero_add 1)]
    erw [hS'.comp_extClass, Ext.comp_zero]
  have hker' : ∀ x, δ' x = 0 → ∃ y, α' y = x := fun x hx =>
    Ext.covariant_sequence_exact₃ _ hS' x (zero_add 1) hx
  -- degree zero
  have hc : ∀ x, c0.c S.X₃ (α x) = α' (c0.c S.X₂ x) := fun x => by
    rw [c0.natural S.g x, Sheaf.H.map_apply]
  -- the endomorphisms
  let ψ₁ := ((stalkEndo s a).app (fs.obj S.X₃)).hom
  let ψ := ((stalkEndo s a).app ((fs.rightDerived 1).obj F)).hom
  have hψ : ∀ x, d (ψ₁ x) = ψ (d x) := fun x => by
    change ((stalkEndo s a).app (fs.obj S.X₃) ≫ St.map (e.inv.app S.X₃ ≫ δ0)).hom x =
      (St.map (e.inv.app S.X₃ ≫ δ0) ≫ (stalkEndo s a).app ((fs.rightDerived 1).obj F)).hom x
    rw [(stalkEndo s a).naturality]
  have hc₁ψ : ∀ x, c0.c S.X₃ (ψ₁ x) = fibreEndo g Φ hΦ S.X₃ 0 (c0.c S.X₃ x) := c0.equivariant S.X₃
  have hδΦ : ∀ x, δ' (fibreEndo g Φ hΦ S.X₃ 0 x) = fibreEndo g Φ hΦ S.X₁ 1 (δ' x) := fun x =>
    (fibreEndo_comp_extClass g Φ hΦ hS 0 1 (zero_add 1) x).symm
  obtain ⟨c, hcd, hinj⟩ := exists_degreeOne_comparison α d α' δ' (c0.c S.X₂) (c0.c S.X₃) hd hdα hker hδα
    hker' hc (c0.bijective _).2 (c0.bijective _).1
  exact ⟨c, hinj, degreeOne_comparison_comm d δ' (c0.c S.X₃) hd c hcd ψ₁ ψ
    (fibreEndo g Φ hΦ S.X₃ 0) (fibreEndo g Φ hΦ S.X₁ 1) hψ hc₁ψ hδΦ⟩

/-- **Degree one from degree zero, as a bijection**: when `(R¹f_* F)_s̄` and `H¹(X_s̄, F|)` are finite of the
same order, an additive bijection between them carrying the action of `a` to that of `Φ`. -/
theorem exists_stalk_r1_addEquiv (c0 : DegreeZeroComparison f s a g Φ hΦ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    [Finite (Sheaf.H.{u + 1} (fibreSheaf g F) 1)]
    (hcard : Nat.card ((stalkAt s).obj (((etaleAbelianDirectImage.{u, 0} f).rightDerived 1).obj F)) =
      Nat.card (Sheaf.H.{u + 1} (fibreSheaf g F) 1)) :
    ∃ e : (stalkAt s).obj (((etaleAbelianDirectImage.{u, 0} f).rightDerived 1).obj F) ≃+
        Sheaf.H.{u + 1} (fibreSheaf g F) 1,
      ∀ x, e (((stalkEndo s a).app _).hom x) = fibreEndo g Φ hΦ F 1 (e x) := by
  obtain ⟨c, hinj, hc⟩ := exists_stalk_r1_injective f s a g Φ hΦ c0 F
  have hbij : Function.Bijective c := ⟨hinj, (hinj.bijective_of_nat_card_le hcard.ge).2⟩
  exact ⟨AddEquiv.ofBijective c hbij, hc⟩

end DegreeOne

end RH.WeilFamily
