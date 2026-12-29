import Vendor.Whole.Dec29.WeilFamily.StalkBaseChange
import Vendor.Whole.Dec29.WeilFamily.DegreeOne
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.StalkComparisonNaturality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ArithmeticFrobeniusInverse
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.RestrictionComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleExtForgetPullback

/-!
# Wiring the degree-one comparison to `StalkLevelExt`

Tom, 2026-12-29: "build the universal curve for tau too".

`DegreeOne.lean` gives, from a degree-zero comparison, an additive bijection between the stalk at `s̄` of
`R¹f_* F` on Mathlib's small étale site and `H¹(Z, g⁻¹F)`, carrying the stalk action of an endomorphism `a`
of `s̄` to the action of `Φ` on `Z`. This file connects its two ends to `StalkLevelExt`
(`StalkBaseChange.lean`), with `Z = W = E_y ×_{κ(y)} Spec κ(y)^alg` and `Φ = id × Spec(σ_geom)`.

* **`abSheafFiberIso_inv_naturality`**: the comparison of the stalk functors of the bounded and of
  Mathlib's small étale site (`abStalkComparison`) carries the map of stalks `geometricPointStalkMap a`
  (Tag 04FN on the bounded site) to the map of Mathlib's points `smallEtalePointHom a`: the port's
  `sheafEquivCompSheafFiberIso_inv_naturality`, for abelian sheaves.
* **`r1StalkAddEquiv`**, **`r1StalkAddEquiv_frob`**: `r1Stalk ≃+ (R¹toU_*(ℤ/ℓⁿ⁺¹))_ȳ` on Mathlib's site,
  carrying `r1StalkFrob` to `stalkEndo ȳ (frobeniusPointHom U y)`.
* **`constRestr`**, **`constRestr_comp`**: restriction on `Hⁿ(-, A)` of a constant sheaf, and its composition law
  (the port's `etaleCohomologyRestrictionMap_comp` with the constant-sheaf coherence).
* **`constRestr_galois_comp_frob`**, **`constRestr_galois_symm`**: on `Hⁿ(X_K, A)`, `(id × Spec frob)^*` undoes
  `π̄^*` (Frobenius descent, the port's `frobeniusRestrictionUnit`), so the geometric Frobenius
  `id × Spec(frob⁻¹)` acts as `π̄^*` (Tag 03SV, for constant coefficients).
* **`fibreEndo_constOn`**: through `g⁻¹ A ≅ A`, the action of `Φ` is `constRestr Φ`.
* **`extToH`**, **`extToH_constantExtRestriction`**: `Ext^i_Λ(Λ, Λ) ≃+ Hⁱ(-, Λ)` (the port's `extForgetSheafH`)
  carries `constantExtRestriction g` to `constRestr g`, for `Λ` a quotient of `ℤ` (`nuIso_inv_comp_constantIso`:
  the module and abelian constant-sheaf comparisons agree).
* **`natCard_stalk_r1`**, **`natCard_H1_fibreW`**: both sides have `ℓ^{2(n+1)}` elements (the port's proper base
  change through `natCard_monodromyModule_eq`; Kummer, the Jacobian and genus one on `W`).
* **`DegreeZeroFrobenius`** (named, the degree-zero input) and **`stalkLevelExt_of_degreeZeroFrobenius`**:
  `StalkLevelExt` from it.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Stacks.EtaleCohomology
  Stacks.Frobenius Opposite

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

/-! ## The stalk comparison of the two small étale sites is natural in the geometric point -/

section Naturality

variable (B : BigEtaleSite.{u}) (X : B.Scheme)

/-- The germ formula for the abelian stalk comparison of the two small étale sites. -/
theorem toPresheafFiber_abSheafEquivCompSheafFiberIso_inv (s : GeometricPoint X.obj)
    (F : Sheaf (SmallEtale.topology B X.obj X.property) AddCommGrpCat.{u + 1})
    (U : SmallEtale B X.obj X.property) (x : (geometricPointFiber B X.obj X.property s).obj U) :
    (geometricSitePoint B X s).toPresheafFiber U x F.obj ≫
        (sheafFiberIsoOfAdjOfFiberIso (geometricSitePoint B X s) (Scheme.pointSmallEtale s.hom)
          (SmallEtale.toEtaleSite B X.obj X.property) (toEtaleSiteFiberIso B X.obj X.property s)
          (SmallEtale.sheafEquiv B X.obj X.property AddCommGrpCat.{u + 1}).toAdjunction).inv.app F =
      ((SmallEtale.sheafEquiv B X.obj X.property AddCommGrpCat.{u + 1}).unit.app F).hom.app (op U) ≫
        (Scheme.pointSmallEtale s.hom).toPresheafFiber
          ((SmallEtale.toEtaleSite B X.obj X.property).obj U)
          ((toEtaleSiteFiberIso B X.obj X.property s).inv.app U x)
          ((SmallEtale.sheafEquiv B X.obj X.property AddCommGrpCat.{u + 1}).functor.obj F).obj :=
  (congrArg ((geometricSitePoint B X s).toPresheafFiber U x F.obj ≫ ·)
      (Category.id_comp _)).symm.trans
    (toPresheafFiber_sheafFiberIsoOfAdjOfFiberIso_inv (geometricSitePoint B X s)
      (Scheme.pointSmallEtale s.hom) (SmallEtale.toEtaleSite B X.obj X.property)
      (SmallEtale.sheafEquiv B X.obj X.property AddCommGrpCat.{u + 1}).toAdjunction
      (toEtaleSiteFiberIso B X.obj X.property s) F U x)

/-- **Naturality of the abelian stalk comparison in the geometric point**: the port's
`sheafEquivCompSheafFiberIso_inv_naturality` for abelian sheaves. -/
theorem abSheafFiberIso_inv_naturality {s t : GeometricPoint X.obj} (a : GeometricPoint.Hom s t) :
    (sheafFiberIsoOfAdjOfFiberIso (geometricSitePoint B X t) (Scheme.pointSmallEtale t.hom)
          (SmallEtale.toEtaleSite B X.obj X.property) (toEtaleSiteFiberIso B X.obj X.property t)
          (SmallEtale.sheafEquiv B X.obj X.property AddCommGrpCat.{u + 1}).toAdjunction).inv ≫
        Functor.whiskerLeft (SmallEtale.sheafEquiv B X.obj X.property AddCommGrpCat.{u + 1}).functor
          (GrothendieckTopology.Point.Hom.sheafFiber (smallEtalePointHom X.obj a)) =
      Functor.whiskerLeft (sheafToPresheaf _ _)
          (geometricPointStalkMap B X.obj X.property a AddCommGrpCat.{u + 1}) ≫
        (sheafFiberIsoOfAdjOfFiberIso (geometricSitePoint B X s) (Scheme.pointSmallEtale s.hom)
          (SmallEtale.toEtaleSite B X.obj X.property) (toEtaleSiteFiberIso B X.obj X.property s)
          (SmallEtale.sheafEquiv B X.obj X.property AddCommGrpCat.{u + 1}).toAdjunction).inv := by
  ext F : 2
  refine (geometricSitePoint B X t).presheafFiber_hom_ext (fun U x => ?_)
  let L := (SmallEtale.sheafEquiv B X.obj X.property AddCommGrpCat.{u + 1}).functor
  have h2 := (Scheme.pointSmallEtale t.hom).toPresheafFiber_presheafFiberDesc
    (A := AddCommGrpCat.{u + 1}) (P := (L.obj F).obj)
    (fun V v => (Scheme.pointSmallEtale s.hom).toPresheafFiber V
      ((smallEtalePointHom X.obj a).hom.app V v) (L.obj F).obj) (by
        intro V W g v
        exact ((Scheme.pointSmallEtale s.hom).toPresheafFiber_w g _ _).trans (by congr 1))
    ((SmallEtale.toEtaleSite B X.obj X.property).obj U)
    ((toEtaleSiteFiberIso B X.obj X.property t).inv.app U x)
  have hl := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (GrothendieckTopology.Point.Hom.sheafFiber
        (smallEtalePointHom X.obj a)).app (L.obj F))
      (toPresheafFiber_abSheafEquivCompSheafFiberIso_inv B X t F U x)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))
  have hr := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (sheafFiberIsoOfAdjOfFiberIso (geometricSitePoint B X s)
        (Scheme.pointSmallEtale s.hom) (SmallEtale.toEtaleSite B X.obj X.property)
        (toEtaleSiteFiberIso B X.obj X.property s)
        (SmallEtale.sheafEquiv B X.obj X.property AddCommGrpCat.{u + 1}).toAdjunction).inv.app F)
      (colimit.ι_pre ((CategoryOfElements.π (geometricPointFiber B X.obj X.property s)).op ⋙
        F.obj) (neighborhoodFunctor B X.obj X.property a).op (op ⟨U, x⟩))).trans
    (toPresheafFiber_abSheafEquivCompSheafFiberIso_inv B X s F U _))
  refine hl.trans (Eq.trans ?_ hr.symm)
  congr 2

end Naturality

/-! ## `r1Stalk` on Mathlib's site, with the Frobenius -/

section R1Stalk

variable (p : ℕ) [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime] (h2 : (2 : ZMod p) ≠ 0) (hℓ : (ℓ : ZMod p) ≠ 0)

attribute [local instance] neZero_pow_succ

/-- The geometric point `ȳ = geometricPointAt U y` over a closed point `y` of `U_{𝔽_p}`. -/
abbrev ybar (y : closedPoints (UBase (ZMod p))) : GeometricPoint (UBase (ZMod p)) :=
  geometricPointAt (UBase (ZMod p)) y.1

/-- The geometric Frobenius `frobeniusPointHom U y : ȳ → ȳ`. -/
def frobA (y : closedPoints (UBase (ZMod p))) : GeometricPoint.Hom (ybar p y) (ybar p y) :=
  have := finite_residueField_U p y
  frobeniusPointHom (UBase (ZMod p)) y.1

/-- **`r1Stalk` is the stalk at `ȳ` of `R¹toU_*(ℤ/ℓⁿ⁺¹)` on Mathlib's small étale site**: the inverse of the
abelian stalk comparison `abStalkComparison` (`R1Rank.lean`), then the counit of the site equivalence and
`epsK`. -/
def r1StalkAddEquiv (y : closedPoints (UBase (ZMod p))) (n : ℕ) :
    r1Stalk p ℓ h2 hℓ y n ≃+
      (stalkAt (ybar p y)).obj ((R1 (ZMod p)).obj (constE (ZMod p) (ℓ ^ (n + 1)))) :=
  (((abStalkComparison (ZMod p) (ybar p y)).app
      ((SmallEtale.sheafEquiv (siteU (ZMod p)) (UObj (ZMod p)).1 (UObj (ZMod p)).2
        AddCommGrpCat.{1}).inverse.obj (Kab (ZMod p) ℓ n))).symm ≪≫
    (stalkAt (ybar p y)).mapIso
      ((SmallEtale.sheafEquiv (siteU (ZMod p)) (UObj (ZMod p)).1 (UObj (ZMod p)).2
        AddCommGrpCat.{1}).counitIso.app (Kab (ZMod p) ℓ n) ≪≫ epsK (ZMod p) ℓ n)).addCommGroupIsoToAddEquiv

/-- **`r1StalkAddEquiv` carries `r1StalkFrob` to the stalk action of `frobeniusPointHom U y`** on Mathlib's
site (`abSheafFiberIso_inv_naturality`). -/
theorem r1StalkAddEquiv_frob (y : closedPoints (UBase (ZMod p))) (n : ℕ) (v : r1Stalk p ℓ h2 hℓ y n) :
    r1StalkAddEquiv p ℓ h2 hℓ y n (r1StalkFrob p ℓ h2 hℓ y n v) =
      ((stalkEndo (ybar p y) (frobA p y)).app _).hom (r1StalkAddEquiv p ℓ h2 hℓ y n v) := by
  have := finite_residueField_U p y
  set M := (SmallEtale.sheafEquiv (siteU (ZMod p)) (UObj (ZMod p)).1 (UObj (ZMod p)).2
    AddCommGrpCat.{1}).inverse.obj (Kab (ZMod p) ℓ n)
  set I := abStalkComparison (ZMod p) (ybar p y)
  set g := (SmallEtale.sheafEquiv (siteU (ZMod p)) (UObj (ZMod p)).1 (UObj (ZMod p)).2
    AddCommGrpCat.{1}).counitIso.app (Kab (ZMod p) ℓ n) ≪≫ epsK (ZMod p) ℓ n
  have hnat := NatTrans.congr_app (abSheafFiberIso_inv_naturality (siteU (ZMod p)) (UObj (ZMod p))
    (frobA p y)) M
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hnat
  have h1 : (I.inv.app M).hom (r1StalkFrob p ℓ h2 hℓ y n v) =
      ((stalkEndo (ybar p y) (frobA p y)).app _).hom ((I.inv.app M).hom v) := by
    have := ConcreteCategory.congr_hom hnat v
    exact this.symm
  have h2' := ConcreteCategory.congr_hom ((stalkEndo (ybar p y) (frobA p y)).naturality g.hom)
    ((I.inv.app M).hom v)
  change ((stalkAt (ybar p y)).map g.hom).hom ((I.inv.app M).hom (r1StalkFrob p ℓ h2 hℓ y n v)) =
    ((stalkEndo (ybar p y) (frobA p y)).app _).hom (((stalkAt (ybar p y)).map g.hom).hom
      ((I.inv.app M).hom v))
  rw [h1]
  exact h2'.symm

end R1Stalk

/-! ## Restriction on `Hⁿ` of a constant sheaf -/

section ConstRestr

attribute [local instance] hasExt_sheaf_smallEtale_succ

variable (A : AddCommGrpCat.{u + 1})

/-- The constant sheaf on `A`. -/
abbrev constOn (X : Scheme.{u}) : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A

/-- **Restriction on `Hⁿ(-, A)` along `g : Y ⟶ X`**: restriction on étale cohomology, then
`g⁻¹ A_X ≅ A_Y`. -/
def constRestr {X Y : Scheme.{u}} (g : Y ⟶ X) (n : ℕ) :
    Sheaf.H.{u + 1} (constOn A X) n →+ Sheaf.H.{u + 1} (constOn A Y) n :=
  (Sheaf.H.map ((etaleAbelianInverseImageConstantIso.{u, 0} g).hom.app A) n).comp
    (etaleCohomologyRestrictionMap.{u, 0, u + 1} g (constOn A X) n)

/-- **Restriction on `Hⁿ(-, A)` composes**: `b^* ∘ a^* = (b ≫ a)^*` (the port's composition law
`etaleCohomologyRestrictionMap_comp` and constant-sheaf coherence `etaleAbelianInverseImageConstantIso_comp`). -/
theorem constRestr_comp {X Y Z : Scheme.{u}} (a : Y ⟶ X) (b : Z ⟶ Y) (n : ℕ)
    (x : Sheaf.H.{u + 1} (constOn A X) n) :
    constRestr A b n (constRestr A a n x) = constRestr A (b ≫ a) n x := by
  have hcomp := etaleCohomologyRestrictionMap_comp.{u, 0, u + 1} a b (b ≫ a) rfl (constOn A X) n x
  have hrr : etaleCohomologyRestrictionMap.{u, 0, u + 1} b _ n
      (etaleCohomologyRestrictionMap.{u, 0, u + 1} a (constOn A X) n x) =
      Sheaf.H.map ((etaleAbelianInverseImageCompIso'.{u, 0} b a (b ≫ a) rfl).hom.app (constOn A X)) n
        (etaleCohomologyRestrictionMap.{u, 0, u + 1} (b ≫ a) (constOn A X) n x) := by
    rw [← hcomp, ← Sheaf.H.map_comp_apply, Iso.inv_hom_id_app, Sheaf.H.map_id_apply]
  have hc := etaleAbelianInverseImageConstantIso_comp.{u, 0} a b (b ≫ a) rfl A
  simp only [Sheaf.H.map_apply] at hrr
  simp only [constRestr, AddMonoidHom.comp_apply, Sheaf.H.map_apply]
  rw [etaleCohomologyRestrictionMap_comp_mk₀.{u, 0, u + 1}]
  erw [hrr]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  congr 2
  rw [hc, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

section Frobenius

variable {k : Type u} [Field k] [Fintype k] (X : Over (Spec (.of k))) (K : Type u) [Field K] [Algebra k K]
  (p f : ℕ) [Fact p.Prime] [CharP k p] (hcard : Fintype.card k = p ^ f) (σ : K ≃ₐ[k] K)
  (hσ : ∀ x : K, σ x = x ^ p ^ f)

include hσ in
/-- **The arithmetic Frobenius undoes `π̄^*` on `Hⁿ(X_K, A)`**: `(id × Spec frob_k)^* ∘ (π_X × id)^* = id` on the
cohomology of the constant sheaf (the port's `etaleCohomologyEndo_comp`, Frobenius descent
`frobeniusRestrictionUnit`, and its constant-sheaf coherence `frobeniusRestrictionConstantCoherence`). -/
theorem constRestr_galois_comp_frob (n : ℕ) (x : Sheaf.H.{u + 1} (constOn A (fieldBaseChange X K)) n) :
    constRestr A (galoisBaseChange X K σ) n
        (constRestr A (geometricFrobeniusBaseChange X K p f hcard) n x) = x := by
  set ga := galoisBaseChange X K σ
  set gb := geometricFrobeniusBaseChange X K p f hcard
  have hY := isInCharacteristic_fieldBaseChange X K p
  have hn : f ≠ 0 := ne_zero_of_card_eq_pow hcard
  have hcomp : absoluteFrobeniusPow (fieldBaseChange X K) p hY f = ga ≫ gb :=
    (galoisBaseChange_comp_geometricFrobeniusBaseChange X K p f hcard σ hσ).symm
  set w := frobeniusRestrictionUnit.{u, 0} p hY hn ga gb hcomp
  have hzA := frobeniusRestrictionConstantCoherence.{u, 0} p hY hn ga gb hcomp A
  have hc : (etaleAbelianInverseImage.{u, 0} ga).map ((etaleAbelianInverseImageConstantIso.{u, 0} gb).hom.app A) ≫
      (etaleAbelianInverseImageConstantIso.{u, 0} ga).hom.app A = w.app (constOn A (fieldBaseChange X K)) := by
    calc _ = ((etaleAbelianInverseImage.{u, 0} ga).map
            ((etaleAbelianInverseImageConstantIso.{u, 0} gb).hom.app A) ≫
          (etaleAbelianInverseImageConstantIso.{u, 0} ga).hom.app A) ≫
          (((etaleAbelianInverseImageConstantIso.{u, 0} ga).app A).inv ≫
            (etaleAbelianInverseImage.{u, 0} ga).map
              ((etaleAbelianInverseImageConstantIso.{u, 0} gb).app A).inv ≫
            w.app (constOn A (fieldBaseChange X K))) := by rw [hzA, Category.comp_id]
      _ = _ := by
        simp only [Iso.app_inv, Category.assoc, Iso.hom_inv_id_app_assoc]
        rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have h := etaleCohomologyEndo_comp.{u, 0, u + 1} ga gb w (constOn A (fieldBaseChange X K))
    ((etaleAbelianInverseImageConstantIso.{u, 0} ga).hom.app A)
    ((etaleAbelianInverseImageConstantIso.{u, 0} gb).hom.app A)
    (frobeniusRestrictionConstantCoherence.{u, 0} p hY hn ga gb hcomp
      (AddCommGrpCat.of (ULift.{u + 1} ℤ))) hc n
  exact congrArg (fun φ => φ x) h

include hcard hσ in
/-- **The arithmetic Frobenius is onto on `Hⁿ(X_K, A)`.** -/
theorem surjective_constRestr_galois (n : ℕ) :
    Function.Surjective (constRestr A (galoisBaseChange X K σ) (X := fieldBaseChange X K) n) := fun x =>
  ⟨_, constRestr_galois_comp_frob A X K p f hcard σ hσ n x⟩

include hcard hσ in
/-- **Restriction along the identity is the identity on `Hⁿ(X_K, A)`** (`constRestr_comp` and the
surjectivity of the arithmetic Frobenius). -/
theorem constRestr_id_fieldBaseChange (n : ℕ) (x : Sheaf.H.{u + 1} (constOn A (fieldBaseChange X K)) n) :
    constRestr A (𝟙 (fieldBaseChange X K)) n x = x := by
  obtain ⟨z, rfl⟩ := surjective_constRestr_galois A X K p f hcard σ hσ n x
  rw [constRestr_comp, Category.id_comp]

include hσ in
/-- **The geometric Frobenius `σ⁻¹ ∈ Gal` acts on `Hⁿ(X_K, A)` as `π̄^*`**: `(id × Spec σ⁻¹)^* = (π_X × id)^*`
on the cohomology of the constant sheaf, `σ` the arithmetic Frobenius (the inverse statement of Tag 03SV). -/
theorem constRestr_galois_symm (n : ℕ) (x : Sheaf.H.{u + 1} (constOn A (fieldBaseChange X K)) n) :
    constRestr A (galoisBaseChange X K σ.symm) n x =
      constRestr A (geometricFrobeniusBaseChange X K p f hcard) n x := by
  have hinv : galoisBaseChange X K σ.symm ≫ galoisBaseChange X K σ = 𝟙 _ := by
    rw [← galoisBaseChange_mul]
    have : σ.symm * σ = 1 := inv_mul_cancel σ
    rw [this, galoisBaseChange_one]
  conv_lhs => rw [← constRestr_galois_comp_frob A X K p f hcard σ hσ n x]
  rw [constRestr_comp, hinv, constRestr_id_fieldBaseChange A X K p f hcard σ hσ]

end Frobenius

/-- **The action of `Φ` on `Hⁿ(Z, g⁻¹ A_X)` is restriction on `Hⁿ(Z, A)`**: through `g⁻¹ A_X ≅ A_Z`, `fibreEndo`
is `constRestr Φ` (`etaleAbelianInverseImageConstantIso_comp` for `Φ ≫ g = g`). -/
theorem fibreEndo_constOn {X Z : Scheme.{u}} (g : Z ⟶ X) (Φ : Z ⟶ Z) (hΦ : Φ ≫ g = g) (n : ℕ)
    (x : Sheaf.H.{u + 1} (fibreSheaf g (constOn A X)) n) :
    Sheaf.H.map ((etaleAbelianInverseImageConstantIso.{u, 0} g).hom.app A) n
        (fibreEndo g Φ hΦ (constOn A X) n x) =
      constRestr A Φ n (Sheaf.H.map ((etaleAbelianInverseImageConstantIso.{u, 0} g).hom.app A) n x) := by
  have hc := etaleAbelianInverseImageConstantIso_comp.{u, 0} g Φ g hΦ.symm A
  simp only [fibreEndo, etaleCohomologyEndo, constRestr, AddMonoidHom.comp_apply, Sheaf.H.map_apply]
  rw [etaleCohomologyRestrictionMap_comp_mk₀.{u, 0, u + 1}, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hc]
  rfl

end ConstRestr

/-! ## `Hⁿ(-, ℤ/N)` of abelian sheaves and `Ext^n(Λ, Λ)` of sheaves of `Λ`-modules, with restriction -/

section ModuleBridge

attribute [local instance] hasExt_sheaf_smallEtale_succ

variable (Λ : Type) [CommRing Λ]

/-- The coefficient group `Λ` (lifted) of the constant sheaf underlying `Λ_X`. -/
abbrev liftAb : AddCommGrpCat.{u + 1} :=
  (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj (ModuleCat.of Λ (ULift.{u + 1} Λ))

/-- `U Λ_X ≅ Λ_X` as abelian sheaves (the port's `constantSheafForget₂Iso`). -/
def nuIso (X : Scheme.{u}) :
    (etaleModuleUnderlyingAbelian X Λ).obj
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology) ≅
      constOn (liftAb.{u} Λ) X :=
  (Stacks.ModuleCatLift.constantSheafForget₂Iso.{u + 1} Λ X.smallEtaleTopology).app
    (ModuleCat.of Λ (ULift.{u + 1} Λ))

/-- `ℤ → Λ`, `n ↦ n · 1`, is onto when `Λ` is a quotient of `ℤ`; so is the induced map of constant sheaves. -/
theorem epi_constantSheaf_map_uliftIntToULiftHom (hΛ : Function.Surjective (Int.castRingHom Λ))
    (X : Scheme.{u}) :
    Epi ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).map (uliftIntToULiftHom Λ)) := by
  have : (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).IsLeftAdjoint :=
    ⟨_, ⟨constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} (etaleSiteTerminalIsTerminal X)⟩⟩
  have hu : Epi (uliftIntToULiftHom.{u} Λ) := by
    rw [AddCommGrpCat.epi_iff_surjective]
    rintro ⟨a⟩
    obtain ⟨m, rfl⟩ := hΛ a
    refine ⟨ULift.up m, ?_⟩
    show (m • (1 : ULift.{u + 1} Λ)) = ULift.up (Int.castRingHom Λ m)
    apply ULift.ext
    show m • (1 : Λ) = (m : Λ)
    rw [zsmul_eq_mul, mul_one]
  exact Functor.map_epi _ _

/-- **The constant-sheaf comparisons for modules and for abelian groups agree** on `U Λ ≅ Λ`: the port's
`etaleModuleUnderlyingAbelianConstantMap_comp_inverseImageConstantIso` (for `ℤ → U Λ`), with `ℤ → Λ` cancelled. -/
theorem nuIso_inv_comp_constantIso (hΛ : Function.Surjective (Int.castRingHom Λ)) {X Y : Scheme.{u}}
    (g : Y ⟶ X) :
    (nuIso Λ Y).inv ≫ (etaleModuleUnderlyingAbelian Y Λ).map
        ((etaleModuleInverseImageConstantIso.{u, 0} Λ g).inv.app (ModuleCat.of Λ (ULift.{u + 1} Λ))) =
      ((etaleAbelianInverseImageConstantIso.{u, 0} g).app (liftAb.{u} Λ)).inv ≫
        (etaleAbelianInverseImage.{u, 0} g).map (nuIso Λ X).inv ≫
        (etaleModuleUnderlyingAbelianInverseImageIso Λ g).hom.app
          (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology) := by
  have := epi_constantSheaf_map_uliftIntToULiftHom Λ hΛ Y
  rw [← cancel_epi ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).map (uliftIntToULiftHom Λ))]
  have hP := etaleModuleUnderlyingAbelianConstantMap_comp_inverseImageConstantIso Λ g
  have hnat := (etaleAbelianInverseImageConstantIso.{u, 0} g).inv.naturality (uliftIntToULiftHom Λ)
  simp only [Functor.comp_map] at hnat
  have hιX : etaleModuleUnderlyingAbelianConstantMap Λ X =
      (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).map (uliftIntToULiftHom Λ) ≫
        (nuIso Λ X).inv := rfl
  have hιY : etaleModuleUnderlyingAbelianConstantMap Λ Y =
      (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).map (uliftIntToULiftHom Λ) ≫
        (nuIso Λ Y).inv := rfl
  rw [hιX, hιY, Functor.map_comp] at hP
  rw [← Category.assoc, hP]
  simp only [Iso.app_inv, Category.assoc]
  rw [← reassoc_of% hnat]

/-- **`Ext^i_Λ(Λ_X, Λ_X) →+ Hⁱ(X, Λ)`**: the port's `extForgetSheafH` (bijective), then `U Λ ≅ Λ`. -/
def extToH (X : Scheme.{u}) (i : ℕ) :
    Ext.{u + 1} (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology)
        (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology) i ≃+
      Sheaf.H.{u + 1} (constOn (liftAb.{u} Λ) X) i :=
  (extForgetSheafHAddEquiv Λ X _ i).trans (sheafHAddEquivOfIso (nuIso Λ X) i)

/-- **Restriction on `Ext^i_Λ(Λ, Λ)` is restriction on `Hⁱ(-, Λ)`**: `extToH` carries `constantExtRestriction g`
to `constRestr g` (the port's `extForgetSheafH_etaleModuleExtRestriction` and `nuIso_inv_comp_constantIso`). -/
theorem extToH_constantExtRestriction (hΛ : Function.Surjective (Int.castRingHom Λ)) {X Y : Scheme.{u}}
    (g : Y ⟶ X) (i : ℕ)
    (a : Ext.{u + 1} (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology)
      (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology) i) :
    extToH Λ Y i (constantExtRestriction Λ g i a) = constRestr (liftAb.{u} Λ) g i (extToH Λ X i a) := by
  set c := etaleAbelianInverseImageConstantIso.{u, 0} g
  set E := etaleModuleInverseImageConstantIso.{u, 0} Λ g
  set uii := etaleModuleUnderlyingAbelianInverseImageIso Λ g
  have h := nuIso_inv_comp_constantIso Λ hΛ g
  have key : uii.hom.app (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology) ≫
      (etaleModuleUnderlyingAbelian Y Λ).map (E.hom.app (ModuleCat.of Λ (ULift.{u + 1} Λ))) ≫
        (nuIso Λ Y).hom =
      (etaleAbelianInverseImage.{u, 0} g).map (nuIso Λ X).hom ≫ c.hom.app (liftAb.{u} Λ) := by
    rw [← cancel_epi (c.inv.app (liftAb.{u} Λ) ≫ (etaleAbelianInverseImage.{u, 0} g).map (nuIso Λ X).inv)]
    calc _ = (((c.app (liftAb.{u} Λ)).inv ≫ (etaleAbelianInverseImage.{u, 0} g).map (nuIso Λ X).inv ≫
          uii.hom.app (Stacks.Cohomology.GlobalSections.constantModuleSheaf Λ X.smallEtaleTopology)) ≫
          (etaleModuleUnderlyingAbelian Y Λ).map (E.hom.app (ModuleCat.of Λ (ULift.{u + 1} Λ))) ≫
            (nuIso Λ Y).hom) := by simp only [Iso.app_inv, Category.assoc]
      _ = ((nuIso Λ Y).inv ≫ (etaleModuleUnderlyingAbelian Y Λ).map
            (E.inv.app (ModuleCat.of Λ (ULift.{u + 1} Λ)))) ≫
          (etaleModuleUnderlyingAbelian Y Λ).map (E.hom.app (ModuleCat.of Λ (ULift.{u + 1} Λ))) ≫
            (nuIso Λ Y).hom := by rw [h]
      _ = 𝟙 _ := by
        rw [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
          Category.id_comp, Iso.inv_hom_id]
      _ = _ := by
        rw [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Iso.inv_hom_id_app]
  simp only [extToH, AddEquiv.trans_apply]
  change Sheaf.H.map (nuIso Λ Y).hom i (extForgetSheafH Λ Y _ i (constantExtRestriction Λ g i a)) =
    constRestr (liftAb.{u} Λ) g i (Sheaf.H.map (nuIso Λ X).hom i (extForgetSheafH Λ X _ i a))
  rw [constantExtRestriction_eq, extForgetSheafH_comp_mk₀, extForgetSheafH_etaleModuleExtRestriction]
  simp only [constRestr, AddMonoidHom.comp_apply, Sheaf.H.map_apply]
  rw [etaleCohomologyRestrictionMap_comp_mk₀.{u, 0, u + 1}, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  congr 2

end ModuleBridge

/-! ## `StalkLevelExt` from the degree-zero comparison -/

section Assembly

attribute [local instance] hasExt_sheaf_smallEtale_succ residueAlgebra neZero_pow_succ

variable (p : ℕ) [Fact p.Prime]

/-- The fibre `W = E_y ×_{κ(y)} Spec κ(y)^alg` on which `π̄ = fibreBarFrob` acts. -/
abbrev fibreW (y : closedPoints (UBase (ZMod p))) : Scheme := fieldBaseChange (fibreE p y) (resBar p y)

/-- `W ⟶ E_y ⟶ E`. -/
def gW (y : closedPoints (UBase (ZMod p))) : fibreW p y ⟶ E (ZMod p) :=
  pullback.fst (fibreE p y).hom (specAlgebraMap _ (resBar p y)) ≫
    pullback.fst (toU (ZMod p)) (Spec.map (CommRingCat.ofHom (evalAlgHom p y).toRingHom))

/-- `id × Spec(σ_geom)` on `W`, `σ_geom = residueGeometricFrobenius U y` the geometric Frobenius of `κ(y)^alg`:
the map of `W` attached to the endomorphism `frobeniusPointHom U y` of `ȳ`. -/
def psiW (y : closedPoints (UBase (ZMod p))) : fibreW p y ⟶ fibreW p y :=
  have := finite_residueField_U p y
  galoisBaseChange (fibreE p y) (resBar p y) (residueGeometricFrobenius (UBase (ZMod p)) y.1)

theorem psiW_comp_gW (y : closedPoints (UBase (ZMod p))) : psiW p y ≫ gW p y = gW p y := by
  have := finite_residueField_U p y
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun z => z ≫
    pullback.fst (toU (ZMod p)) (Spec.map (CommRingCat.ofHom (evalAlgHom p y).toRingHom)))
    (galoisBaseChange_comp_fst _ _ _))

/-- **The degree-zero input for `τ`'s universal curve** (named): at every closed point `y`, a degree-zero
comparison `(toU_* G)_ȳ → H⁰(W, G|_W)`, natural, bijective, carrying `frobeniusPointHom U y` to `id × Spec(σ_geom)`.
`W` is `E_y ×_{κ(y)} Spec κ(y)^alg = E ×_U Spec κ(y)^alg`, the geometric fibre at `ȳ`; the statement is Tag 0A3T
with Tag 03ST in degree zero. -/
def DegreeZeroFrobenius : Prop :=
  ∀ y : closedPoints (UBase (ZMod p)),
    Nonempty (DegreeZeroComparison (toU (ZMod p)) (ybar p y) (frobA p y) (gW p y) (psiW p y) (psiW_comp_gW p y))

variable (ℓ : ℕ) [Fact ℓ.Prime] (h2 : (2 : ZMod p) ≠ 0) (hℓ : (ℓ : ZMod p) ≠ 0)

include h2 hℓ in
/-- **`#(R¹toU_*(ℤ/ℓⁿ⁺¹))_ȳ = ℓ^{2(n+1)}`** on Mathlib's site (`r1StalkAddEquiv`, `frobStalkIso`,
`natCard_monodromyModule_eq`; the port's proper base change, not the comparison built here). -/
theorem natCard_stalk_r1 (y : closedPoints (UBase (ZMod p))) (n : ℕ) :
    Nat.card ((stalkAt (ybar p y)).obj ((R1 (ZMod p)).obj (constE (ZMod p) (ℓ ^ (n + 1))))) =
      (ℓ ^ (n + 1)) ^ 2 := by
  rw [← Nat.card_congr (r1StalkAddEquiv p ℓ h2 hℓ y n).toEquiv,
    ← Nat.card_congr (frobStalkIso p ℓ h2 hℓ (ybar p y) y n).toEquiv,
    natCard_monodromyModule_eq (ZMod p) h2 ℓ hℓ (ybar p y) n]

include h2 in
/-- **`#H¹(W, ℤ/N) = N²`** for `W = E_y ×_{κ(y)} Spec κ(y)^alg`, `N` prime to `p`: Kummer and the Jacobian
(`nonempty_H1_addEquiv_of_isCurve`), genus one (`genus_fibre`, the port's `genus_baseChange`). -/
theorem natCard_H1_fibreW (hℓp : ℓ ≠ p) (y : closedPoints (UBase (ZMod p))) (n : ℕ) :
    Nat.card (Sheaf.H.{1} (fibreSheaf (gW p y) (constE (ZMod p) (ℓ ^ (n + 1)))) 1) = (ℓ ^ (n + 1)) ^ 2 := by
  have := finite_residueField_U p y
  have : GeometricallyIrreducible (fibreE p y).hom := univFibreGeomIrred (ZMod p) _ (evalAlgHom p y)
  have := smooth_fibre (ZMod p) (univSmooth_of_two_ne_zero (ZMod p) h2) _ (evalAlgHom p y)
  obtain ⟨hC, hS, hP⟩ := isCurve_fieldBaseChange (fibreE p y)
  have : IsProjectiveVariety (resBar p y) (pullback.snd (fibreE p y).hom (specAlgebraMap _ (resBar p y))) :=
    { isProjective := isProjectiveMorphism_of_isProper_of_isCurve _ _ }
  have hN : IsUnit (((ℓ ^ (n + 1) : ℕ)) : resBar p y) := by
    rw [Nat.cast_pow]
    refine IsUnit.pow _ (isUnit_iff_ne_zero.2 ?_)
    rw [← map_natCast (algebraMap ((UBase (ZMod p)).residueField y.1) (resBar p y))]
    exact (map_ne_zero _).mpr (ell_ne_zero_residue p ℓ hℓp y)
  obtain ⟨e⟩ := nonempty_H1_addEquiv_of_isCurve
    (pullback.snd (fibreE p y).hom (specAlgebraMap _ (resBar p y))) (ℓ ^ (n + 1)) hN
  have hg : genus (pullback.snd (fibreE p y).hom (specAlgebraMap _ (resBar p y))) = 1 :=
    (genus_baseChange _ (resBar p y) _ _ (fibreE p y).hom (IsPullback.of_hasPullback _ _)).trans
      (genus_fibre (ZMod p) _ _)
  rw [hg] at e
  have e2 : Sheaf.H.{1} (fibreSheaf (gW p y) (constE (ZMod p) (ℓ ^ (n + 1)))) 1 ≃+
      Sheaf.H.{1} ((constantSheaf (pullback (fibreE p y).hom
        (specAlgebraMap _ (resBar p y))).smallEtaleTopology AddCommGrpCat.{1}).obj
          (AddCommGrpCat.of (ULift.{1} (ZMod (ℓ ^ (n + 1)))))) 1 :=
    sheafHAddEquivOfIso ((etaleAbelianInverseImageConstantIso.{0, 0} (gW p y)).app
      (AddCommGrpCat.of (ULift.{1} (ZMod (ℓ ^ (n + 1)))))) 1
  rw [Nat.card_congr e2.toEquiv, Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `id × Spec(σ_geom)` acts on `Hⁿ(W, A)` as `π̄ = fibreBarFrob` (`constRestr_galois_symm` with the arithmetic
Frobenius `σ_geom⁻¹ : x ↦ x^{#κ(y)}`). -/
theorem constRestr_psiW (A : AddCommGrpCat.{1}) (y : closedPoints (UBase (ZMod p))) (n : ℕ)
    (x : Sheaf.H.{1} (constOn A (fibreW p y)) n) :
    constRestr A (psiW p y) n x = constRestr A (fibreBarFrob p y) n x := by
  have := finite_residueField_U p y
  let := fintypeResidue p y
  have := charP_residue p y
  have hσ : ∀ z : resBar p y, (residueGeometricFrobenius (UBase (ZMod p)) y.1).symm z =
      z ^ p ^ residueExp p y := fun z => by
    rw [residueGeometricFrobenius_symm_apply, ← card_residue_eq p y, Nat.card_eq_fintype_card]
  have h := constRestr_galois_symm A (fibreE p y) (resBar p y) p (residueExp p y) (card_residue_eq p y)
    (residueGeometricFrobenius (UBase (ZMod p)) y.1).symm hσ n x
  rw [AlgEquiv.symm_symm] at h
  exact h

/-- **`StalkLevelExt` from the degree-zero comparison**: given `DegreeZeroFrobenius p`, at every closed point `y`
and level `n` the stalk of `R¹toU_*(ℤ/ℓⁿ⁺¹)` at `ȳ` is additively `Ext¹(ℤ/ℓⁿ⁺¹, ℤ/ℓⁿ⁺¹)` on `W`, carrying
`r1StalkFrob` to `π̄^*`. The chain: `r1StalkAddEquiv` (Tag 04FN on both sites), the degree-one comparison
`exists_stalk_r1_addEquiv` (dimension shifting from degree zero; both sides of order `ℓ^{2(n+1)}`),
`g⁻¹(ℤ/N) ≅ ℤ/N` (`fibreEndo_constOn`), `(id × Spec σ_geom)^* = π̄^*` (`constRestr_psiW`, Tag 03SV), and
`Hⁱ ≅ Ext^i` with restriction (`extToH_constantExtRestriction`). -/
theorem stalkLevelExt_of_degreeZeroFrobenius (hℓp : ℓ ≠ p) (H : DegreeZeroFrobenius p) :
    StalkLevelExt p ℓ h2 hℓ := by
  intro y n
  obtain ⟨c0⟩ := H y
  set N := ℓ ^ (n + 1) with hNdef
  have hcardS := natCard_stalk_r1 p ℓ h2 hℓ y n
  have hcardH := natCard_H1_fibreW p ℓ h2 hℓp y n
  have : Finite (Sheaf.H.{1} (fibreSheaf (gW p y) (constE (ZMod p) N)) 1) :=
    Nat.finite_of_card_ne_zero (by rw [hcardH]; exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero))
  obtain ⟨e1, he1⟩ := exists_stalk_r1_addEquiv (toU (ZMod p)) (ybar p y) (frobA p y) (gW p y) (psiW p y)
    (psiW_comp_gW p y) c0 (constE (ZMod p) N) (hcardS.trans hcardH.symm)
  have hΛ : Function.Surjective (Int.castRingHom (ZMod N)) := ZMod.intCast_surjective
  let e0 := r1StalkAddEquiv p ℓ h2 hℓ y n
  let e2 := sheafHAddEquivOfIso ((etaleAbelianInverseImageConstantIso.{0, 0} (gW p y)).app
    (liftAb.{0} (ZMod N))) 1
  let e3 := (extToH (ZMod N) (fibreW p y) 1).symm
  refine ⟨e0.trans (e1.trans (e2.trans e3)), fun v => ?_⟩
  simp only [AddEquiv.trans_apply]
  rw [r1StalkAddEquiv_frob, he1]
  have h4 : Sheaf.H.map ((etaleAbelianInverseImageConstantIso.{0, 0} (gW p y)).app (liftAb.{0} (ZMod N))).hom 1
      (fibreEndo (gW p y) (psiW p y) (psiW_comp_gW p y) (constE (ZMod p) N) 1 (e1 (e0 v))) =
      constRestr (liftAb.{0} (ZMod N)) (psiW p y) 1
        (Sheaf.H.map ((etaleAbelianInverseImageConstantIso.{0, 0} (gW p y)).app (liftAb.{0} (ZMod N))).hom 1
          (e1 (e0 v))) :=
    fibreEndo_constOn (liftAb.{0} (ZMod N)) (gW p y) (psiW p y) (psiW_comp_gW p y) 1 (e1 (e0 v))
  change e3 (Sheaf.H.map _ 1 (fibreEndo (gW p y) (psiW p y) (psiW_comp_gW p y) _ 1 (e1 (e0 v)))) =
    constantExtRestriction (ZMod N) (fibreBarFrob p y) 1 (e3 (Sheaf.H.map _ 1 (e1 (e0 v))))
  rw [h4, constRestr_psiW]
  apply (extToH (ZMod N) (fibreW p y) 1).injective
  rw [extToH_constantExtRestriction (ZMod N) hΛ (fibreBarFrob p y) 1]
  simp only [e3, AddEquiv.apply_symm_apply]

end Assembly

end RH.WeilFamily
