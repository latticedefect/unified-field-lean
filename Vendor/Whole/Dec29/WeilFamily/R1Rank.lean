import Vendor.Whole.Dec29.WeilFamily.R1Fibre
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.DerivedFunctorAdditive
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.StalkComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationStalk
import StacksFrontier.CategoryTheory.Sites.Point.UniverseChangeFiber

/-!
# `R¹` of `τ`'s universal curve is free of rank `2g`, compatibly in `n`; rank two from the genus

Tom, 2026-12-29: "build the universal curve for tau too".

`Monodromy.lean` reads `R¹toU_*(ℤ/ℓⁿ⁺¹)` as finite `π₁(U, x̄)`-modules `Mₙ = monodromyModule k h2 ℓ hℓ n 1 x` and asks for
`R1FreeRankTwo`: equivariant transitions and coordinates `Mₙ ≃ (ℤ/ℓⁿ⁺¹)²` carrying them to reduction. Here:

* **The two maps.** `Tsh`, `Ish`: `R¹` of the reduction `ℤ/ℓⁿ⁺² → ℤ/ℓⁿ⁺¹` and of `ℓ : ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ⁺²` on the constant
  sheaves of `E`; `Tsh_Ish`: their composite is `ℓ` (the constant sheaf functor and `R¹` are additive; the port's
  `Functor.additive_rightDerived`).
* **On the monodromy modules.** `monoAb`: the bounded-site abelian sheaf read off the chain defining `monodromyModule`;
  `psi`: the group underlying `Mₙ` is the abelian 0DV5 (2) module of `monoAb` (the counit of the port's
  `finiteTypeContinuousModuleScalarActionEquivalence`, an identity on data). `towerT`, `towerI`: the two maps through
  the additive 0DV5 (2) equivalence; **`towerT_equivariant`**, **`towerI_towerT`** (`ιₙ ∘ Tₙ = ℓ`).
* **The levels.** `abStalkComparison` (the port's `sheafFiberIsoOfAdjOfFiberIso` for abelian sheaves), `monoStalkIso`,
  **`monoH1AddEquiv`**: `Mₙ ≃+ H¹(E_x̄, ℤ/ℓⁿ⁺¹)`, through the port's canonical stalk identification
  `finiteLocallyConstantAbelianStalkIso` and proper base change `stalkIsoFibreCohomology`;
  **`nonempty_monodromyModule_addEquiv`**: `Mₙ ≃+ (ℤ/ℓⁿ⁺¹)^{2g}` (`R1Fibre.lean`: Kummer and the Jacobian);
  **`natCard_monodromyModule`**: `#Mₙ = ℓ^{2g(n+1)}`, no hypothesis.
* **Rank two.** `GeomFibreGenusOne`: `genus (E_x̄ → Spec Ω) = 1` (named input); **`r1FreeRankTwo_of_genusOne`**
  (`levelTrivialization_of_tower`, `R1Tower.lean`); **`r1FreeRankTwo_iff_genusOne`**: the named input is equivalent to
  `R1FreeRankTwo`; **`exists_monodromy_rep_of_genusOne`**: `ρ : π₁(U, x̄) → GL₂(ℚ_ℓ)` with the trivialization
  constructed.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
  Stacks.GroupCohomology

universe u

set_option synthInstance.maxHeartbeats 400000

namespace RH.WeilFamily

attribute [local instance] moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

/-! ## The coefficient maps `ℤ/ℓⁿ⁺² → ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ⁺²` -/

section Coefficients

variable (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)

/-- Multiplication by `ℓ`, `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ⁺²`, `a ↦ ℓ a`. -/
def mulEll : ZMod (ℓ ^ (n + 1)) →+ ZMod (ℓ ^ (n + 1 + 1)) :=
  ZMod.lift (ℓ ^ (n + 1)) ⟨ℓ • Int.castAddHom (ZMod (ℓ ^ (n + 1 + 1))), by
    show ℓ • (((ℓ ^ (n + 1) : ℕ) : ℤ) : ZMod (ℓ ^ (n + 1 + 1))) = 0
    rw [Int.cast_natCast, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]⟩

omit [Fact ℓ.Prime] in
/-- **Reduction followed by multiplication by `ℓ` is multiplication by `ℓ`** on `ℤ/ℓⁿ⁺²`. -/
theorem mulEll_levelCast (a : ZMod (ℓ ^ (n + 1 + 1))) : mulEll ℓ n (levelCast ℓ n a) = ℓ • a := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast, mulEll, ZMod.lift_coe]
  rfl

/-- The reduction on `ULift` coefficients, a morphism of abelian groups. -/
def redAb : AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (n + 1 + 1)))) ⟶
    AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (n + 1)))) :=
  AddCommGrpCat.ofHom ((AddEquiv.ulift.symm.toAddMonoidHom.comp (levelCast ℓ n).toAddMonoidHom).comp
    AddEquiv.ulift.toAddMonoidHom)

/-- Multiplication by `ℓ` on `ULift` coefficients. -/
def mulAb : AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (n + 1)))) ⟶
    AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (n + 1 + 1)))) :=
  AddCommGrpCat.ofHom ((AddEquiv.ulift.symm.toAddMonoidHom.comp (mulEll ℓ n)).comp AddEquiv.ulift.toAddMonoidHom)

theorem redAb_mulAb : redAb.{u} ℓ n ≫ mulAb.{u} ℓ n = ℓ • 𝟙 _ := by
  ext ⟨a⟩
  rw [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id]
  show mulEll ℓ n (levelCast ℓ n a) = (ℓ • (ULift.up a : ULift.{u + 1} (ZMod (ℓ ^ (n + 1 + 1))))).down
  rw [mulEll_levelCast]
  rfl

end Coefficients

/-! ## The tower of abelian sheaves `R¹toU_*(ℤ/ℓⁿ⁺¹)` and its two maps -/

section Sheaves

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The constant sheaf `ℤ/m` on `E_ét`. -/
abbrev constE (m : ℕ) : Sheaf (E k).smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (constantSheaf (E k).smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} (ZMod m)))

/-- `R¹ toU_*` on abelian sheaves. -/
abbrev R1 : Sheaf (E k).smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
    Sheaf (UBase k).smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (etaleAbelianDirectImage.{u, 0} (toU k)).rightDerived 1

/-- `R¹` of the reduction `ℤ/ℓⁿ⁺² → ℤ/ℓⁿ⁺¹`. -/
def Tsh (n : ℕ) : (R1 k).obj (constE k (ℓ ^ (n + 1 + 1))) ⟶ (R1 k).obj (constE k (ℓ ^ (n + 1))) :=
  (R1 k).map ((constantSheaf _ _).map (redAb ℓ n))

/-- `R¹` of multiplication by `ℓ`, `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ⁺²`. -/
def Ish (n : ℕ) : (R1 k).obj (constE k (ℓ ^ (n + 1))) ⟶ (R1 k).obj (constE k (ℓ ^ (n + 1 + 1))) :=
  (R1 k).map ((constantSheaf _ _).map (mulAb ℓ n))

/-- **`ι ∘ T = ℓ` on `R¹toU_*(ℤ/ℓⁿ⁺²)`**: the constant sheaf functor and `R¹` are additive. -/
theorem Tsh_Ish (n : ℕ) : Tsh k ℓ n ≫ Ish k ℓ n = ℓ • 𝟙 _ := by
  rw [Tsh, Ish, ← Functor.map_comp, ← Functor.map_comp, redAb_mulAb, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, Functor.map_nsmul, CategoryTheory.Functor.map_id]

end Sheaves

/-- A morphism between the finite `G`-modules underlying two finite `Λ`-modules with continuous `G`-action commutes
with the actions. -/
theorem forgetAbelian_hom_equivariant {Λ Λ' : Type} [Ring Λ] [Finite Λ] [Ring Λ'] [Finite Λ'] {G : Type (u + 1)}
    [Group G] [TopologicalSpace G] {M : FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ G}
    {M' : FiniteTypeContinuousModule.{0, u + 1, u + 1} Λ' G}
    (f : (finiteTypeContinuousModuleForgetAbelian Λ G).obj M ⟶ (finiteTypeContinuousModuleForgetAbelian Λ' G).obj M')
    (g : G) (y : M.obj.obj.obj.V) :
    f.hom.hom.hom.hom.hom ((M.obj.obj.obj.ρ g).hom y) = (M'.obj.obj.obj.ρ g).hom (f.hom.hom.hom.hom.hom y) :=
  ConcreteCategory.congr_hom (f.hom.hom.hom.comm g) y

/-! ## The tower maps on the monodromy modules -/

section Monodromy

variable (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  (x : GeometricPoint (UBase k))

attribute [local instance] neZero_pow_succ

/-- The topology of the bounded small étale site of `U`. -/
abbrev JU : GrothendieckTopology (SmallEtale (siteU k) (UObj k).1 (UObj k).2) :=
  SmallEtale.topology (siteU k) (UObj k).1 (UObj k).2

/-- The finite locally constant abelian sheaf on the bounded site whose `π₁`-module is the group underlying
`monodromyModule k h2 ℓ hℓ n 1 x`: the abelian sheaf underlying `R¹toU_*(ℤ/ℓⁿ⁺¹)` transported to the bounded site,
read off the chain defining `monodromyModule`. -/
def monoAb (n : ℕ) : (isFiniteLocallyConstantAbelianSheaf.{u, u + 1, u + 1} (JU k)).FullSubcategory :=
  ((finiteLocallyConstantModuleSheafScalarActionEquivalence (JU k) (ZMod (ℓ ^ (n + 1)))).functor.obj
    ((finiteTypeLocallyConstantModuleSheafBridge (siteU k) (UObj k) (ZMod (ℓ ^ (n + 1)))).inverse.obj
      ((SmallEtale.finiteTypeLocallyConstantSheafEquiv (siteU k) (UObj k) (ZMod (ℓ ^ (n + 1)))).inverse.obj
        ⟨rightDerivedConstantUnit (toU k) 1 (ZMod (ℓ ^ (n + 1))),
          isFiniteTypeLocallyConstant_R_toU k h2 ℓ hℓ n 1⟩))).obj.obj (SingleObj.star _)

/-- The abelian sheaf underlying `R¹toU_*(ℤ/ℓⁿ⁺¹)` as a sheaf of modules, on Mathlib's site. -/
abbrev Kab (n : ℕ) : Sheaf (UBase k).smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (etaleModuleForgetAb (ZMod (ℓ ^ (n + 1))) (UBase k)).obj (rightDerivedConstantUnit (toU k) 1 (ZMod (ℓ ^ (n + 1))))

/-- Its identification with `R¹` of the constant sheaf (the port's `rightDerivedConstantUnitForgetIso`). -/
abbrev epsK (n : ℕ) : Kab k ℓ n ≅ (R1 k).obj (constE k (ℓ ^ (n + 1))) :=
  rightDerivedConstantUnitForgetIso (toU k) 1 (ZMod (ℓ ^ (n + 1)))

/-- A map of the underlying abelian sheaves, transported to the bounded site. -/
def monoAbMap {m n : ℕ} (f : Kab k ℓ m ⟶ Kab k ℓ n) : monoAb k h2 ℓ hℓ m ⟶ monoAb k h2 ℓ hℓ n :=
  ObjectProperty.homMk ((SmallEtale.sheafEquiv (siteU k) (UObj k).1 (UObj k).2 AddCommGrpCat.{u + 1}).inverse.map f)

theorem monoAbMap_comp {m n p : ℕ} (f : Kab k ℓ m ⟶ Kab k ℓ n) (g : Kab k ℓ n ⟶ Kab k ℓ p) :
    monoAbMap k h2 ℓ hℓ (f ≫ g) = monoAbMap k h2 ℓ hℓ f ≫ monoAbMap k h2 ℓ hℓ g := by
  apply ObjectProperty.hom_ext
  exact (SmallEtale.sheafEquiv (siteU k) (UObj k).1 (UObj k).2 AddCommGrpCat.{u + 1}).inverse.map_comp f g

theorem monoAbMap_nsmul {n : ℕ} (c : ℕ) :
    monoAbMap k h2 ℓ hℓ (c • 𝟙 (Kab k ℓ n)) = c • 𝟙 (monoAb k h2 ℓ hℓ n) := by
  have : (SmallEtale.sheafEquiv (siteU k) (UObj k).1 (UObj k).2 AddCommGrpCat.{u + 1}).inverse.Additive :=
    ⟨rfl⟩
  apply ObjectProperty.hom_ext
  exact ((SmallEtale.sheafEquiv (siteU k) (UObj k).1 (UObj k).2 AddCommGrpCat.{u + 1}).inverse.map_nsmul).trans
    (congrArg (c • ·) ((SmallEtale.sheafEquiv (siteU k) (UObj k).1 (UObj k).2 AddCommGrpCat.{u + 1}).inverse.map_id _))

/-- The abelian 0DV5 (2) equivalence through which `monodromyModule` is built. -/
abbrev e2 := finiteLocallyConstantAbelianSheafEquivalence (siteU k) (UObj k) x

instance additive_e2 : (e2 k x).functor.Additive :=
  additive_finiteLocallyConstantAbelianSheafEquivalence (siteU k) (UObj k) x

/-- The finite `π₁`-module (abelian group with continuous action) underlying `monodromyModule k h2 ℓ hℓ n 1 x`. -/
abbrev monoGrp (n : ℕ) : (ContinuousGAddCommGrp.isFinite.{u + 1, u + 1} (EtaleFundamentalGroup (UBase k) x)).FullSubcategory :=
  (finiteTypeContinuousModuleForgetAbelian (ZMod (ℓ ^ (n + 1))) (EtaleFundamentalGroup (UBase k) x)).obj
    (monodromyModule k h2 ℓ hℓ n 1 x)

/-- **The group underlying the monodromy module is the 0DV5 (2) module of the abelian sheaf `monoAb`**: the counit of
the port's `finiteTypeContinuousModuleScalarActionEquivalence` (an identity on underlying data), evaluated at the
unique object of `SingleObj (ℤ/ℓⁿ⁺¹)`. -/
def psi (n : ℕ) : monoGrp k h2 ℓ hℓ x n ≅ (e2 k x).functor.obj (monoAb k h2 ℓ hℓ n) :=
  (AdditiveFunctor.forget _ _ ⋙ (CategoryTheory.evaluation _ _).obj (SingleObj.star (ZMod (ℓ ^ (n + 1))))).mapIso
    ((finiteTypeContinuousModuleScalarActionEquivalence (ZMod (ℓ ^ (n + 1)))
      (EtaleFundamentalGroup (UBase k) x)).counitIso.app
      ((scalarActionCongrRight (ZMod (ℓ ^ (n + 1))) (e2 k x)).functor.obj
        ((finiteLocallyConstantModuleSheafScalarActionEquivalence (JU k) (ZMod (ℓ ^ (n + 1)))).functor.obj
          ((finiteTypeLocallyConstantModuleSheafBridge (siteU k) (UObj k) (ZMod (ℓ ^ (n + 1)))).inverse.obj
            ((SmallEtale.finiteTypeLocallyConstantSheafEquiv (siteU k) (UObj k) (ZMod (ℓ ^ (n + 1)))).inverse.obj
              ⟨rightDerivedConstantUnit (toU k) 1 (ZMod (ℓ ^ (n + 1))),
                isFiniteTypeLocallyConstant_R_toU k h2 ℓ hℓ n 1⟩)))))

/-- The sheaf map `R¹(ℤ/ℓⁿ⁺² → ℤ/ℓⁿ⁺¹)` on the underlying abelian sheaves. -/
abbrev gT (n : ℕ) : Kab k ℓ (n + 1) ⟶ Kab k ℓ n := (epsK k ℓ (n + 1)).hom ≫ Tsh k ℓ n ≫ (epsK k ℓ n).inv

/-- The sheaf map `R¹(ℓ : ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ⁺²)` on the underlying abelian sheaves. -/
abbrev gI (n : ℕ) : Kab k ℓ n ⟶ Kab k ℓ (n + 1) := (epsK k ℓ n).hom ≫ Ish k ℓ n ≫ (epsK k ℓ (n + 1)).inv

/-- The transition as a morphism of finite `π₁(U, x̄)`-modules. -/
def towerTHom (n : ℕ) : monoGrp k h2 ℓ hℓ x (n + 1) ⟶ monoGrp k h2 ℓ hℓ x n :=
  (psi k h2 ℓ hℓ x (n + 1)).hom ≫ (e2 k x).functor.map (monoAbMap k h2 ℓ hℓ (gT k ℓ n)) ≫ (psi k h2 ℓ hℓ x n).inv

/-- Multiplication by `ℓ` as a morphism of finite `π₁(U, x̄)`-modules. -/
def towerIHom (n : ℕ) : monoGrp k h2 ℓ hℓ x n ⟶ monoGrp k h2 ℓ hℓ x (n + 1) :=
  (psi k h2 ℓ hℓ x n).hom ≫ (e2 k x).functor.map (monoAbMap k h2 ℓ hℓ (gI k ℓ n)) ≫ (psi k h2 ℓ hℓ x (n + 1)).inv

theorem towerTHom_towerIHom (n : ℕ) : towerTHom k h2 ℓ hℓ x n ≫ towerIHom k h2 ℓ hℓ x n = ℓ • 𝟙 _ := by
  have hg : gT k ℓ n ≫ gI k ℓ n = ℓ • 𝟙 _ := by
    simp only [gT, gI, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (Tsh k ℓ n), Tsh_Ish, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, Iso.hom_inv_id]
  simp only [towerTHom, towerIHom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, ← monoAbMap_comp, hg, monoAbMap_nsmul, Functor.map_nsmul,
    CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul,
    Iso.hom_inv_id]

/-- **The transition `Tₙ : Mₙ₊₁ → Mₙ`** on the groups underlying the monodromy modules: `R¹` of the reduction, through
the abelian 0DV5 equivalence. -/
def towerT (n : ℕ) :
    (monodromyModule k h2 ℓ hℓ (n + 1) 1 x).obj.obj.obj.V →+ (monodromyModule k h2 ℓ hℓ n 1 x).obj.obj.obj.V :=
  (towerTHom k h2 ℓ hℓ x n).hom.hom.hom.hom.hom

/-- **The map `ιₙ : Mₙ → Mₙ₊₁`**: `R¹` of multiplication by `ℓ`. -/
def towerI (n : ℕ) :
    (monodromyModule k h2 ℓ hℓ n 1 x).obj.obj.obj.V →+ (monodromyModule k h2 ℓ hℓ (n + 1) 1 x).obj.obj.obj.V :=
  (towerIHom k h2 ℓ hℓ x n).hom.hom.hom.hom.hom

/-- **The transitions are equivariant**: they are morphisms of `π₁(U, x̄)`-modules. -/
theorem towerT_equivariant (n : ℕ) (g : EtaleFundamentalGroup (UBase k) x)
    (y : (monodromyModule k h2 ℓ hℓ (n + 1) 1 x).obj.obj.obj.V) :
    towerT k h2 ℓ hℓ x n (((monodromyModule k h2 ℓ hℓ (n + 1) 1 x).obj.obj.obj.ρ g).hom y) =
      ((monodromyModule k h2 ℓ hℓ n 1 x).obj.obj.obj.ρ g).hom (towerT k h2 ℓ hℓ x n y) :=
  forgetAbelian_hom_equivariant (M := monodromyModule k h2 ℓ hℓ (n + 1) 1 x) (M' := monodromyModule k h2 ℓ hℓ n 1 x)
    (towerTHom k h2 ℓ hℓ x n) g y

/-- **`ιₙ ∘ Tₙ = ℓ`** on the monodromy modules. -/
theorem towerI_towerT (n : ℕ) (y : (monodromyModule k h2 ℓ hℓ (n + 1) 1 x).obj.obj.obj.V) :
    towerI k h2 ℓ hℓ x n (towerT k h2 ℓ hℓ x n y) = ℓ • y := by
  have h2' := ConcreteCategory.congr_hom
    ((finiteContinuousAbelianForget (EtaleFundamentalGroup (UBase k) x)).congr_map
      (towerTHom_towerIHom k h2 ℓ hℓ x n)) y
  simp only [Functor.map_comp, Functor.map_nsmul, CategoryTheory.Functor.map_id, AddCommGrpCat.hom_comp,
    AddCommGrpCat.hom_nsmul, AddCommGrpCat.hom_id] at h2'
  exact h2'

end Monodromy

/-! ## The groups underlying the monodromy modules are the stalks, `H¹` of the geometric fibre -/

section Stalk

variable (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  (x : GeometricPoint (UBase k))

/-- **The stalk comparison of the two small étale sites, for abelian sheaves**: the port's
`sheafFiberIsoOfAdjOfFiberIso` at `AddCommGrpCat` (its `ModuleCat` case is the port's `sheafEquivCompSheafFiberIso`). -/
def abStalkComparison :
    (SmallEtale.sheafEquiv (siteU k) (UObj k).1 (UObj k).2 AddCommGrpCat.{u + 1}).functor ⋙
        (Scheme.pointSmallEtale x.hom).sheafFiber ≅
      abelianEtaleStalkFunctor.{u, u + 1} (siteU k) (UObj k).1 (UObj k).2 x :=
  sheafFiberIsoOfAdjOfFiberIso (geometricSitePoint (siteU k) (UObj k) x) (Scheme.pointSmallEtale x.hom)
    (SmallEtale.toEtaleSite (siteU k) (UObj k).1 (UObj k).2)
    (toEtaleSiteFiberIso (siteU k) (UObj k).1 (UObj k).2 x)
    (SmallEtale.sheafEquiv (siteU k) (UObj k).1 (UObj k).2 AddCommGrpCat.{u + 1}).toAdjunction

/-- **The stalk at `x̄` of the bounded-site sheaf `monoAb` is the stalk of `R¹toU_*(ℤ/ℓⁿ⁺¹)` on Mathlib's site**, read at
the universe-lifted point of the proper base change theorem. -/
def monoStalkIso (n : ℕ) :
    (abelianEtaleStalkFunctor.{u, u + 1} (siteU k) (UObj k).1 (UObj k).2 x).obj (monoAb k h2 ℓ hℓ n).obj ≅
      (((Scheme.pointSmallEtale x.hom).ulift.{u + 1}).sheafFiber (A := AddCommGrpCat.{u + 1})).obj
        ((R1 k).obj (constE k (ℓ ^ (n + 1)))) :=
  ((abStalkComparison k x).app
      ((SmallEtale.sheafEquiv (siteU k) (UObj k).1 (UObj k).2 AddCommGrpCat.{u + 1}).inverse.obj (Kab k ℓ n))).symm ≪≫
    ((Scheme.pointSmallEtale x.hom).sheafFiber (A := AddCommGrpCat.{u + 1})).mapIso
      ((SmallEtale.sheafEquiv (siteU k) (UObj k).1 (UObj k).2 AddCommGrpCat.{u + 1}).counitIso.app (Kab k ℓ n) ≪≫
        epsK k ℓ n) ≪≫
    ((GrothendieckTopology.Point.sheafFiberUliftNatIso (Scheme.pointSmallEtale x.hom) AddCommGrpCat.{u + 1}).app
      ((R1 k).obj (constE k (ℓ ^ (n + 1))))).symm

/-- **The group underlying the monodromy module is `H¹(E_x̄, ℤ/ℓⁿ⁺¹)`**, additively: `psi` (the monodromy module is
the abelian 0DV5 (2) module of `monoAb`), the port's canonical stalk identification
`finiteLocallyConstantAbelianStalkIso` (the canonical and the chosen 0DV5 (2) equivalences are the same definition),
`monoStalkIso`, proper base change `stalkIsoFibreCohomology` (Tag 0DDF), and the inverse image of a constant sheaf
(the port's `etaleAbelianInverseImageConstantIso`). -/
def monoH1AddEquiv (n : ℕ) :
    letI := Stacks.EtaleCohomology.hasExt_sheaf_smallEtale_succ (geomFibre k x)
    (monodromyModule k h2 ℓ hℓ n 1 x).obj.obj.obj.V ≃+
      Sheaf.H.{u + 1} ((constantSheaf (geomFibre k x).smallEtaleTopology AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (n + 1)))))) 1 :=
  letI := Stacks.EtaleCohomology.hasExt_sheaf_smallEtale_succ (geomFibre k x)
  (((finiteContinuousAbelianForget (EtaleFundamentalGroup (UBase k) x)).mapIso (psi k h2 ℓ hℓ x n) ≪≫
      ((finiteLocallyConstantAbelianStalkIso (siteU k) (UObj k) (Iso.refl (finiteEtaleFiberFunctor x))).app
        (monoAb k h2 ℓ hℓ n)).symm ≪≫
      monoStalkIso k h2 ℓ hℓ x n ≪≫ stalkIsoFibreCohomology k ℓ n 1 x).addCommGroupIsoToAddEquiv).trans
    (sheafHAddEquivOfIso ((etaleAbelianInverseImageConstantIso.{u, 0} (pullback.fst (toU k) x.hom)).app
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ (n + 1)))))) 1)

end Stalk

/-! ## `R¹toU_*(ℤ/ℓⁿ⁺¹)` is free of rank `2g`, and the monodromy representation -/

section Main

variable (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  (x : GeometricPoint (UBase k))

/-- **Each level is free of rank `2g`**: the group underlying `monodromyModule k h2 ℓ hℓ n 1 x` is additively
`(ℤ/ℓⁿ⁺¹)^{2g}`, `g` the genus of the geometric fibre `E_x̄` (`monoH1AddEquiv`, `nonempty_H1_geomFibre_addEquiv`). -/
theorem nonempty_monodromyModule_addEquiv (n : ℕ) :
    Nonempty ((monodromyModule k h2 ℓ hℓ n 1 x).obj.obj.obj.V ≃+
      (Fin (2 * genus (geomFibreMap k x)) → ZMod (ℓ ^ (n + 1)))) := by
  have hN : ((ℓ ^ (n + 1) : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hℓ
  obtain ⟨e⟩ := nonempty_H1_geomFibre_addEquiv k x h2 (ℓ ^ (n + 1)) hN
  exact ⟨(monoH1AddEquiv k h2 ℓ hℓ x n).trans e⟩

/-- **`#H¹(E_x̄, ℤ/ℓⁿ⁺¹) = ℓ^{2g(n+1)}`** on the monodromy modules, with no hypothesis beyond `2, ℓ ≠ 0` in `k`. -/
theorem natCard_monodromyModule (n : ℕ) :
    Nat.card (monodromyModule k h2 ℓ hℓ n 1 x).obj.obj.obj.V = (ℓ ^ (n + 1)) ^ (2 * genus (geomFibreMap k x)) := by
  obtain ⟨e⟩ := nonempty_monodromyModule_addEquiv k h2 ℓ hℓ x n
  rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The genus of the geometric fibre is one** (named input). The port computes the genus of a plane curve,
`(d − 1)(d − 2)/2` (`AlgebraicGeometry.ProjectiveSpectrum.Proj.genus_planeCurve`, Tag 0BYD), for a closed subscheme of
`ℙ²_Ω` given with its homogeneous ideal; `E_x̄ = E ×_U Spec Ω` is not given in that form (the identification
`E ×_U Spec Ω ≅ Proj Ω[X, Y, Z]/(Y²Z − X³ − aXZ² − bZ³)` is a base change of `Proj` that neither Mathlib nor the port
states). -/
def GeomFibreGenusOne : Prop := genus (geomFibreMap k x) = 1

/-- **`H¹` of the geometric fibre is free of rank two, compatibly in `n`, once the genus is one.** The transitions are
`R¹` of the reductions (`towerT`, equivariant), the maps `ιₙ` are `R¹` of multiplication by `ℓ` (`towerI`), `ιₙ ∘ Tₙ = ℓ`
(`towerI_towerT`), and each level is `(ℤ/ℓⁿ⁺¹)^{2g}` (`nonempty_monodromyModule_addEquiv`); `levelTrivialization_of_tower`
does the rest. -/
theorem r1FreeRankTwo_of_genusOne (hg : GeomFibreGenusOne k x) : R1FreeRankTwo k h2 ℓ hℓ x := by
  refine ⟨levelTrivialization_of_tower ℓ (M := fun n => monodromyModule k h2 ℓ hℓ n 1 x)
    (towerT k h2 ℓ hℓ x) (towerT_equivariant k h2 ℓ hℓ x) (towerI k h2 ℓ hℓ x) (towerI_towerT k h2 ℓ hℓ x)
    (fun n => ?_)⟩
  have e := (nonempty_monodromyModule_addEquiv k h2 ℓ hℓ x n).some
  rw [show genus (geomFibreMap k x) = 1 from hg, mul_one] at e
  exact e

/-- **`R1FreeRankTwo` is exactly the genus**: a trivialization in rank two pins `#H¹(E_x̄, ℤ/ℓ) = ℓ²`
(`LevelTrivialization.natCard_level`), against `ℓ^{2g}` (`natCard_monodromyModule`). So the named input
`GeomFibreGenusOne` is equivalent to the goal, not stronger. -/
theorem r1FreeRankTwo_iff_genusOne : R1FreeRankTwo k h2 ℓ hℓ x ↔ GeomFibreGenusOne k x := by
  refine ⟨fun ⟨τ⟩ => ?_, r1FreeRankTwo_of_genusOne k h2 ℓ hℓ x⟩
  have h1 := τ.natCard_level 0
  rw [natCard_monodromyModule] at h1
  have hℓ2 : 2 ≤ ℓ ^ (0 + 1) := by
    rw [zero_add, pow_one]
    exact (Fact.out : ℓ.Prime).two_le
  have := Nat.pow_right_injective hℓ2 h1
  show genus (geomFibreMap k x) = 1
  omega

/-- **The `ℓ`-adic monodromy representation of the universal curve, from the genus**: a continuous
`ρ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` with entries in `ℤ_ℓ` whose reduction mod `ℓⁿ⁺¹` is the action of `π₁(U, x̄)` on
`R¹toU_*(ℤ/ℓⁿ⁺¹)` (Tag 0DV5 (3)) in the bases of a trivialization; the trivialization is constructed, not assumed. -/
theorem exists_monodromy_rep_of_genusOne (hg : GeomFibreGenusOne k x) :
    ∃ τ : LevelTrivialization ℓ (fun n => monodromyModule k h2 ℓ hℓ n 1 x) 2,
      ∃ σ : EtaleFundamentalGroup (UBase k) x →* GL (Fin 2) ℚ_[ℓ], Continuous σ ∧
        ∀ g i j, ∃ h : ‖(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j‖ ≤ 1,
          ∀ n, PadicInt.toZModPow (n + 1) (⟨(σ g : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]) i j, h⟩ : ℤ_[ℓ]) =
            (levelRep (monodromyModule k h2 ℓ hℓ n 1 x) (τ.basis n) g :
              Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ (n + 1)))) i j := by
  obtain ⟨τ⟩ := r1FreeRankTwo_of_genusOne k h2 ℓ hℓ x hg
  exact ⟨τ, exists_monodromy_rep k h2 ℓ hℓ x τ⟩

end Main

end RH.WeilFamily
