import Vendor.Whole.Dec29.WeilFamily.StalkLevelExtProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SpecializationStalkIdentifications
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedGeometricStalkSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperPushforwardBaseChangeUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkSectionsTransitivity

/-!
# Proper base change in degree zero with the Frobenius: `DegreeZeroFrobenius`, unconditionally

Tom, 2026-12-29: "build the universal curve for tau too".

For `f : X ⟶ Y`, a geometric point `s̄ : Spec Ω ⟶ Y` and a commutative square `g' ≫ f = f' ≫ s̄` (for `τ`: `X' = W =
E_y ×_{κ(y)} Spec κ̄`), the comparison `(f_* G)_s̄ → H⁰(X', g'⁻¹G)` is built germwise: the germ at `(V, v)` of
`σ ∈ G(X ×_Y V)` goes to the restriction of `σ` along `X' ⟶ X ×_Y V`, `(f' ≫ v, g')` (the port's `fibreComparison`,
there over a field base, here over any base).

* `unit_comp_unit_compIso'_inv`, `secRestr_comp_restrC`: units compose through `etaleAbelianInverseImageCompIso'`, so
  restriction of sections is transitive in the scheme over the base (for the inverse image `fibreEndo` uses).
* `evH`, `evH_bijective`, `evH_comp_mk₀`, `evH_fibreEndo`: `H⁰(Z, K) ≃+ K(Z)`, natural, carrying `fibreEndo … 0` to
  restriction along `Φ` (`constIso_unit`, `secRestr_oneZ`: the constant-sheaf comparison carries `1` to `1`).
* `germCmp`, `germCmp_naturality`, `germCmp_equivariant`: the comparison, natural, carrying the stalk action of an
  endomorphism `a` of `s̄` to restriction along any `Φ` over `X` lying over `Spec a` (Tag 03ST in degree zero).
* `secRestr_baseChange`, `germCmp_eq`, `germCmp_bijective`: on germs the comparison is Stacks 03Q1
  (`isIso_geometricStalkToPullbackSectionsAb`) followed by the base change map on sections over `Spec Ω`
  (`etaleAbelianBaseChange_eq_mateEquiv`), so for `f` proper and the square cartesian it is bijective (Tag 0A3U,
  `isIso_etaleAbelianBaseChange_of_isProper`).
* `degreeZeroComparison`: the `DegreeZeroComparison` of `DegreeOne.lean`, from these.
* `isPullback_gW`, `degreeZeroFrobenius`: `W` is the geometric fibre of `toU` at `ȳ`; `DegreeZeroFrobenius p` for
  every prime `p`.
* `stalkLevelExt`, `exists_monodromy_rep_frobenius`, `towerSum_eq_pointSum_sym10_unconditional`: the corollaries of
  `StalkLevelExtProof.lean`, the degree-zero input discharged.

Not in `Vendor.lean`: it imports the AxiomWeil port.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Stacks.EtaleCohomology
  Opposite

universe u

namespace RH.WeilFamily

/-! ## The unit of a composite inverse image -/

section UnitComp

variable {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (ab : X ⟶ Z) (hab : ab = a ≫ b)

/-- **Units compose through `etaleAbelianInverseImageCompIso'`**: on sections over `V`, the unit of `b`, then the
unit of `a`, then `(a ≫ b)⁻¹ ≅ a⁻¹ b⁻¹` inverted, is the unit of `ab` followed by restriction along
`a^* b^* V ⟶ (ab)^* V`. -/
theorem unit_comp_unit_compIso'_inv (F : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) (V : Z.Etale) :
    ((etaleAbelianInverseImageDirectImageAdj.{u, 0} b).unit.app F).hom.app (op V) ≫
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} a).unit.app
        ((etaleAbelianInverseImage.{u, 0} b).obj F)).hom.app (op ((smallEtaleBaseChange b).obj V)) ≫
      ((etaleAbelianInverseImageCompIso'.{u, 0} a b ab hab).inv.app F).hom.app
        (op ((smallEtaleBaseChange a).obj ((smallEtaleBaseChange b).obj V))) =
    ((etaleAbelianInverseImageDirectImageAdj.{u, 0} ab).unit.app F).hom.app (op V) ≫
      ((etaleAbelianInverseImage.{u, 0} ab).obj F).obj.map
        ((smallEtaleBaseChangeComp' a b ab hab).inv.app V).op := by
  have h := unit_conjugateEquiv_symm (etaleAbelianInverseImageDirectImageAdj.{u, 0} ab)
    ((etaleAbelianInverseImageDirectImageAdj.{u, 0} b).comp (etaleAbelianInverseImageDirectImageAdj.{u, 0} a))
    (etaleAbelianDirectImageCompIso'.{u, 0} a b ab hab).inv F
  have h' := congrArg (fun φ => φ.hom.app (op V)) h
  simp only [Adjunction.comp_unit_app, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at h'
  refine (Eq.trans ?_ h'.symm).trans ?_
  · rfl
  · rfl

end UnitComp

/-! ## Bookkeeping in an arbitrary category

Goals among sections of étale sheaves are not type-correct at `implicit` transparency (the objects are fibre products
inside comma categories), so `rw` cannot act on them; the rearrangements are done here on variables, as the port does
(`comp_fac`, `comp_fst_fac` in `StalkSectionsTransitivity.lean`). -/

section Bookkeeping

variable {𝒞 : Type*} [Category 𝒞]

theorem bk_sq {A B C D E F : 𝒞} {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D} {d : A ⟶ E} {e : E ⟶ C} {f : E ⟶ F}
    {g : F ⟶ D} (h1 : a ≫ b = d ≫ e) (h2 : e ≫ c = f ≫ g) : a ≫ b ≫ c = (d ≫ f) ≫ g := by
  rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]

theorem bk_tri {A B C D E : 𝒞} {a : A ⟶ B} {b : B ⟶ C} {c : C ⟶ D} {d : A ⟶ E} {e : E ⟶ C} {g : E ⟶ D}
    (h1 : a ≫ b = d ≫ e) (h2 : e ≫ c = g) : a ≫ b ≫ c = d ≫ g := by
  rw [← Category.assoc, h1, Category.assoc, h2]

theorem bk_comp3 {A B C D E : 𝒞} {x : A ⟶ B} {y : B ⟶ C} {z : C ⟶ D} {f : B ⟶ E} {m : E ⟶ D} {r : A ⟶ E}
    (h : y ≫ z = f ≫ m) (hx : x ≫ f = r) : (x ≫ y) ≫ z = r ≫ m := by
  rw [Category.assoc, h, ← Category.assoc, hx]

theorem bk_fst {A B D E G H I : 𝒞} {a : A ⟶ B} {b : B ⟶ D} {i : D ⟶ E} {f₁ : E ⟶ G} {f₂ : D ⟶ H}
    {f₃ : H ⟶ G} {f₀ : B ⟶ I} {l : I ⟶ H} {k : A ⟶ I} {m : I ⟶ G} {n : A ⟶ G}
    (h₁ : i ≫ f₁ = f₂ ≫ f₃) (h₂ : b ≫ f₂ = f₀ ≫ l) (h₃ : l ≫ f₃ = m) (h₄ : a ≫ f₀ = k) (h₅ : k ≫ m = n) :
    (a ≫ b ≫ i) ≫ f₁ = n := by
  rw [Category.assoc, Category.assoc, h₁, ← Category.assoc b, h₂, Category.assoc, h₃, ← Category.assoc, h₄, h₅]

theorem bk_chain {A B C D E F D' E' E'' B' : 𝒞} {up : A ⟶ B} {m1 : B ⟶ C} {u2 : C ⟶ D} {m2 : D ⟶ E}
    {i1 : E ⟶ F} {u2' : B ⟶ D'} {M1 : D' ⟶ D} {I1 : D' ⟶ E'} {N1 : E' ⟶ E''} {I2 : D ⟶ E''} {N2 : E'' ⟶ F}
    {u' : A ⟶ B'} {Nν : B' ⟶ E'} {N : B' ⟶ F}
    (hu : m1 ≫ u2 = u2' ≫ M1) (hi : M1 ≫ I2 = I1 ≫ N1) (hi2 : m2 ≫ i1 = I2 ≫ N2)
    (hUL : up ≫ u2' ≫ I1 = u' ≫ Nν) (hc : Nν ≫ N1 ≫ N2 = N) :
    (up ≫ m1) ≫ (u2 ≫ m2) ≫ i1 = u' ≫ N := by
  calc (up ≫ m1) ≫ (u2 ≫ m2) ≫ i1 = up ≫ (m1 ≫ u2) ≫ m2 ≫ i1 := by simp only [Category.assoc]
    _ = up ≫ u2' ≫ M1 ≫ (m2 ≫ i1) := by rw [hu]; simp only [Category.assoc]
    _ = up ≫ u2' ≫ (M1 ≫ I2) ≫ N2 := by rw [hi2]; simp only [Category.assoc]
    _ = (up ≫ u2' ≫ I1) ≫ N1 ≫ N2 := by rw [hi]; simp only [Category.assoc]
    _ = u' ≫ N := by rw [hUL, Category.assoc, hc]

theorem bk_const {A B C D E F : 𝒞} {cX : A ⟶ B} {u : B ⟶ C} {ιh' : C ⟶ D} {cT' : A ⟶ D} {M : D ⟶ E}
    {cY : A ⟶ E} {M' : C ⟶ F} {ιh : F ⟶ E} {ιinv : E ⟶ F}
    (hU : (cX ≫ u) ≫ ιh' = cT') (hη : cT' ≫ M = cY) (hn : ιh' ≫ M = M' ≫ ιh) (hi : ιh ≫ ιinv = 𝟙 F) :
    cX ≫ u ≫ M' = cY ≫ ιinv := by
  rw [← hη, ← hU]
  simp only [Category.assoc]
  rw [reassoc_of% hn, hi, Category.comp_id]

theorem bk_nat {A B C E F G : 𝒞} {t : A ⟶ B} {M : B ⟶ C} {D' : C ⟶ E} {Aφ : A ⟶ F} {t' : F ⟶ C}
    {S' : F ⟶ E} {D : B ⟶ G} {S : A ⟶ G} {Bφ : G ⟶ E}
    (hn : t ≫ M = Aφ ≫ t') (hd' : t' ≫ D' = S') (hd : t ≫ D = S) (hs : Aφ ≫ S' = S ≫ Bφ) :
    t ≫ M ≫ D' = t ≫ D ≫ Bφ := by
  rw [← Category.assoc, hn, Category.assoc, hd', hs, ← hd, Category.assoc]

theorem bk_eqv {A B C : 𝒞} {t : A ⟶ B} {e : B ⟶ B} {D : B ⟶ C} {R : C ⟶ C} {t' : A ⟶ B}
    {S' : A ⟶ C} {S : A ⟶ C}
    (he : t ≫ e = t') (hd' : t' ≫ D = S') (hd : t ≫ D = S) (hT : S ≫ R = S') :
    t ≫ e ≫ D = t ≫ D ≫ R := by
  rw [← Category.assoc, he, hd', ← hT, ← hd, Category.assoc]

theorem bk_assoc_trans {A B C D : 𝒞} {x : A ⟶ B} {y : B ⟶ C} {z : C ⟶ D} {w : B ⟶ D} {r : A ⟶ D}
    (h : y ≫ z = w) (hr : x ≫ w = r) : (x ≫ y) ≫ z = r := by
  rw [Category.assoc, h, hr]

theorem bk_sigma {A B C D E F F' : 𝒞} {t : A ⟶ B} {g : B ⟶ C} {γh : C ⟶ D} {iT : D ⟶ E} {u' : A ⟶ F}
    {m' : F ⟶ D} {γi : D ⟶ C} {iV : F ⟶ F'} {m : F' ⟶ E} {u : A ⟶ F'}
    (hg : t ≫ g = (u' ≫ m') ≫ γi) (hγ : γi ≫ γh = 𝟙 D) (hn : m' ≫ iT = iV ≫ m) (hu : u' ≫ iV = u) :
    t ≫ g ≫ γh ≫ iT = u ≫ m := by
  rw [← Category.assoc, hg]
  simp only [Category.assoc]
  rw [reassoc_of% hγ, hn, reassoc_of% hu]

theorem bk_crux {o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 : 𝒞}
    {uy : o0 ⟶ o1} {Mv : o1 ⟶ o2} {UT : o2 ⟶ o3} {ΨT : o3 ⟶ o4} {R : o4 ⟶ o5}
    {U1 : o1 ⟶ o6} {N1 : o6 ⟶ o3} {Ψ1 : o6 ⟶ o7} {N2 : o7 ⟶ o4}
    {I1 : o6 ⟶ o8} {uP : o0 ⟶ o9} {Nν1 : o9 ⟶ o8} {I2' : o8 ⟶ o10} {C1 : o10 ⟶ o7}
    {I2P : o9 ⟶ o11} {Kν1 : o11 ⟶ o10} {CP : o11 ⟶ o12} {Gν1 : o12 ⟶ o7}
    {Gν2 : o12 ⟶ o13} {Gℓ : o13 ⟶ o5} {Kν2 : o11 ⟶ o14} {C2 : o14 ⟶ o13}
    {Nν2 : o9 ⟶ o15} {I2'' : o15 ⟶ o14} {uf : o0 ⟶ o16} {ug : o16 ⟶ o14} {I2inv : o14 ⟶ o15}
    {cnt : o16 ⟶ o0} {uG : o0 ⟶ o13} {bcT : o2 ⟶ o4} (hbc : bcT = UT ≫ ΨT)
    (ha : Mv ≫ UT = U1 ≫ N1) (hb : N1 ≫ ΨT = Ψ1 ≫ N2) (hΨ : Ψ1 = I1 ≫ I2' ≫ C1)
    (hc : uy ≫ U1 ≫ I1 = uP ≫ Nν1) (hd : Nν1 ≫ I2' = I2P ≫ Kν1) (he : Kν1 ≫ C1 = CP ≫ Gν1)
    (hf : Gν1 ≫ N2 ≫ R = Gν2 ≫ Gℓ) (hg : CP ≫ Gν2 = Kν2 ≫ C2) (hh : I2P ≫ Kν2 = Nν2 ≫ I2'')
    (hi : uf ≫ ug ≫ I2inv = uP ≫ Nν2) (hj : I2inv ≫ I2'' = 𝟙 o14) (hk : ug ≫ C2 = cnt ≫ uG)
    (hl : uf ≫ cnt = 𝟙 o0) :
    (uy ≫ Mv) ≫ bcT ≫ R = uG ≫ Gℓ := by
  subst hbc
  have hi' : uP ≫ Nν2 ≫ I2'' = uf ≫ ug := by
    rw [← Category.assoc, ← hi]; simp only [Category.assoc]; rw [hj, Category.comp_id]
  calc (uy ≫ Mv) ≫ (UT ≫ ΨT) ≫ R = uy ≫ (Mv ≫ UT) ≫ ΨT ≫ R := by simp only [Category.assoc]
    _ = uy ≫ U1 ≫ (N1 ≫ ΨT) ≫ R := by rw [ha]; simp only [Category.assoc]
    _ = (uy ≫ U1 ≫ I1) ≫ I2' ≫ C1 ≫ N2 ≫ R := by rw [hb, hΨ]; simp only [Category.assoc]
    _ = uP ≫ (Nν1 ≫ I2') ≫ C1 ≫ N2 ≫ R := by rw [hc]; simp only [Category.assoc]
    _ = uP ≫ I2P ≫ (Kν1 ≫ C1) ≫ N2 ≫ R := by rw [hd]; simp only [Category.assoc]
    _ = uP ≫ I2P ≫ CP ≫ (Gν1 ≫ N2 ≫ R) := by rw [he]; simp only [Category.assoc]
    _ = uP ≫ (I2P ≫ (CP ≫ Gν2)) ≫ Gℓ := by rw [hf]; simp only [Category.assoc]
    _ = (uP ≫ Nν2 ≫ I2'') ≫ C2 ≫ Gℓ := by rw [hg, ← Category.assoc I2P, hh]; simp only [Category.assoc]
    _ = uf ≫ (ug ≫ C2) ≫ Gℓ := by rw [hi']; simp only [Category.assoc]
    _ = uG ≫ Gℓ := by rw [hk, ← Category.assoc, ← Category.assoc, hl, Category.id_comp]

theorem bk_map3 {𝒟 : Type*} [Category 𝒟] (P : 𝒞ᵒᵖ ⥤ 𝒟) {W₀ W₁ W₂ W₃ : 𝒞} (a₁ : W₁ ⟶ W₀) (a₂ : W₂ ⟶ W₁)
    (a₃ : W₃ ⟶ W₂) (φ : W₃ ⟶ W₀) (h : a₃ ≫ a₂ ≫ a₁ = φ) :
    P.map a₁.op ≫ P.map a₂.op ≫ P.map a₃.op = P.map φ.op := by
  subst h; simp only [op_comp, Functor.map_comp, Category.assoc]

theorem bk_map2 {𝒟 : Type*} [Category 𝒟] (P : 𝒞ᵒᵖ ⥤ 𝒟) {W₀ W₁ W₂ : 𝒞} (a₁ : W₁ ⟶ W₀) (a₂ : W₂ ⟶ W₁)
    (φ : W₂ ⟶ W₀) (h : a₂ ≫ a₁ = φ) : P.map a₁.op ≫ P.map a₂.op = P.map φ.op := by
  subst h; simp only [op_comp, Functor.map_comp]

end Bookkeeping

/-! ## Restriction of sections to global sections of an inverse image -/

section SecRestr

/-- **Restriction of a section over `U` to a global section of the inverse image along `p : T ⟶ Z`**, through
`r : T ⟶ U.left` over `p`: the unit of `p⁻¹ ⊣ p_*`, then restriction along `T ⟶ T ×_Z U`. -/
def secRestr {Z T : Scheme.{u}} (p : T ⟶ Z) (U : Z.Etale) (r : T ⟶ U.left) (hr : r ≫ U.hom = p)
    (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    G.obj.obj (op U) ⟶
      ((etaleAbelianInverseImage.{u, 0} p).obj G).obj.obj (op (Scheme.Etale.mk (𝟙 T))) :=
  ((etaleAbelianInverseImageDirectImageAdj.{u, 0} p).unit.app G).hom.app (op U) ≫
    ((etaleAbelianInverseImage.{u, 0} p).obj G).obj.map (smallEtaleBaseChangeLift p U r hr).op

theorem secRestr_congr {Z T : Scheme.{u}} (p : T ⟶ Z) (U : Z.Etale) {r r' : T ⟶ U.left}
    (hr : r ≫ U.hom = p) (hr' : r' ≫ U.hom = p) (h : r = r')
    (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    secRestr p U r hr G = secRestr p U r' hr' G := by
  subst h; rfl

theorem smallEtaleBaseChangeLift_left_fst {Z T : Scheme.{u}} (p : T ⟶ Z) (U : Z.Etale) (r : T ⟶ U.left)
    (hr : r ≫ U.hom = p) : (smallEtaleBaseChangeLift p U r hr).left ≫ pullback.fst U.hom p = r :=
  (congrArg (· ≫ pullback.fst U.hom p) (smallEtaleBaseChangeLift_left p U r hr)).trans (pullback.lift_fst _ _ _)

/-- `secRestr` is natural in the sheaf. -/
theorem secRestr_naturality {Z T : Scheme.{u}} (p : T ⟶ Z) (U : Z.Etale) (r : T ⟶ U.left)
    (hr : r ≫ U.hom = p) {G G' : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : G ⟶ G') :
    φ.hom.app (op U) ≫ secRestr p U r hr G' =
      secRestr p U r hr G ≫ ((etaleAbelianInverseImage.{u, 0} p).map φ).hom.app
        (op (Scheme.Etale.mk (𝟙 T))) := by
  have h1 := congrArg (fun ψ => ψ.hom.app (op U))
    ((etaleAbelianInverseImageDirectImageAdj.{u, 0} p).unit.naturality φ)
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at h1
  exact bk_sq h1 (((etaleAbelianInverseImage.{u, 0} p).map φ).hom.naturality
    (smallEtaleBaseChangeLift p U r hr).op).symm

/-- Restricting along a morphism `m : U ⟶ U'` of étale objects before `secRestr` is `secRestr` along `r ≫ m`. -/
theorem map_comp_secRestr {Z T : Scheme.{u}} (p : T ⟶ Z) {U U' : Z.Etale} (m : U ⟶ U') (r : T ⟶ U.left)
    (hr : r ≫ U.hom = p) (hrm : (r ≫ m.left) ≫ U'.hom = p)
    (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    G.obj.map m.op ≫ secRestr p U r hr G = secRestr p U' (r ≫ m.left) hrm G := by
  have ha : smallEtaleBaseChangeLift p U r hr ≫ (smallEtaleBaseChange p).map m =
      smallEtaleBaseChangeLift p U' (r ≫ m.left) hrm := by
    refine smallEtaleBaseChangeLift_eq p U' (r ≫ m.left) hrm _ ?_
    have hm1 : ((smallEtaleBaseChange p).map m).left ≫ pullback.fst U'.hom p =
        pullback.fst U.hom p ≫ m.left := pullback.lift_fst _ _ _
    exact bk_comp3 hm1 (smallEtaleBaseChangeLift_left_fst p U r hr)
  have h1 := ((etaleAbelianInverseImageDirectImageAdj.{u, 0} p).unit.app G).hom.naturality m.op
  exact bk_tri h1 (bk_map2 ((etaleAbelianInverseImage.{u, 0} p).obj G).obj _ _ _ ha)

/-- **Restriction of global sections of an inverse image along `c : T' ⟶ T`**, read in `(p')⁻¹` for `p' = c ≫ p`. -/
def restrC {Z T T' : Scheme.{u}} (p : T ⟶ Z) (c : T' ⟶ T) (p' : T' ⟶ Z) (hp : p' = c ≫ p)
    (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    ((etaleAbelianInverseImage.{u, 0} p).obj G).obj.obj (op (Scheme.Etale.mk (𝟙 T))) ⟶
      ((etaleAbelianInverseImage.{u, 0} p').obj G).obj.obj (op (Scheme.Etale.mk (𝟙 T'))) :=
  secRestr c (Scheme.Etale.mk (𝟙 T)) c (Category.comp_id c) ((etaleAbelianInverseImage.{u, 0} p).obj G) ≫
    ((etaleAbelianInverseImageCompIso'.{u, 0} c p p' hp).inv.app G).hom.app (op (Scheme.Etale.mk (𝟙 T')))

/-- **Transitivity of `secRestr` in the scheme over the base**: `secRestr` along `r`, then `restrC c`, is `secRestr`
along `c ≫ r`. -/
theorem secRestr_comp_restrC {Z T T' : Scheme.{u}} (p : T ⟶ Z) (c : T' ⟶ T) (p' : T' ⟶ Z) (hp : p' = c ≫ p)
    (U : Z.Etale) (r : T ⟶ U.left) (hr : r ≫ U.hom = p) (hr' : (c ≫ r) ≫ U.hom = p')
    (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    secRestr p U r hr G ≫ restrC p c p' hp G = secRestr p' U (c ≫ r) hr' G := by
  have hlift : smallEtaleBaseChangeLift c (Scheme.Etale.mk (𝟙 T)) c (Category.comp_id c) ≫
      (smallEtaleBaseChange c).map (smallEtaleBaseChangeLift p U r hr) ≫
        (smallEtaleBaseChangeComp' c p p' hp).inv.app U =
      smallEtaleBaseChangeLift p' U (c ≫ r) hr' := by
    subst hp
    refine smallEtaleBaseChangeLift_eq (c ≫ p) U (c ≫ r) hr' _ ?_
    have e1 : ((smallEtaleBaseChangeComp' c p (c ≫ p) rfl).inv.app U).left =
        ((smallEtaleBaseChangeComp c p).inv.app U).left := by
      simp [smallEtaleBaseChangeComp']
    have hν : ((smallEtaleBaseChangeComp' c p (c ≫ p) rfl).inv.app U).left ≫ pullback.fst U.hom (c ≫ p) =
        pullback.fst (pullback.snd U.hom p) c ≫ pullback.fst U.hom p :=
      (congrArg (· ≫ pullback.fst U.hom (c ≫ p)) e1).trans (smallEtaleBaseChangeComp_inv_app_left_fst c p U)
    have hm1 : ((smallEtaleBaseChange c).map (smallEtaleBaseChangeLift p U r hr)).left ≫
        pullback.fst (pullback.snd U.hom p) c =
        pullback.fst (Scheme.Etale.mk (𝟙 T)).hom c ≫ (smallEtaleBaseChangeLift p U r hr).left :=
      pullback.lift_fst _ _ _
    exact bk_fst hν hm1 (smallEtaleBaseChangeLift_left_fst p U r hr)
      (smallEtaleBaseChangeLift_left_fst c (Scheme.Etale.mk (𝟙 T)) c (Category.comp_id c)) rfl
  have hu := ((etaleAbelianInverseImageDirectImageAdj.{u, 0} c).unit.app
    ((etaleAbelianInverseImage.{u, 0} p).obj G)).hom.naturality (smallEtaleBaseChangeLift p U r hr).op
  have hi := ((etaleAbelianInverseImageCompIso'.{u, 0} c p p' hp).inv.app G).hom.naturality
    ((smallEtaleBaseChange c).map (smallEtaleBaseChangeLift p U r hr)).op
  have hi2 := ((etaleAbelianInverseImageCompIso'.{u, 0} c p p' hp).inv.app G).hom.naturality
    (smallEtaleBaseChangeLift c (Scheme.Etale.mk (𝟙 T)) c (Category.comp_id c)).op
  have hUL := unit_comp_unit_compIso'_inv c p p' hp G U
  exact bk_chain hu hi hi2 hUL (bk_map3 ((etaleAbelianInverseImage.{u, 0} p').obj G).obj _ _ _ _ hlift)

end SecRestr

/-! ## `H⁰` as sections over the final object -/

section HZero

attribute [local instance] hasExt_sheaf_smallEtale_succ

/-- The constant sheaf `ℤ` on `Z_ét`. -/
abbrev intSh (Z : Scheme.{u}) : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))

/-- The section `1` of `ℤ` over the final object `Z` of `Z_ét`. -/
def oneZ (Z : Scheme.{u}) : (intSh Z).obj.obj (op (Scheme.Etale.mk (𝟙 Z))) :=
  ((constantSheafAdj Z.smallEtaleTopology AddCommGrpCat.{u + 1} (isTerminalEtaleMkId Z)).unit.app
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom (ULift.up 1)

/-- **`H⁰(Z, K) → K(Z)`**: a class `ℤ ⟶ K` goes to the image of `1`. -/
def evH {Z : Scheme.{u}} (K : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    Sheaf.H.{u + 1} K 0 →+ K.obj.obj (op (Scheme.Etale.mk (𝟙 Z))) where
  toFun x := ((Ext.homEquiv₀ x).hom.app (op (Scheme.Etale.mk (𝟙 Z)))).hom (oneZ Z)
  map_zero' := by
    have : Ext.homEquiv₀ (0 : Sheaf.H.{u + 1} K 0) = 0 := map_zero (Ext.addEquiv₀ (X := intSh Z) (Y := K))
    simp [this]
  map_add' x y := by
    have : Ext.homEquiv₀ (x + y) = Ext.homEquiv₀ x + Ext.homEquiv₀ y := map_add (Ext.addEquiv₀ (X := intSh Z) (Y := K)) x y
    simp [this]

theorem evH_mk₀ {Z : Scheme.{u}} {K : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : intSh Z ⟶ K) :
    evH K (Ext.mk₀ φ) = (φ.hom.app (op (Scheme.Etale.mk (𝟙 Z)))).hom (oneZ Z) := by
  have h : Ext.homEquiv₀ (Ext.mk₀ φ) = φ := Ext.homEquiv₀.apply_symm_apply φ
  change ((Ext.homEquiv₀ (Ext.mk₀ φ)).hom.app (op (Scheme.Etale.mk (𝟙 Z)))).hom (oneZ Z) = _
  rw [h]

/-- `evH` is bijective (the constant-sheaf adjunction at the final object, and `ℤ` free on `1`). -/
theorem evH_bijective {Z : Scheme.{u}} (K : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    Function.Bijective (evH K) := by
  set c := constantSheafAdj Z.smallEtaleTopology AddCommGrpCat.{u + 1} (isTerminalEtaleMkId Z)
  have key : ∀ φ : intSh Z ⟶ K, (φ.hom.app (op (Scheme.Etale.mk (𝟙 Z)))).hom (oneZ Z) =
      (c.homEquiv _ _ φ).hom (ULift.up 1) := fun φ => by
    rw [Adjunction.homEquiv_unit]; rfl
  have hev : (evH K : Sheaf.H.{u + 1} K 0 → _) =
      (fun ψ : AddCommGrpCat.of (ULift.{u + 1} ℤ) ⟶ K.obj.obj (op (Scheme.Etale.mk (𝟙 Z))) => ψ.hom (ULift.up 1)) ∘
        (c.homEquiv _ _) ∘ Ext.homEquiv₀ := by
    funext x; exact key _
  rw [hev]
  refine Function.Bijective.comp ?_ ((c.homEquiv _ _).bijective.comp Ext.homEquiv₀.bijective)
  constructor
  · intro ψ ψ' h
    ext ⟨n⟩
    have e : (ULift.up n : ULift.{u + 1} ℤ) = n • ULift.up 1 := by
      apply ULift.ext; simp
    change ψ.hom (ULift.up n) = ψ'.hom (ULift.up n)
    rw [e, map_zsmul, map_zsmul]
    exact congrArg (n • ·) h
  · intro b
    refine ⟨AddCommGrpCat.ofHom ((zmultiplesHom _ b).comp AddEquiv.ulift.toAddMonoidHom), ?_⟩
    change (1 : ℤ) • b = b
    exact one_smul _ _

/-- `evH` is natural: composing with `mk₀ φ` is applying `φ` on sections over the final object. -/
theorem evH_comp_mk₀ {Z : Scheme.{u}} {K K' : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : K ⟶ K')
    (x : Sheaf.H.{u + 1} K 0) :
    evH K' (x.comp (Ext.mk₀ φ) (add_zero 0)) = (φ.hom.app (op (Scheme.Etale.mk (𝟙 Z)))).hom (evH K x) := by
  obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective (intSh Z) K).2 x
  rw [Ext.mk₀_comp_mk₀, evH_mk₀, evH_mk₀]
  rfl

end HZero

/-! ## The constant sheaf under inverse image -/

section ConstUnit

/-- The unit of the constant-sheaf adjunction at two final objects differs by restriction. -/
theorem constantSheafAdj_unit_map {Z : Scheme.{u}} {T T' : Z.Etale} (hT : IsTerminal T) (hT' : IsTerminal T')
    (m : T ⟶ T') (A : AddCommGrpCat.{u + 1}) :
    (constantSheafAdj Z.smallEtaleTopology AddCommGrpCat.{u + 1} hT').unit.app A ≫
        ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A).obj.map m.op =
      (constantSheafAdj Z.smallEtaleTopology AddCommGrpCat.{u + 1} hT).unit.app A := by
  have hn := ((sheafificationAdjunction Z.smallEtaleTopology AddCommGrpCat.{u + 1}).unit.app
    ((Functor.const Z.Etaleᵒᵖ).obj A)).naturality m.op
  simp only [Functor.id_obj, Functor.const_obj_map] at hn
  simp only [constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj_unit_app, evaluation_obj_map,
    Category.id_comp]
  exact hn.symm

/-- **The constant-sheaf comparison and the unit**: `1` pulled back along `i` is `1`, through
`etaleAbelianInverseImageConstantIso` (a `leftAdjointUniq`). -/
theorem constIso_unit {X Y : Scheme.{u}} (i : Y ⟶ X) (A : AddCommGrpCat.{u + 1}) :
    ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1} (isTerminalEtaleMkId X)).unit.app A ≫
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} i).unit.app
        ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj A)).hom.app
          (op (Scheme.Etale.mk (𝟙 X)))) ≫
      ((etaleAbelianInverseImageConstantIso.{u, 0} i).hom.app A).hom.app
        (op ((smallEtaleBaseChange i).obj (Scheme.Etale.mk (𝟙 X)))) =
    (constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1}
      ((isTerminalEtaleMkId X).isTerminalObj (smallEtaleBaseChange i))).unit.app A := by
  let : MorphismProperty.ContainsIdentities (@Etale : MorphismProperty Scheme.{u}) :=
    (HasRingHomProperty.isMultiplicative RingHom.Etale.stableUnderComposition
      RingHom.Etale.containsIdentities :
        MorphismProperty.IsMultiplicative (@Etale : MorphismProperty Scheme.{u})).toContainsIdentities
  delta etaleAbelianInverseImageConstantIso
  exact Adjunction.unit_leftAdjointUniq_hom_app
    ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1}
      (MorphismProperty.Over.mkIdTerminal (@Etale) X)).comp
      (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (smallEtaleBaseChange i)
        AddCommGrpCat.{u + 1} X.smallEtaleTopology Y.smallEtaleTopology))
    (constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1}
      (IsTerminal.isTerminalObj (smallEtaleBaseChange i) _ (MorphismProperty.Over.mkIdTerminal (@Etale) X))) A

/-- **`1` restricted along `i` is the constant-sheaf comparison of `1`.** -/
theorem secRestr_oneZ {X Y : Scheme.{u}} (i : Y ⟶ X) :
    (secRestr i (Scheme.Etale.mk (𝟙 X)) i (Category.comp_id i) (intSh X)).hom (oneZ X) =
      (((etaleAbelianInverseImageConstantIso.{u, 0} i).inv.app
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom.app (op (Scheme.Etale.mk (𝟙 Y)))).hom (oneZ Y) := by
  have hU := constIso_unit i (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  have hη := constantSheafAdj_unit_map (isTerminalEtaleMkId Y)
    ((isTerminalEtaleMkId X).isTerminalObj (smallEtaleBaseChange i))
    (smallEtaleBaseChangeLift i (Scheme.Etale.mk (𝟙 X)) i (Category.comp_id i))
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  have hn := (((etaleAbelianInverseImageConstantIso.{u, 0} i).hom.app
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom.naturality
      (smallEtaleBaseChangeLift i (Scheme.Etale.mk (𝟙 X)) i (Category.comp_id i)).op).symm
  have hi : ((etaleAbelianInverseImageConstantIso.{u, 0} i).hom.app
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom.app (op (Scheme.Etale.mk (𝟙 Y))) ≫
      ((etaleAbelianInverseImageConstantIso.{u, 0} i).inv.app
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom.app (op (Scheme.Etale.mk (𝟙 Y))) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_app]; rfl
  have key := bk_const hU hη hn hi
  have k2 := congrArg (fun f => AddCommGrpCat.Hom.hom f (ULift.up 1)) key
  simp only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at k2
  exact k2

end ConstUnit

/-! ## The action of `Φ` on `H⁰` -/

section FibreEndoZero

attribute [local instance] hasExt_sheaf_smallEtale_succ

/-- **`Φ` on `H⁰(Z, g⁻¹G)` is `restrC Φ` on sections over `Z`**: through `evH`, `fibreEndo` in degree zero is
restriction of global sections along `Φ`, then `Φ⁻¹ g⁻¹ ≅ g⁻¹`. -/
theorem evH_fibreEndo {X Z : Scheme.{u}} (g : Z ⟶ X) (Φ : Z ⟶ Z) (hΦ : Φ ≫ g = g)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (x : Sheaf.H.{u + 1} (fibreSheaf g G) 0) :
    evH _ (fibreEndo g Φ hΦ G 0 x) = (restrC g Φ g hΦ.symm G).hom (evH _ x) := by
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective (intSh Z) _).2 x
  set ι := etaleAbelianInverseImageConstantIso.{u, 0} Φ
  have hE : fibreEndo g Φ hΦ G 0 (Ext.mk₀ φ) =
      Ext.mk₀ ((ι.inv.app (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
        (etaleAbelianInverseImage.{u, 0} Φ).map φ ≫ (fibreEps g Φ hΦ).hom.app G) := by
    simp only [fibreEndo, etaleCohomologyEndo, AddMonoidHom.comp_apply, Sheaf.H.map_apply,
      etaleCohomologyRestrictionMap_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Category.assoc]
    rfl
  rw [hE, evH_mk₀, evH_mk₀]
  have h1 : (secRestr Φ (Scheme.Etale.mk (𝟙 Z)) Φ (Category.comp_id Φ) ((etaleAbelianInverseImage.{u, 0} g).obj G)).hom
        ((φ.hom.app (op (Scheme.Etale.mk (𝟙 Z)))).hom (oneZ Z)) =
      (((etaleAbelianInverseImage.{u, 0} Φ).map φ).hom.app (op (Scheme.Etale.mk (𝟙 Z)))).hom
        ((secRestr Φ (Scheme.Etale.mk (𝟙 Z)) Φ (Category.comp_id Φ) (intSh Z)).hom (oneZ Z)) :=
    ConcreteCategory.congr_hom
      (secRestr_naturality Φ (Scheme.Etale.mk (𝟙 Z)) Φ (Category.comp_id Φ) φ) (oneZ Z)
  have h2 := secRestr_oneZ Φ
  change ((((fibreEps g Φ hΦ).hom.app G).hom.app (op (Scheme.Etale.mk (𝟙 Z)))).hom
      ((((etaleAbelianInverseImage.{u, 0} Φ).map φ).hom.app (op (Scheme.Etale.mk (𝟙 Z)))).hom
        (((ι.inv.app (AddCommGrpCat.of (ULift.{u + 1} ℤ))).hom.app (op (Scheme.Etale.mk (𝟙 Z)))).hom
          (oneZ Z)))) =
    ((((fibreEps g Φ hΦ).hom.app G).hom.app (op (Scheme.Etale.mk (𝟙 Z)))).hom
      ((secRestr Φ (Scheme.Etale.mk (𝟙 Z)) Φ (Category.comp_id Φ) ((etaleAbelianInverseImage.{u, 0} g).obj G)).hom
        ((φ.hom.app (op (Scheme.Etale.mk (𝟙 Z)))).hom (oneZ Z))))
  rw [h1, h2]

end FibreEndoZero

/-! ## The germwise comparison `(f_* G)_s̄ → Γ(X', g'⁻¹G)` -/

section Germ

variable {X Y X' : Scheme.{u}} (f : X ⟶ Y) (s : GeometricPoint Y) (g' : X' ⟶ X) (f' : X' ⟶ s.source)
  (h : g' ≫ f = f' ≫ s.hom)

/-- `X' ⟶ X ×_Y V` from a lift `r : Spec Ω ⟶ V` of `s̄`: `(f' ≫ r, g')`. -/
def fibLift (V : Y.Etale) (r : s.source ⟶ V.left) (hr : r ≫ V.hom = s.hom) :
    X' ⟶ ((smallEtaleBaseChange f).obj V).left :=
  pullback.lift (f' ≫ r) g' ((Category.assoc _ _ _).trans ((congrArg (f' ≫ ·) hr).trans h.symm))

theorem fibLift_snd (V : Y.Etale) (r : s.source ⟶ V.left) (hr : r ≫ V.hom = s.hom) :
    fibLift f s g' f' h V r hr ≫ ((smallEtaleBaseChange f).obj V).hom = g' :=
  pullback.lift_snd _ _ _

theorem fibLift_fst (V : Y.Etale) (r : s.source ⟶ V.left) (hr : r ≫ V.hom = s.hom) :
    fibLift f s g' f' h V r hr ≫ pullback.fst V.hom f = f' ≫ r :=
  pullback.lift_fst _ _ _

/-- The germ-level map: restrict a section of `G` over `X ×_Y V` to `X'` along `fibLift`. -/
def fibStage (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (V : Y.Etale)
    (v : (Scheme.pointSmallEtale s.hom).fiber.obj V) :
    ((etaleAbelianDirectImage.{u, 0} f).obj G).obj.obj (op V) ⟶
      ((etaleAbelianInverseImage.{u, 0} g').obj G).obj.obj (op (Scheme.Etale.mk (𝟙 X'))) :=
  secRestr g' ((smallEtaleBaseChange f).obj V) (fibLift f s g' f' h V v.left (Over.w v))
    (fibLift_snd f s g' f' h V v.left (Over.w v)) G

theorem fibLift_comp_map (V V' : Y.Etale) (m : V ⟶ V') (r : s.source ⟶ V.left) (hr : r ≫ V.hom = s.hom)
    (hr' : (r ≫ m.left) ≫ V'.hom = s.hom) :
    fibLift f s g' f' h V r hr ≫ ((smallEtaleBaseChange f).map m).left =
      fibLift f s g' f' h V' (r ≫ m.left) hr' := by
  apply pullback.hom_ext
  · have hm1 : ((smallEtaleBaseChange f).map m).left ≫ pullback.fst V'.hom f =
        pullback.fst V.hom f ≫ m.left := pullback.lift_fst _ _ _
    exact (bk_comp3 hm1 (fibLift_fst f s g' f' h V r hr)).trans
      ((Category.assoc _ _ _).trans (fibLift_fst f s g' f' h V' (r ≫ m.left) hr').symm)
  · have hm2 : ((smallEtaleBaseChange f).map m).left ≫ pullback.snd V'.hom f =
        pullback.snd V.hom f := pullback.lift_snd _ _ _
    exact (bk_assoc_trans hm2 (fibLift_snd f s g' f' h V r hr)).trans
      (fibLift_snd f s g' f' h V' (r ≫ m.left) hr').symm

theorem fibStage_compat (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) ⦃V V' : Y.Etale⦄ (m : V ⟶ V')
    (v : (Scheme.pointSmallEtale s.hom).fiber.obj V) :
    ((etaleAbelianDirectImage.{u, 0} f).obj G).obj.map m.op ≫ fibStage f s g' f' h G V v =
      fibStage f s g' f' h G V' ((Scheme.pointSmallEtale s.hom).fiber.map m v) := by
  have hleft : ((Scheme.pointSmallEtale s.hom).fiber.map m v).left = v.left ≫ m.left := rfl
  have hr' : (v.left ≫ m.left) ≫ V'.hom = s.hom := hleft ▸ Over.w ((Scheme.pointSmallEtale s.hom).fiber.map m v)
  refine (map_comp_secRestr g' ((smallEtaleBaseChange f).map m) _ _
    ((congrArg (· ≫ ((smallEtaleBaseChange f).obj V').hom)
      (fibLift_comp_map f s g' f' h V V' m v.left (Over.w v) hr')).trans
      (fibLift_snd f s g' f' h V' _ hr')) G).trans ?_
  exact secRestr_congr g' _ _ _ (fibLift_comp_map f s g' f' h V V' m v.left (Over.w v) hr') G

/-- **The comparison `(f_* G)_s̄ ⟶ (g'⁻¹G)(X')`**, germwise (the port's `fibreComparison` over a field base,
`GaloisActionFibreCohomology.lean`, here over any base). -/
def germCmp (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (stalkAt s).obj ((etaleAbelianDirectImage.{u, 0} f).obj G) ⟶
      ((etaleAbelianInverseImage.{u, 0} g').obj G).obj.obj (op (Scheme.Etale.mk (𝟙 X'))) :=
  (Scheme.pointSmallEtale s.hom).presheafFiberDesc (P := ((etaleAbelianDirectImage.{u, 0} f).obj G).obj)
    (fun V v => fibStage f s g' f' h G V v) (fibStage_compat f s g' f' h G)

theorem toPresheafFiber_germCmp (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (V : Y.Etale)
    (v : (Scheme.pointSmallEtale s.hom).fiber.obj V) :
    (Scheme.pointSmallEtale s.hom).toPresheafFiber V v ((etaleAbelianDirectImage.{u, 0} f).obj G).obj ≫
      germCmp f s g' f' h G = fibStage f s g' f' h G V v :=
  (Scheme.pointSmallEtale s.hom).toPresheafFiber_presheafFiberDesc _ _ V v

/-- `germCmp` is natural in the sheaf. -/
theorem germCmp_naturality {G G' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : G ⟶ G') :
    (stalkAt s).map ((etaleAbelianDirectImage.{u, 0} f).map φ) ≫ germCmp f s g' f' h G' =
      germCmp f s g' f' h G ≫ ((etaleAbelianInverseImage.{u, 0} g').map φ).hom.app
        (op (Scheme.Etale.mk (𝟙 X'))) := by
  refine (Scheme.pointSmallEtale s.hom).presheafFiber_hom_ext (fun V v => ?_)
  exact bk_nat ((Scheme.pointSmallEtale s.hom).toPresheafFiber_naturality
      ((etaleAbelianDirectImage.{u, 0} f).map φ).hom V v)
    (toPresheafFiber_germCmp f s g' f' h G' V v) (toPresheafFiber_germCmp f s g' f' h G V v)
    (secRestr_naturality g' _ _ _ φ)

/-- The stalk action of an endomorphism `a` of `s̄` on germs: the germ at `(V, v)` goes to the germ at `(V, a ≫ v)`. -/
theorem toPresheafFiber_stalkEndo (a : GeometricPoint.Hom s s) (H : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})
    (V : Y.Etale) (v : (Scheme.pointSmallEtale s.hom).fiber.obj V) :
    (Scheme.pointSmallEtale s.hom).toPresheafFiber V v H.obj ≫ (stalkEndo s a).app H =
      (Scheme.pointSmallEtale s.hom).toPresheafFiber V ((smallEtalePointHom Y a).hom.app V v) H.obj := by
  dsimp only [stalkEndo, GrothendieckTopology.Point.Hom.sheafFiber, Functor.whiskerLeft_app]
  simp only [GrothendieckTopology.Point.Hom.presheafFiber_app]
  exact (Scheme.pointSmallEtale s.hom).toPresheafFiber_presheafFiberDesc _ _ V v

variable (a : GeometricPoint.Hom s s) (Φ : X' ⟶ X') (hΦg : Φ ≫ g' = g') (hΦf : Φ ≫ f' = f' ≫ a.hom)

include hΦf hΦg in
theorem fibLift_frob (V : Y.Etale) (r : s.source ⟶ V.left) (hr : r ≫ V.hom = s.hom)
    (hr' : (a.hom ≫ r) ≫ V.hom = s.hom) :
    fibLift f s g' f' h V (a.hom ≫ r) hr' = Φ ≫ fibLift f s g' f' h V r hr := by
  apply pullback.hom_ext
  · refine (fibLift_fst f s g' f' h V _ hr').trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (Φ ≫ ·) (fibLift_fst f s g' f' h V r hr))).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hΦf.symm).trans (Category.assoc _ _ _))
  · refine (fibLift_snd f s g' f' h V _ hr').trans ?_
    exact (hΦg.symm.trans (congrArg (Φ ≫ ·) (fibLift_snd f s g' f' h V r hr)).symm).trans
      (Category.assoc _ _ _).symm

include hΦf in
/-- **The comparison carries the stalk action of `a` to restriction along `Φ`** (Tag 03ST in degree zero, the
port's `fibreComparison_galoisStalkAction` over any base). -/
theorem germCmp_equivariant (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (stalkEndo s a).app ((etaleAbelianDirectImage.{u, 0} f).obj G) ≫ germCmp f s g' f' h G =
      germCmp f s g' f' h G ≫ restrC g' Φ g' hΦg.symm G := by
  refine (Scheme.pointSmallEtale s.hom).presheafFiber_hom_ext (fun V v => ?_)
  have hr' : (a.hom ≫ v.left) ≫ V.hom = s.hom :=
    (Category.assoc _ _ _).trans ((congrArg (a.hom ≫ ·) (Over.w v)).trans a.comm)
  have hc : (Φ ≫ fibLift f s g' f' h V v.left (Over.w v)) ≫ ((smallEtaleBaseChange f).obj V).hom = g' :=
    (Category.assoc _ _ _).trans ((congrArg (Φ ≫ ·) (fibLift_snd f s g' f' h V v.left (Over.w v))).trans hΦg)
  have hT : fibStage f s g' f' h G V v ≫ restrC g' Φ g' hΦg.symm G =
      fibStage f s g' f' h G V ((smallEtalePointHom Y a).hom.app V v) :=
    (secRestr_comp_restrC g' Φ g' hΦg.symm _ _ _ hc G).trans
      (secRestr_congr g' _ _ _ (fibLift_frob f s g' f' h a Φ hΦg hΦf V v.left (Over.w v) hr').symm G)
  exact bk_eqv (toPresheafFiber_stalkEndo s a _ V v) (toPresheafFiber_germCmp f s g' f' h G V _)
    (toPresheafFiber_germCmp f s g' f' h G V v) hT

end Germ

/-! ## The base change map on sections over the final object -/

section BaseChangeGerm

/-- The mate of a 2-square at an object: the unit, then `R₂` of the square and the counit. -/
theorem mateEquiv_app_eq {C D E F : Type*} [Category C] [Category D] [Category E] [Category F]
    {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare G L₁ L₂ H) (d : D) :
    (mateEquiv adj₁ adj₂ α).app d =
      adj₂.unit.app (G.obj (R₁.obj d)) ≫ R₂.map (α.app (R₁.obj d) ≫ H.map (adj₁.counit.app d)) := by
  have hm := mateEquiv_counit adj₁ adj₂ α d
  have e : (adj₂.homEquiv _ _).symm ((mateEquiv adj₁ adj₂ α).app d) =
      α.app (R₁.obj d) ≫ H.map (adj₁.counit.app d) :=
    (Adjunction.homEquiv_counit _ _ _ _).trans hm
  exact ((Equiv.symm_apply_eq _).mp e).trans (Adjunction.homEquiv_unit _ _ _ _)

/-- The first projection of `(smallEtaleBaseChangeComp' a b ab hab).inv` on underlying schemes. -/
theorem baseChangeComp'_inv_left_fst {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (ab : X ⟶ Z) (hab : ab = a ≫ b)
    (V : Z.Etale) :
    ((smallEtaleBaseChangeComp' a b ab hab).inv.app V).left ≫ pullback.fst V.hom ab =
      pullback.fst (pullback.snd V.hom b) a ≫ pullback.fst V.hom b := by
  subst hab
  have e1 : ((smallEtaleBaseChangeComp' a b (a ≫ b) rfl).inv.app V).left =
      ((smallEtaleBaseChangeComp a b).inv.app V).left := by
    simp [smallEtaleBaseChangeComp']
  exact (congrArg (· ≫ pullback.fst V.hom (a ≫ b)) e1).trans (smallEtaleBaseChangeComp_inv_app_left_fst a b V)

end BaseChangeGerm

/-! ## The stalk as sections over `Spec Ω` (Stacks 03Q1) -/

section StalkSec

variable {Y : Scheme.{u}} (s : GeometricPoint Y)

/-- **`H_s̄ ⟶ (s̄⁻¹H)(Spec Ω)`**: the port's `geometricStalkToPullbackSectionsAb` (Stacks 03Q1), read through
`smallEtalePullbackAbIsoEtaleAbelianInverseImage` and the sections over the final object. -/
def stalkSec (H : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (stalkAt s).obj H ⟶
      ((etaleAbelianInverseImage.{u, 0} s.hom).obj H).obj.obj (op (Scheme.Etale.mk (𝟙 s.source))) :=
  (geometricStalkToPullbackSectionsAb s.hom).app H ≫
    (Sheaf.ΓNatIsoSheafSections s.source.smallEtaleTopology AddCommGrpCat.{u + 1}
      (isTerminalEtaleMkId s.source)).hom.app ((smallEtalePullbackAb s.hom).obj H) ≫
    ((smallEtalePullbackAbIsoEtaleAbelianInverseImage s.hom).hom.app H).hom.app
      (op (Scheme.Etale.mk (𝟙 s.source)))

/-- The germ formula: `stalkSec` is restriction along the lift. -/
theorem toPresheafFiber_stalkSec (H : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) (V : Y.Etale)
    (v : (Scheme.pointSmallEtale s.hom).fiber.obj V) :
    (Scheme.pointSmallEtale s.hom).toPresheafFiber V v H.obj ≫ stalkSec s H =
      secRestr s.hom V v.left (Over.w v) H := by
  have hg : (Scheme.pointSmallEtale s.hom).toPresheafFiber V v H.obj ≫
      (geometricStalkToPullbackSectionsAb s.hom).app H =
      (((smallEtaleAdjunctionAb s.hom).unit.app H).hom.app (op V) ≫
        ((smallEtalePullbackAb s.hom).obj H).obj.map (smallEtaleBaseChangeLift s.hom V v.left (Over.w v)).op) ≫
        (Sheaf.ΓNatIsoSheafSections s.source.smallEtaleTopology AddCommGrpCat.{u + 1}
          (isTerminalEtaleMkId s.source)).inv.app ((smallEtalePullbackAb s.hom).obj H) :=
    geometricStalkToPullbackSectionsAb_toPresheafFiber s.hom H V v
  have hγ := (Sheaf.ΓNatIsoSheafSections s.source.smallEtaleTopology AddCommGrpCat.{u + 1}
      (isTerminalEtaleMkId s.source)).inv_hom_id_app ((smallEtalePullbackAb s.hom).obj H)
  have hn := ((smallEtalePullbackAbIsoEtaleAbelianInverseImage s.hom).hom.app H).hom.naturality
    (smallEtaleBaseChangeLift s.hom V v.left (Over.w v)).op
  have hu := congrArg (fun φ => φ.hom.app (op V)) (Adjunction.unit_leftAdjointUniq_hom_app
    (smallEtaleAdjunctionAb s.hom) (etaleAbelianInverseImageDirectImageAdj.{u, u + 1} s.hom) H)
  exact bk_sigma hg hγ hn hu

end StalkSec

/-! ## Bijectivity: the comparison is Stacks 03Q1 followed by proper base change (Tag 0A3U) -/

section Cartesian

variable {X Y X' : Scheme.{u}} (f : X ⟶ Y) (s : GeometricPoint Y) (g' : X' ⟶ X) (f' : X' ⟶ s.source)
  (h : g' ≫ f = f' ≫ s.hom)

theorem stalkSec_bijective (H : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    Function.Bijective (stalkSec s H).hom := by
  have : IsIso (geometricStalkToPullbackSectionsAb s.hom) := isIso_geometricStalkToPullbackSectionsAb s.hom
  have e3 : IsIso (((smallEtalePullbackAbIsoEtaleAbelianInverseImage s.hom).hom.app H).hom.app
      (op (Scheme.Etale.mk (𝟙 s.source)))) :=
    (((sheafToPresheaf _ _).mapIso ((smallEtalePullbackAbIsoEtaleAbelianInverseImage s.hom).app H)).app
      (op (Scheme.Etale.mk (𝟙 s.source)))).isIso_hom
  have : IsIso (stalkSec s H) := by unfold stalkSec; infer_instance
  exact ConcreteCategory.bijective_of_isIso _

/-- The morphisms into `(f' ≫ s̄)^* V` through the two factorisations agree (both have first projection
`f' ≫ v`). -/
theorem baseChange_lift_eq (V : Y.Etale) (v : (Scheme.pointSmallEtale s.hom).fiber.obj V) :
    smallEtaleBaseChangeLift f' (Scheme.Etale.mk (𝟙 s.source)) f' (Category.comp_id f') ≫
        (smallEtaleBaseChange f').map (smallEtaleBaseChangeLift s.hom V v.left (Over.w v)) ≫
          (smallEtaleBaseChangeComp' f' s.hom (f' ≫ s.hom) rfl).inv.app V =
      smallEtaleBaseChangeLift g' ((smallEtaleBaseChange f).obj V) (fibLift f s g' f' h V v.left (Over.w v))
          (fibLift_snd f s g' f' h V v.left (Over.w v)) ≫
        (smallEtaleBaseChangeComp' g' f (f' ≫ s.hom) h.symm).inv.app V := by
  have hr : (f' ≫ v.left) ≫ V.hom = f' ≫ s.hom := (Category.assoc _ _ _).trans (congrArg (f' ≫ ·) (Over.w v))
  have hm1 : ((smallEtaleBaseChange f').map (smallEtaleBaseChangeLift s.hom V v.left (Over.w v))).left ≫
      pullback.fst (pullback.snd V.hom s.hom) f' =
      pullback.fst (Scheme.Etale.mk (𝟙 s.source)).hom f' ≫
        (smallEtaleBaseChangeLift s.hom V v.left (Over.w v)).left := pullback.lift_fst _ _ _
  have eL := smallEtaleBaseChangeLift_eq (f' ≫ s.hom) V (f' ≫ v.left) hr
    (smallEtaleBaseChangeLift f' (Scheme.Etale.mk (𝟙 s.source)) f' (Category.comp_id f') ≫
        (smallEtaleBaseChange f').map (smallEtaleBaseChangeLift s.hom V v.left (Over.w v)) ≫
          (smallEtaleBaseChangeComp' f' s.hom (f' ≫ s.hom) rfl).inv.app V)
    (bk_fst (baseChangeComp'_inv_left_fst f' s.hom (f' ≫ s.hom) rfl V) hm1
      (smallEtaleBaseChangeLift_left_fst s.hom V v.left (Over.w v))
      (smallEtaleBaseChangeLift_left_fst f' (Scheme.Etale.mk (𝟙 s.source)) f' (Category.comp_id f')) rfl)
  have eR := smallEtaleBaseChangeLift_eq (f' ≫ s.hom) V (f' ≫ v.left) hr
    (smallEtaleBaseChangeLift g' ((smallEtaleBaseChange f).obj V) (fibLift f s g' f' h V v.left (Over.w v))
          (fibLift_snd f s g' f' h V v.left (Over.w v)) ≫
        (smallEtaleBaseChangeComp' g' f (f' ≫ s.hom) h.symm).inv.app V)
    ((bk_comp3 (baseChangeComp'_inv_left_fst g' f (f' ≫ s.hom) h.symm V)
      (smallEtaleBaseChangeLift_left_fst g' _ _ (fibLift_snd f s g' f' h V v.left (Over.w v)))).trans
      (fibLift_fst f s g' f' h V v.left (Over.w v)))
  exact eL.trans eR.symm

/-- **The germ formula for proper base change**: on the germ at `(V, v)`, Stacks 03Q1, then the base change map
`s̄⁻¹ f_* G ⟶ f'_* g'⁻¹ G` on sections over `Spec Ω`, then `X' ≅ X' ×_{Spec Ω} Spec Ω`, is `fibStage`. -/
theorem secRestr_baseChange (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (V : Y.Etale)
    (v : (Scheme.pointSmallEtale s.hom).fiber.obj V) :
    secRestr s.hom V v.left (Over.w v) ((etaleAbelianDirectImage.{u, 0} f).obj G) ≫
        ((etaleAbelianBaseChange.{u, 0} f s.hom g' f' h).app G).hom.app (op (Scheme.Etale.mk (𝟙 s.source))) ≫
        ((etaleAbelianInverseImage.{u, 0} g').obj G).obj.map
          (smallEtaleBaseChangeLift f' (Scheme.Etale.mk (𝟙 s.source)) f' (Category.comp_id f')).op =
      fibStage f s g' f' h G V v := by
  have e := etaleAbelianBaseChange_eq_mateEquiv.{u, 0} f s.hom g' f' h (f' ≫ s.hom) h.symm rfl
  have hbc := congrArg (fun φ => φ.hom.app (op (Scheme.Etale.mk (𝟙 s.source))))
    ((congrArg (fun β => NatTrans.app β G) e).trans (mateEquiv_app_eq _ _ _ G))
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at hbc
  have ha := ((etaleAbelianInverseImageDirectImageAdj.{u, 0} f').unit.app
    ((etaleAbelianInverseImage.{u, 0} s.hom).obj ((etaleAbelianDirectImage.{u, 0} f).obj G))).hom.naturality
      (smallEtaleBaseChangeLift s.hom V v.left (Over.w v)).op
  have hb := ((etaleAbelianInverseImageCompIso'.{u, 0} f' s.hom (f' ≫ s.hom) rfl).inv.app
      ((etaleAbelianDirectImage.{u, 0} f).obj G) ≫
    (etaleAbelianInverseImageCompIso'.{u, 0} g' f (f' ≫ s.hom) h.symm).hom.app
      ((etaleAbelianDirectImage.{u, 0} f).obj G) ≫
    (etaleAbelianInverseImage.{u, 0} g').map ((etaleAbelianInverseImageDirectImageAdj.{u, 0} f).counit.app G)).hom.naturality
      ((smallEtaleBaseChange f').map (smallEtaleBaseChangeLift s.hom V v.left (Over.w v))).op
  have hc := unit_comp_unit_compIso'_inv f' s.hom (f' ≫ s.hom) rfl ((etaleAbelianDirectImage.{u, 0} f).obj G) V
  have hd := ((etaleAbelianInverseImageCompIso'.{u, 0} g' f (f' ≫ s.hom) h.symm).hom.app
    ((etaleAbelianDirectImage.{u, 0} f).obj G)).hom.naturality
      ((smallEtaleBaseChangeComp' f' s.hom (f' ≫ s.hom) rfl).inv.app V).op
  have he := ((etaleAbelianInverseImage.{u, 0} g').map
    ((etaleAbelianInverseImageDirectImageAdj.{u, 0} f).counit.app G)).hom.naturality
      ((smallEtaleBaseChangeComp' f' s.hom (f' ≫ s.hom) rfl).inv.app V).op
  have hf := (bk_map3 ((etaleAbelianInverseImage.{u, 0} g').obj G).obj _ _ _ _
    (baseChange_lift_eq f s g' f' h V v)).trans (bk_map2 ((etaleAbelianInverseImage.{u, 0} g').obj G).obj _ _ _ rfl).symm
  have hg := ((etaleAbelianInverseImage.{u, 0} g').map
    ((etaleAbelianInverseImageDirectImageAdj.{u, 0} f).counit.app G)).hom.naturality
      ((smallEtaleBaseChangeComp' g' f (f' ≫ s.hom) h.symm).inv.app V).op
  have hh := ((etaleAbelianInverseImageCompIso'.{u, 0} g' f (f' ≫ s.hom) h.symm).hom.app
    ((etaleAbelianDirectImage.{u, 0} f).obj G)).hom.naturality
      ((smallEtaleBaseChangeComp' g' f (f' ≫ s.hom) h.symm).inv.app V).op
  have hi := unit_comp_unit_compIso'_inv g' f (f' ≫ s.hom) h.symm ((etaleAbelianDirectImage.{u, 0} f).obj G) V
  have hj : ((etaleAbelianInverseImageCompIso'.{u, 0} g' f (f' ≫ s.hom) h.symm).inv.app
        ((etaleAbelianDirectImage.{u, 0} f).obj G)).hom.app
          (op ((smallEtaleBaseChange g').obj ((smallEtaleBaseChange f).obj V))) ≫
      ((etaleAbelianInverseImageCompIso'.{u, 0} g' f (f' ≫ s.hom) h.symm).hom.app
        ((etaleAbelianDirectImage.{u, 0} f).obj G)).hom.app
          (op ((smallEtaleBaseChange g').obj ((smallEtaleBaseChange f).obj V))) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id_app]; rfl
  have hk := congrArg (fun φ => φ.hom.app (op ((smallEtaleBaseChange f).obj V)))
    ((etaleAbelianInverseImageDirectImageAdj.{u, 0} g').unit.naturality
      ((etaleAbelianInverseImageDirectImageAdj.{u, 0} f).counit.app G))
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at hk
  have hl := congrArg (fun φ => φ.hom.app (op V))
    ((etaleAbelianInverseImageDirectImageAdj.{u, 0} f).right_triangle_components G)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at hl
  exact bk_crux hbc ha hb rfl hc hd he hf hg.symm hh.symm hi hj hk.symm hl

/-- **`germCmp` factors as Stacks 03Q1, the base change map on sections over `Spec Ω`, and `X' ≅ X' ×_Ω Ω`.** -/
theorem germCmp_eq (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    germCmp f s g' f' h G =
      stalkSec s ((etaleAbelianDirectImage.{u, 0} f).obj G) ≫
        ((etaleAbelianBaseChange.{u, 0} f s.hom g' f' h).app G).hom.app (op (Scheme.Etale.mk (𝟙 s.source))) ≫
        ((etaleAbelianInverseImage.{u, 0} g').obj G).obj.map
          (smallEtaleBaseChangeLift f' (Scheme.Etale.mk (𝟙 s.source)) f' (Category.comp_id f')).op := by
  refine (Scheme.pointSmallEtale s.hom).presheafFiber_hom_ext (fun V v => ?_)
  refine (toPresheafFiber_germCmp f s g' f' h G V v).trans ((secRestr_baseChange f s g' f' h G V v).symm.trans ?_)
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (toPresheafFiber_stalkSec s ((etaleAbelianDirectImage.{u, 0} f).obj G) V v))).symm

/-- **The comparison is bijective for `f` proper and the square cartesian** (Stacks 03Q1 and Tag 0A3U, the port's
`isIso_geometricStalkToPullbackSectionsAb` and `isIso_etaleAbelianBaseChange_of_isProper`). -/
theorem germCmp_bijective [IsProper f] (sq : IsPullback g' f' f s.hom)
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    Function.Bijective (germCmp f s g' f' sq.w G).hom := by
  have : IsIso (etaleAbelianBaseChange.{u, 0} f s.hom g' f' sq.w) :=
    isIso_etaleAbelianBaseChange_of_isProper f s.hom g' f' sq
  have hT : IsTerminal ((smallEtaleBaseChange f').obj (Scheme.Etale.mk (𝟙 s.source))) :=
    (isTerminalEtaleMkId s.source).isTerminalObj (smallEtaleBaseChange f')
  have eℓ : smallEtaleBaseChangeLift f' (Scheme.Etale.mk (𝟙 s.source)) f' (Category.comp_id f') =
      ((isTerminalEtaleMkId X').uniqueUpToIso hT).hom := hT.hom_ext _ _
  have hbc : Function.Bijective
      (((etaleAbelianBaseChange.{u, 0} f s.hom g' f' sq.w).app G).hom.app
        (op (Scheme.Etale.mk (𝟙 s.source)))).hom :=
    ((((sheafToPresheaf _ _).mapIso (asIso ((etaleAbelianBaseChange.{u, 0} f s.hom g' f' sq.w).app G))).app
      (op (Scheme.Etale.mk (𝟙 s.source)))).addCommGroupIsoToAddEquiv).bijective
  have hR : Function.Bijective (((etaleAbelianInverseImage.{u, 0} g').obj G).obj.map
      (smallEtaleBaseChangeLift f' (Scheme.Etale.mk (𝟙 s.source)) f' (Category.comp_id f')).op).hom := by
    rw [eℓ]
    exact ((((etaleAbelianInverseImage.{u, 0} g').obj G).obj.mapIso
      ((isTerminalEtaleMkId X').uniqueUpToIso hT).op).addCommGroupIsoToAddEquiv).bijective
  rw [germCmp_eq]
  exact (hR.comp hbc).comp (stalkSec_bijective s _)

end Cartesian

/-! ## The degree-zero comparison with the Frobenius -/

section Assemble

attribute [local instance] hasExt_sheaf_smallEtale_succ

theorem evH_ofBijective_symm {Z : Scheme.{u}} (K : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u + 1})
    (z : K.obj.obj (op (Scheme.Etale.mk (𝟙 Z)))) :
    evH K ((AddEquiv.ofBijective (evH K) (evH_bijective K)).symm z) = z :=
  (AddEquiv.ofBijective (evH K) (evH_bijective K)).apply_symm_apply z

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsProper f] (s : GeometricPoint Y) (a : GeometricPoint.Hom s s)
  (g : Z ⟶ X) (fZ : Z ⟶ s.source) (sq : IsPullback g fZ f s.hom) (Φ : Z ⟶ Z) (hΦ : Φ ≫ g = g)
  (hΦf : Φ ≫ fZ = fZ ≫ a.hom)

/-- **Tags 0A3T and 03ST in degree zero, at a geometric point, for `f` proper**: the natural bijection
`(f_* G)_s̄ ≃ H⁰(Z, g⁻¹G)` for `Z` the geometric fibre (any `Z` with a cartesian square over `s̄`), carrying the stalk
action of an endomorphism `a` of `s̄` to the action of any `Φ` over `X` lying over `Spec a`. -/
def degreeZeroComparison : DegreeZeroComparison f s a g Φ hΦ where
  c G := (AddEquiv.ofBijective (evH (fibreSheaf g G)) (evH_bijective _)).symm.toAddMonoidHom.comp
    (germCmp f s g fZ sq.w G).hom
  natural {G G'} φ x := by
    apply (evH_bijective _).1
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply]
    rw [evH_comp_mk₀, evH_ofBijective_symm, evH_ofBijective_symm]
    exact ConcreteCategory.congr_hom (germCmp_naturality f s g fZ sq.w φ) x
  bijective G := by
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom]
    exact (AddEquiv.bijective _).comp (germCmp_bijective f s g fZ sq G)
  equivariant G x := by
    apply (evH_bijective _).1
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply]
    rw [evH_fibreEndo, evH_ofBijective_symm, evH_ofBijective_symm]
    exact ConcreteCategory.congr_hom (germCmp_equivariant f s g fZ sq.w a Φ hΦ hΦf G) x

end Assemble

/-! ## `τ`'s universal curve: the degree-zero input, unconditionally -/

section Tau

open Stacks.Frobenius

attribute [local instance] residueAlgebra

variable (p : ℕ) [Fact p.Prime]

/-- `W = E_y ×_{κ(y)} Spec κ̄ ⟶ Spec κ̄`. -/
abbrev fW (y : closedPoints (UBase (ZMod p))) : fibreW p y ⟶ (ybar p y).source :=
  pullback.snd (fibreE p y).hom (specAlgebraMap _ (resBar p y))

/-- **`W` is the geometric fibre**: `W ⟶ E`, `W ⟶ Spec κ̄` is a pullback of `toU` along `ȳ`
(`E_y = E ×_U Spec κ(y)`, `W = E_y ×_{κ(y)} Spec κ̄`, and `ȳ = Spec κ̄ → Spec κ(y) → U` by
`fromSpecResidueField_UBase`). -/
theorem isPullback_gW (y : closedPoints (UBase (ZMod p))) :
    IsPullback (gW p y) (fW p y) (toU (ZMod p)) (ybar p y).hom := by
  have h₁ := IsPullback.of_hasPullback (fibreE p y).hom (specAlgebraMap _ (resBar p y))
  have h₂ := IsPullback.of_hasPullback (toU (ZMod p))
    (Spec.map (CommRingCat.ofHom (evalAlgHom p y).toRingHom))
  have e : specAlgebraMap _ (resBar p y) ≫ Spec.map (CommRingCat.ofHom (evalAlgHom p y).toRingHom) =
      (ybar p y).hom := by
    change _ = specAlgebraMap ((UBase (ZMod p)).residueField y.1) (resBar p y) ≫
      (UBase (ZMod p)).fromSpecResidueField y.1
    rw [fromSpecResidueField_UBase]
    rfl
  have h := h₁.paste_horiz h₂
  rw [e] at h
  exact h

/-- `id × Spec(σ_geom)` lies over the geometric Frobenius of `κ̄`. -/
theorem psiW_comp_fW (y : closedPoints (UBase (ZMod p))) :
    psiW p y ≫ fW p y = fW p y ≫ (frobA p y).hom := by
  have := finite_residueField_U p y
  exact galoisBaseChange_comp_snd _ _ _

/-- **`DegreeZeroFrobenius p`, unconditionally** (every prime `p`): at each closed point `y` of `U_{𝔽_p}`, proper base
change for `toU_*` at `ȳ` in degree zero with the Frobenius, from the port's Stacks 03Q1 and Tag 0A3U and the
germwise Tag 03ST. -/
theorem degreeZeroFrobenius : DegreeZeroFrobenius p := fun y => by
  have := isProper_toU (ZMod p)
  exact ⟨degreeZeroComparison (toU (ZMod p)) (ybar p y) (frobA p y) (gW p y) (fW p y) (isPullback_gW p y)
    (psiW p y) (psiW_comp_gW p y) (psiW_comp_fW p y)⟩

open RH.TowerCancellation RH.LefschetzTau

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **`StalkLevelExt` with no hypothesis beyond `2 ≠ 0` in `𝔽_p` and `ℓ ≠ p`**: proper base change at `ȳ` with its
Frobenius, one level, degree one. -/
theorem stalkLevelExt_of_two_ne_zero (h2 : (2 : ZMod p) ≠ 0) (hℓ : (ℓ : ZMod p) ≠ 0) (hℓp : ℓ ≠ p) :
    StalkLevelExt p ℓ h2 hℓ :=
  stalkLevelExt_of_degreeZeroFrobenius p ℓ h2 hℓ hℓp (degreeZeroFrobenius p)

/-- **`StalkLevelExt` for `p ≥ 5`, `ℓ ≠ p`.** -/
theorem stalkLevelExt (hp : 5 ≤ p) (hℓp : ℓ ≠ p) :
    StalkLevelExt p ℓ (two_ne_zero_zmod_of_five_le hp) (ell_ne_zero_zmod hℓp) :=
  stalkLevelExt_of_degreeZero p ℓ hp hℓp (degreeZeroFrobenius p)

/-- **The monodromy of `τ`'s universal curve with its Frobenius traces and determinants**: for `p ≥ 5`, `ℓ ≠ p`, the
continuous `σ : π₁(U, x̄) →* GL₂(ℚ_ℓ)` has `Tr σ(F_y) = a_{E_y}` and `det σ(F_y) = #κ(y)` at every closed point `y`. -/
theorem exists_monodromy_rep_frobenius (hp : 5 ≤ p) (hℓp : ℓ ≠ p) (x : GeometricPoint (UBase (ZMod p))) :
    ∃ σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ], Continuous σ ∧
      MonodromyFrobeniusTrace p ℓ x σ ∧
      ∀ y : closedPoints (UBase (ZMod p)),
        (σ (geometricFrobeniusFamily (UToSpec (ZMod p)) x y) : Matrix (Fin 2) (Fin 2) ℚ_[ℓ]).det =
          ((Nat.card ((UBase (ZMod p)).residueField y.1) : ℤ) : ℚ_[ℓ]) :=
  exists_monodromy_rep_frobenius_of_degreeZero p ℓ hp hℓp (degreeZeroFrobenius p) x

/-- **The tower sum is the point side of the trace formula on `U` for `Sym¹⁰ σ`**, for `p ≥ 5`, `ℓ ≠ p`, `N ≥ 1`, with
nothing assumed. (`towerSum_eq_pointSum_sym10` is the name of the conditional form in `Sym10PointSide.lean`.) -/
theorem towerSum_eq_pointSum_sym10_unconditional (hp : 5 ≤ p) (hℓp : ℓ ≠ p)
    (x : GeometricPoint (UBase (ZMod p))) :
    ∃ σ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin 2) ℚ_[ℓ], Continuous σ ∧
      ∀ {r : ℕ} (ρ : EtaleFundamentalGroup (UBase (ZMod p)) x →* GL (Fin r) ℚ_[ℓ]),
        (∀ g, (ρ g : Matrix (Fin r) (Fin r) ℚ_[ℓ]).trace = sym10Char p ℓ x σ g) →
        ∀ N : ℕ, 1 ≤ N →
          ((towerSum p N : ℤ) : ℚ_[ℓ]) = RH.TauWeilII.pointSum ℓ (UToSpec (ZMod p)) x ρ N :=
  towerSum_eq_pointSum_sym10_of_degreeZero p ℓ hp hℓp (degreeZeroFrobenius p) x

end Tau

end RH.WeilFamily
