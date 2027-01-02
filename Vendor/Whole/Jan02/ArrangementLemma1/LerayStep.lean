import Vendor.Whole.Jan02.ArrangementLemma1.LineBundleBase
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.LerayVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.MultiplicativeFirstCohomology

/-!
# Lemma 1, the base, step (c): `Hⁿ(X, ℤ/ℓ) = 0` passes from `X` to `X ×_k 𝔸¹`

Tom, 2027-01-02: "Go on".

For `k` algebraically closed, `ℓ` invertible and `f : X → Spec k` smooth: if `Hⁿ(X, ℤ/ℓ) = 0` for all `n ≥ 1`, then the same holds on
`X ×_k 𝔸¹`. Leray along the projection `h : X ×_k 𝔸¹ → X` (`subsingleton_sheafH_of_forall_subsingleton_sheafH_rightDerived`, Stacks 0732):
`R^q h_* = 0` for `q ≥ 1` (`isZero_rightDerived_fst`), and `h_* Λ ≅ f⁻¹ g_* Λ ≅ f⁻¹ Λ ≅ Λ` in degree zero (smooth base change in degree
zero, `isIso_unit_lineMap`).

* **`constΛ`**, **`constPullbackIso`**: `ℤ/ℓ` on a scheme, and `i⁻¹ Λ_Z ≅ Λ_Y` for every `i : Y ⟶ Z`.
* **`sheafHEquiv`**: cohomology does not see an isomorphism of sheaves.
* **`subsingleton_sheafH_pullback`**: the step.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor Stacks.EtaleCohomology.Purity

universe u

namespace RH.ArrangementLemma1

variable {ℓ : ℕ}

/-- `ℤ/ℓ` on `Y`, as an abelian sheaf. -/
abbrev constΛ (ℓ : ℕ) (Y : Scheme.{u}) : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (etaleModuleUnderlyingAbelian Y (ZMod ℓ)).obj (unitSheaf (X := Y) ℓ)

/-- **`i⁻¹ Λ_Z ≅ Λ_Y`**, for the constructed inverse image. -/
def constInvImageIso {Y Z : Scheme.{u}} (i : Y ⟶ Z) :
    (etaleAbelianInverseImage.{u, 0} i).obj (constΛ ℓ Z) ≅ constΛ ℓ Y :=
  (etaleModuleUnderlyingAbelianInverseImageIso (ZMod ℓ) i).app (unitSheaf (X := Z) ℓ) ≪≫
    (etaleModuleUnderlyingAbelian Y (ZMod ℓ)).mapIso (inverseImageUnitIso (ℓ := ℓ) i)

/-- **`i⁻¹ Λ_Z ≅ Λ_Y`.** -/
def constPullbackIso {Y Z : Scheme.{u}} (i : Y ⟶ Z) :
    (smallEtalePullbackAb i).obj (constΛ ℓ Z) ≅ constΛ ℓ Y :=
  (Functor.sheafPullbackConstruction.sheafPullbackIso (smallEtaleBaseChange i) AddCommGrpCat.{u + 1}
      Z.smallEtaleTopology Y.smallEtaleTopology).app (constΛ ℓ Z) ≪≫ constInvImageIso i

/-- **Cohomology does not see an isomorphism of sheaves.** -/
def sheafHEquiv {Y : Scheme.{u}} {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}} (e : F ≅ G) (n : ℕ) :
    Sheaf.H.{u + 1, u + 1} F n ≃ Sheaf.H.{u + 1, u + 1} G n :=
  (AlgebraicGeometry.SmallEtale.extPostcompIsoAddEquiv e n).toEquiv

/-- `Ext` into a zero object vanishes. -/
theorem subsingleton_ext_of_isZero {C : Type*} [Category C] [Abelian C] [HasExt C] (X Y : C) (hY : IsZero Y) (n : ℕ) :
    Subsingleton (Ext X Y n) := by
  refine ⟨fun a b => ?_⟩
  have h : ∀ c : Ext X Y n, c = 0 := fun c => by
    rw [← Ext.comp_mk₀_id c, show 𝟙 Y = 0 from hY.eq_of_src _ _, Ext.mk₀_zero, Ext.comp_zero]
  rw [h a, h b]

/-- The cohomology of a zero sheaf vanishes. -/
theorem subsingleton_sheafH_of_isZero {Y : Scheme.{u}} {F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (hF : IsZero F) (n : ℕ) : Subsingleton (Sheaf.H.{u + 1, u + 1} F n) :=
  subsingleton_ext_of_isZero _ _ hF n

variable {k : Type u} [Field k] [IsAlgClosed k] (hℓ : IsUnit (ℓ : k))

include hℓ in
/-- The stalks of `ℤ/ℓ` on the affine line are killed by `ℓ`, invertible on `Spec k`. -/
theorem lineΛ_torsion : ∀ (t : GeometricPoint (Purity.affineLine k)) (a : (smallEtaleStalkAb t.hom).obj (lineΛ ℓ k)),
    ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(Spec (.of k), ⊤)) ∧ n • a = 0 := by
  intro t a
  refine ⟨ℓ, Nat.pos_of_ne_zero (ne_zero_of_isUnit' hℓ), ?_, ?_⟩
  · have : ((ℓ : ℤ) : Γ(Spec (.of k), ⊤)) = (Scheme.ΓSpecIso (.of k)).inv.hom (ℓ : k) := by simp
    rw [this]
    exact hℓ.map _
  · have := congrArg (fun φ => ((smallEtaleStalkAb t.hom).map φ).hom a) (nsmul_id_lineΛ (ℓ := ℓ) (k := k))
    simpa [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id] using this

include hℓ in
/-- **The Leray step**: for `f : X → Spec k` smooth, if `Hⁿ(X, ℤ/ℓ) = 0` for every `n ≥ 1`, then `Hⁿ(X ×_k 𝔸¹, ℤ/ℓ) = 0` for every
`n ≥ 1`. -/
theorem subsingleton_sheafH_pullback {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f]
    (hX : ∀ n : ℕ, 1 ≤ n → Subsingleton (Sheaf.H.{u + 1, u + 1} (constΛ ℓ X) n)) (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (Sheaf.H.{u + 1, u + 1} (constΛ ℓ (pullback f (lineMap k))) n) := by
  let h := pullback.fst f (lineMap k)
  let e := pullback.snd f (lineMap k)
  let sq := IsPullback.of_hasPullback f (lineMap k)
  let F' := (smallEtalePullbackAb e).obj (lineΛ ℓ k)
  have hF' : Subsingleton (Sheaf.H.{u + 1, u + 1} F' n) := by
    refine LerayVanishing.subsingleton_sheafH_of_forall_subsingleton_sheafH_rightDerived h F' n (fun q _ => ?_)
    rcases Nat.eq_zero_or_pos q with rfl | hq1
    · have hiso := SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth f h e (lineMap k) sq (lineΛ ℓ k)
        (lineΛ_torsion hℓ) 0
      let i1 := (asIso ((higherBaseChangeMapAb f (lineMap k) h e sq.w 0).app (lineΛ ℓ k))).symm
      let i2 := (smallEtalePushforwardAb (lineMap k)).rightDerivedZeroIsoSelf.app (lineΛ ℓ k)
      let i3 := (etaleAbelianDirectImage.{u, 0} (lineMap k)).mapIso (constInvImageIso (ℓ := ℓ) (lineMap k)).symm
      have := isIso_unit_lineMap (k := k) (constΛ ℓ (Spec (.of k)))
      let i4 := (asIso ((etaleAbelianInverseImageDirectImageAdj.{u, 0} (lineMap k)).unit.app
        (constΛ ℓ (Spec (.of k))))).symm
      let i5 := (smallEtalePullbackAb f).mapIso (i2 ≪≫ i3 ≪≫ i4) ≪≫ constPullbackIso (ℓ := ℓ) f
      exact @Equiv.subsingleton _ _ (sheafHEquiv (i1 ≪≫ i5) (n - 0)) (by rw [Nat.sub_zero]; exact hX n hn)
    · exact subsingleton_sheafH_of_isZero (isZero_rightDerived_fst hℓ f q hq1) _
  exact @Equiv.subsingleton _ _ (sheafHEquiv (constPullbackIso (ℓ := ℓ) e).symm n) hF'

/-- **Affine `t`-space over `k`** as the iterated fibre product `Spec k ×_k 𝔸¹ ×_k ⋯ ×_k 𝔸¹`, with its structure morphism. -/
def affT (k : Type u) [Field k] : ℕ → Σ X : Scheme.{u}, X ⟶ Spec (.of k)
  | 0 => ⟨Spec (.of k), 𝟙 _⟩
  | t + 1 => ⟨pullback (affT k t).2 (lineMap k), pullback.fst _ _ ≫ (affT k t).2⟩

instance smooth_affT (t : ℕ) : Smooth (affT k t).2 := by
  induction t with
  | zero => exact (inferInstance : Smooth (𝟙 (Spec (.of k))))
  | succ t ih =>
    show Smooth (pullback.fst (affT k t).2 (lineMap k) ≫ (affT k t).2)
    have : Smooth (lineMap k) := AffineSpace.smooth_over (ULift.{u} (Fin 1)) (Spec (.of k))
    have : Smooth (pullback.fst (affT k t).2 (lineMap k)) := inferInstance
    infer_instance

include hℓ in
/-- `Hⁿ(Spec k, ℤ/ℓ) = 0` for `n ≥ 1`: `cd(Spec k) = 0`. -/
theorem subsingleton_sheafH_spec (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (Sheaf.H.{u + 1, u + 1} (constΛ ℓ (Spec (.of k))) n) := by
  have hcd := AlgebraicGeometry.Scheme.etaleCohomologicalDimension_spec_le_zero_of_isSepClosed k
  have hb := AlgebraicGeometry.Scheme.isEtaleCohomologyBound_etaleCohomologicalDimension (Spec (.of k))
  exact hb _ (torsionSheafProperty_etaleModuleForget_obj ℓ (Nat.pos_of_ne_zero (ne_zero_of_isUnit' hℓ)) _ _) n
    (lt_of_le_of_lt hcd (by exact_mod_cast hn))

include hℓ in
/-- **`Hⁿ(𝔸ᵗ_k, ℤ/ℓ) = 0` for every `n ≥ 1` and every `t`.** -/
theorem subsingleton_sheafH_affT (t n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (Sheaf.H.{u + 1, u + 1} (constΛ ℓ (affT k t).1) n) := by
  induction t generalizing n with
  | zero => exact subsingleton_sheafH_spec hℓ n hn
  | succ t ih => exact subsingleton_sheafH_pullback hℓ (affT k t).2 (fun m hm => ih m hm) n hn

include hℓ in
/-- **The same in the `Ext` form of Lemma 1**: `Hⁿ(𝔸ᵗ_k, ℤ/ℓ) = Extⁿ(Λ, Λ) = 0` for `n ≥ 1`. -/
theorem subsingleton_H_affT (t n : ℕ) (hn : 1 ≤ n) : Subsingleton (H ℓ (affT k t).1 n) :=
  @Equiv.subsingleton _ _ (extForgetSheafHAddEquiv (ZMod ℓ) (affT k t).1 _ n).toEquiv
    (subsingleton_sheafH_affT hℓ t n hn)

end RH.ArrangementLemma1

end

#print axioms RH.ArrangementLemma1.subsingleton_sheafH_pullback
#print axioms RH.ArrangementLemma1.subsingleton_H_affT
