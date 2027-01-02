import Vendor.Whole.Jan02.ArrangementLemma1.RelativeLine
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.Unconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperPushforwardBaseChange
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedAffine

/-!
# Lemma 1, the base, step (b): the projection `X ×_k 𝔸¹ → X` has no higher direct images

Tom, 2027-01-02: "Go on".

For `k` algebraically closed, `ℓ` invertible in `k` and `f : X → Spec k` smooth, let `h : X ×_k 𝔸¹ → X` and `e : X ×_k 𝔸¹ → 𝔸¹` be the
projections. Smooth base change (`Stacks.EtaleCohomology.SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth`, Stacks 0EYU) makes
`f⁻¹ R^q g_* Λ ≅ R^q h_* e⁻¹ Λ`, `g : 𝔸¹_k → Spec k`; the left side is `0` for `q ≥ 1` (`isZero_rightDerived_lineMap`), so

* **`isZero_rightDerived_fst`**: `R^q h_* (e⁻¹ Λ) = 0` for every `q ≥ 1`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor Stacks.EtaleCohomology.Purity

universe u

namespace RH.ArrangementLemma1

variable {ℓ : ℕ} {k : Type u} [Field k] [IsAlgClosed k] (hℓ : IsUnit (ℓ : k))

/-- `ℓ` kills `ℤ/ℓ` on the affine line. -/
theorem nsmul_id_lineΛ : ℓ • 𝟙 (lineΛ ℓ k) = 0 := by
  have h0 : ℓ • 𝟙 (unitSheaf (X := Purity.affineLine k) ℓ) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul]
  calc ℓ • 𝟙 (lineΛ ℓ k) = (etaleModuleUnderlyingAbelian (Purity.affineLine k) (ZMod ℓ)).map
        (ℓ • 𝟙 (unitSheaf (X := Purity.affineLine k) ℓ)) := by
          rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
    _ = 0 := by rw [h0, CategoryTheory.Functor.map_zero]

include hℓ in
/-- **Smooth base change from `𝔸¹_k → Spec k`**: for `f : X → Spec k` smooth, `R^q h_* (e⁻¹ Λ) = 0`, `q ≥ 1`, for the projections
`h : X ×_k 𝔸¹ → X`, `e : X ×_k 𝔸¹ → 𝔸¹`. -/
theorem isZero_rightDerived_fst {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] (q : ℕ) (hq : 1 ≤ q) :
    IsZero (((smallEtalePushforwardAb (pullback.fst f (lineMap k))).rightDerived q).obj
      ((smallEtalePullbackAb (pullback.snd f (lineMap k))).obj (lineΛ ℓ k))) := by
  have hN := ne_zero_of_isUnit' hℓ
  have hF : ∀ (t : GeometricPoint (Purity.affineLine k)) (a : (smallEtaleStalkAb t.hom).obj (lineΛ ℓ k)),
      ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(Spec (.of k), ⊤)) ∧ n • a = 0 := by
    intro t a
    refine ⟨ℓ, Nat.pos_of_ne_zero hN, ?_, ?_⟩
    · have : ((ℓ : ℤ) : Γ(Spec (.of k), ⊤)) = (Scheme.ΓSpecIso (.of k)).inv.hom (ℓ : k) := by simp
      rw [this]
      exact hℓ.map _
    · have := congrArg (fun φ => ((smallEtaleStalkAb t.hom).map φ).hom a) (nsmul_id_lineΛ (ℓ := ℓ) (k := k))
      simpa [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id] using this
  have hiso := Stacks.EtaleCohomology.SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth f
    (pullback.fst f (lineMap k)) (pullback.snd f (lineMap k)) (lineMap k) (IsPullback.of_hasPullback f (lineMap k))
    (lineΛ ℓ k) hF q
  have hsrc : IsZero ((smallEtalePullbackAb f).obj (((smallEtalePushforwardAb (lineMap k)).rightDerived q).obj (lineΛ ℓ k))) :=
    Functor.map_isZero _ (isZero_rightDerived_lineMap hℓ q hq)
  exact hsrc.of_iso (asIso ((higherBaseChangeMapAb f (lineMap k) (pullback.fst f (lineMap k))
    (pullback.snd f (lineMap k)) (IsPullback.of_hasPullback f (lineMap k)).w q).app (lineΛ ℓ k))).symm

/-- A geometrically irreducible morphism is geometrically connected. -/
theorem geometricallyConnected_of_geometricallyIrreducible {X Y : Scheme.{u}} (f : X ⟶ Y) [GeometricallyIrreducible f] :
    GeometricallyConnected f :=
  ⟨fun _ _ y _ fst snd h => by
    have := GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) y fst snd h
    exact IrreducibleSpace.connectedSpace _⟩

instance : GeometricallyConnected (lineMap k) := geometricallyConnected_of_geometricallyIrreducible _

/-- **Degree zero on `Spec k`**: for every abelian sheaf `G` on `Spec k`, the unit `G → g_* g⁻¹ G` of `g : 𝔸¹_k → Spec k` is an isomorphism
(bijective on global sections since `g` is flat, quasi-compact and geometrically connected, Stacks 0A3I, and global sections detect
isomorphisms on the spectrum of a separably closed field). -/
theorem isIso_unit_lineMap (G : Sheaf (Scheme.smallEtaleTopology (Spec (.of k))) AddCommGrpCat.{u + 1}) :
    IsIso ((etaleAbelianInverseImageDirectImageAdj.{u, 0} (lineMap k)).unit.app G) :=
  isIso_of_isIso_Γ_map_of_isSepClosed k _ (isIso_Γ_map_etaleAbelianUnit_of_flat (lineMap k) G)

end RH.ArrangementLemma1

end

#print axioms RH.ArrangementLemma1.isZero_rightDerived_fst
#print axioms RH.ArrangementLemma1.isIso_unit_lineMap
