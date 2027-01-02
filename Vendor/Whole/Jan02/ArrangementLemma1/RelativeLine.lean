import Vendor.Whole.Jan02.ArrangementLemma1.AffineLine
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperPushforwardBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.SeparablyClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionHigherDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleDerivedSectionsRestriction
import StacksFrontier.Algebra.Homology.RightDerivedSecondEdgeEpi

/-!
# Lemma 1, the base, step (a): the higher direct images of `𝔸¹_k → Spec k` vanish

Tom, 2027-01-02: "Start step (a)".

For `k` algebraically closed, `ℓ` invertible in `k`, `g : 𝔸¹_k → Spec k` and `Λ = ℤ/ℓ`: `R^q g_* Λ = 0` for `q ≥ 1`.
* `q ≥ 2`: `Stacks.EtaleCohomology.Purity.isZero_rightDerived_pushforward_of_isSepClosed` (an affine morphism of relative dimension `≤ 1`
  over a separably closed field, Stacks 03SC).
* `q = 1`: the five-term sequence of `Γ ∘ g_*` (`Stacks.Cohomology.RightDerivedCoEdge.epi_secondEdge_app_one_of_isZero`) makes
  `Γ(R¹ g_* Λ)` a quotient of `H¹(𝔸¹, Λ) = 0` once `H²(Spec k, g_* Λ) = 0` (`cd(Spec k) = 0`,
  `etaleCohomologicalDimension_spec_le_zero_of_isSepClosed`); on `Spec k` a sheaf with no global sections is zero
  (`Stacks.EtaleCohomology.isIso_of_isIso_Γ_map_of_isSepClosed`).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor Stacks.EtaleCohomology.Purity
open ZeroObject

universe u

namespace RH.ArrangementLemma1

variable {ℓ : ℕ} {k : Type u} [Field k] [IsAlgClosed k] (hℓ : IsUnit (ℓ : k))

/-- `ℤ/ℓ` on the affine line, as an abelian sheaf. -/
abbrev lineΛ (ℓ : ℕ) (k : Type u) [Field k] : Sheaf (Purity.affineLine k).smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (etaleModuleUnderlyingAbelian (Purity.affineLine k) (ZMod ℓ)).obj (unitSheaf (X := Purity.affineLine k) ℓ)

/-- The structure morphism `g : 𝔸¹_k → Spec k`. -/
abbrev lineMap (k : Type u) [Field k] : Purity.affineLine k ⟶ Spec (.of k) := Purity.affineLine k ↘ Spec (.of k)

include hℓ in
/-- **`R^q g_* Λ = 0` for `q ≥ 2`.** -/
theorem isZero_rightDerived_lineMap_of_two_le (q : ℕ) (hq : 2 ≤ q) :
    IsZero (((smallEtalePushforwardAb (lineMap k)).rightDerived q).obj (lineΛ ℓ k)) := by
  have hN := ne_zero_of_isUnit' hℓ
  have hY : topologicalKrullDim (Purity.affineLine k) ≤ 1 :=
    (AlgebraicGeometry.topologicalKrullDim_affineSpace k (ULift.{u} (Fin 1))).le
  refine Purity.isZero_rightDerived_pushforward_of_isSepClosed k (𝟙 _) (lineMap k) hY (lineΛ ℓ k)
    (Nat.pos_of_ne_zero hN) ?_ q hq
  have h0 : ℓ • 𝟙 (unitSheaf (X := Purity.affineLine k) ℓ) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul]
  calc ℓ • 𝟙 (lineΛ ℓ k) = (etaleModuleUnderlyingAbelian (Purity.affineLine k) (ZMod ℓ)).map
        (ℓ • 𝟙 (unitSheaf (X := Purity.affineLine k) ℓ)) := by rw [CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
    _ = 0 := by rw [h0, CategoryTheory.Functor.map_zero]

include hℓ in
/-- **`R¹ g_* Λ = 0`**: by the five-term sequence, `Γ(R¹ g_* Λ)` is a quotient of `H¹(𝔸¹, Λ) = 0` since `H²(Spec k, g_* Λ) = 0`, and a
sheaf on `Spec k` with no global sections is zero. -/
theorem isZero_rightDerived_lineMap_one :
    IsZero (((smallEtalePushforwardAb (lineMap k)).rightDerived 1).obj (lineΛ ℓ k)) := by
  have hN := ne_zero_of_isUnit' hℓ
  let P := smallEtalePushforwardAb (lineMap k)
  let Q := Sheaf.Γ (Scheme.smallEtaleTopology (Spec (.of k))) AddCommGrpCat.{u + 1}
  have htor : Stacks.Torsion.torsionSheafProperty _ (P.obj (lineΛ ℓ k)) :=
    torsionSheafProperty_smallEtaleDirectImageAb.{0, u} (lineMap k) (lineΛ ℓ k)
      (torsionSheafProperty_etaleModuleForget_obj ℓ (Nat.pos_of_ne_zero hN) _ _)
  have hcd := AlgebraicGeometry.Scheme.etaleCohomologicalDimension_spec_le_zero_of_isSepClosed k
  have hb := AlgebraicGeometry.Scheme.isEtaleCohomologyBound_etaleCohomologicalDimension (Spec (.of k))
  have h2s : Subsingleton (Sheaf.H (P.obj (lineΛ ℓ k)) 2) := hb _ htor 2 (lt_of_le_of_lt hcd (by norm_num))
  have h2 : IsZero ((Q.rightDerived 2).obj (P.obj (lineΛ ℓ k))) :=
    (Stacks.Cohomology.GlobalSections.subsingleton_sheafH_iff_isZero_rightDerivedΓ.{0} _ _ _).1 h2s
  have hepi := Stacks.Cohomology.RightDerivedCoEdge.epi_secondEdge_app_one_of_isZero P Q (lineΛ ℓ k) h2
  have h1s : Subsingleton (Sheaf.H (lineΛ ℓ k) 1) :=
    @Equiv.subsingleton _ _ (extForgetSheafHAddEquiv (ZMod ℓ) (Purity.affineLine k) _ 1).toEquiv.symm
      (subsingleton_H_affineLine_one hℓ)
  have h1 : IsZero (((Sheaf.Γ (Scheme.smallEtaleTopology (Purity.affineLine k)) AddCommGrpCat.{u + 1}).rightDerived 1).obj
      (lineΛ ℓ k)) :=
    (Stacks.Cohomology.GlobalSections.subsingleton_sheafH_iff_isZero_rightDerivedΓ.{0} _ _ _).1 h1s
  have h1' : IsZero (((P ⋙ Q).rightDerived 1).obj (lineΛ ℓ k)) :=
    h1.of_iso ((Functor.rightDerivedIsoOfNatIso (smallEtalePushforwardAbGlobalSectionsIso (lineMap k)) 1).app _)
  have hQ : IsZero (Q.obj ((P.rightDerived 1).obj (lineΛ ℓ k))) :=
    IsZero.of_epi ((Stacks.Cohomology.RightDerivedCoEdge.secondEdge P Q 1).app (lineΛ ℓ k)) h1'
  have hiso : IsIso (Q.map (0 : (P.rightDerived 1).obj (lineΛ ℓ k) ⟶ 0)) :=
    ⟨⟨0, hQ.eq_of_src _ _, (Functor.map_isZero Q (isZero_zero _)).eq_of_src _ _⟩⟩
  have hφ := Stacks.EtaleCohomology.isIso_of_isIso_Γ_map_of_isSepClosed k _ hiso
  exact (isZero_zero _).of_iso (asIso (0 : (P.rightDerived 1).obj (lineΛ ℓ k) ⟶ 0))

include hℓ in
/-- **`R^q g_* Λ = 0` for every `q ≥ 1`**, `g : 𝔸¹_k → Spec k`. -/
theorem isZero_rightDerived_lineMap (q : ℕ) (hq : 1 ≤ q) :
    IsZero (((smallEtalePushforwardAb (lineMap k)).rightDerived q).obj (lineΛ ℓ k)) := by
  rcases Nat.lt_or_ge q 2 with h | h
  · obtain rfl : q = 1 := by omega
    exact isZero_rightDerived_lineMap_one hℓ
  · exact isZero_rightDerived_lineMap_of_two_le hℓ q h

end RH.ArrangementLemma1

end

#print axioms RH.ArrangementLemma1.isZero_rightDerived_lineMap
