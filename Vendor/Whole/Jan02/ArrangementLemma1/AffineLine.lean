import Vendor.Whole.Jan02.ArrangementLemma1.Gysin
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.AffineLineRootsOfUnity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.AffineCurve
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.WeilPairingCurve
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionCoefficientsDirectSums
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleExtForgetPullback
import StacksFrontier.AlgebraicGeometry.ProjectiveCurve.Basic

/-!
# Lemma 1, the base: `Hᵠ(𝔸¹_k, ℤ/ℓ) = 0` for `q ≥ 1`

Tom, 2027-01-02: "Go on".

For `k` algebraically closed and `ℓ` invertible in `k`: `Ext¹` and `Ext²` of `ℤ/ℓ` on the affine line vanish, through `ℤ/ℓ ≅ μ_ℓ`
(`Stacks.Picard.extRootsOfUnityAddEquiv`) and the port's `H¹(𝐀¹, μ_ℓ) = H²(𝐀¹, μ_ℓ) = 0`
(`Stacks.EtaleCohomology.Purity.subsingleton_sheafH_one_rootsOfUnity_affineLine`, `…_two_…`).

* **`subsingleton_H_affineLine_one`**, **`subsingleton_H_affineLine_two`**.
* **`subsingleton_H_affineLine_of_two_le`**: `Hᵠ(𝔸¹_k, ℤ/ℓ) = 0` for `q ≥ 2`, from `cd(𝔸¹_k) ≤ 1` (`etaleCohomologicalDimension_le_one_of_isSepClosed`,
  Stacks 0F0S) and `Extᵠ_Λ(Λ, Λ) ≃ Hᵠ(𝔸¹, ℤ/ℓ)` (`extForgetSheafHAddEquiv`).
* **`subsingleton_H_affineLine`**: every `q ≥ 1`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor Stacks.EtaleCohomology.Purity

universe u

namespace RH.ArrangementLemma1

variable {ℓ : ℕ} {k : Type u} [Field k] [IsAlgClosed k] (hℓ : IsUnit (ℓ : k))

include hℓ in
theorem exists_primitiveRoot : ∃ ζ : k, IsPrimitiveRoot ζ ℓ := by
  have : NeZero (ℓ : k) := ⟨hℓ.ne_zero⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot k ℓ

include hℓ in
theorem ne_zero_of_isUnit' : ℓ ≠ 0 := by
  rintro rfl
  simp at hℓ

include hℓ in
/-- **`H¹(𝔸¹_k, ℤ/ℓ) = 0`.** -/
theorem subsingleton_H_affineLine_one : Subsingleton (H ℓ (Purity.affineLine k) 1) := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot hℓ
  have hN := ne_zero_of_isUnit' hℓ
  have h := subsingleton_sheafH_one_rootsOfUnity_affineLine k (Nat.pos_of_ne_zero hN) hℓ
  exact @Equiv.subsingleton _ _ (Stacks.Picard.extRootsOfUnityAddEquiv (Purity.affineLine k ↘ Spec (.of k)) hζ hN 1).toEquiv h

include hℓ in
/-- **`H²(𝔸¹_k, ℤ/ℓ) = 0`.** -/
theorem subsingleton_H_affineLine_two : Subsingleton (H ℓ (Purity.affineLine k) 2) := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot hℓ
  have hN := ne_zero_of_isUnit' hℓ
  have h := subsingleton_sheafH_two_rootsOfUnity_affineLine k (Nat.pos_of_ne_zero hN) hℓ
  exact @Equiv.subsingleton _ _ (Stacks.Picard.extRootsOfUnityAddEquiv (Purity.affineLine k ↘ Spec (.of k)) hζ hN 2).toEquiv h

include hℓ in
/-- **`Hᵠ(𝔸¹_k, ℤ/ℓ) = 0` for `q ≥ 2`**: affine curves over an algebraically closed field have cohomological dimension `≤ 1`. -/
theorem subsingleton_H_affineLine_of_two_le (q : ℕ) (hq : 2 ≤ q) : Subsingleton (H ℓ (Purity.affineLine k) q) := by
  have hN := ne_zero_of_isUnit' hℓ
  have hY : topologicalKrullDim (Purity.affineLine k) ≤ 1 :=
    (AlgebraicGeometry.topologicalKrullDim_affineSpace k (ULift.{u} (Fin 1))).le
  have hcd := AlgebraicGeometry.Scheme.etaleCohomologicalDimension_le_one_of_isSepClosed (Ω := k)
    (Purity.affineLine k ↘ Spec (.of k)) hY
  have hb := AlgebraicGeometry.Scheme.isEtaleCohomologyBound_etaleCohomologicalDimension (Purity.affineLine k)
  have htor := torsionSheafProperty_etaleModuleForget_obj ℓ (Nat.pos_of_ne_zero hN) (Purity.affineLine k)
    (unitSheaf (X := Purity.affineLine k) ℓ)
  have hlt : AlgebraicGeometry.Scheme.etaleCohomologicalDimension (Purity.affineLine k) < (q : ℕ∞) :=
    lt_of_le_of_lt hcd (by exact_mod_cast hq)
  have hsub := hb _ htor q hlt
  exact @Equiv.subsingleton _ _ (extForgetSheafHAddEquiv (ZMod ℓ) (Purity.affineLine k) _ q).toEquiv hsub

include hℓ in
/-- **`Hᵠ(𝔸¹_k, ℤ/ℓ) = 0` for every `q ≥ 1`.** -/
theorem subsingleton_H_affineLine (q : ℕ) (hq : 1 ≤ q) : Subsingleton (H ℓ (Purity.affineLine k) q) := by
  rcases Nat.lt_or_ge q 2 with h | h
  · obtain rfl : q = 1 := by omega
    exact subsingleton_H_affineLine_one hℓ
  · exact subsingleton_H_affineLine_of_two_le hℓ q h

end RH.ArrangementLemma1

end

#print axioms RH.ArrangementLemma1.subsingleton_H_affineLine_one
#print axioms RH.ArrangementLemma1.subsingleton_H_affineLine_two
#print axioms RH.ArrangementLemma1.subsingleton_H_affineLine
