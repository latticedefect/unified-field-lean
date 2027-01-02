import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.KummerFlagClass
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.PrincipalDivisor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.LocalPurityGluing
import StacksFrontier.CategoryTheory.Abelian.ExtAdjunction

/-!
# Lemma 1, the Gysin step: removing a principal smooth divisor multiplies the cohomology by at most that of the divisor

Tom, 2027-01-02: "Start Lemma 1".

Lichtman's Lemma 1 bounds `dim Hⁱ(U, 𝔽₂) ≤ C(M, i)` for the complement `U` of `M` hyperplanes, by removing them one at a time. One step:
`k` algebraically closed, `ℓ` invertible in `k`, `Λ = ℤ/ℓ`, `φ : X ⟶ 𝔸¹_k` smooth, `T = φ⁻¹(0)` and `U = φ⁻¹(𝔾_m)`. Then

  `#H^{q+1}(U) ≤ #H^{q+1}(X) · #Hᵠ(T)`,  `#H⁰(U) ≤ #H⁰(X)`,

cohomology being `Hᵠ(Y) = Extᵠ(Λ_Y, Λ_Y)` in sheaves of `Λ`-modules on `Y_étale`, as in the port's Kummer classes. With `ℓ` prime the
cardinalities are `ℓ^{dim}`, so this is `dim H^{q+1}(U) ≤ dim H^{q+1}(X) + dim Hᵠ(T)`.

The proof is the long exact sequence of `Ext(−, Λ_X)` along `0 → j_! j⁻¹ Λ_X → Λ_X → i_* i⁻¹ Λ_X → 0` (Tag 095L,
`Stacks.EtaleCohomology.KummerFlag.divisorShortComplex_shortExact`; Mathlib's `Ext.contravariant_sequence_exact₁`), read through
* extension by zero: `Extᵠ_X(j_! A, B) ≅ Extᵠ_U(A, j⁻¹ B)` (`Stacks.ExtAdjunction.extMap_bijective`), so the first term is `Hᵠ(U)`;
* purity: `Ext^{q+2}_X(i_* G, Λ_X) ≅ Extᵠ_T(G, Λ_T)`, and `Ext¹_X(i_* G, Λ_X) = 0`
  (`Stacks.EtaleCohomology.Purity.exists_ext_purity_principalDivisor`, SGA 4 XVI 3.7), so the third is `Hᵠ(T)`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor Stacks.EtaleCohomology.Purity

universe u

namespace RH.ArrangementLemma1

/-! ## Counting along an exact sequence -/

/-- **In an exact `A → B → C`, `#B ≤ #A · #C`**, when `A` and `C` are finite; and then `B` is finite. -/
theorem card_le_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (r : A →+ B) (δ : B →+ C) (h : ∀ b, δ b = 0 → ∃ a, r a = b) [Finite A] [Finite C] :
    Finite B ∧ Nat.card B ≤ Nat.card A * Nat.card C := by
  have hker : δ.ker ≤ r.range := fun b hb => (h b hb).imp fun a ha => ha
  have : Finite r.range := Finite.of_surjective _ (AddMonoidHom.rangeRestrict_surjective r)
  have hfk : Finite δ.ker := Finite.of_injective _ (AddSubgroup.inclusion_injective hker)
  have hk : Nat.card δ.ker ≤ Nat.card A :=
    (Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective hker)).trans
      (Nat.card_le_card_of_surjective _ (AddMonoidHom.rangeRestrict_surjective r))
  have e := (QuotientAddGroup.quotientKerEquivRange δ).toEquiv
  have hfq : Finite (B ⧸ δ.ker) := Finite.of_equiv _ e.symm
  have hq : Nat.card (B ⧸ δ.ker) ≤ Nat.card C := by
    rw [Nat.card_congr e]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  have hB := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup δ.ker
  have hpos : 0 < Nat.card B := by
    rw [hB]
    exact Nat.mul_pos Nat.card_pos Nat.card_pos
  refine ⟨Nat.finite_of_card_ne_zero hpos.ne', ?_⟩
  rw [hB, mul_comm]
  exact Nat.mul_le_mul hk hq

section Ext

variable {C : Type*} [Category C] [Abelian C] [HasExt C]

/-- `Ext` does not see an isomorphism in the first variable. -/
def extEquivLeft {A A' : C} (e : A ≅ A') (B : C) (n : ℕ) : Ext A B n ≃ Ext A' B n where
  toFun x := (Ext.mk₀ e.inv).comp x (zero_add n)
  invFun y := (Ext.mk₀ e.hom).comp y (zero_add n)
  left_inv x := by
    dsimp only
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.mk₀_id_comp]
  right_inv y := by
    dsimp only
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.mk₀_id_comp]

/-- `Ext` does not see an isomorphism in the second variable. -/
def extEquivRight (A : C) {B B' : C} (e : B ≅ B') (n : ℕ) : Ext A B n ≃ Ext A B' n where
  toFun x := x.comp (Ext.mk₀ e.hom) (add_zero n)
  invFun y := y.comp (Ext.mk₀ e.inv) (add_zero n)
  left_inv x := by
    dsimp only
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.comp_mk₀_id]
  right_inv y := by
    dsimp only
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, e.inv_hom_id, Ext.comp_mk₀_id]

end Ext

/-! ## The Gysin step -/

/-- **`Hᵠ(Y, ℤ/ℓ) = Extᵠ(Λ_Y, Λ_Y)`.** -/
abbrev H (ℓ : ℕ) (Y : Scheme.{u}) (q : ℕ) : Type _ := Ext (unitSheaf (X := Y) ℓ) (unitSheaf (X := Y) ℓ) q

variable {ℓ : ℕ} {k : Type u} [Field k] [IsAlgClosed k] (hℓ : IsUnit (ℓ : k))
  {X T : Scheme.{u}} (φ : X ⟶ Purity.affineLine k) [Smooth φ] (i : T ⟶ X) [IsClosedImmersion i]
  (ψ : T ⟶ Spec (.of k)) (hT : IsPullback i ψ φ (Purity.origin k))

/-- The sequence `0 → j_! j⁻¹ Λ_X → Λ_X → i_* i⁻¹ Λ_X → 0`, `j : U = φ⁻¹(𝔾_m) ⟶ X`, `i : T ⟶ X`. -/
abbrev gysinSC : ShortComplex (EtaleModules.{u, 0} (ZMod ℓ) X) :=
  KummerFlag.divisorShortComplex (N := ℓ) (Purity.complementOpen φ).ι i (Purity.range_complementOpen_ι φ i ψ hT)

theorem gysinSC_shortExact : (gysinSC (ℓ := ℓ) φ i ψ hT).ShortExact :=
  KummerFlag.divisorShortComplex_shortExact _ _ _

/-- **The first term is the cohomology of the complement**: `Extᵠ_X(j_! j⁻¹ Λ_X, Λ_X) ≃ Hᵠ(U)`. -/
def extOpenEquiv (q : ℕ) :
    Ext (gysinSC (ℓ := ℓ) φ i ψ hT).X₁ (unitSheaf (X := X) ℓ) q ≃ H ℓ (Purity.complementOpen φ).toScheme q :=
  let adj := etaleModuleExtensionByZeroAdj.{u, 0} (ZMod ℓ) (Purity.complementOpen φ).ι
  let e := Purity.unitSheafRestrictionIso (N := ℓ) (Purity.complementOpen φ)
  (Equiv.ofBijective _ (Stacks.ExtAdjunction.extMap_bijective adj
    ((etaleModuleRestriction.{u, 0} (ZMod ℓ) (Purity.complementOpen φ).ι).obj (unitSheaf (X := X) ℓ))
    (unitSheaf (X := X) ℓ) q)).symm.trans ((extEquivLeft e _ q).trans (extEquivRight _ e q))

/-- `i⁻¹ Λ_X ≅ Λ_T`. -/
def inverseImageUnitIso :
    (etaleModuleInverseImage.{u, 0} (ZMod ℓ) i).obj (unitSheaf (X := X) ℓ) ≅ unitSheaf (X := T) ℓ :=
  (etaleModuleInverseImageConstantIso.{u, 0} (ZMod ℓ) i).app (ModuleCat.of (ZMod ℓ) (ULift.{u + 1} (ZMod ℓ)))

include hℓ in
/-- **The third term is the cohomology of the divisor, two degrees down**: `Ext^{q+2}_X(i_* i⁻¹ Λ_X, Λ_X) ≃ Hᵠ(T)` (purity). -/
def extClosedEquiv (q : ℕ) :
    Ext (gysinSC (ℓ := ℓ) φ i ψ hT).X₃ (unitSheaf (X := X) ℓ) (q + 2) ≃ H ℓ T q :=
  (Equiv.ofBijective _ ((Purity.exists_ext_purity_principalDivisor hℓ φ i ψ hT).choose_spec.1
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) i).obj (unitSheaf (X := X) ℓ)) q)).symm.trans
    (extEquivLeft (inverseImageUnitIso (ℓ := ℓ) i) _ q)

include hℓ in
/-- **`Ext¹_X(i_* i⁻¹ Λ_X, Λ_X) = 0`** (purity). -/
theorem subsingleton_extClosed_one :
    Subsingleton (Ext (gysinSC (ℓ := ℓ) φ i ψ hT).X₃ (unitSheaf (X := X) ℓ) 1) :=
  (Purity.exists_ext_purity_principalDivisor hℓ φ i ψ hT).choose_spec.2
    ((etaleModuleInverseImage.{u, 0} (ZMod ℓ) i).obj (unitSheaf (X := X) ℓ)) 1 (by norm_num)

include hℓ hT in
/-- **The Gysin step**: `#H^{q+1}(U) ≤ #H^{q+1}(X) · #Hᵠ(T)`, and `H^{q+1}(U)` is finite when the two on the right are. -/
theorem card_H_complement_le_succ (q : ℕ) [Finite (H ℓ X (q + 1))] [Finite (H ℓ T q)] :
    Finite (H ℓ (Purity.complementOpen φ).toScheme (q + 1)) ∧
      Nat.card (H ℓ (Purity.complementOpen φ).toScheme (q + 1)) ≤
        Nat.card (H ℓ X (q + 1)) * Nat.card (H ℓ T q) := by
  set S := gysinSC (ℓ := ℓ) φ i ψ hT
  have hS := gysinSC_shortExact (ℓ := ℓ) φ i ψ hT
  have : Finite (Ext S.X₂ (unitSheaf (X := X) ℓ) (q + 1)) := inferInstanceAs (Finite (H ℓ X (q + 1)))
  have : Finite (Ext S.X₃ (unitSheaf (X := X) ℓ) (q + 2)) :=
    Finite.of_equiv _ (extClosedEquiv hℓ φ i ψ hT q).symm
  obtain ⟨hfin, hle⟩ := card_le_of_exact
    ((Ext.mk₀ S.f).precomp (unitSheaf (X := X) ℓ) (zero_add (q + 1)))
    (hS.extClass.precomp (unitSheaf (X := X) ℓ) (show 1 + (q + 1) = q + 2 by omega))
    (fun x hx => Ext.contravariant_sequence_exact₁ hS _ x (show 1 + (q + 1) = q + 2 by omega) hx)
  refine ⟨Finite.of_equiv _ (extOpenEquiv φ i ψ hT (q + 1)), ?_⟩
  rw [← Nat.card_congr (extOpenEquiv φ i ψ hT (q + 1)), ← Nat.card_congr (extClosedEquiv hℓ φ i ψ hT q)]
  exact hle

include hℓ hT in
/-- **The Gysin step in degree zero**: `#H⁰(U) ≤ #H⁰(X)`. -/
theorem card_H_complement_le_zero [Finite (H ℓ X 0)] :
    Finite (H ℓ (Purity.complementOpen φ).toScheme 0) ∧
      Nat.card (H ℓ (Purity.complementOpen φ).toScheme 0) ≤ Nat.card (H ℓ X 0) := by
  set S := gysinSC (ℓ := ℓ) φ i ψ hT
  have hS := gysinSC_shortExact (ℓ := ℓ) φ i ψ hT
  have : Finite (Ext S.X₂ (unitSheaf (X := X) ℓ) 0) := inferInstanceAs (Finite (H ℓ X 0))
  have hsub := subsingleton_extClosed_one hℓ φ i ψ hT
  have : Finite (Ext S.X₃ (unitSheaf (X := X) ℓ) 1) := Finite.of_subsingleton
  obtain ⟨hfin, hle⟩ := card_le_of_exact
    ((Ext.mk₀ S.f).precomp (unitSheaf (X := X) ℓ) (zero_add 0))
    (hS.extClass.precomp (unitSheaf (X := X) ℓ) (show 1 + 0 = 1 by omega))
    (fun x hx => Ext.contravariant_sequence_exact₁ hS _ x (show 1 + 0 = 1 by omega) hx)
  refine ⟨Finite.of_equiv _ (extOpenEquiv φ i ψ hT 0), ?_⟩
  rw [← Nat.card_congr (extOpenEquiv φ i ψ hT 0)]
  calc Nat.card (Ext S.X₁ (unitSheaf (X := X) ℓ) 0) ≤ Nat.card (Ext S.X₂ (unitSheaf (X := X) ℓ) 0) *
        Nat.card (Ext S.X₃ (unitSheaf (X := X) ℓ) 1) := hle
    _ = Nat.card (H ℓ X 0) := by
      have h1 : Nat.card (Ext S.X₃ (unitSheaf (X := X) ℓ) 1) = 1 := Nat.card_eq_one_iff_unique.2 ⟨hsub, ⟨0⟩⟩
      rw [h1, mul_one]; rfl

end RH.ArrangementLemma1

end

#print axioms RH.ArrangementLemma1.card_H_complement_le_succ
#print axioms RH.ArrangementLemma1.card_H_complement_le_zero
