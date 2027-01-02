import Vendor.Whole.Jan01.ZerosBalance.LeftOrder
import Vendor.Whole.Dec30.BrandtCommute.EigenformEveryLevel

/-!
# The two endomorphism theorems at `11` with no instance hypothesis

Tom, 2027-01-02: "close the open items" (item 4b of `dag/plans/2027-01-02_balance_open_items_todo.md`).

`end_eq_O` and `end_eq_leftOrder` took the residue field's algebraic closedness, characteristic, `ZMod 11`-algebra structure and
algebraicity over `𝔽₁₁` as instance hypotheses. Here they are derived for the residue field of any valuation subring of `ℚ̄` over
`11`: algebraically closed (`RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed`), of characteristic `11`
(`ValuationSubring.charP_residueField_of_liesOverPrime_def`), a `ZMod 11`-algebra (`ZMod.algebra`), algebraic over it
(`RH.BrandtCommute.residue_isAlgebraic`).

* **`end_1728`**: every elliptic curve with `j = 1728` over that field has endomorphism ring `O` (`Lam1 2`, basis `vO`).
* **`end_0`**: every elliptic curve with `j = 0` has endomorphism ring `O_L(I)`, with basis `vL` and six units.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ZerosBalance.Deuring

open RH.ZerosBalance.Eleven RH.Thesis.Ricci.CMOrders QuaternionAlgebra

/-- **`End(E) ≅ O` for every curve with `j = 1728`, over the residue field of any place of `ℚ̄` over `11`.** -/
theorem end_1728 (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 11)
    (W : WeierstrassCurve (IsLocalRing.ResidueField A)) [W.IsElliptic] (hW : W.j = 1728) :
    ∃ θW : ↥(WeierstrassCurve.rationalEndSubring (IsLocalRing.ResidueField A) W) →+* B,
      Function.Injective θW ∧ Set.range θW = (Submodule.span ℤ (Set.range vO) : Set B) := by
  classical
  haveI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  haveI : CharP (IsLocalRing.ResidueField A) 11 := ValuationSubring.charP_residueField_of_liesOverPrime_def (by norm_num) hA
  letI := ZMod.algebra (IsLocalRing.ResidueField A) 11
  haveI := RH.BrandtCommute.residue_isAlgebraic 11 A hA
  obtain ⟨θW, h1, h2⟩ := end_eq_O A hA W hW
  refine ⟨θW, h1, ?_⟩
  rw [h2, vO]
  exact (congrArg (fun S : Submodule ℤ (RH.Thesis.Ricci.CMOrders.BB 2) => (S : Set (RH.Thesis.Ricci.CMOrders.BB 2)))
    (RH.CdBalance.span_vLam1 2)).symm

/-- **`End(E) ≅ O_L(I)` for every curve with `j = 0`**, `O_L(I) = ⟨−½ + ¼i − ¼k, −1, −½ + i + ½j, 2i⟩`, over the residue field
of any place of `ℚ̄` over `11`. -/
theorem end_0 (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime 11)
    (W : WeierstrassCurve (IsLocalRing.ResidueField A)) [W.IsElliptic] (hW : W.j = 0) :
    ∃ θW : ↥(WeierstrassCurve.rationalEndSubring (IsLocalRing.ResidueField A) W) →+* B,
      Function.Injective θW ∧ Set.range θW = (Submodule.span ℤ (Set.range vL) : Set B) := by
  classical
  haveI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  haveI : CharP (IsLocalRing.ResidueField A) 11 := ValuationSubring.charP_residueField_of_liesOverPrime_def (by norm_num) hA
  letI := ZMod.algebra (IsLocalRing.ResidueField A) 11
  haveI := RH.BrandtCommute.residue_isAlgebraic 11 A hA
  obtain ⟨θW, h1, h2⟩ := end_eq_leftOrder A hA W hW
  exact ⟨θW, h1, by rw [h2, leftOrder_eq_span]⟩

/-- **The two supersingular curves at `11` and their endomorphism rings, with their units**: `O` with `4` units for `j = 1728`,
`O_L(I)` with `6` for `j = 0`. -/
theorem two_curves :
    type_of% @end_1728 ∧ type_of% @end_0 ∧ RH.EichlerTrace.unitCount (Lam1 2) = 4 ∧
      RH.EichlerTrace.unitCount leftOrder = 6 :=
  ⟨@end_1728, @end_0, unitCount_O, unitCount_leftOrder⟩

end RH.ZerosBalance.Deuring
