import Vendor.FLT.Definitions.Def_ModularCurve_AtkinLehnerPartial
import Vendor.FLT.Definitions.Def_ModularCurve_HeckeOperator
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_exists_algEquiv_comp_heckeAlphaBar_eq_heckeBetaBar
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] ModularCurve.instIsDomainTensorProduct AlgebraicClosure.Rat.isGalois
attribute [-simp] ModularCurve.coe_baseChangeEquiv_apply ModularCurve.baseChangeHom_tmul

set_option autoImplicit false

open ModularCurve

theorem ModularCurve.exists_algEquiv_comp_heckeAlphaBar_eq_heckeBetaBar
    (L : Type*) [Field L] [Algebra ℚ L] (N ℓ : ℕ) [NeZero N] [NeZero ℓ]
    (σ : modularFunctionFieldFull (N * ℓ) ≃ₐ[ℚ] modularFunctionFieldFull (N * ℓ))
    (hσ : IsAtkinLehnerAutFull N ℓ σ) :
    ∃ τ : laurentBaseChange L (modularFunctionFieldFull (N * ℓ)) ≃ₐ[L]
        laurentBaseChange L (modularFunctionFieldFull (N * ℓ)),
      τ.toAlgHom.comp (heckeAlphaBar L N ℓ) = heckeBetaBar L N ℓ ∧
      τ.toAlgHom.comp (heckeBetaBar L N ℓ) = heckeAlphaBar L N ℓ := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_exists_algEquiv_comp_heckeAlphaBar_eq_heckeBetaBar.solution
