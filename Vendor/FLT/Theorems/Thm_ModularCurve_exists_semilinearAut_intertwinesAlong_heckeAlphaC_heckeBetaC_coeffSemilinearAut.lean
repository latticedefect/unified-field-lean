import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_CharLDegeneracyHecke
import Vendor.FLT.Definitions.Def_ModularCurve_CoeffSemilinearAut
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_exists_semilinearAut_intertwinesAlong_heckeAlphaC_heckeBetaC_coeffSemilinearAut
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
open AlgebraicCurve ModularCurve

theorem ModularCurve.exists_semilinearAut_intertwinesAlong_heckeAlphaC_heckeBetaC_coeffSemilinearAut
    (N ℓ : ℕ) [NeZero N] [NeZero ℓ] {k : Type*} [Field k] (τ : k ≃+* k) :
    ∃ g' : SemilinearAut k ↥(charLDegeneracyRoof k N ℓ),
      SemilinearAut.IntertwinesAlong (heckeAlphaC k N ℓ).toRingHom (coeffSemilinearAut N τ) g' ∧
      SemilinearAut.IntertwinesAlong (heckeBetaC k N ℓ).toRingHom (coeffSemilinearAut N τ) g' := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_exists_semilinearAut_intertwinesAlong_heckeAlphaC_heckeBetaC_coeffSemilinearAut.solution
