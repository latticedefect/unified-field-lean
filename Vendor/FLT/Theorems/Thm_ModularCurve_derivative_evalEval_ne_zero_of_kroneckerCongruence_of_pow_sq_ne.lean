import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_KroneckerTransport
import Vendor.FLT.Definitions.Def_ModularCurve_PhiGen
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularCurve_derivative_evalEval_ne_zero_of_kroneckerCongruence_of_pow_sq_ne
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

open Polynomial ModularCurve

theorem ModularCurve.derivative_evalEval_ne_zero_of_kroneckerCongruence_of_pow_sq_ne
    (ℓ : ℕ) [Fact ℓ.Prime] (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)
    (k : Type*) [Field k] [CharP k ℓ] (b : k) (hb : b ^ (ℓ ^ 2) ≠ b) :
    (Polynomial.derivative (data.Φ.map (Polynomial.mapRingHom (Int.castRingHom k)))).evalEval b (b ^ ℓ) ≠ 0 ∧
    (Polynomial.derivative ((swapBivar data.Φ).map (Polynomial.mapRingHom (Int.castRingHom k)))).evalEval b (b ^ ℓ) ≠ 0 := by p2m_exact_reverting @_root_.P2MW.S_ModularCurve_derivative_evalEval_ne_zero_of_kroneckerCongruence_of_pow_sq_ne.solution
