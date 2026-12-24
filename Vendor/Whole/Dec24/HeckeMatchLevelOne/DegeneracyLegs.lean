import Vendor.FLT.Theorems.Thm_ModularCurve_heckeAlphaCIntegral_unconditional
import Vendor.FLT.Theorems.Thm_ModularCurve_heckeBetaCIntegral_unconditional

/-!
# The degeneracy legs at every level

The supersingular genus `RH.GluedGenus.ssGenus p K N …` and its doors (Ogg on the shtuka, the Čerednik–Drinfeld shtuka,
the glued genus, the mixed Eichler–Shimura chain) carry the binder
`hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC K N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K N ℓ).toRingHom.IsIntegral`.
`ModularCurve.heckeAlphaCIntegral_unconditional` and `ModularCurve.heckeBetaCIntegral_unconditional` state both
halves for every field and level; `heckeAlphaC_heckeBetaC_isIntegral` is that binder.
-/

set_option autoImplicit false

namespace RH.HeckeMatchLevelOne

open ModularCurve

/-- **The degeneracy legs are integral at every level.** For every field `K`, level `N` and `ℓ`, both degeneracy maps
`heckeAlphaC K N ℓ` and `heckeBetaC K N ℓ` of the Fermat tree's roof `charLDegeneracyRoof K N ℓ` are integral. On the
proof path: it is the binder `hlegs` of the supersingular genus and of every door built on it, at every `K` and `N`,
from the Fermat tree's `heckeAlphaCIntegral_unconditional` and `heckeBetaCIntegral_unconditional`. -/
theorem heckeAlphaC_heckeBetaC_isIntegral (K : Type*) [Field K] (N : ℕ) [NeZero N] :
    ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC K N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K N ℓ).toRingHom.IsIntegral :=
  fun ℓ _ => ⟨heckeAlphaCIntegral_unconditional K N ℓ, heckeBetaCIntegral_unconditional K N ℓ⟩

end RH.HeckeMatchLevelOne
