import Vendor.Whole.Nov21.ClosedPolynomial.ClosedPolynomial
import Vendor.Whole.Dec23.DeuringBridge.CMReductionSeven
import Vendor.Whole.Dec23.DeuringBridge.EpochSupersingular

/-!
# `hasse_3375`: the reduction to `√−7`, and the inert half

`RH.ClosedPolynomial.hasse_3375` (`Vendor/Whole/Nov21/ClosedPolynomial/ClosedPolynomial.lean`): for a prime `q ≥ 5`,
`q ≠ 7`, the Hasse coefficient `[x^{q−1}] (x³ − 35x − 98)^{(q−1)/2}` vanishes mod `q` exactly when `χ₋₇(q) = −1`. It is a
theorem since 2026-12-28. This file is the reduction of 2026-12-24 that it went through:

* `hasse_3375_of_sqrtNegSevenEnd`: the statement from `SqrtNegSevenEnd`, a rational endomorphism `γ` of
  `y² = x³ − 35x − 98` with `γ ∘ γ = [−7]`.
* `hasse_3375_inert`: the inert half from `RH.OggShtuka.hasse_f3375` alone.

`SqrtNegSevenEnd`, `chi7mZ_eq_neg_one_iff` and the ordinarity argument are in
`Vendor/Whole/Dec28/SqrtNegSeven/Cm7Split.lean` (same names), where `sqrtNegSevenEnd` proves the hypothesis: `γ = 2ω − 1`, `ω`
the 2-isogeny of the curve to itself (`RH.OggShtuka.exists_cm7_omega`). None of this uses RH.
-/

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve

namespace RH.SorryFill.ClosedPolynomial

/-- **The record's `hasse_3375` with `SqrtNegSevenEnd` as its one hypothesis.** For a prime `q ≥ 5`, `q ≠ 7`,
`[x^{q−1}] (x³ − 35x − 98)^{(q−1)/2} = 0` in `𝔽_q` exactly when `χ₋₇(q) = −1`. The inert half is
`RH.OggShtuka.hasse_f3375`; the split half is `hasse_cm7_ne_zero_of_sqrtNegSevenEnd`. Not RH. -/
theorem hasse_3375_of_sqrtNegSevenEnd (H : SqrtNegSevenEnd) (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (h7 : q ≠ 7) :
    RH.ClosedPolynomial.hasse q (RH.ClosedPolynomial.f3375 q) = 0 ↔ RH.LevelJoin.HeckeTwo.chi7mZ q = -1 := by
  have hq2 : q ≠ 2 := by omega
  rw [chi7mZ_eq_neg_one_iff q hq2 h7]
  unfold RH.ClosedPolynomial.hasse RH.ClosedPolynomial.f3375
  constructor
  · intro h hsq
    apply hasse_cm7_ne_zero_of_sqrtNegSevenEnd H hq2 h7 hsq
    rw [hasse_cm7_eq, h, mul_zero]
  · intro hns
    exact RH.OggShtuka.hasse_f3375 hns

/-- **The inert half of `hasse_3375`, unconditionally**: `χ₋₇(q) = −1` gives the vanishing (`RH.OggShtuka.hasse_f3375`
with `chi7mZ_eq_neg_one_iff`). Not RH. -/
theorem hasse_3375_inert (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (h7 : q ≠ 7) (hχ : RH.LevelJoin.HeckeTwo.chi7mZ q = -1) :
    RH.ClosedPolynomial.hasse q (RH.ClosedPolynomial.f3375 q) = 0 := by
  have hq2 : q ≠ 2 := by omega
  unfold RH.ClosedPolynomial.hasse RH.ClosedPolynomial.f3375
  exact RH.OggShtuka.hasse_f3375 ((chi7mZ_eq_neg_one_iff q hq2 h7).1 hχ)

example : type_of% @RH.ClosedPolynomial.hasse_3375 := hasse_3375_of_sqrtNegSevenEnd sqrtNegSevenEnd

end RH.SorryFill.ClosedPolynomial

#print axioms RH.SorryFill.ClosedPolynomial.hasse_3375_of_sqrtNegSevenEnd
#print axioms RH.SorryFill.ClosedPolynomial.hasse_3375_inert
