import Vendor.Whole.Dec30.OpenEnd.CuspForms
import Vendor.Whole.Dec30.OpenEnd.ArithmeticEcho

/-!
# Every echo leaks to one side: finite networks to many radii, the arithmetic echo to one line

Tom, 2026-12-30: "okay lets get crazy with it".

One statement for the three scatterers the tree now has, each with its cusp:

* the supersingular Hecke network at every prime level `p`, for every prime `ℓ ≠ p`, opened at any cell: every non-real resonance at
  `Re s ≤ ½`; on the critical line exactly the modes dark at the cell, the cusp forms (`RH.OpenEnd.CuspForms.every_level_cusp_forms`);
* the modular surface: every resonance of its echo `Λ(2s − 1)/Λ(2s)` in the strip on `Re s = ¼` (`RH.OpenEnd.ArithmeticEcho.modular_resonance`,
  by the Riemann hypothesis);
* every number field: the same line for its Dedekind zeta function (`number_field_resonance`, by OpenAI's theorem).

**What it teaches.** Every echo in the tree leaks to the same side of the critical line. The finite networks spread their
resonances, each mode at its own depth `|u|² = N/(q(N − M))` set by its weight at the cusp; the arithmetic echoes put every resonance
at one depth. Cusp forms on the line, everything else to the left: that is common to all three. One depth for every resonance is what
the Riemann hypothesis adds.

**Triviality check.** A conjunction of the three theorems by name (`type_of%`), so it says exactly what they say together.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.OneSide

/-- **Every echo leaks to one side**: the Hecke networks at every prime level (cusp forms on the line, every other non-real
resonance to its left), the modular surface (every resonance on `Re s = ¼`), and every number field (the same). -/
theorem one_side (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p)
    [NeZero (ℓ : ℕ)]
    (hαc : (ModularCurve.heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (ModularCurve.heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    type_of% (RH.OpenEnd.CuspForms.every_level_cusp_forms p hp A hA ℓ hℓp hαc hβc) ∧
      (∀ {s : ℂ}, 0 < s.re → s.re < 1 / 2 → completedRiemannZeta (2 * s) = 0 → s.re = 1 / 4) ∧
      ∀ (K : Type) [Field K] [NumberField K], type_of% (RH.OpenEnd.ArithmeticEcho.number_field_resonance K) :=
  ⟨RH.OpenEnd.CuspForms.every_level_cusp_forms p hp A hA ℓ hℓp hαc hβc,
    fun h0 h1 h => RH.OpenEnd.ArithmeticEcho.modular_resonance h0 h1 h,
    fun K _ _ => RH.OpenEnd.ArithmeticEcho.number_field_resonance K⟩

end RH.OpenEnd.OneSide
