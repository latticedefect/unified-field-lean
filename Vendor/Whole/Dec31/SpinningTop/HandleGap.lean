import Vendor.Whole.Dec31.SpinningTop.CircleHandle
import Vendor.Whole.Dec13.BoostRotation.BoostRotation

/-!
# The handle's gap is the tree's gap

Tom, 2026-12-31: "well does it tell us about the guage theory", "yes prove handle_gap".

At an odd prime `ℓ` where a top with whole moments and spin is on the level of no axis, its Euler factor is `(1 − αX)(1 − ᾱX)` with `|α| = √ℓ` (`factor_turn`), and its trace `λ = α + ᾱ` is real.

* **`handle_gap`**: `λ = 2√ℓ cos θ` for a real angle `θ`, a rotation; the handle's pair `(1, ℓ)` has trace `ℓ + 1 = 2√ℓ cosh η`, `η = ½ log ℓ`, a boost (`racket_pair`); and their difference is
  `(ℓ + 1) − λ = 2√ℓ (cosh η − cos θ) ≥ (√ℓ − 1)² > 0`.

These are `RH.BoostRotation`'s `angle_of_ramanujan`, `vacuum_eq`, `gap_eq`, `gap_ge` and `gap_pos`: the gap of the class walk of ym_gap (its `strong_gap` at `q = 3`) and of the rank-16 genus, the `Δ = (√q − 1)²` of `dag/YM_MAP.md`.

**What it teaches.** The racket's handle is the vacuum of the gauge network and the moving body is its matter. The handle boosts at the rapidity `½ log ℓ`, the body turns, and the lag between the two is the gap at strong coupling, the same
number at every prime and every body.

**Not here.** Weak coupling. This is one prime and one body; the open step of the gap, from the network to the lattice `ℤ⁴` at large `β`, is not touched.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open Polynomial ComplexConjugate Real
open RH.BoostRotation (rapidity)

/-- **The handle's gap.** At an odd prime `ℓ` where the top is on the level of no axis: the body's Frobenius turns, the handle's pair boosts, and the trace between them is at least `(√ℓ − 1)²`. -/
theorem handle_gap {a b c x y z : ℤ} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hfree : ¬ (ℓ : ℤ) ∣ legA a b c x y z * legB a b c x y z * (legA a b c x y z + legB a b c x y z)) :
    ∃ α : ℂ, ‖α‖ = √(ℓ : ℝ) ∧ (∀ T : ℂ, (factor (topQ a b c x y z) ℓ).eval₂ (Int.castRingHom ℂ) T = (1 - α * T) * (1 - conj α * T)) ∧
      α + conj α = ((2 * α.re : ℝ) : ℂ) ∧
      (∃ θ : ℝ, 2 * α.re = 2 * √(ℓ : ℝ) * cos θ ∧ ((ℓ : ℝ) + 1) - 2 * α.re = 2 * √(ℓ : ℝ) * (cosh (rapidity ℓ) - cos θ)) ∧
      (1 - Polynomial.C (1 : ℤ) * X) * (1 - Polynomial.C ((1 : ℤ) * ℓ) * X) = 1 - Polynomial.C ((1 : ℤ) * (ℓ + 1)) * X + Polynomial.C (ℓ : ℤ) * X ^ 2 ∧
      (ℓ : ℝ) + 1 = 2 * √(ℓ : ℝ) * cosh (rapidity ℓ) ∧
      (√(ℓ : ℝ) - 1) ^ 2 ≤ ((ℓ : ℝ) + 1) - 2 * α.re ∧ 0 < ((ℓ : ℝ) + 1) - 2 * α.re := by
  obtain ⟨α, hα, hf⟩ := factor_turn hℓ2 hfree
  have hq : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.out.pos
  have h1 : (ℓ : ℝ) ≠ 1 := by exact_mod_cast hℓ.out.one_lt.ne'
  have hR : |2 * α.re| ≤ 2 * √(ℓ : ℝ) := by
    rw [abs_mul, abs_two, ← hα]; exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm α) zero_le_two
  have hR' : 2 * α.re ≤ 2 * √(ℓ : ℝ) := (le_abs_self _).trans hR
  obtain ⟨θ, hθ⟩ := RH.BoostRotation.angle_of_ramanujan hq hR
  refine ⟨α, hα, hf, Complex.add_conj α, ⟨θ, hθ, by rw [hθ]; exact RH.BoostRotation.gap_eq hq θ⟩, (racket_pair hℓ.out).1,
    RH.BoostRotation.vacuum_eq hq, RH.BoostRotation.gap_ge hq hR', RH.BoostRotation.gap_pos hq h1 hR'⟩

end RH.SpinningTop
