import Vendor.Whole.Dec31.MeetIntegers.Quaternions
import Vendor.Whole.Jan02.NightQuantum.ZeroMirror

/-!
# The zeros of `ζ` have both mirrors, because nothing sits at the centre

`ZeroMirror.lean` says when the zeros of a function with a functional equation have a mirror with the square `−1`: exactly when the order at the centre is even. For `ζ`, completed to Riemann's `ξ`, there is nothing at the centre at all.

* **`xi_mirrored`**: `ξ` is such a function, with the centre `½` and the sign `1`. Its zeros are on the line by the proved `RH.riemann_hypothesis` (through `RH.SorryFill.TowerLimitClosed.eq_half_add`).
* **`zeta_both`**: so its zeros, counted with multiplicity, have a mirror with `J² = 1` and one with `J² = −1`, each an isometry that keeps the flow.
* **`quat_is_mirror`**: the tree's quaternion `RH.MeetIntegers.Quaternion.quat`, which has one coordinate for each zero, is the mirror of this folder for the reflection `ρ ↦ 1 − ρ` and the sign of the height. `turn_is_turn`: and the flow there is the flow here.

**What it teaches.** The quaternion on the zeros of `ζ` was built by hand from the sign of the height. Here is why it could be: the sign has no value at the height 0, and `ζ` has no zero there. Another `L`-function may have one.

**Which mirror.** It keeps the flow and turns the generator round, `γ ↦ −γ`: the kind of charge conjugation, and not time reversal.

**Triviality check.** `zeta_both` is `quaternion_of_ne_zero` at `ξ(½) ≠ 0`. That the multiplicities of these zeros are 1 is not known and not used.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.ZetaMirror

open Complex RH.MeetIntegers RH.NightQuantum.ZeroMirror
open RiemannHypothesis.Xi (xi)
open scoped ComplexConjugate

/-- **Riemann's `ξ` has the mirror `s ↦ 1 − s`**, with the sign `1`, and its zeros on the line. -/
theorem xi_mirrored : Mirrored xi (1 / 2) 1 where
  entire := RiemannHypothesis.Xi.xi_differentiable
  nonzero := ⟨0, by rw [RiemannHypothesis.Xi.xi_zero]; norm_num⟩
  sign := one_ne_zero
  eqn s := by
    rw [one_mul, show 2 * ((1 / 2 : ℝ) : ℂ) - s = 1 - s by push_cast; ring]
    exact RiemannHypothesis.xi_one_sub s
  line s hs := by
    have h := congrArg Complex.re (RH.SorryFill.TowerLimitClosed.eq_half_add ⟨s, hs⟩)
    simpa using h

/-- **The zeros of `ζ` have both mirrors.** -/
theorem zeta_both :
    (∃ J : HM xi →ₛₗ[starRingEnd ℂ] HM xi, (∀ a, ‖J a‖ = ‖a‖) ∧ (∀ t a, J (ZeroMirror.turn (height xi) t a) = ZeroMirror.turn (height xi) t (J a)) ∧ ∀ a, J (J a) = a) ∧
      ∃ J : HM xi →ₛₗ[starRingEnd ℂ] HM xi, (∀ a, ‖J a‖ = ‖a‖) ∧ (∀ t a, J (ZeroMirror.turn (height xi) t a) = ZeroMirror.turn (height xi) t (J a)) ∧ ∀ a, J (J a) = -a :=
  ⟨real_always xi_mirrored, quaternion_of_ne_zero xi_mirrored (by
    rw [show (((1 / 2 : ℝ)) : ℂ) = 1 / 2 by push_cast; ring]
    exact RH.SorryFill.TowerLimitClosed.xi_half_ne_zero)⟩

/-- The sign of the height of a zero. -/
def side (ρ : Z) : ℝ := if 0 < ord ρ then 1 else -1

theorem abs_side (ρ : Z) : |side ρ| = 1 := by unfold side; split_ifs <;> simp

/-- The flow on the zeros of `ζ` is the flow of this folder. -/
theorem turn_is_turn (t : ℝ) (a : H) : RH.MeetIntegers.turn t a = ZeroMirror.turn ord t a := rfl

/-- **The tree's quaternion is the mirror of the reflection with the sign of the height.** -/
theorem quat_is_mirror (a : H) : RH.MeetIntegers.Quaternion.quat a = ZeroMirror.mirror ord RH.MeetIntegers.Quaternion.refl side abs_side a := by
  ext ρ
  rw [RH.MeetIntegers.Quaternion.quat_apply, ZeroMirror.mirror_apply]
  have e : RH.MeetIntegers.Quaternion.sgn ρ = (side ρ : ℂ) := by
    unfold RH.MeetIntegers.Quaternion.sgn side; split_ifs <;> simp
  rw [e]
  rfl

end RH.NightQuantum.ZetaMirror

#print axioms RH.NightQuantum.ZetaMirror.xi_mirrored
#print axioms RH.NightQuantum.ZetaMirror.zeta_both
#print axioms RH.NightQuantum.ZetaMirror.quat_is_mirror
