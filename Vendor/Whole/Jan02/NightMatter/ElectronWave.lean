import Vendor.Whole.Jan02.NightMatter.ElectronClock
import Vendor.Whole.Dec30.ThesisDirac.ElectronLine

/-!
# The electron's own wave at rest moves by Frobenius at 2

`RH.NightMatter.ElectronClock` is about the number `(−1 + i)/2` and a matrix. This file puts it on the operator of
`RH.ThesisDirac.OneWilson` and on the electron's field there.

* **`rest_is_frobenius`**: on every network, a wave at rest changes by `t` in a step of time exactly when `2t`, or `2/t`, solves
  `X² − λX + 2 = 0` for a value `λ` of the network.
* **`electron_wave`**: the electron's field at 197 solves the operator with a step that is half of a Frobenius root of its curve over the field
  of two elements, and that step is a zero of the network's determinant.
* `electron_steps`: both Frobenius roots, halved, and their inverses are steps of a wave at rest at 197.

What it teaches: the step in time of `RH.ThesisDirac.electron_at_rest` is read off the electron's curve, from its five points over the field of
two elements. What it is not: no mass. The network's line and the curve are compared at 2 only, and that the electron is this line is put in.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightMatter.ElectronWave

open Matrix RH.ThesisDirac RH.FillM8 RH.WeilHodge RH.NightMatter.OneQuadratic
open YangMills (Walk)

/-- **A wave at rest moves in time by half of Frobenius at 2**, or by the inverse, on every network. -/
theorem rest_is_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι] (w : Walk ι) {t : ℂ} (ht : t ≠ 0) :
    (∃ u : Matrix (Fin 4) ι ℂ, u ≠ 0 ∧ ∀ x, oneWilson w (fun y => wave (rest t) y • u) x = 0) ↔
      ∃ lam : ℂ, (∃ v : ι → ℂ, v ≠ 0 ∧ stepC w *ᵥ v = lam • v) ∧
        ((2 * t) ^ 2 - lam * (2 * t) + 2 = 0 ∨ (2 * t⁻¹) ^ 2 - lam * (2 * t⁻¹) + 2 = 0) := by
  rw [rest_is_zeta w ht, zetaDet, zetaDet, ElectronClock.step_is_half_frobenius _ ht,
    ElectronClock.step_is_half_frobenius _ (inv_ne_zero ht)]
  constructor
  · rintro (⟨l, hv, h⟩ | ⟨l, hv, h⟩)
    · exact ⟨l, hv, Or.inl h⟩
    · exact ⟨l, hv, Or.inr h⟩
  · rintro ⟨l, hv, h | h⟩
    · exact Or.inl ⟨l, hv, h⟩
    · exact Or.inr ⟨l, hv, h⟩

/-- The electron's wave at 197 over the complex numbers. -/
def eWaveC : Fin 17 → ℂ := fun i => (eWave i : ℂ)

theorem eWaveC_ne : eWaveC ≠ 0 := fun h => by
  have := congrFun h 7
  simp [eWaveC, eWave] at this

theorem eWaveC_value : stepC net197 *ᵥ eWaveC = (-2 : ℂ) • eWaveC := by
  funext i
  have h : ∑ j, (c197.B i j : ℂ) * (eWave j : ℂ) = -2 * eWave i := by exact_mod_cast electron_line i
  show ∑ j, stepC net197 i j * (eWave j : ℂ) = -2 * (eWave i : ℂ)
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [stepC, Matrix.of_apply, net_P]
  push_cast; ring

/-- **The electron's own wave**: it solves the operator at rest, its step is half of a Frobenius root of its curve at 2, and the step is a zero
of the network's determinant. -/
theorem electron_wave :
    (∀ x, oneWilson net197 (fun y => wave (rest RH.ThesisDirac.eStep) y • eField) x = 0) ∧
      2 * RH.ThesisDirac.eStep ∈ curveRoots ElectronClock.curve2 ∧ zetaDet net197 RH.ThesisDirac.eStep = 0 :=
  ⟨electron_at_rest, ElectronClock.electron_clock.1, ElectronClock.clock_of_value eWaveC_ne eWaveC_value⟩

/-- **Both Frobenius roots, halved, and their inverses are steps of a wave at rest at 197.** -/
theorem electron_steps {t : ℂ} (ht : t ≠ 0) (h : 2 * t ∈ curveRoots ElectronClock.curve2 ∨ 2 * t⁻¹ ∈ curveRoots ElectronClock.curve2) :
    ∃ u : Matrix (Fin 4) (Fin 17) ℂ, u ≠ 0 ∧ ∀ x, oneWilson net197 (fun y => wave (rest t) y • u) x = 0 := by
  refine (rest_is_frobenius net197 ht).2 ⟨-2, ⟨eWaveC, eWaveC_ne, eWaveC_value⟩, ?_⟩
  refine h.imp (fun h => ?_) fun h => ?_ <;>
  · rw [mem_frobRoots_iff, ElectronClock.trace_two, Nat.card_zmod] at h
    push_cast at h
    exact h

end RH.NightMatter.ElectronWave

#print axioms RH.NightMatter.ElectronWave.rest_is_frobenius
#print axioms RH.NightMatter.ElectronWave.electron_wave
#print axioms RH.NightMatter.ElectronWave.electron_steps
