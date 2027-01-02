import Vendor.Whole.Jan01.OneThread.Thread
import Vendor.Whole.Jan01.TorsionForms.OnlyFourSym

/-!
# For every number there is a law

`one_thread` speaks of every law of gravity that is a form, turns with the frame and reads the curvature. Here it is shown that it speaks of something: for each real `Λ`, zero too, there is such a law with the number `Λ`.

* **`every_number`**: the law is Lovelock's with the orders `0` and `1` (`lovelock_there`), its constant chosen by reading the table on the space of constant curvature.

Used by name: `lovelock_there`, `toFlux_form`, `toFlux_turns`, `toFlux_star`, `ric_bent`, `rup_bent`, `lov1_const`, `ways_pos` (`TorsionForms`, `CascadeBoxes`); `natural_einstein` (`FromSymmetry`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneThread

open Finset Matrix RH.CascadeBoxes RH.FromSymmetry RH.TorsionForms
attribute [-instance] Classical.decEq Classical.propDecidable

/-- Lovelock's tensor of order zero is the unit. -/
theorem lovR_zero (R : Cu 4) (a : Fin 4) : (lovR 4 0).val R a a = 1 := by
  have : IsEmpty (Fin 0 ⊕ Fin 0) := inferInstance
  simp [Resp.val, lovR, gdet, Matrix.det_unique, dirs, dl]
  exact Finset.prod_eq_one fun i _ => i.elim0

/-- **For every number there is a law of gravity**: a form, that turns with every frame of the same volume, reads the curvature, and has the number `Λ`. -/
theorem every_number (i₀ : Fin 4) (Λ : ℝ) : ∃ Φ : Flux, IsForm Φ ∧ (∀ M : Mat 4, M.det = 1 → TurnsForm Φ M) ∧
    (∃ a r, ∃ R : Alg 4, Φ a (fun i => ax (r i)) (cu (lz i₀) R.1 r) ≠ Φ a (fun i => ax (r i)) 0) ∧ ∃ N : ℝ, Number i₀ Φ N Λ := by
  have hε := lz_sq i₀
  have hw : (0 : ℝ) < ways 2 (0 : Fin 4) := Nat.cast_pos.2 (ways_pos (by omega) 0)
  generalize hwe : (ways 2 (0 : Fin 4) : ℝ) = w at hw
  obtain ⟨Ψ, h1, h2, h3⟩ := lovelock_there 3 fun k => if k = 0 then Λ * (-(2 * w) / 3) else 1
  have hF := toFlux_form h1
  have hQ : ∀ M : Mat 4, M.det = 1 → TurnsForm (toFlux Ψ) M := fun M hM => toFlux_turns ((turnsD_one hM).1 (h2 M))
  obtain ⟨α, l, h⟩ := natural_einstein i₀ hF fun M hM => hQ M hM.2.1
  have e0 : lz i₀ 0 ≠ 0 := fun e => by have := hε 0; rw [e] at this; norm_num at this
  have key : ∀ K : ℝ, l - 3 * α * K = Λ * (-(2 * w) / 3) + 2 * K * w := fun K => by
    have a1 := congrFun (congrFun (h ⟨bent (lz i₀) K, bent_mem _ K⟩) 0) 0
    rw [toFlux_star _ (bent_mem _ K), h3, rup_bent hε, (ric_bent hε K).1, (ric_bent hε K).2] at a1
    rw [show range (3 / 2 + 1) = {0, 1} from rfl, sum_pair (by norm_num), if_pos rfl, if_neg one_ne_zero, lovR_one, lov1_const, if_pos rfl, lovR_zero, hwe] at a1
    simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul] at a1
    refine mul_left_cancel₀ e0 ?_
    linear_combination -a1
  have k0 := key 0
  have k1 := key 1
  have hl : l = Λ * (-(2 * w) / 3) := by linarith
  have ha : α = -(2 * w) / 3 := by linarith
  have hα : α ≠ 0 := by rw [ha]; exact div_ne_zero (neg_ne_zero.2 (by positivity)) (by norm_num)
  refine ⟨toFlux Ψ, hF, hQ, ?_, α, ?_⟩
  · by_contra no
    push Not at no
    have same : star (lz i₀) (toFlux Ψ) (bent (lz i₀) 1) = star (lz i₀) (toFlux Ψ) 0 := by
      have z : ∀ r, cu (lz i₀) (0 : Cu 4) r = 0 := fun r => by funext i; ext b c; fin_cases i <;> simp [cu, RH.FromSymmetry.up]
      ext a d
      simp only [RH.FromSymmetry.star, Matrix.of_apply, z, no a _ ⟨_, bent_mem (lz i₀) 1⟩]
    have b : bent (lz i₀) 0 = 0 := by funext a b c d; simp [bent]
    have a1 := h ⟨_, bent_mem (lz i₀) 1⟩
    have a0 := h ⟨_, bent_mem (lz i₀) 0⟩
    simp only [same, (ric_bent hε _).1, (ric_bent hε _).2] at a1 a0
    rw [b] at a0
    have q := congrFun (congrFun (a1.symm.trans a0) 0) 0
    simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul] at q
    have : α * lz i₀ 0 = 0 := by linear_combination -(1 / 3) * q
    exact (mul_eq_zero.1 this).elim hα e0
  · have n := number_of_table hα h
    rwa [show l / α = Λ by rw [hl, ← ha]; field_simp] at n

end RH.OneThread
