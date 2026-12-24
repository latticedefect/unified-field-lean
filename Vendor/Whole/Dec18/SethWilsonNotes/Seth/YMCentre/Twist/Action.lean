import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.Basic

/-!
# `S₄` axis relabellings of twist classes (`YMCentre/Twist/Action.lean`)

`act` is a right action of `S₄` on `ℤ₂⁶` (`act_one`, `act_mul`), the cup-square is invariant
(`q_act`: `q` counts the perfect matchings of the graph `n` on the four axes, mod 2), and
thm:duality in one slicing plus `S₄` symmetry gives it in every slicing (`dualityAll_of_symm`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Twist

theorem plane_ends : ∀ p : Fin 6, plane (ends p).1 (ends p).2 = p := by decide

theorem ends_ne : ∀ p : Fin 6, (ends p).1 ≠ (ends p).2 := by decide

theorem plane_comm : ∀ x y : Fin 4, plane x y = plane y x := by decide

theorem ends_plane : ∀ x y : Fin 4, x ≠ y →
    ((ends (plane x y)).1 = x ∧ (ends (plane x y)).2 = y) ∨
      ((ends (plane x y)).1 = y ∧ (ends (plane x y)).2 = x) := by decide

theorem act_one (n : Tw) : act 1 n = n := by
  funext p; simp only [act, Equiv.Perm.one_apply, plane_ends]

theorem act_mul (σ τ : Equiv.Perm (Fin 4)) (n : Tw) : act τ (act σ n) = act (σ * τ) n := by
  funext p
  simp only [act, Equiv.Perm.mul_apply]
  rcases ends_plane _ _ (τ.injective.ne (ends_ne p)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, plane_comm]

/-- Transpositions preserve `q` (exact check over all `4 × 4 × 64` cases). -/
theorem q_act_swap_aux : ∀ x y : Fin 4, ∀ a b c d e g : ZMod 2,
    q (act (Equiv.swap x y) (tw ![a, b, c] ![d, e, g])) = q (tw ![a, b, c] ![d, e, g]) := by
  decide +kernel

theorem q_act_swap (x y : Fin 4) (n : Tw) : q (act (Equiv.swap x y) n) = q n :=
  forall_tw (P := fun n => q (act (Equiv.swap x y) n) = q n) (q_act_swap_aux x y) n

/-- The cup-square is `S₄`-invariant. -/
theorem q_act (σ : Equiv.Perm (Fin 4)) : ∀ n : Tw, q (act σ n) = q n := by
  refine Equiv.Perm.swap_induction_on (motive := fun σ => ∀ n : Tw, q (act σ n) = q n) σ ?_ ?_
  · intro n; rw [act_one]
  · intro f x y _ ih n; rw [← act_mul, ih, q_act_swap]

theorem act_swap_self (n : Tw) : act (Equiv.swap 0 0) n = n := by
  rw [Equiv.swap_self]; exact act_one n

/-- Every-slicing duality contains the time-axis-`0` one. -/
theorem duality_of_all {Z : Tw → ℝ} (h : DualityAll Z) : Duality Z := fun ms k => by
  have h0 := h 0 ms k
  simp only [act_swap_self] at h0
  exact h0

/-- With `S₄` symmetry, duality in the time-axis-`0` slicing gives it in every slicing. -/
theorem dualityAll_of_symm {Z : Tw → ℝ} (hD : Duality Z) (hS : S4Symm Z) : DualityAll Z :=
  fun μ ms k => by
    have hS' : ∀ n, Z (act (Equiv.swap 0 μ) n) = Z n := hS _
    simp only [hS']
    exact hD ms k

end YMCentre.Twist
