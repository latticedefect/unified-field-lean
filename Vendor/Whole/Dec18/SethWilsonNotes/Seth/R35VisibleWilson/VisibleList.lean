import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35VisibleWilson.VisibleCut
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutWeighted

set_option autoImplicit false

open StatementsV3 YMIRBasin.ConcreteLink

noncomputable section
namespace R35.Cut

variable {L : ℕ} [NeZero L] (β : ℝ)
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L
local notation "Patches" => List (Finset (Link L))

/-- Left to right conditional projections, with no separation restriction. -/
def pass : Patches → (Pair L → ℝ) → Pair L → ℝ
  | [], X => X
  | A :: l, X => pass l (visible β A X)

/-- Each loss is evaluated at the output of all earlier projections.
The normalization of average already contains the first factor 1/2. -/
def paid : Patches → (Pair L → ℝ) → ℝ
  | [], _ => 0
  | A :: l, X => patchLoss β A X + paid l (visible β A X)

theorem pass_cont (l : Patches) {X : Pair L → ℝ} (hx : Continuous X) :
    Continuous (pass β l X) := by
  induction l generalizing X with
  | nil => exact hx
  | cons A l ih => exact ih (visible_cont β A hx)

theorem paid_nonneg (l : Patches) {X : Pair L → ℝ} (hx : Continuous X) :
    0 ≤ paid β l X := by
  induction l generalizing X with
  | nil => exact le_rfl
  | cons A l ih => exact add_nonneg (patchLoss_nonneg β A hx) (ih (visible_cont β A hx))

theorem paid_append (l r : Patches) (X : Pair L → ℝ) :
    paid β (l ++ r) X = paid β l X + paid β r (pass β l X) := by
  induction l generalizing X with
  | nil => simp [paid, pass]
  | cons A l ih => simp only [List.cons_append, paid, pass, ih, add_assoc]

theorem pass_energy (l : Patches) {X : Pair L → ℝ} (hx : Continuous X) :
    average β (fun p => pass β l X p ^ 2) + paid β l X = average β (fun p => X p ^ 2) := by
  induction l generalizing X with
  | nil => simp [pass, paid]
  | cons A l ih =>
    simp only [pass, paid]
    rw [add_comm (patchLoss β A X), ← add_assoc, ih (visible_cont β A hx)]
    exact visible_square β A hx

/-- A projection repeated immediately cannot charge its first loss twice. -/
theorem paid_repeat (A : Finset (Link L)) (X : Pair L → ℝ) :
    paid β [A, A] X = patchLoss β A X := by
  have hz : patchLoss β A (visible β A X) = 0 := by
    simp [patchLoss, visible_invariant, average]
  simp only [paid, hz, add_zero]

theorem paid_zero (l : Patches) {X : Pair L → ℝ} (hx : Continuous X)
    (hz : average β (fun p => X p ^ 2) = 0) : paid β l X = 0 := by
  have he := pass_energy β l hx
  have h : 0 ≤ average β (fun p => pass β l X p ^ 2) := by
    unfold average
    exact div_nonneg (MeasureTheory.integral_nonneg fun _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (by positivity)
  linarith only [he, hz, h, paid_nonneg β l hx]

theorem pass_invariant (l : Patches) {X Y : Pair L → ℝ}
    (hx : Continuous X) (hy : Continuous Y)
    (hY : ∀ A ∈ l, ∀ p, Y (exchange A p) = Y p) :
    average β (fun p => pass β l X p * Y p) =
      average β (fun p => X p * Y p) := by
  induction l generalizing X with
  | nil => rfl
  | cons A l ih =>
    have hh : ∀ B ∈ l, ∀ p, Y (exchange B p) = Y p :=
      fun B hb => hY B (List.mem_cons_of_mem _ hb)
    rw [pass, ih (visible_cont β A hx) hh]
    exact visible_pairing β A hx hy (hY A (List.mem_cons_self ..))

theorem pass_pair (l : Patches) {X : Pair L → ℝ} {J : Ω → ℝ}
    (hx : Continuous X) (hj : Continuous J) (hJ : ∀ A ∈ l, Supports Aᶜ J) :
    average β (fun p => pass β l X p * diff J p) =
      average β (fun p => X p * diff J p) :=
  pass_invariant β l hx (diff_cont hj) (fun A ha => diff_even (hJ A ha))

/-- The target difference is fixed at every step. No division by the
variance or a patch mass is used, including on zero-energy inputs. -/
theorem pass_bound (l : Patches) {F J : Ω → ℝ}
    (hf : Continuous F) (hj : Continuous J) (hJ : ∀ A ∈ l, Supports Aᶜ J)
    (hzF : E β F = 0) (hzJ : E β J = 0) :
    |E β (fun U => F U * J U)| ≤
      Real.sqrt (E β (fun U => F U ^ 2) - paid β l (diff F)) *
      Real.sqrt (E β (fun U => J U ^ 2)) := by
  have he := pass_energy β l (diff_cont hf)
  rw [diff_square β hf hzF] at he
  have hp := pass_pair β l (diff_cont hf) hj hJ
  rw [replica_covariance β hf hj, hzF, zero_mul, sub_zero] at hp
  have hb := average_cs β (pass_cont β l (diff_cont hf)) (diff_cont hj)
  rwa [hp, eq_sub_of_add_eq he, diff_square β hj hzJ] at hb

end R35.Cut
