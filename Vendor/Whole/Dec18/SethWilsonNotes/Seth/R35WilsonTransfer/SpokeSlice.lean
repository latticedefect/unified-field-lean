import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeAxis

set_option autoImplicit false
set_option maxHeartbeats 230000

open StatementsV3 YMCentre.Twist.ElectricRP YMCentre.StrongCoupling R35.Cross
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Spokes

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L

/-- All spatial links in the hyperplane with time coordinate t. -/
abbrev Slice (d : Fin 4) (t : ZMod L) :=
  {y : LatticeSite L // y d = t} → {i : Fin 4 // i ≠ d} → SUN 2

def restrictTime (d : Fin 4) (t : ZMod L) (U : Ω) : Slice d t := fun y i => U y.val i.val

theorem continuous_restrict (d : Fin 4) (t : ZMod L) : Continuous (restrictTime d t) := by
  apply continuous_pi
  intro y
  apply continuous_pi
  intro i
  exact (continuous_apply i.val).comp (continuous_apply y.val)

def probe {d : Fin 4} {t : ZMod L} (F : C(Slice d t, ℝ)) : C(Ω, ℝ) :=
  ⟨fun U => F (restrictTime d t U), F.continuous.comp (continuous_restrict d t)⟩

theorem probe_ext (d : Fin 4) (x : LatticeSite L) {t : ZMod L} (ht : t ≠ x d)
    (F : C(Slice d t, ℝ)) : Exterior (axisSite (swapTime d) x) (orient d (probe F)) := by
  intro U g
  apply congrArg F
  funext y i
  have hi : (swapTime d) i.val ≠ 3 := by
    have he : swapTime d d = 3 := by simp [swapTime]
    exact he ▸ (swapTime d).injective.ne i.property
  have hn : y.val d ≠ x d := by rw [y.property]; exact ht
  apply refill_out
  · intro e
    exact hn (by simpa only [time_site] using congrFun e 3)
  · intro e
    exact hn (by simpa only [shiftBack, Pi.sub_apply, Pi.single_eq_of_ne hi.symm, sub_zero,
      time_site] using congrFun e 3)

variable [NeZero L]

theorem physical_bound (d : Fin 4) (β : ℝ) (F J : C(Ω, ℝ))
    (T : Space L →L[ℝ] Space L) {c : ℝ} (hc : ‖T‖ ≤ c) :
    |⟪physical d β F, T (physical d β J)⟫| ≤
      c * Real.sqrt (wilsonExpectation 2 L β (fun U => F U ^ 2)) *
        Real.sqrt (wilsonExpectation 2 L β (fun U => J U ^ 2)) := by
  rw [← physical_norm d, ← physical_norm d, mul_comm c, mul_assoc]
  apply (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
  exact mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))) (norm_nonneg _)

variable (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 3/50)
  (d : Fin 4) (x : LatticeSite L) {s t : ZMod L} (hs : s ≠ x d) (ht : t ≠ x d)
  (F : C(Slice d s, ℝ)) (J : C(Slice d t, ℝ))

include hL hβ h hs ht

/-- Any two boundary times off the modified slice, including the time-axis
convention d = 0 of the site-reflection construction. -/
theorem slice_entry :
    ⟪physical d β (probe F),
      siteOp hL hβ h (axisSite (swapTime d) x) (physical d β (probe J))⟫ =
    wilsonExpectation 2 L β (fun U => probe F U * probe J U) -
      referenceAt d β x (fun U => probe F U * probe J U) := by
  rw [physical, physical, site_entry hL hβ h _ _ _ (probe_ext d x hs F) (probe_ext d x ht J),
    reference_axis]
  rw [← state_inner, ← physical_entry d β (probe F) (probe J)]
  rfl

theorem slice_bound :
    |wilsonExpectation 2 L β (fun U => probe F U * probe J U) -
      referenceAt d β x (fun U => probe F U * probe J U)| ≤
      1/39 * Real.sqrt (wilsonExpectation 2 L β (fun U => probe F U ^ 2)) *
        Real.sqrt (wilsonExpectation 2 L β (fun U => probe J U ^ 2)) := by
  rw [← slice_entry hL hβ h d x hs ht F J]
  exact physical_bound _ _ _ _ _ (siteOp_norm hL hβ h _)

end R35.Spokes
