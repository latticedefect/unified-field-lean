-- MOVED from intake/raw/scratch_2026-11-07/work_scan/agent_B4/t2.lean (whole file; the imports and names are those of the built
-- modules: `RH.Plans.Hammer` is `RH.Hammer`, the two cited theorems carry `_vendored`; the `#check` line is dropped).
import Vendor.Nov05.Hammer.WidenTwo
import Vendor.Nov05.Hammer.WidenTwoQ
import Vendor.Nov05.Hammer.WidenTwoTail
import Vendor.Whole.Nov03.DoorWiden
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_iff
import Theorems.Thm_RH_Thesis_CC_cosTransform_Q
import Theorems.Thm_RH_Thesis_CC_window_hasCompactSupport
open RH.Thesis MeasureTheory

theorem pf3_iff : RH.Thesis.Transfer.PFLevel 3 ↔ ∀ g : ℝ → ℝ, IsWindow 3 g → poleMoment g = 0 →
      0 ≤ ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * RH.Hammer.WidenTwo.K2 τ := by
  have h1 := RH.Stitch.TransferStep.widen_core_iff (n := 2) le_rfl
  have h2 := RH.Hammer.WidenTwo.widenCore_two_iff_vendored
  have e : ((2:ℕ):ℝ) + 1 = 3 := by norm_num
  rw [e] at h1
  unfold RH.ConnectWeil.WidenCore at h2
  rw [e] at h2
  exact (h1.symm.trans h2)

example (H : ∀ h : ℝ → ℝ, IsWindow 3 h →
      0 ≤ ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * RH.Hammer.WidenTwoQ.K2 τ)) :
    RH.Thesis.Transfer.PFLevel 3 := by
  refine pf3_iff.mpr ?_
  intro g hg hM
  obtain ⟨h, hh, he⟩ := RH.Hammer.WidenTwoQ.rung_two_Q_vendored hg hM
  have : RH.Hammer.WidenTwo.K2 = RH.Hammer.WidenTwoQ.K2 := rfl
  rw [this, he]; exact H h hh

theorem pf3_iff_Q : RH.Thesis.Transfer.PFLevel 3 ↔ ∀ h : ℝ → ℝ, IsWindow 3 h →
      0 ≤ ∫ τ in Set.Ioi (0:ℝ), cosTransform h τ ^ 2 * ((τ ^ 2 + 1 / 4) ^ 2 * RH.Hammer.WidenTwoQ.K2 τ) := by
  constructor
  · intro H h hh
    have hg := RH.Plans.DoorWiden.isWindow_Hop hh
    have hM := RH.Plans.DoorWiden.poleMoment_Hop hh
    have := pf3_iff.mp H _ hg hM
    have hc : HasCompactSupport h := RH.Thesis.CC.window_hasCompactSupport hh
    have e : ∀ τ, cosTransform (RH.Plans.DoorWiden.Hop h) τ = (τ ^ 2 + 1 / 4) * cosTransform h τ := fun τ => by
      exact RH.Thesis.CC.cosTransform_Q hh.smooth hc τ
    convert this using 2
    ext τ
    rw [e]
    show _ = _ * RH.Hammer.WidenTwo.K2 τ
    unfold RH.Hammer.WidenTwo.K2 RH.Hammer.WidenTwoQ.K2
    ring
  · intro H
    refine pf3_iff.mpr ?_
    intro g hg hM
    obtain ⟨h, hh, he⟩ := RH.Hammer.WidenTwoQ.rung_two_Q_vendored hg hM
    have : RH.Hammer.WidenTwo.K2 = RH.Hammer.WidenTwoQ.K2 := rfl
    rw [this, he]; exact H h hh
