-- MOVED from intake/raw/scratch_2026-11-07/work_scan/agent_B3/ef1.lean (the theorem; the `#print` and `#check` lines are dropped).
-- The source did not compile against the built `EFBridge`, whose `XiZeros` and `xiDivisor` are private copies: the hypothesis is
-- stated here with the public ones of `Definitions.Def_RH_Thesis_Hadamard`, which have the same definitions, and the two sums
-- are identified by unfolding (`h2`).
import Vendor.Whole.Nov05.EFBridge
import Definitions.Def_RH_Thesis_Hadamard
open RH.Thesis RH.Thesis.Xi RH.EFBridge

/-- Wire's hypothesis from `EFBridge`: if on every pole-free window the Weil form is the sum over the zeros on the line alone, then
the Riemann hypothesis holds. -/
theorem RH.EFBridge.wire_from_ef
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = ∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
        cosTransform g u.val.im ^ 2) : _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_offLine_zero (fun x hx g hg hM => ?_)
  have h := weilForm_eq_onLine_add_offLine hx hg
  have h2 : (∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) * cosTransform g u.val.im ^ 2) =
      (∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) * cosTransform g u.val.im ^ 2) +
        offLineSum g := (hW x hx g hg hM).symm.trans h
  linarith
