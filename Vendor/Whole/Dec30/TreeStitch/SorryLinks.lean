import Vendor.Whole.Dec30.TreeStitch.Supply
import Vendor.Whole.Dec24.PrimeErrors.MertensSqrt
import Vendor.Whole.Dec24.SorryFill.AtomicZeroSide
import Vendor.Whole.Dec24.SorryFill.ExplicitFormula
import Vendor.Whole.Dec24.SorryFill.Ghost
import Vendor.Whole.Dec24.SorryFill.LeeYang
import Vendor.Whole.Dec24.SorryFill.PolyaHZero
import Vendor.Whole.Dec24.SorryFill.RootFills
import Vendor.Whole.Nov01.Doors.Door1.Door1
import Vendor.Whole.Nov01.Doors.Door2.Door2
import Vendor.Whole.Nov01.Doors.Door3.Door3
import Vendor.Whole.Nov01.Doors.Door4.Door4
import Vendor.Whole.Nov01.Doors.Ghost.Ghost
import Vendor.Whole.Nov05.Hammer.WidenCoreHammer
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.ExplicitFormula
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.KnifeConstruction
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.KnifeT34
import Vendor.Whole.Nov12.ThesisUnit11Layout.RiemannHypothesis.TowerLimitClosed
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.LeeYangNSpinFull
import Vendor.Whole.Oct31.ConnesConsani.Open

/-!
# The tree's `sorry`s, each tied to the theorem that proves its statement

`dag/routes.jsonl` marks 22 theorems of the tree that use `sorry`, all on the November road to RH and Connes–Consani's
skeleton. For 17 of them a theorem elsewhere, mostly in `RH.SorryFill` (Dec24), proves the same statement word for word,
hypotheses and conclusion, but nothing said so. Each `same_statement` here checks by `rfl` that the `sorry` and its proof are
one statement. The `sorry` stays in its file (those files are imported by the proofs, so they cannot import them back); the
statement is proved, and the graph now links the two.

Left: 5 `sorry`s with no proof of the same statement (`dag/plans/2026-12-30_tree_stitch.md`).
-/

namespace RH.TreeStitch.SorryLinks

same_statement RH.Door1.ghost_approx RH.SorryFill.Door1.ghost_approx as ghost_approx_proved
same_statement RH.Door2.kreinRep_of_rh RH.SorryFill.Door2.kreinRep_of_rh as kreinRep_of_rh_proved
same_statement RH.Door2.photonFree_two_three RH.SorryFill.Door2.photonFree_two_three as photonFree_two_three_proved
same_statement RH.Door3.H_zero RH.SorryFill.Door3.H_zero as H_zero_proved
same_statement RH.Door3.realRooted_near_zero RH.SorryFill.Door3.realRooted_near_zero as realRooted_near_zero_proved
same_statement RH.Door4.mertensSqrt_of_rh RH.PrimeErrors.mertensSqrt_of_thesisRH as mertensSqrt_of_rh_proved
same_statement RH.Door4.rh_of_hankel_moment_posSemidef RH.SorryFill.Door4.rh_of_hankel_moment_posSemidef as rh_of_hankel_moment_posSemidef_proved
same_statement RH.Ghost.negExists_level RH.SorryFill.Ghost.negExists_level as negExists_level_proved
same_statement RH.Plans.Hammer.WidenCoreHammer.hole RH.SorryFill.WidenCoreHammer.hole as hole_proved
same_statement RH.Plans.Hammer.WidenCoreHammer.hole_two RH.SorryFill.WidenCoreHammer.hole_two as hole_two_proved
same_statement RiemannHypothesis.explicit_formula_windows_weighted RH.SorryFill.ExplicitFormula.explicit_formula_windows_weighted as explicit_formula_windows_weighted_proved
same_statement RiemannHypothesis.exists_window_weilForm_neg RH.SorryFill.Knife.exists_window_weilForm_neg as exists_window_weilForm_neg_proved
same_statement RiemannHypothesis.exists_window_weilForm_neg_recentered RH.SorryFill.Knife.exists_window_weilForm_neg_recentered as exists_window_weilForm_neg_recentered_proved
same_statement RiemannHypothesis.TowerLimitClosed.atomic_zero_side RH.SorryFill.TowerLimitClosed.atomic_zero_side as atomic_zero_side_proved
same_statement YMClosure.LeeYangNSpinFull.ruelle_polydisc_bound RH.SorryFill.LeeYang.ruelle_polydisc_bound as ruelle_polydisc_bound_proved
same_statement RH.Thesis.CC.Open.photonFree_lt_two RH.SorryFill.ConnesConsani.photonFree_lt_two as photonFree_lt_two_proved

same_statement RH.Door1.noNegPlane_step RH.SorryFill.Door1.noNegPlane_step as noNegPlane_step_proved
end RH.TreeStitch.SorryLinks

