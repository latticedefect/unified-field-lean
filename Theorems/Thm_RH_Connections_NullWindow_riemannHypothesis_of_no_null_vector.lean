-- GENERATED statement from intake/raw/plans_2026-11-09/null_window_door/NullWindowDoor.lean@5968c4bc (whole file; commit 5968c4bc, the null-window door: RH from the absence of critical null vectors) :: RH.Connections.NullWindow.riemannHypothesis_of_no_null_vector
-- (intake copy intake/raw/plans_2026-11-09/null_window_door/NullWindowDoor.lean; laid out at the pin as module Plans.Nov09.NullWindowDoor = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit54 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_NullWindow_riemannHypothesis_of_no_null_vector
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Connections.NullWindow

section

/-- **RH from the absence of critical null vectors**, through the sealed door `RH.Stitch.riemannHypothesis_of_widen_core`:
if for no `n ≥ 2` with `W_n ≥ 0` at level `n` does a critical level `y* ∈ [n, n + 1]` (positive at `y*`, failing above)
carry a null vector of `W_n`, then RH. On route 1 this is the route's door: its one hypothesis is the non-existence of the
critical null vector. Proof path: riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) applied
to widen_core_of_no_null_vector at every `n`. -/
@[blueprint "thm:rh-connections-nullwindow-riemannhypothesis-of-no-null-vector"]
theorem riemannHypothesis_of_no_null_vector
    (hno : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → PosAt n ystar →
        (∀ y, ystar < y → ¬ PosAt n y) → ∀ gs : ℝ → ℝ, ¬ IsNullVector n ystar gs) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_NullWindow_riemannHypothesis_of_no_null_vector.solution

end

end RH.Connections.NullWindow
