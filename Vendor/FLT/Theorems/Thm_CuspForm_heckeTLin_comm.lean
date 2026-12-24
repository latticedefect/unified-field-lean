import Mathlib
import Vendor.FLT.Definitions.Def_ModularForm_HeckeOperatorForms
import P2M.Util
import Vendor.FLT.P2M.Sol.S_CuspForm_heckeTLin_comm
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem CuspForm.heckeTLin_comm {N : ℕ} (k : ℤ) {p q : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N)
    (hq : q.Prime) (hqN : ¬ q ∣ N) :
    Commute (CuspForm.heckeTLin k hp hpN) (CuspForm.heckeTLin k hq hqN) := by p2m_exact_reverting @_root_.P2MW.S_CuspForm_heckeTLin_comm.solution
