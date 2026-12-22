-- NEW statement (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_golden_closure.md
-- (Tom: "you know what you want to try in lean so do it"); the mathematics is H91/H92 of the hints register.
-- Closed by the DAG composition Solutions/S_RH_Golden_goldenRH.lean (2026-12-22); the statement is unchanged.
import Architect
import P2M.Util
import Solutions.S_RH_Golden_goldenRH
import Definitions.Def_RH_Golden_Chi5

namespace RH.Golden

/-- **The golden target.** `ζ · L(χ₅)`, the Dedekind zeta function of `ℚ(√5)`, has no zero with real part `> 1/2`.
On the proof path it is the hypothesis of the golden door `RH.Golden.zeta_ne_zero_of_goldenRH`; by `goldenRH_iff` it is
`RH.zeta_ne_zero_of_half_lt_re` together with the same statement for `χ₅`, so the two roots supply it. -/
@[blueprint "thm:golden-goldenrh"]
theorem goldenRH : GoldenRH := by p2m_exact_reverting @P2MW.S_RH_Golden_goldenRH.solution

end RH.Golden
