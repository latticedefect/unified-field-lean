-- DAG composition, not generated from a source: the rung route's input reduced to the root (the Prove2me "reduction"
-- shape). The only content is the application of
-- RH.Connections.rungMap_all_iff_rh (sealed: `RungMap D` at every rung in (2, 4] is equivalent to RiemannHypothesis) to
-- RH.riemann_hypothesis, which is proved.
import Theorems.Thm_RH_Connections_rungMap_all_iff_rh
import Theorems.Thm_RH_riemann_hypothesis

namespace P2MW.S_RH_RungRoute_rungMap_all

theorem solution : ∀ D : ℝ, 2 < D → D ≤ 4 → RH.RungRoute.RungMap D :=
  RH.Connections.rungMap_all_iff_rh.mpr RH.riemann_hypothesis

end P2MW.S_RH_RungRoute_rungMap_all
