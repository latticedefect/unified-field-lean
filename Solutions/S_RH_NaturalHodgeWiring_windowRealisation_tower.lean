-- DAG composition, not generated from a source: the natural Hodge route's open input corrected to its negation (Tom
-- 2026-12-24: "review the Riemann and Yang-Mills lean ... just go fix it"). The proof is the Fricke-visibility no-go
-- RH.RealisationNoGo.windowRealisation_tower_false, compiled in module Vendor.Whole.Nov07.RealisationNoGo.
import Vendor.Whole.Nov07.RealisationNoGo

namespace P2MW.S_RH_NaturalHodgeWiring_windowRealisation_tower

theorem solution : ¬ RH.NaturalHodgeWiring.windowRealisation_tower_statement :=
  RH.RealisationNoGo.windowRealisation_tower_false

end P2MW.S_RH_NaturalHodgeWiring_windowRealisation_tower
