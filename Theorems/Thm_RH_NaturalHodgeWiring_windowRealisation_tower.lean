-- Statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e :: RH.NaturalHodgeWiring.windowRealisation_tower,
-- corrected 2026-12-24 to its negation: the source states `windowRealisation_tower_statement`, which the tree refutes
-- (RH.RealisationNoGo.windowRealisation_tower_false, RH.Connections.WindowTower.not_windowRealisation_tower).
-- Closed by the DAG composition Solutions/S_RH_NaturalHodgeWiring_windowRealisation_tower.lean.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_windowRealisation_tower
import Definitions.Def_RH_NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

/-- No window realisation on a tower of Brandt levels exists: its Hecke and Fricke conditions put the Fricke defect
`heckeW_p g − g` of a photon-free window in the kernel of the window map, where the Weil form is nonzero.
Proof path: the natural Hodge route; the input of its door `riemannHypothesis_of_windowRealisation_tower` is false as
stated. -/
@[blueprint "thm:rh-naturalhodgewiring-windowrealisation-tower"]
theorem windowRealisation_tower : ¬ windowRealisation_tower_statement := by
  p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_windowRealisation_tower.solution

end RH.NaturalHodgeWiring
