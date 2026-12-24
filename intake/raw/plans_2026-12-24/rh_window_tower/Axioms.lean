import Theorems.Thm_RH_NaturalHodgeWiring_windowRealisation_tower
import Theorems.Thm_RH_NaturalHodgeWiring_riemannHypothesis_of_windowRealisation_tower
import Vendor.Whole.Nov08.WindowTowerRefuted

-- the corrected node and its solution
#print axioms RH.NaturalHodgeWiring.windowRealisation_tower
#print axioms P2MW.S_RH_NaturalHodgeWiring_windowRealisation_tower.solution
-- the two refutations of the same Prop in the tree
#print axioms RH.RealisationNoGo.windowRealisation_tower_false
#print axioms RH.Connections.WindowTower.not_windowRealisation_tower
-- the door whose input the node refutes
#print axioms RH.NaturalHodgeWiring.riemannHypothesis_of_windowRealisation_tower

-- the node's type is the negation of the door's input; the second refutation has the same type
example : ¬ RH.NaturalHodgeWiring.windowRealisation_tower_statement := RH.NaturalHodgeWiring.windowRealisation_tower
example : ¬ RH.NaturalHodgeWiring.windowRealisation_tower_statement :=
  RH.Connections.WindowTower.not_windowRealisation_tower
