import Definitions.Def_U63_TowerLimitRealisation
import Vendor.Nov12.TowerLimitRealisation
import Theorems.Thm_RH_TowerLimitRealisation_riemannHypothesis_of_limitWindowRealisation
import Theorems.Thm_RH_TowerLimitRealisation_riemannHypothesis_of_limitWindowRealisation_wire
import Theorems.Thm_RH_TowerLimitRealisation_nonempty_hodgeRealisation_of_limitWindowRealisation

/-!
# A window map into the limit of the Brandt levels

`RH.NaturalHodgeWiring.WindowRealisationTower` realises the Weil form of each scale `x` on one finite Brandt level and
asks Hecke equivariance at the level prime together with Atkin–Lehner fixedness of the window images; each of the two is
impossible. `LimitWindowRealisation` replaces the finite level by the direct limit `S.Lim` of a directed system `S` of
Brandt levels (`RH.TowerLimit.BrandtSystem`) and keeps the fields a Hodge realisation reads: orthogonality to the
photon of the limit and the Weil identity. It gives a `RH.HodgeRealisation.HodgeRealisation`, hence RH through the
door `RH.HodgeRealisation.rh_of_hodgeRealisation`.
-/

-- Every declaration of this module is in the tree: `LimitWindowRealisation`, its instances and
-- `limitWindowRealisation_statement` in `Definitions.Def_U63_TowerLimitRealisation`, `toHodgeRealisation` in
-- `Vendor.Nov12.TowerLimitRealisation`, the three doors in `Theorems.Thm_RH_TowerLimitRealisation_*`.

#print axioms RH.TowerLimitRealisation.riemannHypothesis_of_limitWindowRealisation
#print axioms RH.TowerLimitRealisation.riemannHypothesis_of_limitWindowRealisation_wire
#print axioms RH.TowerLimitRealisation.nonempty_hodgeRealisation_of_limitWindowRealisation
