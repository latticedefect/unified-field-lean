import Vendor.Whole.Nov12.TowerLimit.TowerLimitRealisation
import Vendor.Whole.Nov12.TowerLimitResidue

/-!
# The two refutations of the frozen realisation, read on the limit

* **Fricke.** `RH.RealisationNoGo` refutes `WindowRealisationTower` from two of its fields: Hecke equivariance at the
  level prime `p` (`v (heckeW p g) = T p v g`) and Atkin–Lehner fixedness (`T p v g = v g`) give `v (heckeW p g) = v g`,
  so the Weil form vanishes on the Fricke defect `heckeW p g - g`, which `frickeVisible` makes nonzero.
  `no_window_map_fixing_level_hecke` runs the argument for any window map into any space with any bilinear form: no
  window map, into a finite level or a limit, has the two properties together. `LimitWindowRealisation` has neither field, and
  `LimitWindowRealisation.not_level_hecke_and_fixed` shows that no operator on `S.Lim` could supply both.
* **Rank.** `RH.Connections.WindowTower` refutes it from `weil_eq` on a finite level: the Weil form is positive on
  nonzero photon-free windows of level `2` (`weilForm_pos_le_two`), so the window map is injective on them, and they
  span more dimensions than a finite level has. On the limit the same injectivity gives `kfam`, an uncountable linearly
  independent family of photon-free windows of level `2`, mapped injectively into `S.Lim`. So the image lies in no
  subspace of countable dimension: not in one level (`not_factor_through_level`), not in any countable set of levels
  (`not_countable_levels`); `S.Lim` is not finite-dimensional and the index type `I` is not countable.
-/

-- Every declaration of this module is in the tree, in `Vendor.Whole.Nov12.TowerLimitResidue` (the same file, its
-- import lines mapped to the tree's modules).

#print axioms RH.TowerLimitRealisation.no_window_map_fixing_level_hecke
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.not_level_hecke_and_fixed
#print axioms RH.TowerLimitRealisation.kfam_linearIndependent
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.eq_zero_of_U_two
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.not_mem_of_rank_le_aleph0
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.rank_iSup_range_le
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.not_countable_levels
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.not_factor_through_level
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.not_finiteDimensional
#print axioms RH.TowerLimitRealisation.LimitWindowRealisation.not_countable_index
