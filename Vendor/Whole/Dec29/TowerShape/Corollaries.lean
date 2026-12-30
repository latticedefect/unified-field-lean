import Vendor.Whole.Dec29.TowerShape.Proved
import Vendor.Whole.Dec28.TauSheaf.TauSheaf
import Vendor.Whole.Dec29.WeilShtuka.SheafTower
import Vendor.Whole.Dec18.TurokCmHartnollMp.RankinPower

/-!
# What the tower gives: Ramanujan for `τ` is the cancellation of the point sums, and the Weil side needs only the sheaf

Tom, 2026-12-29: "Prove TowerShape". With `RH.TowerShape.towerLefschetz` (no hypothesis) the tree's conditional theorems
on `τ` lose their tower hypothesis:

* **`ramanujan_iff_cancellation`**: at every prime `p ≥ 5`, `|τ(p)| ≤ 2p^{11/2}` exactly when the normalised Lefschetz
  sums over the `𝔽_{pⁿ}` are `O(p^{11n/2})` (`RH.TowerCancellation.Cancellation`);
* **`tau_window`**: `|τ(p)| ≤ 2p⁶` at every prime `p ≥ 5`, from the tower alone (the trivial estimate);
* **`ramanujan_of_sym10Sheaf`**: the `Sym¹⁰` sheaf input `RH.TauSheaf.Sym10Sheaf p` alone gives `|τ(p)| ≤ 2p^{11/2}`;
* **`sheafTowerAt_iff`**: the Weil-side input of the shtuka files, `RH.WeilShtuka.SheafTowerAt p`, is `Sym10Sheaf p`.
-/

set_option autoImplicit false

namespace RH.TowerShape

theorem ramanujan_iff_cancellation (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) :
    |(RH.Rank16Holonomy.tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) ↔ RH.TowerCancellation.Cancellation p :=
  RH.TowerCancellation.ramanujan_iff_cancellation p (towerLefschetz p h5)

theorem tau_window (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) :
    (RH.Rank16Holonomy.tau p : ℝ) ^ 2 ≤ 4 * ((p : ℝ) ^ 6) ^ 2 :=
  RH.RankinPower.tau_window p (by omega) (towerLefschetz p h5)

theorem ramanujan_of_sym10Sheaf (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (hS : RH.TauSheaf.Sym10Sheaf p) :
    |(RH.Rank16Holonomy.tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) :=
  RH.TauSheaf.ramanujan_of_sheaf p hS (towerLefschetz p h5)

theorem sheafTowerAt_iff (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    RH.WeilShtuka.SheafTowerAt p ↔ @RH.TauSheaf.Sym10Sheaf p ⟨hp⟩ :=
  ⟨fun h => (h hp h5).1, fun hS hp' _ => ⟨hS, @towerLefschetz p ⟨hp'⟩ h5⟩⟩

end RH.TowerShape
