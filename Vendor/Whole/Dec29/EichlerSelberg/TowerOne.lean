import Vendor.Whole.Dec29.EichlerSelberg.PeriodDataDelta
import Vendor.Whole.Dec29.DeuringCount.DeuringClosed

/-!
# The first floor of the tower at every prime `p ≥ 5`

Eichler–Selberg for `τ` (`eichlerSelberg12`, from the period polynomial of `Δ`) and Deuring's count
(`RH.DeuringCount.towerOne_of_eichlerSelberg`) give **`towerOne`**: `RH.WeilES.TowerOne p`, i.e.
`towerSum p 1 = (p − 1)(−1 − τ(p))` (the Lefschetz sum of `Sym¹⁰` over the curves `y² = x³ + Ax + B` over `𝔽_p`),
at every prime `p ≥ 5`, with no hypothesis.
-/

set_option autoImplicit false

namespace RH.EichlerSelberg

/-- **The first floor of the tower**, at every prime `p ≥ 5`. -/
theorem towerOne {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) : RH.WeilES.TowerOne p :=
  RH.DeuringCount.towerOne_of_eichlerSelberg h5 (eichlerSelberg12 hp.out)

/-- **`τ`'s tower is its shape.** With the first floor proved, the tower identity over every `𝔽_{pⁿ}`
(`RH.TowerCancellation.TowerLefschetz`) holds exactly when `H¹_c` has its shape: the Eisenstein root and a rank-2 piece
of determinant `p¹¹` (`RH.WeilES.TowerShape`), at every prime `p ≥ 5`. -/
theorem towerLefschetz_iff_shape {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) :
    RH.TowerCancellation.TowerLefschetz p ↔ RH.WeilES.TowerShape p :=
  ⟨fun h => ((RH.WeilES.towerLefschetz_iff_shape_and_one p).1 h).1,
    fun h => (RH.WeilES.towerLefschetz_iff_shape_and_one p).2 ⟨h, towerOne h5⟩⟩

/-- The kernel's check at `p ≤ 19` (`RH.WeilES.eichlerSelberg12_small`) and the theorem state the same `Prop`. -/
example : RH.WeilES.EichlerSelberg12 19 := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact RH.WeilES.eichlerSelberg12_small 19 (by simp)

end RH.EichlerSelberg
