import Vendor.Whole.Dec29.TowerShape.Final
import Vendor.Whole.Dec29.DeuringQ.DeuringUpperQ
import Vendor.Whole.Dec29.SupersingularQ.Tower

/-!
# `τ`'s tower over every `𝔽_{pⁿ}`, with no hypothesis

Tom, 2026-12-29: "Prove TowerShape". Route: `dag/plans/2026-12-29_towershape_route.md`.

* **`towerLefschetz`**: `TowerLefschetz p` at every prime `p ≥ 5`: for every `n ≥ 1`,
  `Σ_{(A,B) ∈ 𝔽_{pⁿ}², 4A³+27B² ≠ 0} h₁₀(a_{A,B}, pⁿ) = (pⁿ − 1)(−1 − γ₁ⁿ − γ₂ⁿ)`, `γ₁ + γ₂ = τ(p)`, `γ₁γ₂ = p¹¹`.
  `towerLefschetz_of_inputs` with Deuring's upper bound over `𝔽_q` (`RH.DeuringQ.deuringUpperQ`) and the supersingular
  curves over `𝔽_q` (`RH.SupersingularQ.hss`, `ss_sum_even_le`, `ss_sum_odd`).
* **`towerShape`**: `RH.WeilES.TowerShape p` (`RH.EichlerSelberg.towerLefschetz_iff_shape`).
-/

set_option autoImplicit false

namespace RH.TowerShape

/-- **`τ`'s tower identity over every `𝔽_{pⁿ}`, at every prime `p ≥ 5`.** -/
theorem towerLefschetz (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) : RH.TowerCancellation.TowerLefschetz p :=
  towerLefschetz_of_inputs p h5
    (fun n hn => RH.DeuringQ.deuringUpperQ h5 (by omega))
    (fun n hn => RH.SupersingularQ.hss p n h5 hn)
    (fun n hn he => RH.SupersingularQ.ss_sum_even_le p n h5 hn he)
    (fun n ho => RH.SupersingularQ.ss_sum_odd p n h5 (by obtain ⟨j, rfl⟩ := ho; omega) ho)

/-- **`TowerShape p` at every prime `p ≥ 5`**: `H¹_c` of the `j`-line with `Sym¹⁰` coefficients has the Eisenstein root
and a pair of product `p¹¹`, read off from the points of the curves over every `𝔽_{pⁿ}`. -/
theorem towerShape (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) : RH.WeilES.TowerShape p :=
  (RH.EichlerSelberg.towerLefschetz_iff_shape h5).1 (towerLefschetz p h5)

end RH.TowerShape
