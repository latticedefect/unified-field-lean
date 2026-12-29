import Vendor.Whole.Dec28.TauSheaf.TauSheaf

/-!
# The Weil-side inputs for `τ`, prime by prime: the hypothesis the shtuka files now take

Tom, 2026-12-29: "go do all of it". `RH.Rank16Holonomy.DeligneBound` (`|τ(p)| ≤ 2p^{11/2}` at every prime) is a hypothesis
of the shtuka picture (`RH.PhaseIndependence.Shtuka`, `RH.ProofStitch`), of the rank-16 mass gap and of `Δ`'s phases.
`RH.TauSheaf` reduces it to two inputs at each prime `p ≥ 5`: the `Sym¹⁰` sheaf input `Sym10Sheaf p` and the tower identity
`TowerLefschetz p`. Two producers feed `Sym10Sheaf p`:

* AxiomMath's Weil conjectures (`RH.WeilDischarge.sym10SheafW_of_occurs`, through Deligne's occurrence `Sym10Occurs p`);
* Weil II with coefficients (`RH.TauWeilII.sym10SheafW_of_weilIIData`).

Both import the AxiomWeil port, whose closure cannot meet grh-compact's (root `reprMap`), which the shtuka picture reaches
through `RH.generalized_riemann_hypothesis`. So the shtuka files take the inputs in the form stated here, from `TauSheaf`
alone, and the port side proves this form (`Vendor/Whole/Dec29/WeilShtuka/WeilShtukaPort.lean`).

* `SheafTowerAt p`: at `p ≥ 5`, `Sym10Sheaf p ∧ TowerLefschetz p` (nothing at `p = 2, 3`);
* `deligneAt_of_sheafTowerAt`: `|τ(p)| ≤ 2p^{11/2}` at `p` from the inputs at `p` alone (`p = 2, 3` by
  `RH.TowerCancellation.deligne_two_three`);
* `SheafTower`, `deligneBound_of_sheafTower`: at every prime, `DeligneBound` (`RH.TauSheaf.deligneBound_of_sheaf`).
-/

set_option autoImplicit false

noncomputable section

open RH.Rank16Holonomy RH.TowerCancellation RH.TauSheaf

namespace RH.WeilShtuka

/-- **The Weil-side inputs for `τ` at `p`**: for `p` prime and `p ≥ 5`, the `Sym¹⁰` sheaf input and the tower identity. -/
def SheafTowerAt (p : ℕ) : Prop :=
  ∀ hp : p.Prime, 5 ≤ p → @Sym10Sheaf p ⟨hp⟩ ∧ @TowerLefschetz p ⟨hp⟩

/-- **The Weil-side inputs for `τ` at every prime.** -/
def SheafTower : Prop := ∀ p, SheafTowerAt p

/-- **Deligne's bound at `p` from the inputs at `p`**: `RH.TauSheaf.ramanujan_of_sheaf` at `p ≥ 5`, and
`RH.TowerCancellation.deligne_two_three` at `p = 2, 3`. -/
theorem deligneAt_of_sheafTowerAt {p : ℕ} (hp : p.Prime) (h : SheafTowerAt p) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) := by
  by_cases h5 : 5 ≤ p
  · exact @ramanujan_of_sheaf p ⟨hp⟩ (h hp h5).1 (h hp h5).2
  · have : p = 2 ∨ p = 3 := by
      interval_cases p <;> simp_all <;> norm_num at hp
    rw [deligne_at_iff]
    rcases this with rfl | rfl
    · exact deligne_two_three.1
    · exact deligne_two_three.2

/-- **`DeligneBound` from the inputs at every prime**, `RH.TauSheaf.deligneBound_of_sheaf`. -/
theorem deligneBound_of_sheafTower (h : SheafTower) : DeligneBound :=
  deligneBound_of_sheaf fun p hp h5 => h p hp h5

end RH.WeilShtuka
