import Vendor.Whole.Dec29.DrumWalls.ShellShears
import Vendor.Whole.Dec30.TwinLink.HurwitzFrames

/-!
# The twelve tetrahedral turns of the cube on the contacts and on the 147 sites

Tom, 2026-12-30: "wire 143 144 147 into the twin chain".

The kernel's counts that `BetweenChain.lean` reads. The twelve tetrahedral turns of the cube (an even permutation of the axes with an even
number of sign changes, the symmetry the jitterbug keeps at every stage) act freely on the twelve contacts, so on the 147 sites within three
steps they fix `147` at the identity and `3` elsewhere (`RH.DrumWalls.nodes_are_pairs`: sites kept = pairs of contacts kept + 3).

**What was there**, used by name: `RH.TwelveRound.Move`, `move`, `contacts` (Dec26); `RH.DrumWalls.one`, `chi`, `ballF`,
`nodes_are_pairs` (Dec29); `hurwitz` (`HurwitzFrames.lean`).

* `tet`: the tetrahedral turns; `tet_card`: twelve; `tet_rot`: they are turns (`chi 3 = 1`).
* **`tet_free`**: a tetrahedral turn fixes all twelve contacts if it is the identity, none otherwise.
* **`tet_147`**: it fixes 147 sites if it is the identity, 3 otherwise.
* `tet_sums`, `hurwitz_sums`: the sums over the group that count the invariant patterns (`12 · 15` on the 147 sites, `12 · 12` on the pairs
  of contacts; `24 · 11`, `24 · 12` for the values `143, −1` and `144, 0` over the 24 Hurwitz units).

**Triviality check.** Finite checks over the 48 moves and the 24 Hurwitz units by the kernel, and `nodes_are_pairs`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Finset RH.TwelveRound RH.DrumWalls GoldenIcosian RH.SeedShell

attribute [-instance] Classical.decEq Classical.propDecidable

/-- The twelve tetrahedral turns of the cube: an even permutation of the axes and an even number of sign changes. -/
abbrev tet (g : Move) : Prop := Equiv.Perm.sign g.1 = 1 ∧ ∏ i, (g.2 i : ℤ) = 1

theorem tet_card : (univ.filter tet).card = 12 := by decide +kernel

theorem tet_rot : ∀ g : Move, tet g → chi 3 g = 1 := by decide +kernel

/-- **The tetrahedral turns act freely on the contacts.** -/
theorem tet_free : ∀ g : Move, tet g →
    ((contacts 2).filter fun v => move g v = v).card = if g = RH.DrumWalls.one then 12 else 0 := by decide +kernel

/-- **On the 147 sites: 147 at the identity, 3 at the other eleven tetrahedral turns.** -/
theorem tet_147 : ∀ g : Move, tet g →
    ((ballF 3).filter fun v => move g v = v).card = if g = RH.DrumWalls.one then 147 else 3 := by
  intro g hg
  rw [nodes_are_pairs.1 g (tet_rot g hg), tet_free g hg]
  split_ifs <;> norm_num

theorem tet_sums :
    ∑ g ∈ univ.filter tet, ((ballF 3).filter fun v => move g v = v).card = 12 * 15 ∧
    ∑ g ∈ univ.filter tet, ((contacts 2).filter fun v => move g v = v).card ^ 2 = 12 * 12 := by decide +kernel

theorem hurwitz_sums :
    (hurwitz.map fun h => if h.x0 = (2, 0) ∨ h.x0 = (-2, 0) then (143 : ℤ) else -1).sum = 24 * 11 ∧
    (hurwitz.map fun h => if h.x0 = (2, 0) ∨ h.x0 = (-2, 0) then (144 : ℤ) else 0).sum = 24 * 12 := by decide +kernel

end RH.TwinLink
