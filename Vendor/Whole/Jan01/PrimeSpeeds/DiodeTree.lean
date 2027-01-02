import Vendor.Whole.Jan01.PrimeSpeeds.Network
import Vendor.Whole.Jan01.PrimeSpeeds.Diode

/-!
# Where six to one is forced: a network of seven neighbours with no closed loop

`Diode.lean`: the crystal's twelve steps have no split six to one along any axis. Here is the network that has it: seven neighbours at every place and no closed loop. From a start every other place has one neighbour nearer and six further (`Network.nearer_unique`, `nearer_exists`), and the walk goes out at `5/7`, the derivation chain's net flow (`Crystal.crystal_flow`).
-/

set_option autoImplicit false

namespace RH.PrimeSpeeds.Diode

/-! ## Where six to one is forced -/

/-- **Six to one is forced on a network of seven neighbours with no closed loop**: from a start, every other place has exactly one neighbour nearer (`Network.nearer_unique`, `nearer_exists`), six further, and the walk goes out at the speed `5/7`, the derivation chain's net flow. -/
theorem six_one_on_a_tree {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (hd : ∀ v, G.degree v = 7) (o : V) :
    Filter.Tendsto (fun n : ℕ => ((Network.netStep G)^[n] fun w => (G.dist o w : ℝ)) o / n) Filter.atTop (nhds (5 / 7)) := by
  have h := Network.tree_speed hG (q := 6) (by norm_num) (fun v => by rw [hd]) o
  have e : spd ((6 : ℕ) : ℝ) = 5 / 7 := by norm_num [spd]
  rwa [e] at h

end RH.PrimeSpeeds.Diode
