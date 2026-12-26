import Vendor.Whole.Dec26.TwinNode.TwinNode

/-!
# Light sent round a five-fold node comes back the other way in time, and the two make a massive state

Tom, 2026-12-26: "this is really just about trapping light I realize into mass", "Push, keep chasing".

`ColourStack.lean`: the twelve steps of the close-packed crystal, with the interval `(x₀ + x₁ + x₂)² − 2|x|²` along the time axis `(111)`. The six coloured steps, which change the layer,
are null, light (`step_null`); the six inside the layer are colourless and have interval `−4`. `TwinNode.lean`: round a five-fold node the crystal comes back reversed in time.

* **`round_node_light`**: the shadow of a step of light of colour `c`, turned round five sectors, is the shadow of a step of light of the anticolour, and the two shadows add to a
  colourless step of the layer.
* **`light_into_mass`**: so for each step of light going up in time there is exactly the step of light going down in time over its turned shadow, and the two together are a step of
  the crystal inside the layer: colourless, of interval `−4`, not light. Light that goes round a five-fold node is turned back in time, and with its return it is massive.
* `twice_round`: one turn round the node reverses the crystal in time, a second gives it back; light closes on itself only after two turns.

**Triviality check.** `round_node_light` and `light_into_mass` are checked by the kernel on the six shadows of light and the three steps going up; the content is that the node's
turn is the twin of `TwinNode.lean` and that its partner is always one step of light, with the sum always a step of the layer. That two null vectors pointing forward and backward in
time add to a non-null one is ordinary relativity; here they are steps of one crystal, joined by the node.

What is not here: a dynamics in which light is caught at a node, or an energy of the node. "Light" and "mass" are the null and non-null steps of `RH.ColourStack.interval`,
not a field; that a cone of gravity in two dimensions of space is a point mass is a reading.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinNode

open RH.ColourStack RH.ColourGlue RH.EisensteinCount RH.TwistedNode

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] ZMod.decidableEq instDecidableEqFin Int.instDecidableEq instDecidableEqProd

/-- **Light comes back as its anticolour.** The shadow of a step of light of colour `c ≠ 0`, turned round a node of five sectors, is the shadow of a
step of the anticolour; the two shadows add to a colourless step of the layer. -/
theorem round_node_light : ∀ c : ZMod 3, c ≠ 0 → ∀ v ∈ states c, rot^[5] v ∈ states (-c) ∧ tint (v + rot^[5] v) = 0 ∧ quad (v + rot^[5] v) = 3 := by
  decide +kernel

/-- **Light trapped into mass.** For every step of light going up in time (`height 1`, interval `0`), the step whose shadow is its shadow turned round a
five-fold node goes down in time, is light too, and the two together are a step of the crystal (squared length `2`) inside the layer, colourless, of interval `−4`: not light. -/
theorem light_into_mass : ∀ x ∈ steps.filter (fun x => height x = 1), ∃ y ∈ steps.filter (fun x => height x = -1),
    plane y = rot^[5] (plane x) ∧ interval x = 0 ∧ interval y = 0 ∧ (x + y) 0 ^ 2 + (x + y) 1 ^ 2 + (x + y) 2 ^ 2 = 2 ∧ height (x + y) = 0 ∧ colour (x + y) = 0 ∧ interval (x + y) = -4 := by
  decide +kernel

/-- **One turn is not enough, two are**: round a five-fold node the crystal comes back reversed in time, round it twice as itself. -/
theorem twice_round (v : ℤ × ℤ) (h : ℤ) : (Over (rot^[5] v) h ↔ Over v (-h)) ∧ (Over (rot^[10] v) h ↔ Over v h) := by
  refine ⟨five_is_twin v h, ?_⟩
  rw [node_reverses]
  norm_num

end RH.TwinNode

#print axioms RH.TwinNode.round_node_light
#print axioms RH.TwinNode.light_into_mass
#print axioms RH.TwinNode.twice_round
