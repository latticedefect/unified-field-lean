import Mathlib

/-!
# The twist that keeps the electron on the `D₄` in `E₈`

Tom, 2027-01-01: "Chase D₄", "its twisted and it only interacts or tunnel inot phtono by alpha". Of the 240 roots of `E₈`, 24 lie in the four directions of space and time (`OnE8.lean`,
`ways_in_e8`). The other 216 have a part in the four hidden directions: for a given visible part the hidden part runs over one of the three eights of `D₄`, or over the 24 roots of
the hidden `D₄`. Let the wave change its sign along two of the hidden directions (`sgn`).

* **`eights_close`**: then over each of the three eights the signs add up to zero, and so do the signs times the hidden step. So the 192 roots that join the two parts give nothing, in
  Wilson's term and in the motion.
* **`hidden_close`**: over the 24 hidden roots the signs add up to `−8`, a fixed number, and the signs times the step to zero.
* `twist_twice`: the twist done twice is none.

**What the tree had, found only afterwards.** The electron as light with half a turn, and its vertex with light: `RH.LightVortex.mobius_two_turns`, `gives_off_light`, `square_closes`
(`Mobius.lean`), `one_round_flips` (`LightVortex/Twist.lean`). The split `240 = 24 + 24 + 192`: `gluing_counts`, and for every shell `e8_glue_all_shells` (hawking_page). New here is only
that a sign along two hidden directions closes the 216. `RH.LightVortex.light_blind_to_twist` says that light on an even self-dual lattice does not feel a spinor's sign, and that it has to
be put beside it; the sign here is put in too.

So a twisted wave sees the 24 ways of `D₄` and a mass, and nothing else of `E₈`. By numbers on the whole operator, with its 16 components: nothing leaks, to `10⁻¹³`, at random momenta;
and in a search from 1500 starts the only patterns without leakage are the six choices of two directions out of four.

**With light:** `RH.LightVortex.gives_off_light`.

**Put in, and not derived.** That the electron has the twist. That the price of the vertex is `α`. The mass that the closed roots leave, `224 r`, taken out by hand.
**Against the rule for `δ`:** the spinor in eight dimensions has 8 states that go forward in time, four copies of the electron's two, and the twist does not choose one. With 8 the value is
`137.0359003`, which misses.
-/

set_option autoImplicit false

namespace RH.CuspDressing

/-- The sign of the wave after the hidden step `h`, in doubled coordinates: it changes along the last two directions. -/
def sgn (h : Fin 4 → ℤ) : ℤ := if (h 2 + h 3) % 4 = 0 then 1 else -1

/-- The eight vectors `±2 e_j`. -/
def eightV : Finset (Fin 4 → ℤ) := (Fintype.piFinset fun _ => ({-2, 0, 2} : Finset ℤ)).filter fun h => ∑ i, h i ^ 2 = 4

/-- The two eights of entries `±1`, by the parity of the sum. -/
def eightS (p : Fin 2) : Finset (Fin 4 → ℤ) := (Fintype.piFinset fun _ => ({-1, 1} : Finset ℤ)).filter fun h => (∑ i, h i) % 4 = 2 * (p : ℤ)

/-- The 24 roots of the hidden `D₄`. -/
def hidden24 : Finset (Fin 4 → ℤ) := (Fintype.piFinset fun _ => ({-2, 0, 2} : Finset ℤ)).filter fun h => ∑ i, h i ^ 2 = 8

/-- **The three eights close.** -/
theorem eights_close :
    (eightV.card = 8 ∧ ∑ h ∈ eightV, sgn h = 0 ∧ ∀ j, ∑ h ∈ eightV, sgn h * h j = 0) ∧
      ∀ p, (eightS p).card = 8 ∧ ∑ h ∈ eightS p, sgn h = 0 ∧ ∀ j, ∑ h ∈ eightS p, sgn h * h j = 0 := by
  decide +kernel

/-- **The 24 hidden roots leave a number and no motion.** -/
theorem hidden_close : hidden24.card = 24 ∧ ∑ h ∈ hidden24, sgn h = -8 ∧ ∀ j, ∑ h ∈ hidden24, sgn h * h j = 0 := by
  decide +kernel

/-- **Twice the twist is none.** -/
theorem twist_twice (h : Fin 4 → ℤ) : sgn h * sgn h = 1 := by
  unfold sgn; split_ifs <;> norm_num

end RH.CuspDressing

#print axioms RH.CuspDressing.eights_close
#print axioms RH.CuspDressing.hidden_close
#print axioms RH.CuspDressing.twist_twice
