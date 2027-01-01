import Vendor.Whole.Dec31.WholeCounts.WholeCounts

/-!
# Half the regular character of the Klein group: whole on every cyclic subgroup, half on the group

Mined from OpenAI's release of 31 December 2026, *The arithmetic tensor curve*, the guide §2.4 (from paper VI,
Example 93.2): half the regular character of the Klein four-group is a character on every cyclic subgroup, yet all four
of its coefficients are `1/2`. It is why their interpolated class function `∑ cᵢ tr Uᵢ` is not yet known to be a
character.

On `V = ℤ/2 × ℤ/2` (written additively), `f = (2, 0, 0, 0)`. Proved here, with no hypothesis, by computation:

* **`half_coeffs`**: `∑_g f(g) χ_a(g) = 2` for each of the four characters `χ_a`, so each multiplicity is `2/4 = 1/2`;
  and `half_not_whole`: `4 ∤ 2`.
* **`half_cyclic`**: on every cyclic subgroup `{0, h}`, `f(0) ± f(h) = 2`: multiplicities `1` and `1`, whole.
* **`half_dimension`**: the dimension `2` passes the tree's test of `RH.WholeCounts.whole_iff`: every `anti 2 k ≥ 0`.
* **`half_wedge`**: the exterior square `Λ²f(g) = (f(g)² − f(2g))/2` has `∑_g (f(g)² − f(2g)) = −4`, so its trivial
  multiplicity is `−4/8 = −1/2`: not whole, and negative.

**What it teaches.** The dimension test of `WholeCounts` and restriction to cyclic subgroups both miss a fractional
multiplicity; the trivial multiplicity of the exterior square catches it. To know a class function is a character one
needs the exterior powers as class functions, not only their dimensions.

**Not proved here.** Anything about OpenAI's interpolation; only their example.
-/

set_option autoImplicit false

namespace RH.HeckeLegs

/-- The Klein four-group, additively. -/
abbrev V4 := ZMod 2 × ZMod 2

/-- Half the regular character. -/
def half (g : V4) : ℤ := if g = 0 then 2 else 0

/-- The character of `a`: `g ↦ (−1)^(a·g)`. -/
def chr (a g : V4) : ℤ := if a.1 * g.1 + a.2 * g.2 = 0 then 1 else -1

/-- **Each of the four coefficients is `2/4`.** -/
theorem half_coeffs : ∀ a : V4, ∑ g : V4, half g * chr a g = 2 := by decide

theorem half_not_whole : ¬ (4 : ℤ) ∣ 2 := by decide

/-- **Whole on every cyclic subgroup**: on `{0, h}`, `h ≠ 0`, both multiplicities `(f(0) ± f(h))/2` are `1`. -/
theorem half_cyclic : ∀ h : V4, h ≠ 0 → half 0 + half h = 2 ∧ half 0 - half h = 2 := by decide

/-- **The dimension is whole**: it passes `whole_iff`. -/
theorem half_dimension : ∀ k : ℕ, 0 ≤ RH.WholeCounts.anti ((half 0 : ℤ) : ℝ) k :=
  (RH.WholeCounts.whole_iff _).2 ⟨2, by simp [half]⟩

/-- **The exterior square is not whole**: `∑_g (f(g)² − f(2g)) = −4`, a trivial multiplicity of `−1/2`. -/
theorem half_wedge : ∑ g : V4, (half g ^ 2 - half (g + g)) = -4 := by decide

end RH.HeckeLegs

#print axioms RH.HeckeLegs.half_coeffs
#print axioms RH.HeckeLegs.half_not_whole
#print axioms RH.HeckeLegs.half_cyclic
#print axioms RH.HeckeLegs.half_dimension
#print axioms RH.HeckeLegs.half_wedge
