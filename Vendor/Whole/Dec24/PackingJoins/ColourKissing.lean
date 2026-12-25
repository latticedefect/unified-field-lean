import Vendor.Whole.Dec24.PackingJoins.KissingEight
import Vendor.Whole.Dec23.CubeGlue.TetracodeRoots
import Vendor.Whole.Nov17.ThesisFinalLean.Framework.Substrate.SpinlessBootstrap

/-!
# The kissing configuration of `E8` is the set of states of the tetracode's colour fluxes

What the Lean states:

* `tetracodeWords`: the nine words of the tetracode (`RH.ColourGlue.tetracode`) as a finite set.
* `e8RootsDbl_card_eq_sum_rootsOf`: the 240 roots of `E8` split by their four colour charges into the nine words,
  `240 = ∑_w |rootsOf w|`.
* `e8Point_rootsOf_subset`: the roots of charge `w`, scaled to the unit sphere, are points of the kissing configuration
  `e8Code`.
* `e8Code_card_eq_sum_rootsOf`: the kissing configuration has as many points as the roots summed over the charges.
* **`kissingNumber_eight_eq_colour_states`**: `SpherePacking.kissingNumber 8 = |rootsOf 0| + ∑_{w ≠ 0} ∏_i dim (colours (w i))`:
  the kissing number in dimension 8 is the 24 uncharged roots (the four copies of `A₂`) plus, for each of the eight nonzero
  tetracode words, the product of the dimensions of the colour fluxes in its four slots (`3 · 3 · 3 = 27`).

The bijection behind the count is `RH.ColourGlue.roots_states`: for a nonzero word `w`, the roots of charge `w` are, one for
one, the choices of a state of the flux `w i` in each slot.

Which objects it joins, and why this is on the path: OpenAI's kissing number (`SpherePacking.kissingNumber`, joined to the
tree's `E8` in `RH.PackingJoins.kissingNumber_eight`), the tree's colour fluxes of the tetracode (`RH.ColourGlue`,
`Vendor/Whole/Dec23/CubeGlue/`), and their reading `240 = 4 · 6 + 8 · 27`. The 240 contact points of the densest packing
in dimension 8 are the colour states of four `SU(3)` fluxes glued by the tetracode.
-/

namespace RH.PackingJoins

open RH.ColourGlue

/-- The nine words of the tetracode, as a finite set. -/
abbrev tetracodeWords : Finset (Fin 4 → ZMod 3) := Finset.univ.filter fun w => w ∈ tetracode

/-- The 240 roots of `E8` split by their four colour charges into the nine tetracode words. -/
theorem e8RootsDbl_card_eq_sum_rootsOf :
    RH.Thesis.PackingE8.e8RootsDbl.card = ∑ w ∈ tetracodeWords, (rootsOf w).card := by
  rw [Finset.card_eq_sum_card_fiberwise (s := RH.Thesis.PackingE8.e8RootsDbl) (f := fun x i => slot i x)
    (t := tetracodeWords) fun x _ => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, slots_mem x⟩)]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold rootsOf
  exact congrArg Finset.card (Finset.filter_congr fun x _ => funext_iff)

/-- The roots of charge `w`, scaled to the unit sphere, are points of the kissing configuration of `E8`. -/
theorem e8Point_rootsOf_subset (w : Fin 4 → ZMod 3) :
    (rootsOf w).map ⟨e8Point, e8Point_injective⟩ ⊆ e8Code.points := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  have hx' : x ∈ RH.GluedGenus.e8RootsDbl := by
    rw [RH.ColourLattice.e8RootsDbl_eq]; exact (Finset.mem_filter.1 hx).1
  exact Finset.mem_map.2 ⟨x, hx', rfl⟩

/-- The kissing configuration of `E8` has as many points as its roots summed over the colour charges. -/
theorem e8Code_card_eq_sum_rootsOf : e8Code.points.card = ∑ w ∈ tetracodeWords, (rootsOf w).card := by
  rw [e8Code_card, ← e8RootsDbl_card_eq_sum_rootsOf, RH.Thesis.PackingE8.e8RootsDbl_card]

/-- **The kissing number in dimension 8 counts colour-flux states**: the 24 uncharged roots plus, for each nonzero word of
the tetracode, the product of the dimensions of the colour fluxes in its four slots. -/
theorem kissingNumber_eight_eq_colour_states :
    SpherePacking.kissingNumber 8 =
      (((rootsOf 0).card + ∑ w ∈ tetracodeWords.erase 0, ∏ i, (colours (w i)).dim : ℕ) : ℕ∞) := by
  have hsum : ∑ w ∈ tetracodeWords.erase 0, ∏ i, (colours (w i)).dim = ∑ _w ∈ tetracodeWords.erase 0, 27 :=
    Finset.sum_congr rfl fun w hw => by
      have hwT := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hw)).2
      rw [← roots_dim hwT (Finset.ne_of_mem_erase hw), card_rootsOf hwT (Finset.ne_of_mem_erase hw)]
  have h0 : (0 : Fin 4 → ZMod 3) ∈ tetracodeWords := Finset.mem_filter.2 ⟨Finset.mem_univ _, tetracode.zero_mem⟩
  have hT : (tetracodeWords.erase 0).card = 8 := by rw [Finset.card_erase_of_mem h0, card_tetracode]
  rw [kissingNumber_eight, hsum, Finset.sum_const, hT, card_rootsOf_zero]
  rfl

/-- The thesis's three gluing counts of `240` (`Framework.Substrate.SpinlessBootstrap.gluing_counts_three_ways`:
`D₄ + D₄`, the tetracode's triangular layers, `A₄ + A₄`) are each the kissing number in dimension 8; the tetracode one is
`kissingNumber_eight_eq_colour_states` as a count of roots. -/
theorem kissingNumber_eight_eq_gluing_counts :
    SpherePacking.kissingNumber 8 = ((2 * 24 + 3 * (8 * 8) : ℕ) : ℕ∞) ∧
      SpherePacking.kissingNumber 8 = ((4 * 6 + 8 * 27 : ℕ) : ℕ∞) ∧
      SpherePacking.kissingNumber 8 = ((2 * 20 + 4 * (5 * 10) : ℕ) : ℕ∞) := by
  obtain ⟨h1, h2, h3⟩ := Framework.Substrate.SpinlessBootstrap.gluing_counts_three_ways
  exact ⟨by rw [kissingNumber_eight, h1]; rfl, by rw [kissingNumber_eight, h2]; rfl,
    by rw [kissingNumber_eight, h3]; rfl⟩

end RH.PackingJoins
