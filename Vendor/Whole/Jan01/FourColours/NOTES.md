# FourColours: the four colours of E₈ are family, colour, left and right; and what the family symmetry alone fixes

Items 2 and 6 of `Jan01/CascadeScout/NOTES.md`; item 36 of `dag/plans/2026-12-31_emad_physics_list.md`.

## Searches
`search_tree.sh`, `find`, and `rg` over Vendor, docs, dag/plans, scripts, Theorems, Solutions, paper, intake, for: trinification, tetracode, glue, colour digit, triality, charge quantisation, fractional charge, electric charge, hypercharge, centre of SU(3), `A₂⁴`, `SU(3)_L`, antisymmetric, family symmetry, three families, `ε_abc`.
Storyboard: the beat on the tetracode (`e8_glue`, 27 roots for each word, the colours as layers); no beat on the charge.

## What the tree had
* The glue: `RH.ColourGlue.e8_glue`, `slots_mem`, `tetracode_dual`, `roots_states`, `card_rootsOf`. The generation: `RH.ThesisCh8.gen16`, `t3`, `hyp`, `charges`, `su2L_root`. In two orders of the eight coordinates; no file joined them.
* `RH.ChemicalPotential.electric_integral`: quarks of charge `2/3`, `−1/3` with no net colour have a whole charge. There the charges are put in, "not derived".
* `RH.RootTriangle.TrialityColours`: triality carried onto the tetracode's planes by `mapW`: two fixed, two turned, no digit moved. Which two was "a choice".
* `RH.FamilyCoupling`: `one_coupling`, `masses` (one Higgs field), `massMatrix_vol`, `one_of_each`. `RH.ColourTime.eight`, `tri_frame`.
* Not found: the isometry to the generation, charge read from the glue, a statement with the family symmetry alone, `SU(3) × SO(10)`.

## Findings
1. The isometry is a reordering of the coordinates, `(x₀, x₁, x₂, x₇, x₆, x₃, x₄, x₅)`; no halves, no signs. The Weyl groups of left and right give others that fix family and colour; the Lean needs only the one.
2. `left = family + colour`, `right = family − colour`. The charge is a form on left and right only, `3Q ≡ left − right ≡ −colour`. The quark `3` has digit `1`, so the sign is minus.
3. `charge_forced`: whole charges for the roots without colour force thirds of the colour digit for everything in E₈.
4. The two readings of "colour". The star's colours are at 90°, three states of one quark are at 60°: not the same alone (`not_colour_alone`). With `hand` they are the quark colours and the families turned together, the sign is the hand, and the eight are one up quark of each colour, all in different families, their antiquarks, and a neutral weak root for each hand.
   `EightReflection`'s rows are then time and three (colour, family) pairs, and its two signs left and right.
5. Family symmetry alone: `± g ε_abc` for any three fields; any number of Higgs fields; `0, m, m` for a pair of fields that stands alone.
6. **Two corrections to the scout's item 6.** The count is **7**, not 16 (`seven_couplings`). Sixteen is the count for the signed reflections, a finite group; recomputed: 7 with charges that add up and 9 with charges that do not. And "three different masses need the family symmetry broken" holds for the up quarks (`up_alone`, `up_quarks`) and not for the down quarks:
   `d` and `D` have the same family, colour and charge, and with one unit of each of the four neutral Higgs fields the squared levels are `1, φ², φ⁻²` (`down_escapes`). The golden ratio comes from the simplest choice of four unit vectors and means nothing for nature.

## Verdict
Real joins: the tetracode is the table of matter; charge is forced; the star's eight are quarks, antiquarks and weak roots. The mass part is sharper than the scout's.

## Left
* Charged leptons: they have partners too (two fields of charge `−1` in the 27, as the down quarks by the same symmetry of family, left and right). Done in `Jan01/Leptons/`.
* Which Higgs values a potential would choose; `SU(5)` and the Standard Model's group in the place of `SO(10)`.
* Whether `hand` can be singled out: it is a choice, as `mapW` was.
