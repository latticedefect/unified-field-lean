# Leptons: the electrons have the masses of the down quarks, for all Higgs values; the neutral leptons cannot all be heavy

Item 41 of `dag/plans/2026-12-31_emad_physics_list.md`. Follows `Jan01/FourColours` (join 810), which left the charged leptons open.

## Found-table
| idea | what ours has | what was missing |
|---|---|---|
| who has the down quark's charges, and its Higgs fields | `RH.FourColours.down_two`, `neutralHiggs`, `down_blocks`, `down_escapes` (`Jan01/FourColours/FamilyShape.lean`) | the same for charge `∓1` and `0`, and that there are no others |
| one coupling, its sign under exchange | `RH.FamilyCoupling.one_coupling`, `coupling_swap`, `coupling_turn` (`Dec31/FamilyCoupling/OneCoupling.lean`) | used by name |
| seven couplings | `RH.FourColours.seven_couplings`, `sum_on_kind`, `symmetric_three` (`Seven.lean`) | what they leave of a relation between leptons and quarks |
| levels `0, m, m` | `masses`, `family_shape`, `one_pair_levels` | used by name |
| electron and down quark related | nothing. Searched: lepton, electron, neutrino, down quark, leptoquark, Yukawa, Georgi, b-tau, trinification, seesaw, Majorana, mass matrix, Pati, `SU(4)`; `find lepton` gives only `@mass` | `electron_is_down`, `same_levels` |
| a fourth colour | `Dec30/ThesisCh8/Generations.lean` and thesis §8: Pati and Salam's `SU(4)` on the places 5, 6, 7. `leptoquark_count_gram` (`Dec31/ThesisCh7/Roots.lean`) is another thing: roots between places 0–2 and 3–7 | the `SU(4)` on the places 3, 5, 6, 7, with the electric charge in it |
| thesis ch. 7 and 8 on leptons | the golden ladder `m = m_e φⁿ`, `lepton_dets`, Koide (`koide_iff`); §7.11 lists Yukawa matrices as open | no statement there ties the electron to the down quark; nothing here bears on the ladder |
| three readings tell one mass | not found: single mass, one mass, Stieltjes, Lehmann, mixture, spectral density (hits are other subjects) | `one_mass` |

## Results
1. **The relation.** One root of `SO(10)`, `−e₃ + e₅`, takes the anti-down quark to the electron and the positron to the down quark (`lq_moves`), and no neutral Higgs field feels it (`neutral_iff_four`). So `M_e = ± M_dᵀ ±` for all values of all four Higgs fields (`electron_is_down`), and the six levels are equal with their multiplicities (`same_levels`).
   The classical form is right: transposed, up to a sign for each field. All four blocks carry it at once.
2. **What is used.** Only that one step is kept (`relation`). Not `E₆`, not the families.
3. **Seven couplings.** The relation stays with the two places exchanged (`seven_slots`). As the places stand, the blocks `16·10·16` and `10·16·16` have their two numbers exchanged (`seven_blocks`): the product of the six masses still agrees (`product_stays`), and all levels agree for all Higgs values exactly when those two numbers have the same size (`agree_iff`), which holds for one field (`one_field`).
4. **Neutrinos.** The block `ν ν^c` is the up quark's (`neutrino_up`). Of the fifteen neutral fields at least two stay massless with seven numbers (`two_massless`), at least three with `E₈`'s (`three_massless`); one of them points along the Higgs values (`higgs_is_massless`). In numbers, generic values, not in Lean: exactly three and exactly two.

## Against experiment
It does not agree. `m_μ/m_e` is about 207 and `m_s/m_d` about 20, and those ratios hardly run. No Higgs values in the 27 help, since the relation holds for all. At least two neutrinos have a mass. Both are known faults of models with the 27 alone; no measured mass was fitted or is claimed.

## Triviality
`across` is one line. `higgs_is_massless` is that an antisymmetric form vanishes on equal vectors. The content is that one root does it for all Higgs values, `agree_iff`, and the count of the neutral states.

## Ledger of his files
All read through, statements and proofs, except: `Reflection/Certificate.lean` is integer tables, of which the definitions were read; lines over about 200 to 260 characters were cut in `Reflection/`, `Derivations/` and `Determination.lean`.

`Reflection/`
| file | what it proves | verdict |
|---|---|---|
| FiniteChecks, Certificate, Weights | tables of the 81 roots and their signs, checked | `one_coupling` needs none |
| Rigidity, Identifications, Consequences | eight signed turns leave one coupling; it alternates; 20 partners | ours: `one_coupling`, `coupling_swap` |
| Forms, Stable, Neutral | all 78 turns say the same | ours: `Kept` |
| Separation | 46 turns leave a second table | ours, sharper: `seven_couplings` |
| Exchange | the turn of the empty state as pair creation | nothing for us |
| Trade | a sign no rescaling removes | the signs are signs of the fields, `massMatrix_vol` |
| Grading, Lattice | additive charges kept are killed by 3 | ours: `charge_forced`, `digits_word` |
| Return, Reflection, Reading, Signal | the mirror `x − 2 mean` keeps the lattice only at width 8; 42 as a variance | `Jan01/EightReflection`; numbers of his clock |
| Operators, Sectors, Conservation | the mirror on `k` particles in `n` places, `n = 4k` | settled in the scout |
| Quotient, Coordinates, FamilyBridge, Consolidation | 30 + 51, the same pairing in two bases | packaging |

`Physics/Cascade/`
| file | what it proves | verdict |
|---|---|---|
| Clocks, Roots, Pairing | two clocks on the 240 roots, the 81 as a graph, a generation's anomalies | ours: `Frame.lean`, `charges_cancel`. His neutral pairing has one fixed Higgs direction and no lepton statement |
| Kernel, SignedAction, EightBridge, Transfer | 51 kernel states as `3(10 + 5̄) + 6·1`; transfer `sin²(9t/2)` | nothing for us |
| Occupation | the spinor form, one algebra, 3 + 5 places from `4l = 2^l` | nothing for us |
| Gauge, Connection (in Gauge), EightCircle | charges on five modes, the connection `[P, X]`, circles meet in three | settled in the scout |
| Affine, EightModes, EightLinear, EightCurrent, EightPulse | eight modes on the sphere, nine unseen numbers and a pulse that reads them | nothing for us |
| EightGeometry | light as `det(U − V) = 0` | item 4 of the scout |
| Maxwell, ResponseField, EightMaxwell | sourced Maxwell on the sphere in few waves, solvable iff no net charge | ours: `Jan01/ClosedSums`, `GaugeUniverse` |
| Spectrum, Mass, PlaneRead | `|ω| = n + 3/2`, `D² + m²` | ours: `SphereWaves`, `weyl_count` |
| Vacuum | the fermion vacuum gives one scalar kernel; **three readings tell one mass** | the second is real and general: `OneMass.lean` |
| VacuumReading, Response | the empty state; thermal response to a pulse | ours: `ThermalFlow` |
| FreeFall | temperature `H/2π` on a free fall | ours: `balanced_iff` |
| Geometry, Equations, Opening, Consequences | Einstein with `Λ = 3H²`, one dimension, one table | ours, or his packaging |

`Determination.lean`: collects these. `Derivations/ChargeLink`: the root that joins colour to weak is one, in his matching; nothing on leptons. `Higgs`: an `SU(2)` potential of degree four is `a + b|z|² + c|z|⁴`; no potential is used here.
`Chiral`, `SignedMass`, `Rotation`: a doublet at one frequency, his 66 × 15 map at mass `s`, its frames; nothing for us.

## Left
* A potential that chooses the Higgs values. What breaks the step between quark and lepton: no value of the 27's neutral fields does, so it has to be a field outside the 27. Which one, and with what coupling, is not worked out.
* A Lean proof that three is exact for some Higgs values.
